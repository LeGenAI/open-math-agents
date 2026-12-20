import OMAStatements.S_mo_20193

namespace Sol

open OMA.S_mo_20193

def ind {E S : Type} [DecidableEq E] [DecidableEq S] (e : E) (s : S) : Chain E S :=
  fun i j => if i = e then if j = s then 1 else 0 else 0

def letter {E S : Type} [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (a : E × Bool) (s : S) : Chain E S :=
  fun i j => if i = a.1 then
      (if a.2 then (if j = s then 1 else 0) else (if p a.1 j = s then -1 else 0))
    else 0

theorem boundary_add {E S : Type} [Fintype E] [Fintype S] (p : E → Equiv.Perm S)
    (x y : Chain E S) (w : S → ℤ) :
    boundary p (fun i j => x i j + y i j) w = boundary p x w + boundary p y w := by
  simp only [boundary, add_mul, Finset.sum_add_distrib]

theorem boundary_comb {E S : Type} [Fintype E] [Fintype S] (p : E → Equiv.Perm S)
    (x y z : Chain E S) (w : S → ℤ) :
    boundary p (fun i j => x i j + (y i j - z i j)) w =
      boundary p x w + (boundary p y w - boundary p z w) := by
  simp only [boundary, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem boundary_ind {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (e : E) (s : S) (w : S → ℤ) :
    boundary p (ind e s) w = w s - w (p e s) := by
  unfold boundary
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single s]
    · simp [ind]
    · intro b _ hb
      simp [ind, hb]
    · intro h
      exact absurd (Finset.mem_univ s) h
  · intro b _ hb
    simp [ind, hb]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem boundary_letter {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (a : E × Bool) (s : S) (w : S → ℤ) :
    boundary p (letter p a s) w = w s - w (step p a s) := by
  obtain ⟨e, b⟩ := a
  unfold boundary
  rw [Finset.sum_eq_single e]
  · cases b
    · rw [Finset.sum_eq_single ((p e).symm s)]
      · simp [letter, step] <;> ring
      · intro j _ hj
        have hne : p e j ≠ s := by
          intro h
          apply hj
          rw [← h, Equiv.symm_apply_apply]
        simp [letter, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single s]
      · simp [letter, step]
      · intro j _ hj
        simp [letter, hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · intro b' _ hb'
    simp [letter, hb']
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem part2 {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (u : Word E) : ∀ (s : S) (w : S → ℤ),
    boundary p (lifted p u s) w = w s - w (dest p u s) := by
  induction u with
  | nil =>
    intro s w
    simp [boundary, lifted, dest]
  | cons a u ih =>
    intro s w
    have hsplit : lifted p (a :: u) s =
        fun i j => letter p a s i j + lifted p u (step p a s) i j := by
      funext i j
      rfl
    rw [hsplit, boundary_add p (letter p a s) (lifted p u (step p a s)) w,
      boundary_letter, ih]
    simp only [dest]
    ring

theorem sum_delta {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (z : Chain E S) (i : E) (j : S) :
    ∑ e, ∑ s, z e s * (if i = e then if j = s then (1 : ℤ) else 0 else 0) = z i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem part1a {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (o : S) (r : S → Word E) (hr : ∀ s, dest p (r s) o = s)
    (e : E) (s : S) : closed p (loop p (fun j => lifted p (r j) o) e s) := by
  intro w
  show boundary p (fun i j => ind e s i j +
    (lifted p (r s) o i j - lifted p (r (p e s)) o i j)) w = 0
  rw [boundary_comb p (ind e s) (lifted p (r s) o) (lifted p (r (p e s)) o) w,
    boundary_ind, part2 p (r s) o w, part2 p (r (p e s)) o w, hr s, hr (p e s)]
  ring

theorem part1b {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (o : S) (r : S → Word E) (z : Chain E S) (hz : closed p z)
    (i : E) (j : S) :
    z i j = ∑ e, ∑ s, z e s * loop p (fun k => lifted p (r k) o) e s i j := by
  have h0 : boundary p z (fun k => lifted p (r k) o i j) = 0 := hz _
  calc z i j = z i j + boundary p z (fun k => lifted p (r k) o i j) := by
        rw [h0, add_zero]
    _ = ∑ e, ∑ s, z e s * (if i = e then if j = s then (1 : ℤ) else 0 else 0) +
          ∑ e, ∑ s, z e s * (lifted p (r s) o i j - lifted p (r (p e s)) o i j) := by
        rw [sum_delta] <;> rfl
    _ = ∑ e, ∑ s, z e s * loop p (fun k => lifted p (r k) o) e s i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [loop]
        ring

theorem mono_none_apply (b : Bool) : mono none b = !b := rfl

theorem mono_none_symm (b : Bool) : (mono none).symm b = !b := rfl

theorem mono_some_apply (x b : Bool) : mono (some x) b = b := rfl

theorem mono_some_symm (x b : Bool) : (mono (some x)).symm b = b := rfl

theorem part3 (u : Word (Option Bool)) : ∀ i j,
    lifted mono u false i j + lifted mono u true i j = downstairs u i := by
  induction u with
  | nil =>
    intro i j
    simp [lifted, downstairs]
  | cons a u ih =>
    intro i j
    have hl : ∀ s, lifted mono (a :: u) s i j =
        letter mono a s i j + lifted mono u (step mono a s) i j := fun s => rfl
    have hd : downstairs (a :: u) i =
        (if i = a.1 then if a.2 then 1 else -1 else 0) + downstairs u i := rfl
    rw [hl, hl, hd, ← ih i j]
    obtain ⟨e, b⟩ := a
    rcases e with _ | x <;> rcases i with _ | y <;> cases b <;> cases j <;>
      (try cases x) <;> (try cases y) <;>
      simp [letter, step, mono_none_apply, mono_none_symm, mono_some_apply,
        mono_some_symm] <;> ring

theorem part4 (σ : Equiv.Perm Bool) : (∀ s, σ s = s) ∨ (∀ s, mono none (σ s) = s) := by
  have hinj : σ false ≠ σ true := fun h => by simpa using σ.injective h
  cases h0 : σ false <;> cases h1 : σ true
  all_goals first
    | exact absurd (h0.trans h1.symm) hinj
    | (left; intro s; cases s <;> assumption)
    | (right; intro s; cases s <;> simp [h0, h1, mono_none_apply])

theorem part5 (v : Bool → Bool → ℤ) : closed mono (handles v) := by
  intro w
  simp [boundary, handles, Fintype.sum_option, mono_some_apply]

theorem closed_none (z : TChain) (hz : closed mono z) : z none false = z none true := by
  have h := hz (fun b => if b then 0 else 1)
  simp [boundary, Fintype.sum_option, Fintype.sum_bool, mono_none_apply,
    mono_some_apply] at h
  omega

theorem part6 (z : TChain) (hz : closed mono z) : ∃! v, homologous z (handles v) := by
  have hn := closed_none z hz
  refine ⟨fun i j => z (some i) j, ?_, ?_⟩
  · refine ⟨z none false, 0, ?_⟩
    intro i j
    rcases i with _ | i
    · cases j <;> simp [handles, cap, hn]
    · simp [handles, cap]
  · rintro v ⟨a, b, h⟩
    funext i j
    have h1 := h (some i) j
    simp [handles, cap] at h1
    exact h1.symm

theorem part7 : ∃ z, closed mono z ∧ ¬homologous z (fun i j => z i (!j)) := by
  refine ⟨handles (fun i j => if i then (if j then 0 else 1) else 0), part5 _, ?_⟩
  rintro ⟨a, b, h⟩
  have h1 := h (some true) false
  simp [handles, cap] at h1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_20193.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E S _ _ _ _ p o r hr
    exact ⟨fun e s => Sol.part1a p o r hr e s, fun z hz i j => Sol.part1b p o r z hz i j⟩
  · intro E S _ _ _ _ p u s w
    exact Sol.part2 p u s w
  · intro u i j
    exact Sol.part3 u i j
  · exact Sol.part4
  · exact Sol.part5
  · exact Sol.part6
  · exact Sol.part7
