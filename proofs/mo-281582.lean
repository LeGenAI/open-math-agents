import OMAStatements.S_mo_281582
import Mathlib

namespace Sol

variable {d k : Nat} {V : Type*}

theorem zero_ne_top (hk : 0 < k) : (0 : Fin (k+1)) ≠ OMA.S_mo_281582.top k := by
  intro h
  have h' : ((0 : Fin (k+1)) : Nat) = k := congrArg Fin.val h
  first
  | (rw [Fin.val_zero] at h'; omega)
  | (simp at h'; omega)
  | (simp at h')
  | omega

theorem reset_self (a : OMA.S_mo_281582.Grid d k) (i : Fin d) :
    OMA.S_mo_281582.reset a i i = 0 := by
  first
  | exact if_pos rfl
  | simp [OMA.S_mo_281582.reset]

theorem reset_ne (a : OMA.S_mo_281582.Grid d k) {i j : Fin d} (h : i ≠ j) :
    OMA.S_mo_281582.reset a j i = a i := by
  first
  | exact if_neg h
  | (simp only [OMA.S_mo_281582.reset]; exact if_neg h)
  | simp [OMA.S_mo_281582.reset, h]

theorem reset_comm (a : OMA.S_mo_281582.Grid d k) (i j : Fin d) :
    OMA.S_mo_281582.reset (OMA.S_mo_281582.reset a i) j
      = OMA.S_mo_281582.reset (OMA.S_mo_281582.reset a j) i := by
  funext x
  by_cases hxi : x = i
  · by_cases hxj : x = j
    · subst hxi
      subst hxj
      rfl
    · rw [reset_ne _ hxj, hxi, reset_self, reset_self]
  · by_cases hxj : x = j
    · rw [hxj, reset_self]
      rw [hxj] at hxi
      rw [reset_ne _ hxi, reset_self]
    · rw [reset_ne _ hxj, reset_ne _ hxi, reset_ne _ hxi, reset_ne _ hxj]

/-- Number of coordinates at the top value. -/
def cnt (a : OMA.S_mo_281582.Grid d k) : Nat :=
  (Finset.univ.filter (fun x => a x = OMA.S_mo_281582.top k)).card

theorem cnt_reset (hk : 0 < k) (a : OMA.S_mo_281582.Grid d k) (i : Fin d)
    (hi : a i = OMA.S_mo_281582.top k) :
    cnt (OMA.S_mo_281582.reset a i) + 1 = cnt a := by
  have hs : (Finset.univ.filter
        (fun x => OMA.S_mo_281582.reset a i x = OMA.S_mo_281582.top k)) =
      (Finset.univ.filter (fun x => a x = OMA.S_mo_281582.top k)).erase i := by
    ext x
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    by_cases hx : x = i
    · rewrite [hx, reset_self]
      constructor
      · intro h0
        exact absurd h0.2 (zero_ne_top hk)
      · intro h0
        exact (h0.1 rfl).elim
    · rewrite [reset_ne a hx]
      constructor
      · intro h0
        exact ⟨hx, h0⟩
      · intro h0
        exact h0.2
  have hmem : i ∈ Finset.univ.filter (fun x => a x = OMA.S_mo_281582.top k) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hi⟩
  have h1 := Finset.card_erase_of_mem hmem
  have h2 := Finset.card_pos.mpr ⟨i, hmem⟩
  show (Finset.univ.filter
        (fun x => OMA.S_mo_281582.reset a i x = OMA.S_mo_281582.top k)).card + 1 =
      (Finset.univ.filter (fun x => a x = OMA.S_mo_281582.top k)).card
  rewrite [hs]
  omega

theorem cnt_eq_zero (a : OMA.S_mo_281582.Grid d k)
    (ha : ∀ i, a i ≠ OMA.S_mo_281582.top k) : cnt a = 0 := by
  show (Finset.univ.filter (fun x => a x = OMA.S_mo_281582.top k)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  exact ha x

theorem exists_top (a : OMA.S_mo_281582.Grid d k) (h : cnt a ≠ 0) :
    ∃ i, a i = OMA.S_mo_281582.top k := by
  by_contra hne
  apply h
  apply cnt_eq_zero
  intro i hi
  exact hne ⟨i, hi⟩

/-- Values on the grid points with no top coordinate. -/
noncomputable def base (h : {a : OMA.S_mo_281582.Grid d k // ∀ i, a i ≠ OMA.S_mo_281582.top k} → V)
    (v0 : V) (a : OMA.S_mo_281582.Grid d k) : V :=
  if H : ∀ i, a i ≠ OMA.S_mo_281582.top k then h ⟨a, H⟩ else v0

/-- Recursive extension: with fuel `n + 1`, peel off one chosen top coordinate. -/
noncomputable def F (T : Fin d → OMA.S_mo_281582.Grid d k → V → V)
    (b : OMA.S_mo_281582.Grid d k → V) : Nat → OMA.S_mo_281582.Grid d k → V
  | 0, a => b a
  | n+1, a =>
    if H : ∃ i, a i = OMA.S_mo_281582.top k then
      T (Classical.choose H) a (F T b n (OMA.S_mo_281582.reset a (Classical.choose H)))
    else b a

theorem F_zero (T : Fin d → OMA.S_mo_281582.Grid d k → V → V)
    (b : OMA.S_mo_281582.Grid d k → V) (a : OMA.S_mo_281582.Grid d k) :
    F T b 0 a = b a := by
  first
  | rfl
  | simp only [F]

theorem F_succ (T : Fin d → OMA.S_mo_281582.Grid d k → V → V)
    (b : OMA.S_mo_281582.Grid d k → V) (n : Nat) (a : OMA.S_mo_281582.Grid d k)
    (H : ∃ i, a i = OMA.S_mo_281582.top k) :
    F T b (n+1) a =
      T (Classical.choose H) a (F T b n (OMA.S_mo_281582.reset a (Classical.choose H))) := by
  first
  | (simp only [F]; rw [dif_pos H])
  | simp only [F, dif_pos H]
  | (rw [F, dif_pos H])
  | exact dif_pos H

theorem F_step (hk : 0 < k) (T : Fin d → OMA.S_mo_281582.Grid d k → V → V)
    (b : OMA.S_mo_281582.Grid d k → V) (a : OMA.S_mo_281582.Grid d k)
    (H : ∃ i, a i = OMA.S_mo_281582.top k) :
    F T b (cnt a) a =
      T (Classical.choose H) a
        (F T b (cnt (OMA.S_mo_281582.reset a (Classical.choose H)))
          (OMA.S_mo_281582.reset a (Classical.choose H))) := by
  have hj : a (Classical.choose H) = OMA.S_mo_281582.top k := Classical.choose_spec H
  have hc := cnt_reset hk a (Classical.choose H) hj
  rewrite [← hc]
  exact F_succ T b _ a H

theorem key (hk : 0 < k) (T : Fin d → OMA.S_mo_281582.Grid d k → V → V)
    (b : OMA.S_mo_281582.Grid d k → V)
    (hT : ∀ (i j : Fin d) (a : OMA.S_mo_281582.Grid d k), i ≠ j → a i = OMA.S_mo_281582.top k → a j = OMA.S_mo_281582.top k → ∀ v,
      T i a (T j (OMA.S_mo_281582.reset a i) v) = T j a (T i (OMA.S_mo_281582.reset a j) v)) :
    ∀ m (a : OMA.S_mo_281582.Grid d k), cnt a = m → ∀ i, a i = OMA.S_mo_281582.top k →
      F T b (cnt a) a =
        T i a (F T b (cnt (OMA.S_mo_281582.reset a i)) (OMA.S_mo_281582.reset a i)) := by
  intro m
  induction m with
  | zero =>
    intro a ha i hi
    have := cnt_reset hk a i hi
    exfalso
    omega
  | succ m ih =>
    intro a ha i hi
    have H : ∃ j, a j = OMA.S_mo_281582.top k := ⟨i, hi⟩
    have hj : a (Classical.choose H) = OMA.S_mo_281582.top k := Classical.choose_spec H
    rw [F_step hk T b a H]
    by_cases hij : i = Classical.choose H
    · rw [hij]
    · have hcj : cnt (OMA.S_mo_281582.reset a (Classical.choose H)) = m := by
        have := cnt_reset hk a _ hj
        omega
      have hci : cnt (OMA.S_mo_281582.reset a i) = m := by
        have := cnt_reset hk a i hi
        omega
      have hi' : OMA.S_mo_281582.reset a (Classical.choose H) i = OMA.S_mo_281582.top k := by
        rewrite [reset_ne a hij]
        exact hi
      have hj' : OMA.S_mo_281582.reset a i (Classical.choose H) = OMA.S_mo_281582.top k := by
        rewrite [reset_ne a (Ne.symm hij)]
        exact hj
      rewrite [ih _ hcj i hi', ih _ hci _ hj', reset_comm a i (Classical.choose H)]
      exact (hT i (Classical.choose H) a hij hi hj _).symm

theorem uniq (hk : 0 < k) (T : Fin d → OMA.S_mo_281582.Grid d k → V → V)
    (b : OMA.S_mo_281582.Grid d k → V)
    (h : {a : OMA.S_mo_281582.Grid d k // ∀ i, a i ≠ OMA.S_mo_281582.top k} → V)
    (hT : ∀ (i j : Fin d) (a : OMA.S_mo_281582.Grid d k), i ≠ j → a i = OMA.S_mo_281582.top k → a j = OMA.S_mo_281582.top k → ∀ v,
      T i a (T j (OMA.S_mo_281582.reset a i) v) = T j a (T i (OMA.S_mo_281582.reset a j) v))
    (hb : ∀ (a : OMA.S_mo_281582.Grid d k) (ha : ∀ i, a i ≠ OMA.S_mo_281582.top k),
      b a = h ⟨a, ha⟩)
    (g : OMA.S_mo_281582.Grid d k → V)
    (hg1 : ∀ (i : Fin d) (a : OMA.S_mo_281582.Grid d k), a i = OMA.S_mo_281582.top k → g a = T i a (g (OMA.S_mo_281582.reset a i)))
    (hg2 : ∀ (a : OMA.S_mo_281582.Grid d k) (ha : ∀ i, a i ≠ OMA.S_mo_281582.top k),
      g a = h ⟨a, ha⟩) :
    ∀ m (a : OMA.S_mo_281582.Grid d k), cnt a = m → g a = F T b (cnt a) a := by
  intro m
  induction m with
  | zero =>
    intro a ha
    have hall : ∀ i, a i ≠ OMA.S_mo_281582.top k := by
      intro i hi
      have := cnt_reset hk a i hi
      omega
    rewrite [hg2 a hall, ha, F_zero]
    exact (hb a hall).symm
  | succ m ih =>
    intro a ha
    obtain ⟨i, hi⟩ := exists_top a (by omega)
    have hc : cnt (OMA.S_mo_281582.reset a i) = m := by
      have := cnt_reset hk a i hi
      omega
    rw [hg1 i a hi, key hk T b hT _ a rfl i hi, ih (OMA.S_mo_281582.reset a i) hc]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_281582.main := by
  intro d k hk V hV T hT nodes hnodes h
  obtain ⟨v0⟩ := hV
  have hb : ∀ (a : OMA.S_mo_281582.Grid d k) (ha : ∀ i, a i ≠ OMA.S_mo_281582.top k),
      Sol.base h v0 a = h ⟨a, ha⟩ := by
    intro a ha
    first
    | exact dif_pos ha
    | (unfold Sol.base; rw [dif_pos ha])
    | simp [Sol.base, ha]
  refine ⟨fun a => Sol.F T (Sol.base h v0) (Sol.cnt a) a, ?_, ?_, ?_⟩
  · intro i a hi
    exact Sol.key hk T (Sol.base h v0) hT _ a rfl i hi
  · intro a ha
    show Sol.F T (Sol.base h v0) (Sol.cnt a) a = h ⟨a, ha⟩
    rewrite [Sol.cnt_eq_zero a ha, Sol.F_zero]
    exact hb a ha
  · intro g hg1 hg2
    funext a
    exact Sol.uniq hk T (Sol.base h v0) h hT hb g hg1 hg2 _ a rfl
