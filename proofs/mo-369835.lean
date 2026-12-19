import OMAStatements.S_mo_369835
import Mathlib

namespace Sol

open OMA.S_mo_369835

universe u

section Semigroup

variable {n : ℕ} {c : ZMod n → Bool}

theorem kup_ge (c : ZMod n → Bool) (i : ZMod n) : n ≤ kupischLen c i := by
  unfold kupischLen; split_ifs <;> omega

theorem kup_le (c : ZMod n → Bool) (i : ZMod n) : kupischLen c i ≤ n + 1 := by
  unfold kupischLen; split_ifs <;> omega

theorem kup_false {i : ZMod n} (h : c i = false) : kupischLen c i = n := by
  simp [kupischLen, h]

theorem kup_true {i : ZMod n} (h : c i = true) : kupischLen c i = n + 1 := by
  simp [kupischLen, h]

theorem true_of_kup {i : ZMod n} (h : kupischLen c i = n + 1) : c i = true := by
  unfold kupischLen at h
  split_ifs at h with h1
  · exact h1
  · omega

theorem kup_tail (c : ZMod n → Bool) (i j : ZMod n) (a m : ℕ) (hj : j = i + (a : ZMod n))
    (h : a + m < kupischLen c i) : m < kupischLen c j := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [Nat.cast_zero, add_zero] at hj
    subst hj
    omega
  · have h1 := kup_le c i
    have h2 := kup_ge c j
    omega

theorem path_ext_iff {p q : NecklacePath c} : p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h1
    rw [Fin.ext h2]

theorem sm_some (i : ZMod n) (a : Fin (kupischLen c i)) (j : ZMod n) (b : Fin (kupischLen c j)) :
    semigroupMul (some ⟨i, a⟩ : NecklaceSemigroup c) (some ⟨j, b⟩) =
      if h : j = i + (a.val : ZMod n) ∧ a.val + b.val < kupischLen c i then
        some ⟨i, ⟨a.val + b.val, h.2⟩⟩ else none := rfl

theorem sm_none_left (x : NecklaceSemigroup c) : semigroupMul none x = none := rfl

theorem sm_none_right (x : NecklaceSemigroup c) : semigroupMul x none = none := by
  rcases x with _ | ⟨i, a⟩ <;> rfl

theorem sm_eq_some (q r p : NecklacePath c) :
    semigroupMul (some q) (some r) = some p ↔
      r.1 = q.1 + (q.2.val : ZMod n) ∧ q.2.val + r.2.val < kupischLen c q.1 ∧
        p.1 = q.1 ∧ p.2.val = q.2.val + r.2.val := by
  obtain ⟨i, a⟩ := q
  obtain ⟨j, b⟩ := r
  rw [sm_some]
  by_cases h : j = i + (a.val : ZMod n) ∧ a.val + b.val < kupischLen c i
  · rw [dif_pos h, Option.some_inj, path_ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h.1, h.2, h1.symm, h2.symm⟩,
      fun ⟨_, _, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  · rw [dif_neg h]
    exact ⟨fun h' => absurd h' (Option.some_ne_none p).symm,
      fun ⟨h1, h2, _, _⟩ => (h ⟨h1, h2⟩).elim⟩

theorem sm_left (o : NecklaceSemigroup c) (r w : NecklacePath c) :
    semigroupMul o (some r) = some w ↔
      ∃ s, o = some s ∧ semigroupMul (some s) (some r) = some w := by
  rcases o with _ | s
  · simp [sm_none_left]
  · simp

theorem sm_right (q w : NecklacePath c) (o : NecklaceSemigroup c) :
    semigroupMul (some q) o = some w ↔
      ∃ t, o = some t ∧ semigroupMul (some q) (some t) = some w := by
  rcases o with _ | t
  · simp [sm_none_right]
  · simp

theorem sm_assoc (x y z : NecklaceSemigroup c) :
    semigroupMul (semigroupMul x y) z = semigroupMul x (semigroupMul y z) := by
  rcases x with _ | ⟨i, a⟩
  · rfl
  rcases y with _ | ⟨j, b⟩
  · simp only [sm_none_left, sm_none_right]
  rcases z with _ | ⟨k, d⟩
  · simp only [sm_none_right]
  apply Option.ext
  intro w
  rw [sm_left, sm_right]
  constructor
  · rintro ⟨s, hs, hsw⟩
    rw [sm_eq_some] at hs hsw
    obtain ⟨hj, hab, hs1, hs2⟩ := hs
    obtain ⟨hk, hsd, hw1, hw2⟩ := hsw
    dsimp only at hj hab hs1 hs2 hk hsd hw2
    rw [hs2] at hk hsd hw2
    rw [hs1] at hk hsd hw1
    have hbd : b.val + d.val < kupischLen c j :=
      kup_tail c i j a.val (b.val + d.val) hj (by omega)
    refine ⟨⟨j, ⟨b.val + d.val, hbd⟩⟩, ?_, ?_⟩
    · rw [sm_eq_some]
      refine ⟨?_, hbd, rfl, rfl⟩
      show k = j + (b.val : ZMod n)
      rw [hk, Nat.cast_add, ← add_assoc, ← hj]
    · rw [sm_eq_some]
      exact ⟨hj, by show a.val + (b.val + d.val) < kupischLen c i; omega, hw1,
        by show w.2.val = a.val + (b.val + d.val); omega⟩
  · rintro ⟨t, ht, htw⟩
    rw [sm_eq_some] at ht htw
    obtain ⟨hk, hbd, ht1, ht2⟩ := ht
    obtain ⟨hj, had, hw1, hw2⟩ := htw
    dsimp only at hk hbd ht1 ht2 hj had hw1 hw2
    rw [ht1] at hj
    rw [ht2] at had hw2
    have hab : a.val + b.val < kupischLen c i := by omega
    refine ⟨⟨i, ⟨a.val + b.val, hab⟩⟩, ?_, ?_⟩
    · rw [sm_eq_some]
      exact ⟨hj, hab, rfl, rfl⟩
    · rw [sm_eq_some]
      refine ⟨?_, by show a.val + b.val + d.val < kupischLen c i; omega, hw1,
        by show w.2.val = a.val + b.val + d.val; omega⟩
      show k = i + ((a.val + b.val : ℕ) : ZMod n)
      rw [hk, Nat.cast_add, ← add_assoc, ← hj]

theorem card_sg [NeZero n] (c : ZMod n → Bool) :
    Fintype.card (NecklaceSemigroup c) =
      1 + n * n + (Finset.univ.filter fun i : ZMod n => c i = true).card := by
  rw [Fintype.card_option, Fintype.card_sigma, Finset.card_filter]
  simp only [Fintype.card_fin]
  have h : ∀ i : ZMod n, kupischLen c i = n + (if c i = true then 1 else 0) := by
    intro i
    unfold kupischLen
    split_ifs <;> rfl
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  omega

end Semigroup

section Sums

variable {K : Type u} [Field K]

theorem reorderL {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → K) :
    ∑ s, ∑ r, ∑ a, ∑ b, G s r a b = ∑ a, ∑ b, ∑ r, ∑ s, G s r a b := by
  calc ∑ s, ∑ r, ∑ a, ∑ b, G s r a b = ∑ s, ∑ a, ∑ b, ∑ r, G s r a b := by
        refine Finset.sum_congr rfl fun s _ => ?_
        calc ∑ r, ∑ a, ∑ b, G s r a b = ∑ a, ∑ r, ∑ b, G s r a b := Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ r, G s r a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ s, ∑ b, ∑ r, G s r a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ s, ∑ r, G s r a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ r, ∑ s, G s r a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem rot3 {ι : Type*} [Fintype ι] (F : ι → ι → ι → K) :
    ∑ a, ∑ b, ∑ d, F a b d = ∑ b, ∑ d, ∑ a, F a b d := by
  calc ∑ a, ∑ b, ∑ d, F a b d = ∑ b, ∑ a, ∑ d, F a b d := Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, F a b d := Finset.sum_congr rfl fun b _ => Finset.sum_comm

end Sums

section Alg

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}

/-- Coordinate of `x` at the path from `i` of arrow-length `m` (zero if no such path). -/
def coord (x : NecklaceAlg K c) (i : ZMod n) (m : ℕ) : K :=
  if h : m < kupischLen c i then x ⟨i, ⟨m, h⟩⟩ else 0

theorem coord_val (x : NecklaceAlg K c) (i : ZMod n) (d : Fin (kupischLen c i)) :
    coord x i d.val = x ⟨i, d⟩ := by
  unfold coord
  rw [dif_pos d.isLt]

theorem coord_ge (x : NecklaceAlg K c) (i : ZMod n) (m : ℕ) (h : kupischLen c i ≤ m) :
    coord x i m = 0 := by
  unfold coord
  rw [dif_neg (by omega)]

theorem sm_eq_some' (q r : NecklacePath c) (i : ZMod n) (d : Fin (kupischLen c i)) :
    semigroupMul (some q) (some r) = some ⟨i, d⟩ ↔
      q.1 = i ∧ r.1 = i + (q.2.val : ZMod n) ∧ d.val = q.2.val + r.2.val := by
  obtain ⟨j, b⟩ := q
  rw [sm_eq_some]
  dsimp only
  constructor
  · rintro ⟨h1, -, rfl, h4⟩
    exact ⟨rfl, h1, h4⟩
  · rintro ⟨rfl, h1, h4⟩
    exact ⟨h1, by have := d.isLt; omega, rfl, h4⟩

theorem inner_sum (y : NecklaceAlg K c) (q : NecklacePath c) (i : ZMod n)
    (d : Fin (kupischLen c i)) (a : K) :
    ∑ r : NecklacePath c, (if semigroupMul (some q) (some r) = some ⟨i, d⟩ then a * y r else 0) =
      if q.1 = i ∧ q.2.val ≤ d.val then
        a * coord y (i + (q.2.val : ZMod n)) (d.val - q.2.val) else 0 := by
  simp_rw [sm_eq_some']
  by_cases hq : q.1 = i ∧ q.2.val ≤ d.val
  · rw [if_pos hq]
    obtain ⟨hq1, hq2⟩ := hq
    by_cases hm : d.val - q.2.val < kupischLen c (i + (q.2.val : ZMod n))
    · rw [Finset.sum_eq_single ⟨i + (q.2.val : ZMod n), ⟨d.val - q.2.val, hm⟩⟩]
      · rw [if_pos ⟨hq1, rfl, by dsimp only; omega⟩, coord, dif_pos hm]
      · intro r _ hr
        rw [if_neg]
        rintro ⟨-, h1, h2⟩
        exact hr (path_ext_iff.2 ⟨h1, by dsimp only; omega⟩)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [coord, dif_neg hm, mul_zero]
      apply Finset.sum_eq_zero
      intro r _
      rw [if_neg]
      rintro ⟨-, h1, h2⟩
      apply hm
      have := r.2.isLt
      rw [← h1]
      omega
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg]
    rintro ⟨h1, -, h2⟩
    exact hq ⟨h1, by omega⟩

theorem algMul_apply (x y : NecklaceAlg K c) (i : ZMod n) (d : Fin (kupischLen c i)) :
    algMul x y ⟨i, d⟩ = ∑ k ∈ Finset.range (d.val + 1),
      coord x i k * coord y (i + (k : ZMod n)) (d.val - k) := by
  unfold algMul
  simp only [inner_sum]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · have hd := d.isLt
    have h1 : ∀ a : Fin (kupischLen c i),
        (if (⟨i, a⟩ : NecklacePath c).1 = i ∧ (⟨i, a⟩ : NecklacePath c).2.val ≤ d.val then
          x ⟨i, a⟩ * coord y (i + ((⟨i, a⟩ : NecklacePath c).2.val : ZMod n))
            (d.val - (⟨i, a⟩ : NecklacePath c).2.val) else 0) =
        (fun k : ℕ => if k ≤ d.val then
          coord x i k * coord y (i + (k : ZMod n)) (d.val - k) else 0) a.val := by
      intro a
      dsimp only
      rw [coord_val]
      by_cases h : a.val ≤ d.val
      · rw [if_pos ⟨rfl, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Fin.sum_univ_eq_sum_range
      (fun k : ℕ => if k ≤ d.val then coord x i k * coord y (i + (k : ZMod n)) (d.val - k)
        else 0), ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hj h
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem coord_algMul (x y : NecklaceAlg K c) (i : ZMod n) (m : ℕ) (hm : m < kupischLen c i) :
    coord (algMul x y) i m = ∑ k ∈ Finset.range (m + 1),
      coord x i k * coord y (i + (k : ZMod n)) (m - k) := by
  rw [coord, dif_pos hm, algMul_apply]

theorem algMul_add_left (x x' y : NecklaceAlg K c) :
    algMul (x + x') y = algMul x y + algMul x' y := by
  funext p
  simp only [algMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

theorem algMul_add_right (x y y' : NecklaceAlg K c) :
    algMul x (y + y') = algMul x y + algMul x y' := by
  funext p
  simp only [algMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

theorem algMul_smul_left (a : K) (x y : NecklaceAlg K c) :
    algMul (a • x) y = a • algMul x y := by
  funext p
  simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

theorem algMul_smul_right (a : K) (x y : NecklaceAlg K c) :
    algMul x (a • y) = a • algMul x y := by
  funext p
  simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

theorem zero_algMul (y : NecklaceAlg K c) : algMul 0 y = 0 := by
  funext p
  simp [algMul]

theorem algMul_zero (x : NecklaceAlg K c) : algMul x 0 = 0 := by
  funext p
  simp [algMul]

theorem key_left (w : NecklaceSemigroup c) (r p : NecklacePath c) (f : K) :
    ∑ s : NecklacePath c, (if semigroupMul (some s) (some r) = some p then
      (if w = some s then f else 0) else 0) =
      if semigroupMul w (some r) = some p then f else 0 := by
  rcases w with _ | s0
  · simp [sm_none_left]
  · rw [Finset.sum_eq_single s0]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem key_right (q p : NecklacePath c) (w : NecklaceSemigroup c) (f : K) :
    ∑ t : NecklacePath c, (if semigroupMul (some q) (some t) = some p then
      (if w = some t then f else 0) else 0) =
      if semigroupMul (some q) w = some p then f else 0 := by
  rcases w with _ | t0
  · simp [sm_none_right]
  · rw [Finset.sum_eq_single t0]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem algMul_assoc (x y z : NecklaceAlg K c) :
    algMul (algMul x y) z = algMul x (algMul y z) := by
  funext p
  have h1 : algMul (algMul x y) z p = ∑ s : NecklacePath c, ∑ r : NecklacePath c,
      ∑ q₁ : NecklacePath c, ∑ q₂ : NecklacePath c,
        (if semigroupMul (some s) (some r) = some p then
          (if semigroupMul (some q₁) (some q₂) = some s then x q₁ * y q₂ * z r else 0)
          else 0) := by
    simp only [algMul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : semigroupMul (some s) (some r) = some p
    · simp only [if_pos h, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      split_ifs <;> ring
    · simp only [if_neg h, Finset.sum_const_zero]
  have h2 : algMul x (algMul y z) p = ∑ q₁ : NecklacePath c, ∑ t : NecklacePath c,
      ∑ q₂ : NecklacePath c, ∑ r : NecklacePath c,
        (if semigroupMul (some q₁) (some t) = some p then
          (if semigroupMul (some q₂) (some r) = some t then x q₁ * y q₂ * z r else 0)
          else 0) := by
    simp only [algMul]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : semigroupMul (some q₁) (some t) = some p
    · simp only [if_pos h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    · simp only [if_neg h, Finset.sum_const_zero]
  rw [h1, h2]
  refine (reorderL _).trans (Eq.trans ?_ (Finset.sum_congr rfl fun q₁ _ => (rot3 _).symm))
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [key_left, key_right, sm_assoc]

/-- Diagonal element `∑ i, φ i • e_i`. -/
def diag (φ : ZMod n → K) : NecklaceAlg K c := fun p => if p.2.val = 0 then φ p.1 else 0

theorem coord_diag (φ : ZMod n → K) (i : ZMod n) (k : ℕ) :
    coord (diag (c := c) φ) i k = if k = 0 then φ i else 0 := by
  unfold coord
  by_cases h : k < kupischLen c i
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h, if_neg]
    have := kup_ge c i
    have := NeZero.pos n
    omega

theorem diag_mul (φ : ZMod n → K) (y : NecklaceAlg K c) (p : NecklacePath c) :
    algMul (diag φ) y p = φ p.1 * y p := by
  obtain ⟨i, d⟩ := p
  rw [algMul_apply, Finset.sum_eq_single 0]
  · rw [coord_diag, if_pos rfl, Nat.cast_zero, add_zero, Nat.sub_zero, coord_val]
  · intro k _ hk
    rw [coord_diag, if_neg hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

theorem mul_diag (φ : ZMod n → K) (y : NecklaceAlg K c) (p : NecklacePath c) :
    algMul y (diag φ) p = y p * φ (p.1 + (p.2.val : ZMod n)) := by
  obtain ⟨i, d⟩ := p
  rw [algMul_apply, Finset.sum_eq_single d.val]
  · rw [coord_diag, Nat.sub_self, if_pos rfl, coord_val]
  · intro k hk hkd
    have := Finset.mem_range.1 hk
    rw [coord_diag, if_neg (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

theorem basisElem_apply (q p : NecklacePath c) :
    (basisElem q : NecklaceAlg K c) p = if p.1 = q.1 ∧ p.2.val = q.2.val then 1 else 0 := by
  show (if p = q then (1 : K) else 0) = _
  by_cases h : p = q
  · rw [if_pos h, if_pos (path_ext_iff.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (path_ext_iff.2 h'))]

theorem coord_basis (q : NecklacePath c) (j : ZMod n) (k : ℕ) :
    coord (basisElem q : NecklaceAlg K c) j k = if j = q.1 ∧ k = q.2.val then 1 else 0 := by
  unfold coord
  by_cases h : k < kupischLen c j
  · rw [dif_pos h, basisElem_apply]
  · rw [dif_neg h, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h q.2.isLt

theorem idem_apply (i : ZMod n) (p : NecklacePath c) :
    (idem i : NecklaceAlg K c) p = if p.1 = i ∧ p.2.val = 0 then 1 else 0 :=
  basisElem_apply _ _

theorem coord_idem (i j : ZMod n) (k : ℕ) :
    coord (idem i : NecklaceAlg K c) j k = if j = i ∧ k = 0 then 1 else 0 :=
  coord_basis _ _ _

theorem sum_idem : (∑ i : ZMod n, idem i : NecklaceAlg K c) = diag (fun _ => 1) := by
  funext p
  rw [Finset.sum_apply]
  simp only [idem_apply, diag]
  by_cases h : p.2.val = 0
  · simp [h]
  · simp [h]

theorem idem_mul_apply (i : ZMod n) (x : NecklaceAlg K c) (p : NecklacePath c) :
    algMul (idem i) x p = if p.1 = i then x p else 0 := by
  obtain ⟨j, d⟩ := p
  rw [algMul_apply, Finset.sum_eq_single 0]
  · rw [coord_idem, Nat.cast_zero, add_zero, Nat.sub_zero, coord_val]
    dsimp only
    by_cases h : j = i
    · rw [if_pos ⟨h, rfl⟩, if_pos h, one_mul]
    · rw [if_neg (fun h' => h h'.1), if_neg h, zero_mul]
  · intro k _ hk
    rw [coord_idem, if_neg (fun h' => hk h'.2), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

theorem idem_idem (i j : ZMod n) :
    algMul (idem (K := K) (c := c) i) (idem j) = if i = j then idem i else 0 := by
  funext p
  rw [idem_mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, idem_apply]
    by_cases hp : p.1 = i
    · rw [if_pos hp]
    · rw [if_neg hp, if_neg (fun h => hp h.1)]
  · rw [if_neg hij, Pi.zero_apply]
    by_cases hp : p.1 = i
    · rw [if_pos hp, idem_apply, if_neg (fun h => hij (hp.symm.trans h.1))]
    · rw [if_neg hp]

theorem idem_mul_iff (i : ZMod n) (x : NecklaceAlg K c) :
    algMul (idem i) x = x ↔ ∀ p : NecklacePath c, p.1 ≠ i → x p = 0 := by
  constructor
  · intro h p hp
    rw [← h, idem_mul_apply, if_neg hp]
  · intro h
    funext p
    rw [idem_mul_apply]
    by_cases hp : p.1 = i
    · rw [if_pos hp]
    · rw [if_neg hp, h p hp]

theorem one_algMul (x : NecklaceAlg K c) : algMul (∑ i : ZMod n, idem i) x = x := by
  rw [sum_idem]
  funext p
  rw [diag_mul, one_mul]

theorem algMul_one (x : NecklaceAlg K c) : algMul x (∑ i : ZMod n, idem i) = x := by
  rw [sum_idem]
  funext p
  rw [mul_diag, mul_one]

end Alg

/-- A type synonym carrying the ring structure of the contracted semigroup algebra. -/
def Alg (K : Type u) [Field K] {n : ℕ} (c : ZMod n → Bool) : Type u := NecklacePath c → K

section AlgInst

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}

instance instACG : AddCommGroup (Alg K c) := inferInstanceAs (AddCommGroup (NecklacePath c → K))

instance instMod : Module K (Alg K c) := inferInstanceAs (Module K (NecklacePath c → K))

instance instRing : Ring (Alg K c) :=
  { instACG with
    mul := fun x y => algMul (K := K) (c := c) x y
    one := (∑ i : ZMod n, idem i : NecklaceAlg K c)
    mul_assoc := fun x y z => algMul_assoc x y z
    one_mul := fun x => one_algMul x
    mul_one := fun x => algMul_one x
    left_distrib := fun x y z => algMul_add_right x y z
    right_distrib := fun x y z => algMul_add_left x y z
    zero_mul := fun x => zero_algMul x
    mul_zero := fun x => algMul_zero x }

instance instAlgebra : Algebra K (Alg K c) :=
  Algebra.ofModule (fun a x y => algMul_smul_left a x y) (fun a x y => algMul_smul_right a x y)

/-- The identity map, as a linear equivalence. -/
def eqv : Alg K c ≃ₗ[K] NecklaceAlg K c where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem eqv_mul (x y : Alg K c) : eqv (x * y) = algMul (eqv x) (eqv y) := rfl

theorem eqv_one : eqv (1 : Alg K c) = ∑ i : ZMod n, idem i := rfl

end AlgInst

section Uniserial

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}

theorem coord_supp {i j : ZMod n} {x : NecklaceAlg K c}
    (h : ∀ p : NecklacePath c, p.1 ≠ i → x p = 0) (hj : j ≠ i) (k : ℕ) : coord x j k = 0 := by
  unfold coord
  split_ifs with hk
  · exact h _ hj
  · rfl

theorem decomp (i : ZMod n) (x : NecklaceAlg K c) (h : ∀ p : NecklacePath c, p.1 ≠ i → x p = 0) :
    x = ∑ d : Fin (kupischLen c i), x ⟨i, d⟩ • (basisElem ⟨i, d⟩ : NecklaceAlg K c) := by
  ext ⟨j, e⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, basisElem_apply]
  by_cases hj : j = i
  · subst j
    rw [Finset.sum_eq_single e]
    · simp
    · intro d _ hd
      rw [if_neg, mul_zero]
      rintro ⟨-, h2⟩
      exact hd (Fin.ext h2).symm
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [h _ hj]
    symm
    apply Finset.sum_eq_zero
    intro d _
    rw [if_neg, mul_zero]
    rintro ⟨h1, -⟩
    exact hj h1

theorem mem_sum {M : Set (NecklaceAlg K c)} (hM : IsRightSubmodule M) {ι : Type*}
    (s : Finset ι) (f : ι → NecklaceAlg K c) (hf : ∀ t ∈ s, f t ∈ M) : ∑ t ∈ s, f t ∈ M :=
  Finset.sum_induction f (· ∈ M) (fun a b ha hb => hM.2.1 a b ha hb) hM.1 hf

theorem basis_mem_rad (i : ZMod n) (d : Fin (kupischLen c i)) (r : ℕ) :
    (basisElem ⟨i, d⟩ : NecklaceAlg K c) ∈ radicalPiece i r ↔ r ≤ d.val := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have := h.2 d hlt
    simp [basisElem_apply] at this
  · intro hr
    refine ⟨fun p hp => ?_, fun e he => ?_⟩
    · rw [basisElem_apply, if_neg (fun h => hp h.1)]
    · rw [basisElem_apply, if_neg]
      intro h
      have h2 : e.val = d.val := h.2
      omega

theorem zero_mem_rad (i : ZMod n) (r : ℕ) : (0 : NecklaceAlg K c) ∈ radicalPiece i r :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem eq_zero_of_mem_rad {i : ZMod n} {r : ℕ} (hr : kupischLen c i ≤ r) {x : NecklaceAlg K c}
    (hx : x ∈ radicalPiece i r) : x = 0 := by
  ext ⟨j, e⟩
  by_cases hj : j = i
  · subst j
    exact hx.2 e (by have := e.isLt; omega)
  · exact hx.1 ⟨j, e⟩ hj

theorem rad_inj {i : ZMod n} {r r' : ℕ}
    (h : (radicalPiece i r : Set (NecklaceAlg K c)) = radicalPiece i r')
    (hr : r ≤ kupischLen c i) (hr' : r' ≤ kupischLen c i) : r = r' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hm : (basisElem ⟨i, ⟨r, by omega⟩⟩ : NecklaceAlg K c) ∈ radicalPiece i r :=
      (basis_mem_rad i _ r).2 le_rfl
    rw [h, basis_mem_rad] at hm
    have : r' ≤ r := hm
    omega
  · have hm : (basisElem ⟨i, ⟨r', by omega⟩⟩ : NecklaceAlg K c) ∈ radicalPiece i r' :=
      (basis_mem_rad i _ r').2 le_rfl
    rw [← h, basis_mem_rad] at hm
    have : r ≤ r' := hm
    omega

theorem zmod_cast_eq {k r : ℕ} (hr : r ≤ k) (hk : k ≤ n) (h : (k : ZMod n) = (r : ZMod n)) :
    k = r ∨ (k = n ∧ r = 0) := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge k n with hk' | hk'
  · left
    rwa [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt (by omega)] at h
  · have hkn : k = n := by omega
    subst hkn
    rw [Nat.mod_self] at h
    rcases Nat.lt_or_ge r k with hr' | hr'
    · rw [Nat.mod_eq_of_lt hr'] at h
      exact Or.inr ⟨rfl, h.symm⟩
    · left
      omega

theorem mul_shift (i : ZMod n) (x : NecklaceAlg K c) (hx : ∀ p : NecklacePath c, p.1 ≠ i → x p = 0)
    (r : ℕ) (hbelow : ∀ k, k < r → coord x i k = 0) (d : Fin (kupischLen c i)) (hd : r < d.val)
    (h : d.val - r < kupischLen c (i + (r : ZMod n))) :
    algMul x (basisElem ⟨i + (r : ZMod n), ⟨d.val - r, h⟩⟩) =
      coord x i r • (basisElem ⟨i, d⟩ : NecklaceAlg K c) := by
  ext ⟨j, e⟩
  rw [algMul_apply, Pi.smul_apply, smul_eq_mul, basisElem_apply]
  simp only [coord_basis]
  by_cases hj : j = i
  · subst j
    rw [Finset.sum_eq_single r]
    · congr 1
      by_cases he : e.val = d.val
      · rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, he⟩]
      · rw [if_neg (fun h' => he (by have := h'.2; omega)), if_neg (fun h' => he h'.2)]
    · intro k hk hkr
      by_cases hk' : k < r
      · rw [hbelow k hk', zero_mul]
      by_cases hkL : kupischLen c i ≤ k
      · rw [coord_ge x i k hkL, zero_mul]
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      have h1' : (k : ZMod n) = (r : ZMod n) := add_left_cancel h1
      have := kup_le c i
      have hek := e.isLt
      rcases zmod_cast_eq (by omega) (by omega) h1' with h3 | ⟨h3, h4⟩
      · exact hkr h3
      · omega
    · intro hr
      rw [Finset.mem_range] at hr
      rw [if_neg, mul_zero]
      rintro ⟨-, h2⟩
      omega
  · rw [Finset.sum_eq_zero, if_neg (fun h' => hj h'.1), mul_zero]
    intro k _
    rw [coord_supp hx hj k, zero_mul]

theorem uniserial (i : ZMod n) (M : Set (NecklaceAlg K c)) (hM : IsRightSubmodule M)
    (hMi : ∀ x ∈ M, algMul (idem i) x = x) :
    ∃! r : Fin (kupischLen c i + 1), M = radicalPiece i r.val := by
  classical
  have hsupp : ∀ x ∈ M, ∀ p : NecklacePath c, p.1 ≠ i → x p = 0 :=
    fun x hx => (idem_mul_iff i x).1 (hMi x hx)
  suffices hex : ∃ r : ℕ, r ≤ kupischLen c i ∧ M = radicalPiece i r by
    obtain ⟨r, hr, hMr⟩ := hex
    refine ⟨⟨r, by omega⟩, hMr, fun r' hr' => ?_⟩
    apply Fin.ext
    exact rad_inj (hr'.symm.trans hMr) (by omega) hr
  by_cases hz : ∀ x ∈ M, x = 0
  · refine ⟨kupischLen c i, le_rfl, ?_⟩
    ext x
    constructor
    · intro hx
      rw [hz x hx]
      exact zero_mem_rad i _
    · intro hx
      rw [eq_zero_of_mem_rad le_rfl hx]
      exact hM.1
  · push_neg at hz
    obtain ⟨x, hxM, hx0⟩ := hz
    have hP : ∃ m, ∃ y ∈ M, coord y i m ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hx0
      ext ⟨j, e⟩
      by_cases hj : j = i
      · subst j
        rw [← coord_val x i e]
        exact hcon _ x hxM
      · exact hsupp x hxM ⟨j, e⟩ hj
    obtain ⟨r0, ⟨x0, hx0M, hx0r⟩, hmin⟩ : ∃ r0, (∃ y ∈ M, coord y i r0 ≠ 0) ∧
        ∀ m < r0, ∀ y ∈ M, coord y i m = 0 :=
      ⟨Nat.find hP, Nat.find_spec hP, fun m hm y hy => by
        by_contra hne
        exact Nat.find_min hP hm ⟨y, hy, hne⟩⟩
    have hr0L : r0 < kupischLen c i := by
      by_contra hge
      push_neg at hge
      exact hx0r (coord_ge x0 i r0 hge)
    have hx0s := hsupp x0 hx0M
    have hbelow : ∀ k, k < r0 → coord x0 i k = 0 := fun k hk => hmin k hk x0 hx0M
    have hgt : ∀ d : Fin (kupischLen c i), r0 < d.val →
        (basisElem ⟨i, d⟩ : NecklaceAlg K c) ∈ M := by
      intro d hd
      have h : d.val - r0 < kupischLen c (i + (r0 : ZMod n)) :=
        kup_tail c i _ r0 (d.val - r0) rfl (by have := d.isLt; omega)
      have hmem : algMul x0 (basisElem ⟨i + (r0 : ZMod n), ⟨d.val - r0, h⟩⟩) ∈ M :=
        hM.2.2.2 _ _ hx0M
      rw [mul_shift i x0 hx0s r0 hbelow d hd h] at hmem
      have := hM.2.2.1 (coord x0 i r0)⁻¹ _ hmem
      rwa [smul_smul, inv_mul_cancel₀ hx0r, one_smul] at this
    have hB : ∀ d : Fin (kupischLen c i), r0 ≤ d.val →
        (basisElem ⟨i, d⟩ : NecklaceAlg K c) ∈ M := by
      intro d hd
      rcases lt_or_eq_of_le hd with hlt | heq
      · exact hgt d hlt
      · have hzM : x0 + ∑ e : Fin (kupischLen c i),
            (if r0 < e.val then -(x0 ⟨i, e⟩) else 0) • (basisElem ⟨i, e⟩ : NecklaceAlg K c) ∈ M := by
          apply hM.2.1 _ _ hx0M
          apply mem_sum hM
          intro e _
          by_cases he : r0 < e.val
          · rw [if_pos he]
            exact hM.2.2.1 _ _ (hgt e he)
          · rw [if_neg he, zero_smul]
            exact hM.1
        have hzeq : x0 + ∑ e : Fin (kupischLen c i),
            (if r0 < e.val then -(x0 ⟨i, e⟩) else 0) • (basisElem ⟨i, e⟩ : NecklaceAlg K c) =
            coord x0 i r0 • (basisElem ⟨i, d⟩ : NecklaceAlg K c) := by
          ext ⟨j, e⟩
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisElem_apply]
          by_cases hj : j = i
          · subst j
            rw [Finset.sum_eq_single e]
            · simp only [eq_self_iff_true, and_self, if_true, mul_one, true_and]
              rcases lt_trichotomy e.val r0 with h1 | h1 | h1
              · rw [if_neg (show ¬ r0 < e.val by omega), if_neg (show ¬ e.val = d.val by omega),
                  add_zero, mul_zero, ← coord_val x0 i e, hbelow _ h1]
              · rw [if_neg (show ¬ r0 < e.val by omega), if_pos (show e.val = d.val by omega),
                  add_zero, mul_one, ← coord_val x0 i e, h1]
              · rw [if_pos h1, if_neg (show ¬ e.val = d.val by omega), mul_zero, add_neg_cancel]
            · intro e' _ he'
              rw [if_neg (show ¬ (i = i ∧ e.val = e'.val) from
                fun h' => he' (Fin.ext h'.2).symm), mul_zero]
            · intro h'
              exact absurd (Finset.mem_univ _) h'
          · rw [hx0s ⟨j, e⟩ hj, Finset.sum_eq_zero,
              if_neg (show ¬ (j = i ∧ e.val = d.val) from fun h' => hj h'.1)]
            · simp
            · intro e' _
              rw [if_neg (show ¬ (j = i ∧ e.val = e'.val) from fun h' => hj h'.1), mul_zero]
        rw [hzeq] at hzM
        have := hM.2.2.1 (coord x0 i r0)⁻¹ _ hzM
        rwa [smul_smul, inv_mul_cancel₀ hx0r, one_smul] at this
    refine ⟨r0, hr0L.le, ?_⟩
    ext y
    constructor
    · intro hy
      refine ⟨hsupp y hy, fun d hd => ?_⟩
      rw [← coord_val y i d]
      exact hmin d.val hd y hy
    · intro hy
      rw [decomp i y hy.1]
      apply mem_sum hM
      intro d _
      by_cases hd : r0 ≤ d.val
      · exact hM.2.2.1 _ _ (hB d hd)
      · rw [hy.2 d (by omega), zero_smul]
        exact hM.1

end Uniserial

section Frobenius

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}

theorem coord_add (x y : NecklaceAlg K c) (i : ZMod n) (m : ℕ) :
    coord (x + y) i m = coord x i m + coord y i m := by
  unfold coord
  split_ifs <;> simp

theorem coord_smul (a : K) (x : NecklaceAlg K c) (i : ZMod n) (m : ℕ) :
    coord (a • x) i m = a * coord x i m := by
  unfold coord
  split_ifs <;> simp

theorem algMul_sub_right (x y y' : NecklaceAlg K c) :
    algMul x (y - y') = algMul x y - algMul x y' := by
  funext p
  simp only [algMul, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- The functional summing the coordinates of arrow-length `L - 1`. -/
def socleFun (L : ℕ) : NecklaceAlg K c →ₗ[K] K where
  toFun x := ∑ i : ZMod n, coord x i (L - 1)
  map_add' x y := by simp only [coord_add, Finset.sum_add_distrib]
  map_smul' a x := by simp only [coord_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]

theorem exists_ne_zero {x : NecklaceAlg K c} (hx : x ≠ 0) : ∃ p : NecklacePath c, x p ≠ 0 := by
  by_contra h
  push_neg at h
  exact hx (funext h)

theorem frob_of_const (L : ℕ) (hL : ∀ i : ZMod n, kupischLen c i = L) :
    IsFrobeniusFunctional (socleFun (K := K) (c := c) L) := by
  have hL1 : 1 ≤ L := by
    rw [← hL 0]
    have := kup_ge c 0
    have := NeZero.pos n
    omega
  constructor
  · intro x hx
    obtain ⟨⟨i, d⟩, hid⟩ := exists_ne_zero hx
    have hdL : d.val < L := by rw [← hL i]; exact d.isLt
    have hy : L - 1 - d.val < kupischLen c (i + (d.val : ZMod n)) := by
      have := hL (i + (d.val : ZMod n)); omega
    refine ⟨basisElem ⟨i + (d.val : ZMod n), ⟨L - 1 - d.val, hy⟩⟩, ?_⟩
    show ∑ j : ZMod n, coord (algMul x _) j (L - 1) ≠ 0
    rw [Finset.sum_eq_single i]
    · rw [coord_algMul _ _ _ _ (by rw [hL]; omega), Finset.sum_eq_single d.val]
      · rw [coord_basis, if_pos ⟨rfl, rfl⟩, mul_one, coord_val]
        exact hid
      · intro k hk hkd
        rw [coord_basis, if_neg, mul_zero]
        rintro ⟨-, h2⟩
        have h2' : L - 1 - k = L - 1 - d.val := h2
        have := Finset.mem_range.1 hk
        omega
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · intro j _ hj
      rw [coord_algMul _ _ _ _ (by rw [hL]; omega)]
      apply Finset.sum_eq_zero
      intro k hk
      rw [coord_basis]
      split_ifs with hc
      · exfalso
        obtain ⟨hc1, hc2⟩ := hc
        have hc1' : j + (k : ZMod n) = i + (d.val : ZMod n) := hc1
        have hc2' : L - 1 - k = L - 1 - d.val := hc2
        have := Finset.mem_range.1 hk
        have hkd : k = d.val := by omega
        rw [hkd] at hc1'
        exact hj (add_right_cancel hc1')
      · rw [mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro y hy
    obtain ⟨⟨j, k⟩, hjk⟩ := exists_ne_zero hy
    have hkL : k.val < L := by rw [← hL j]; exact k.isLt
    have hx : L - 1 - k.val < kupischLen c (j - ((L - 1 - k.val : ℕ) : ZMod n)) := by
      have := hL (j - ((L - 1 - k.val : ℕ) : ZMod n)); omega
    refine ⟨basisElem ⟨j - ((L - 1 - k.val : ℕ) : ZMod n), ⟨L - 1 - k.val, hx⟩⟩, ?_⟩
    show ∑ i : ZMod n, coord (algMul _ y) i (L - 1) ≠ 0
    rw [Finset.sum_eq_single (j - ((L - 1 - k.val : ℕ) : ZMod n))]
    · rw [coord_algMul _ _ _ _ (by rw [hL]; omega), Finset.sum_eq_single (L - 1 - k.val)]
      · rw [coord_basis, if_pos ⟨rfl, rfl⟩, one_mul, sub_add_cancel]
        have : L - 1 - (L - 1 - k.val) = k.val := by omega
        rw [this, coord_val]
        exact hjk
      · intro k' _ hk'
        rw [coord_basis, if_neg, zero_mul]
        rintro ⟨-, h2⟩
        exact hk' h2
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · intro i _ hi
      rw [coord_algMul _ _ _ _ (by rw [hL]; omega)]
      apply Finset.sum_eq_zero
      intro k' _
      rw [coord_basis, if_neg, zero_mul]
      rintro ⟨h1, -⟩
      exact hi h1
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem mul_socle (x : NecklaceAlg K c) (a : ZMod n) (m : Fin (kupischLen c a))
    (h : ∀ (i : ZMod n) (k : ℕ), 1 ≤ k → i + (k : ZMod n) = a → m.val + k < kupischLen c i →
      False) :
    algMul x (basisElem ⟨a, m⟩) = coord x a 0 • (basisElem ⟨a, m⟩ : NecklaceAlg K c) := by
  ext ⟨i, d⟩
  rw [algMul_apply, Pi.smul_apply, smul_eq_mul, basisElem_apply, Finset.sum_eq_single 0]
  · rw [coord_basis, Nat.cast_zero, add_zero, Nat.sub_zero]
    dsimp only
    split_ifs with hc
    · rw [hc.1]
    · simp
  · intro k hk hk0
    rw [coord_basis, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    have h2' : d.val - k = m.val := h2
    have hkr := Finset.mem_range.1 hk
    exact h i k (by omega) h1 (by have := d.isLt; omega)
  · intro h0
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0

theorem exists_switch (h1 : ¬ ∀ i : ZMod n, c i = false) (h2 : ¬ ∀ i : ZMod n, c i = true) :
    ∃ b : ZMod n, c b = false ∧ c (b + 1) = true := by
  by_contra hcon
  push_neg at hcon h1 h2
  obtain ⟨j, hj⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have hk' : c k = false := by simpa using hk
  have hall : ∀ m : ℕ, c (k + (m : ZMod n)) = false := by
    intro m
    induction m with
    | zero => simpa using hk'
    | succ m ih =>
      have := hcon _ ih
      rw [Nat.cast_succ, ← add_assoc]
      simpa using this
  apply hj
  have e : k + ((j - k).val : ZMod n) = j := by
    rw [ZMod.natCast_zmod_val]
    ring
  rw [← e]
  exact hall _

theorem not_frob (b : ZMod n) (hb : c b = false) (hb1 : c (b + 1) = true)
    (f : NecklaceAlg K c →ₗ[K] K) : ¬ IsFrobeniusFunctional f := by
  rintro ⟨-, hright⟩
  have hLa : kupischLen c (b + 1) = n + 1 := kup_true hb1
  have hn1 := NeZero.pos n
  have h1 : n - 1 < kupischLen c (b + 1) := by omega
  have h2 : n < kupischLen c (b + 1) := by omega
  have hv1 : ∀ x : NecklaceAlg K c, algMul x (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩) =
      coord x (b + 1) 0 • (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩ : NecklaceAlg K c) := by
    intro x
    apply mul_socle
    intro i k hk1 hik hlt
    have := kup_le c i
    have hk : k = 1 := by dsimp only at hlt; omega
    subst hk
    have hLi : kupischLen c i = n + 1 := by dsimp only at hlt; omega
    have hci := true_of_kup hLi
    have hib : i = b := by
      rw [Nat.cast_one] at hik
      exact add_right_cancel hik
    rw [hib, hb] at hci
    exact Bool.false_ne_true hci
  have hv2 : ∀ x : NecklaceAlg K c, algMul x (basisElem ⟨b + 1, ⟨n, h2⟩⟩) =
      coord x (b + 1) 0 • (basisElem ⟨b + 1, ⟨n, h2⟩⟩ : NecklaceAlg K c) := by
    intro x
    apply mul_socle
    intro i k hk1 hik hlt
    have := kup_le c i
    dsimp only at hlt
    omega
  have e1 : (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩ : NecklaceAlg K c) ⟨b + 1, ⟨n, h2⟩⟩ = 0 := by
    rw [basisElem_apply, if_neg]
    rintro ⟨-, h⟩
    have h' : n = n - 1 := h
    omega
  have e2 : (basisElem ⟨b + 1, ⟨n, h2⟩⟩ : NecklaceAlg K c) ⟨b + 1, ⟨n, h2⟩⟩ = 1 := by
    rw [basisElem_apply, if_pos ⟨rfl, rfl⟩]
  have e3 : (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩ : NecklaceAlg K c) ⟨b + 1, ⟨n - 1, h1⟩⟩ = 1 := by
    rw [basisElem_apply, if_pos ⟨rfl, rfl⟩]
  by_cases hf1 : f (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩) = 0
  · obtain ⟨x, hx⟩ := hright (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩) (by
      intro h0
      have := congrFun h0 ⟨b + 1, ⟨n - 1, h1⟩⟩
      rw [e3] at this
      exact one_ne_zero this)
    apply hx
    rw [hv1, map_smul, hf1, smul_zero]
  · obtain ⟨x, hx⟩ := hright (f (basisElem ⟨b + 1, ⟨n, h2⟩⟩) • basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩ -
        f (basisElem ⟨b + 1, ⟨n - 1, h1⟩⟩) • basisElem ⟨b + 1, ⟨n, h2⟩⟩) (by
      intro h0
      have := congrFun h0 ⟨b + 1, ⟨n, h2⟩⟩
      rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, e1, e2, smul_eq_mul, smul_eq_mul,
        mul_zero, mul_one, zero_sub, Pi.zero_apply, neg_eq_zero] at this
      exact hf1 this)
    apply hx
    rw [algMul_sub_right, algMul_smul_right, algMul_smul_right, hv1, hv2, map_sub, map_smul,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

theorem frobenius (c : ZMod n → Bool) :
    (∃ f : NecklaceAlg K c →ₗ[K] K, IsFrobeniusFunctional f) ↔
      ((∀ i : ZMod n, c i = false) ∨ (∀ i : ZMod n, c i = true)) := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hcon
    obtain ⟨b, hb, hb1⟩ := exists_switch (not_or.1 hcon).1 (not_or.1 hcon).2
    exact not_frob b hb hb1 f hf
  · rintro (hw | hb)
    · exact ⟨socleFun n, frob_of_const n fun i => kup_false (hw i)⟩
    · exact ⟨socleFun (n + 1), frob_of_const (n + 1) fun i => kup_true (hb i)⟩

end Frobenius

section Taft

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {c : ZMod n → Bool}

/-- The element `∑ i, [i, i + b]` (all paths of arrow-length `b`). -/
def Xf (b : ℕ) : NecklaceAlg K c := fun p => if p.2.val = b then 1 else 0

theorem coord_Xf (b : ℕ) (i : ZMod n) (k : ℕ) :
    coord (Xf (K := K) (c := c) b) i k = if k < kupischLen c i ∧ k = b then 1 else 0 := by
  unfold coord
  by_cases h : k < kupischLen c i
  · rw [dif_pos h]
    show (if k = b then (1 : K) else 0) = _
    by_cases hk : k = b
    · rw [if_pos hk, if_pos ⟨h, hk⟩]
    · rw [if_neg hk, if_neg (fun h' => hk h'.2)]
  · rw [dif_neg h, if_neg (fun h' => h h'.1)]

theorem Xf_mul (hn : 2 ≤ n) (b : ℕ) : algMul (Xf (K := K) (c := c) b) (Xf 1) = Xf (b + 1) := by
  ext ⟨i, d⟩
  rw [algMul_apply, Finset.sum_eq_single b]
  · rw [coord_Xf, coord_Xf]
    show _ = if d.val = b + 1 then (1 : K) else 0
    have hdL := d.isLt
    have h2 := kup_ge c (i + (b : ZMod n))
    by_cases hd : d.val = b + 1
    · rw [if_pos (show b < kupischLen c i ∧ b = b from ⟨by omega, rfl⟩),
        if_pos (show d.val - b < kupischLen c (i + (b : ZMod n)) ∧ d.val - b = 1 from
          ⟨by omega, by omega⟩), if_pos hd, one_mul]
    · rw [if_neg hd, if_neg (show ¬ (d.val - b < kupischLen c (i + (b : ZMod n)) ∧
          d.val - b = 1) from fun h' => hd (by have := h'.2; omega)), mul_zero]
  · intro k _ hk
    rw [coord_Xf, if_neg (show ¬ (k < kupischLen c i ∧ k = b) from fun h' => hk h'.2), zero_mul]
  · intro hb
    have hb' : ¬ b < d.val + 1 := fun h' => hb (Finset.mem_range.2 h')
    rw [coord_Xf (b := 1), if_neg (show ¬ (d.val - b < kupischLen c (i + (b : ZMod n)) ∧
      d.val - b = 1) from fun h' => by have := h'.2; omega), mul_zero]

theorem pow_mod_n {u : K} (hu : u ^ n = 1) (a : ℕ) : u ^ (a % n) = u ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hu, one_pow, one_mul]

theorem eqv_pow_diag (φ : ZMod n → K) (a : ℕ) :
    eqv ((eqv.symm (diag (c := c) φ)) ^ a) = diag (fun i => φ i ^ a) := by
  induction a with
  | zero => simp only [pow_zero, eqv_one, sum_idem]
  | succ a ih =>
    rw [pow_succ, eqv_mul, ih, LinearEquiv.apply_symm_apply]
    funext p
    rw [diag_mul]
    show φ p.1 ^ a * (if p.2.val = 0 then φ p.1 else 0) =
      if p.2.val = 0 then φ p.1 ^ (a + 1) else 0
    split_ifs <;> ring

theorem eqv_pow_X (hn : 2 ≤ n) (b : ℕ) :
    eqv ((eqv.symm (Xf (K := K) (c := c) 1)) ^ b) = Xf b := by
  induction b with
  | zero =>
    rw [pow_zero, eqv_one, sum_idem]
    rfl
  | succ b ih =>
    rw [pow_succ, eqv_mul, ih, LinearEquiv.apply_symm_apply]
    exact Xf_mul hn b

/-- Column `b` of the coordinates of `w`, indexed by the vertex. -/
def wcol (w : NecklaceAlg K c) (b : Fin n) : Fin n → K :=
  fun t => coord w ((t.val : ℕ) : ZMod n) b.val

theorem coord_S (hL : ∀ i : ZMod n, kupischLen c i = n) (u : K) (coeff : Fin n → Fin n → K)
    (t b : Fin n) :
    coord (∑ a : Fin n, ∑ b' : Fin n, coeff a b' •
        algMul (diag (c := c) (fun i : ZMod n => (u ^ i.val) ^ a.val)) (Xf b'.val))
      ((t.val : ℕ) : ZMod n) b.val =
      Matrix.mulVec (Matrix.vandermonde (fun s : Fin n => u ^ s.val)) (fun a => coeff a b) t := by
  have hb : b.val < kupischLen c ((t.val : ℕ) : ZMod n) := by rw [hL]; exact b.isLt
  rw [coord, dif_pos hb]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diag_mul, Matrix.mulVec, dotProduct,
    Matrix.vandermonde_apply, ZMod.val_cast_of_lt t.isLt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [Xf, if_pos]
    simp
    ring
  · intro b' _ hb'
    simp only [Xf]
    rw [if_neg (show ¬ (b.val = b'.val) from fun h' => hb' (Fin.ext h').symm)]
    ring
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem taft_basis (hL : ∀ i : ZMod n, kupischLen c i = n) (u : K)
    (hinj : Function.Injective (fun t : Fin n => u ^ t.val)) (w : NecklaceAlg K c) :
    ∃! coeff : Fin n → Fin n → K, w = ∑ a : Fin n, ∑ b : Fin n,
      coeff a b • algMul (diag (c := c) (fun i : ZMod n => (u ^ i.val) ^ a.val)) (Xf b.val) := by
  have hdet : IsUnit (Matrix.vandermonde (fun s : Fin n => u ^ s.val)).det :=
    isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have hext : ∀ w' : NecklaceAlg K c, (∀ t b : Fin n, coord w ((t.val : ℕ) : ZMod n) b.val =
      coord w' ((t.val : ℕ) : ZMod n) b.val) → w = w' := by
    intro w' h
    ext ⟨i, d⟩
    have hd : d.val < n := by
      have h1 := hL i
      have h2 := d.isLt
      omega
    have := h ⟨i.val, ZMod.val_lt i⟩ ⟨d.val, hd⟩
    simp only [ZMod.natCast_zmod_val] at this
    rwa [coord_val, coord_val] at this
  refine ⟨fun a b => Matrix.mulVec (Matrix.vandermonde (fun s : Fin n => u ^ s.val))⁻¹
    (wcol w b) a, ?_, ?_⟩
  · apply hext
    intro t b
    rw [coord_S hL]
    show wcol w b t = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro coeff h
    funext a b
    have hcol : Matrix.mulVec (Matrix.vandermonde (fun s : Fin n => u ^ s.val))
        (fun a => coeff a b) = wcol w b := by
      funext t
      rw [← coord_S hL u coeff t b, ← h]
      rfl
    show coeff a b = Matrix.mulVec (Matrix.vandermonde (fun s : Fin n => u ^ s.val))⁻¹
      (wcol w b) a
    rw [← hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem taft (hn : 2 ≤ n) (hw : ∀ i : ZMod n, c i = false) (u : K) (hu : u ^ n = 1)
    (hprim : ∀ k : ℕ, 0 < k → k < n → u ^ k ≠ 1) :
    ∃ C X : Alg K c, C ^ n = 1 ∧ X ^ n = 0 ∧ X * C = u • (C * X) ∧
      ∀ z : Alg K c, ∃! coeff : Fin n → Fin n → K,
        z = ∑ a : Fin n, ∑ b : Fin n, coeff a b • (C ^ a.val * X ^ b.val) := by
  have hL : ∀ i : ZMod n, kupischLen c i = n := fun i => kup_false (hw i)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hu
    exact zero_ne_one hu
  have hinj : Function.Injective (fun t : Fin n => u ^ t.val) := by
    intro s t hst
    have hst' : u ^ s.val = u ^ t.val := hst
    by_contra hne
    have hne' : s.val ≠ t.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · apply hprim (t.val - s.val) (by omega) (by omega)
      have e : u ^ t.val = u ^ s.val * u ^ (t.val - s.val) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e] at hst'
      exact mul_left_cancel₀ (pow_ne_zero _ hu0) (by rw [mul_one]; exact hst'.symm)
    · apply hprim (s.val - t.val) (by omega) (by omega)
      have e : u ^ s.val = u ^ t.val * u ^ (s.val - t.val) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e] at hst'
      exact mul_left_cancel₀ (pow_ne_zero _ hu0) (by rw [mul_one]; exact hst')
  refine ⟨eqv.symm (diag (fun i : ZMod n => u ^ i.val)), eqv.symm (Xf 1), ?_, ?_, ?_, ?_⟩
  · apply eqv.injective
    rw [eqv_pow_diag, eqv_one, sum_idem]
    congr 1
    funext i
    rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  · apply eqv.injective
    rw [eqv_pow_X hn, map_zero]
    funext p
    show (if p.2.val = n then (1 : K) else 0) = 0
    rw [if_neg]
    have h1 := p.2.isLt
    have h2 := hL p.1
    omega
  · apply eqv.injective
    show algMul (Xf 1) (diag (fun i : ZMod n => u ^ i.val)) =
      u • algMul (diag (fun i : ZMod n => u ^ i.val)) (Xf 1)
    funext p
    rw [Pi.smul_apply, mul_diag, diag_mul, smul_eq_mul]
    show (if p.2.val = 1 then (1 : K) else 0) * u ^ (p.1 + (p.2.val : ZMod n)).val =
      u * (u ^ p.1.val * if p.2.val = 1 then (1 : K) else 0)
    by_cases h : p.2.val = 1
    · rw [if_pos h, h, Nat.cast_one, one_mul, mul_one]
      haveI : Fact (1 < n) := ⟨by omega⟩
      rw [ZMod.val_add, ZMod.val_one, pow_mod_n hu, pow_succ, mul_comm]
    · rw [if_neg h, zero_mul, mul_zero, mul_zero]
  · intro z
    obtain ⟨coeff, hco, huniq⟩ := taft_basis hL u hinj (eqv z)
    have key : ∀ coeff' : Fin n → Fin n → K,
        eqv (∑ a : Fin n, ∑ b : Fin n, coeff' a b •
          ((eqv.symm (diag (c := c) (fun i : ZMod n => u ^ i.val))) ^ a.val *
            (eqv.symm (Xf (K := K) (c := c) 1)) ^ b.val)) =
        ∑ a : Fin n, ∑ b : Fin n, coeff' a b •
          algMul (diag (c := c) (fun i : ZMod n => (u ^ i.val) ^ a.val)) (Xf b.val) := by
      intro coeff'
      simp only [map_sum, map_smul, eqv_mul, eqv_pow_diag, eqv_pow_X hn]
    refine ⟨coeff, eqv.injective ?_, fun coeff' h' => huniq coeff' ?_⟩
    · rw [key]
      exact hco
    · rw [h', key]

end Taft

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_369835.main := by
  intro K _ n _ hn c
  refine ⟨⟨fun x y z => Sol.sm_assoc x y z, fun x => ⟨Sol.sm_none_left x, Sol.sm_none_right x⟩,
    Sol.card_sg c⟩, ?_, ?_, ?_⟩
  · refine ⟨Sol.Alg K c, Sol.instRing, Sol.instAlgebra, Sol.eqv, fun x y => rfl, rfl,
      Sol.idem_idem, Sol.idem_mul_iff, ?_⟩
    exact fun hw u hu hprim _ => Sol.taft hn hw u hu hprim
  · exact Sol.uniserial
  · exact Sol.frobenius c
