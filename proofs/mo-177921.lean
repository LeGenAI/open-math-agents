import OMAStatements.S_mo_177921
import Mathlib

namespace Sol

open OMA.S_mo_177921 Finset

/-- `g t = (-1)^t (t + 1)`; this is both the zero-section weight and the shape of the
cotangent entries. -/
def g (t : ℕ) : ℚ := (-1 : ℚ) ^ t * ((t + 1 : ℕ) : ℚ)

/-- The cotangent entry on natural indices. -/
def cE (n a b : ℕ) : ℚ := if n ≤ a + b then g (a + b - n) else 0

/-- The denominator `(-1)^(n+1) (n+1)`. -/
def sN (n : ℕ) : ℚ := (-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ)

/-- The claimed inverse on natural indices. -/
def invN (n a b : ℕ) : ℚ :=
  if a + b + 1 = n then 2 else if a + b + 2 = n ∨ a + b = n then 1 else 0

theorem g_ne (t : ℕ) : g t ≠ 0 := by
  unfold g
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem sN_ne (n : ℕ) : sN n ≠ 0 := by
  unfold sN
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem g_rec (t : ℕ) : g t + 2 * g (t + 1) + g (t + 2) = 0 := by
  unfold g
  push_cast
  simp only [pow_add, pow_one]
  ring

theorem cE_pos (n a b : ℕ) (h : n ≤ a + b) : cE n a b = g (a + b - n) := by
  unfold cE
  rw [if_pos h]

theorem cE_neg (n a b : ℕ) (h : a + b < n) : cE n a b = 0 := by
  unfold cE
  rw [if_neg (Nat.not_le.mpr h)]

-- Centrosymmetry of the corrected pairing

theorem core_id (x y k : ℕ) :
    g k + g (y + k + 1) * g (x + k + 1) / sN (x + y + k + 2) =
      g x * g y / sN (x + y + k + 2) := by
  have hs := sN_ne (x + y + k + 2)
  rw [eq_div_iff hs, add_mul, div_mul_cancel₀ _ hs]
  unfold g sN
  push_cast
  simp only [pow_add, pow_one]
  rcases neg_one_pow_eq_or ℚ x with hx | hx <;>
  rcases neg_one_pow_eq_or ℚ y with hy | hy <;>
  rcases neg_one_pow_eq_or ℚ k with hk | hk <;>
  simp only [hx, hy, hk] <;> ring

theorem core_id' (n a b x y k : ℕ) (ha : a = y + k + 1) (hb : b = x + k + 1)
    (hn : n = x + y + k + 2) : g k + g a * g b / sN n = g x * g y / sN n := by
  subst ha hb hn
  exact core_id x y k

theorem centro_ge (n a b : ℕ) (ha : a < n) (hb : b < n) (h : n ≤ a + b) :
    cE n a b + g a * g b / sN n =
      cE n (n - (a + 1)) (n - (b + 1)) + g (n - (a + 1)) * g (n - (b + 1)) / sN n := by
  rw [cE_pos n a b h, cE_neg n (n - (a + 1)) (n - (b + 1)) (by omega), zero_add]
  exact core_id' n a b (n - (a + 1)) (n - (b + 1)) (a + b - n) (by omega) (by omega) (by omega)

theorem centro (n a b : ℕ) (ha : a < n) (hb : b < n) :
    cE n a b + g a * g b / sN n =
      cE n (n - (a + 1)) (n - (b + 1)) + g (n - (a + 1)) * g (n - (b + 1)) / sN n := by
  rcases le_or_gt n (a + b) with h | h
  · exact centro_ge n a b ha hb h
  · rcases Nat.lt_or_ge (a + b + 1) n with h' | h'
    · have := centro_ge n (n - (a + 1)) (n - (b + 1)) (by omega) (by omega) (by omega)
      rw [show n - (n - (a + 1) + 1) = a by omega, show n - (n - (b + 1) + 1) = b by omega] at this
      exact this.symm
    · rw [show n - (a + 1) = b by omega, show n - (b + 1) = a by omega,
        cE_neg n a b h, cE_neg n b a (by omega)]
      ring

theorem centroFin (n : ℕ) (i j : Fin n) :
    cE n i.1 j.1 + g i.1 * g j.1 / sN n =
      cE n (Fin.rev i).1 (Fin.rev j).1 + g (Fin.rev i).1 * g (Fin.rev j).1 / sN n := by
  rw [Fin.val_rev, Fin.val_rev]
  exact centro n i.1 j.1 i.2 j.2

theorem gkz_apply (n : ℕ) (c : Fin n → ℚ) (i : Fin n) : gkzDual n c i = c (Fin.rev i) := by
  unfold gkzDual
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

theorem pairing_eq (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d =
      ∑ i : Fin n, ∑ j : Fin n, c i * (cE n i.1 j.1 + g i.1 * g j.1 / sN n) * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing
  rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show c i * cE n i.1 j.1 * d j + g i.1 * c i * (g j.1 * d j) / sN n = _
  ring

theorem part2 (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = pluckerPairing n (gkzDual n c) (gkzDual n d) := by
  rw [pairing_eq, pairing_eq]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  simp only [Fin.revPerm_apply, gkz_apply, Fin.rev_rev]
  rw [centroFin n i j]

-- Standard basis vectors

theorem pairing_std (n : ℕ) (c : Fin n → ℚ) (r : Fin n) :
    cotangentPairing n c (stdBasis n r) = ∑ i, c i * cotangentEntry n i r := by
  unfold cotangentPairing
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj
    simp [stdBasis, hj]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem cot_std_std (n : ℕ) (r s : Fin n) :
    cotangentPairing n (stdBasis n r) (stdBasis n s) = cotangentEntry n r s := by
  rw [pairing_std, Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj
    simp [stdBasis, hj]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem zsp_std (n : ℕ) (r : Fin n) :
    zeroSectionPairing n (stdBasis n r) = zeroSectionWeight n r := by
  unfold zeroSectionPairing
  rw [Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj
    simp [stdBasis, hj]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem gkz_std (n : ℕ) (r : Fin n) : gkzDual n (stdBasis n r) = stdBasis n (Fin.rev r) := by
  funext i
  rw [gkz_apply]
  by_cases h : i = Fin.rev r
  · subst h
    simp [stdBasis]
  · have h' : Fin.rev i ≠ r := fun h'' => h (by rw [← h'', Fin.rev_rev])
    simp [stdBasis, h, h']

theorem part1 (n : ℕ) (hn : 2 ≤ n) :
    cotangentPairing n (stdBasis n ⟨n - 1, by omega⟩) (stdBasis n ⟨n - 1, by omega⟩) ≠
        cotangentPairing n (gkzDual n (stdBasis n ⟨n - 1, by omega⟩))
          (gkzDual n (stdBasis n ⟨n - 1, by omega⟩)) ∧
      zeroSectionPairing n (stdBasis n ⟨n - 1, by omega⟩) ≠
        zeroSectionPairing n (gkzDual n (stdBasis n ⟨n - 1, by omega⟩)) := by
  rw [gkz_std, cot_std_std, cot_std_std, zsp_std, zsp_std]
  have hr : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  rw [hr]
  constructor
  · have e1 : cotangentEntry n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = g (n - 2) := by
      show cE n (n - 1) (n - 1) = g (n - 2)
      rw [cE_pos n (n - 1) (n - 1) (by omega)]
      congr 1
      omega
    have e2 : cotangentEntry n ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      show cE n 0 0 = 0
      exact cE_neg n 0 0 (by omega)
    rw [e1, e2]
    exact g_ne (n - 2)
  · show g (n - 1) ≠ g 0
    have h0 : g 0 = 1 := by norm_num [g]
    rw [h0]
    unfold g
    rw [show n - 1 + 1 = n by omega]
    have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
    rcases neg_one_pow_eq_or ℚ (n - 1) with h | h <;> rw [h] <;> intro h' <;> linarith

-- The inverse matrix

theorem invN_eq (i m k : ℕ) :
    invN (i + m + 1) i k =
      (if k = m then 2 else 0) + (if k + 1 = m then 1 else 0) + (if k = m + 1 then 1 else 0) := by
  unfold invN
  split_ifs <;> first | omega | norm_num

theorem rowsum (i m : ℕ) (F : ℕ → ℚ) :
    ∑ k ∈ range (i + m + 1), invN (i + m + 1) i k * F k =
      2 * F m + (if 1 ≤ m then F (m - 1) else 0) + (if 1 ≤ i then F (m + 1) else 0) := by
  have hsplit : ∀ k, invN (i + m + 1) i k * F k =
      (if k = m then 2 * F k else 0) + (if k + 1 = m then F k else 0) +
        (if k = m + 1 then F k else 0) := by
    intro k
    rw [invN_eq]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ range (i + m + 1), (if k = m then 2 * F k else 0) = 2 * F m := by
    rw [Finset.sum_eq_single m]
    · exact if_pos rfl
    · intro b _ hb
      rw [if_neg hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (show m < i + m + 1 by omega)) h
  have h2 : ∑ k ∈ range (i + m + 1), (if k + 1 = m then F k else 0) =
      if 1 ≤ m then F (m - 1) else 0 := by
    by_cases hm : 1 ≤ m
    · rw [if_pos hm, Finset.sum_eq_single (m - 1)]
      · rw [if_pos (show m - 1 + 1 = m by omega)]
      · intro b _ hb
        rw [if_neg (show ¬ (b + 1 = m) by omega)]
      · intro h
        exact absurd (Finset.mem_range.mpr (show m - 1 < i + m + 1 by omega)) h
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg (show ¬ (k + 1 = m) by omega)]
  have h3 : ∑ k ∈ range (i + m + 1), (if k = m + 1 then F k else 0) =
      if 1 ≤ i then F (m + 1) else 0 := by
    by_cases hi : 1 ≤ i
    · rw [if_pos hi, Finset.sum_eq_single (m + 1)]
      · exact if_pos rfl
      · intro b _ hb
        rw [if_neg hb]
      · intro h
        exact absurd (Finset.mem_range.mpr (show m + 1 < i + m + 1 by omega)) h
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [if_neg (show ¬ (k = m + 1) by omega)]
  rw [h1, h2, h3]

theorem Bsum (i m : ℕ) :
    2 * g m + (if 1 ≤ m then g (m - 1) else 0) + (if 1 ≤ i then g (m + 1) else 0) =
      if i = 0 then sN (i + m + 1) else 0 := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    rw [if_neg (show ¬ (1 ≤ 0) by omega), if_pos (rfl : (0 : ℕ) = 0)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      norm_num [g, sN]
    · rw [if_pos (show 1 ≤ m from hm)]
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      rw [show p + 1 - 1 = p by omega]
      unfold g sN
      push_cast
      simp only [pow_add, pow_one]
      ring
  · rw [if_pos (show 1 ≤ i from hi), if_neg (show ¬ (i = 0) by omega)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      norm_num [g]
    · rw [if_pos (show 1 ≤ m from hm)]
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega]
      have := g_rec p
      linarith

theorem Asum (i m j : ℕ) (hj : j < i + m + 1) :
    2 * cE (i + m + 1) m j + (if 1 ≤ m then cE (i + m + 1) (m - 1) j else 0) +
        (if 1 ≤ i then cE (i + m + 1) (m + 1) j else 0) =
      (if i = j then 1 else 0) - (if i = 0 then g j else 0) := by
  have g0 : g 0 = 1 := by norm_num [g]
  have g1 : g 1 = -2 := by norm_num [g]
  rcases lt_trichotomy j i with hji | hji | hji
  · rw [cE_neg (i + m + 1) m j (by omega), cE_neg (i + m + 1) (m - 1) j (by omega),
      cE_neg (i + m + 1) (m + 1) j (by omega),
      if_neg (show ¬ (i = j) by omega), if_neg (show ¬ (i = 0) by omega)]
    simp
  · rw [hji, cE_neg (i + m + 1) m i (by omega), cE_neg (i + m + 1) (m - 1) i (by omega),
      cE_pos (i + m + 1) (m + 1) i (by omega), show m + 1 + i - (i + m + 1) = 0 by omega, g0]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      norm_num [g0]
    · norm_num [g0, show 1 ≤ i from hi, show i ≠ 0 by omega]
  · rcases Nat.lt_or_ge j (i + 2) with hj2 | hj2
    · have hji' : j = i + 1 := by omega
      rw [hji', cE_pos (i + m + 1) m (i + 1) (by omega),
        cE_neg (i + m + 1) (m - 1) (i + 1) (by omega),
        cE_pos (i + m + 1) (m + 1) (i + 1) (by omega),
        show m + (i + 1) - (i + m + 1) = 0 by omega,
        show m + 1 + (i + 1) - (i + m + 1) = 1 by omega,
        if_neg (show ¬ (i = i + 1) by omega), g0, g1]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        norm_num [g1]
      · norm_num [show 1 ≤ i from hi, show i ≠ 0 by omega]
    · obtain ⟨t, rfl⟩ : ∃ t, j = i + 2 + t := ⟨j - (i + 2), by omega⟩
      rw [cE_pos (i + m + 1) m (i + 2 + t) (by omega),
        cE_pos (i + m + 1) (m - 1) (i + 2 + t) (by omega),
        cE_pos (i + m + 1) (m + 1) (i + 2 + t) (by omega),
        show m + (i + 2 + t) - (i + m + 1) = t + 1 by omega,
        show m - 1 + (i + 2 + t) - (i + m + 1) = t by omega,
        show m + 1 + (i + 2 + t) - (i + m + 1) = t + 2 by omega,
        if_pos (show 1 ≤ m by omega), if_neg (show ¬ (i = i + 2 + t) by omega)]
      have hr := g_rec t
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        rw [if_neg (show ¬ (1 ≤ 0) by omega), if_pos (rfl : (0 : ℕ) = 0),
          show 0 + 2 + t = t + 2 by omega]
        linarith
      · rw [if_pos (show 1 ≤ i from hi), if_neg (show ¬ (i = 0) by omega)]
        linarith

theorem mix (c1 c2 : Prop) [Decidable c1] [Decidable c2] (x0 x1 x2 y0 y1 y2 v s : ℚ) :
    2 * (x0 + y0 * v / s) + (if c1 then x1 + y1 * v / s else 0) +
        (if c2 then x2 + y2 * v / s else 0) =
      (2 * x0 + (if c1 then x1 else 0) + (if c2 then x2 else 0)) +
        (2 * y0 + (if c1 then y1 else 0) + (if c2 then y2 else 0)) * v / s := by
  split_ifs <;> ring

theorem entry_formula (i m j : ℕ) (hj : j < i + m + 1) :
    2 * (cE (i + m + 1) m j + g m * g j / sN (i + m + 1)) +
        (if 1 ≤ m then cE (i + m + 1) (m - 1) j + g (m - 1) * g j / sN (i + m + 1) else 0) +
        (if 1 ≤ i then cE (i + m + 1) (m + 1) j + g (m + 1) * g j / sN (i + m + 1) else 0) =
      if i = j then 1 else 0 := by
  rw [mix, Asum i m j hj, Bsum i m]
  by_cases h0 : i = 0
  · rw [if_pos h0, if_pos h0, mul_div_cancel_left₀ _ (sN_ne _)]
    ring
  · rw [if_neg h0, if_neg h0]
    ring

theorem entryN (i m j : ℕ) (hj : j < i + m + 1) :
    ∑ k ∈ range (i + m + 1),
        invN (i + m + 1) i k * (cE (i + m + 1) k j + g k * g j / sN (i + m + 1)) =
      if i = j then 1 else 0 :=
  (rowsum i m (fun k => cE (i + m + 1) k j + g k * g j / sN (i + m + 1))).trans
    (entry_formula i m j hj)

theorem entryN' (n a b : ℕ) (ha : a < n) (hb : b < n) :
    ∑ k ∈ range n, invN n a k * (cE n k b + g k * g b / sN n) = if a = b then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a + m + 1 := ⟨n - (a + 1), by omega⟩
  exact entryN a m b hb

theorem invP (n : ℕ) : pluckerInvMatrix n * pluckerMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine ((Fin.sum_univ_eq_sum_range
    (fun k => invN n i.1 k * (cE n k j.1 + g k * g j.1 / sN n)) n).trans
      (entryN' n i.1 j.1 i.2 j.2)).trans ?_
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]

-- The dual degree formula

theorem coef (n a : ℕ) (ha : a < n) (hn : 2 ≤ n) :
    g a + 2 * cE n a (n - 1) + cE n a (n - 2) = if a = 0 then 1 else 0 := by
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a
    · rw [cE_neg n 0 (n - 1) (by omega), cE_neg n 0 (n - 2) (by omega)]
      norm_num [g]
    · rw [cE_pos n 1 (n - 1) (by omega), cE_neg n 1 (n - 2) (by omega),
        show 1 + (n - 1) - n = 0 by omega]
      norm_num [g]
  · obtain ⟨t, rfl⟩ : ∃ t, a = t + 2 := ⟨a - 2, by omega⟩
    rw [cE_pos n (t + 2) (n - 1) (by omega), cE_pos n (t + 2) (n - 2) (by omega),
      show t + 2 + (n - 1) - n = t + 1 by omega, show t + 2 + (n - 2) - n = t by omega,
      if_neg (show ¬ (t + 2 = 0) by omega)]
    have := g_rec t
    linarith

theorem coefFin0 (n : ℕ) (hn : 2 ≤ n) :
    zeroSectionWeight n ⟨0, by omega⟩ + 2 * cotangentEntry n ⟨0, by omega⟩ ⟨n - 1, by omega⟩ +
      cotangentEntry n ⟨0, by omega⟩ ⟨n - 2, by omega⟩ = 1 := by
  have h := coef n 0 (by omega) hn
  rw [if_pos rfl] at h
  exact h

theorem coefFinNe (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (hi : i.1 ≠ 0) :
    zeroSectionWeight n i + 2 * cotangentEntry n i ⟨n - 1, by omega⟩ +
      cotangentEntry n i ⟨n - 2, by omega⟩ = 0 := by
  have h := coef n i.1 i.2 hn
  rw [if_neg hi] at h
  exact h

theorem part4a (n : ℕ) (hn : 2 ≤ n) (c : Fin n → ℚ) :
    c ⟨0, by omega⟩ =
      zeroSectionPairing n c + 2 * cotangentPairing n c (stdBasis n ⟨n - 1, by omega⟩) +
        cotangentPairing n c (stdBasis n ⟨n - 2, by omega⟩) := by
  rw [pairing_std, pairing_std]
  unfold zeroSectionPairing
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · have h := coefFin0 n hn
    linear_combination (-(c ⟨0, by omega⟩)) * h
  · intro b _ hb
    have h := coefFinNe n hn b (fun h' => hb (Fin.ext h'))
    linear_combination (c b) * h
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem part4b (c : Fin 2 → ℚ) (d δ κ : ℚ) (h1 : c ⟨1, by omega⟩ = d)
    (h2 : zeroSectionPairing 2 c = d ^ 2 - 3 * d - 2 * δ - 3 * κ) :
    c ⟨0, by omega⟩ = d * (d - 1) - 2 * δ - 3 * κ := by
  have h := part4a 2 le_rfl c
  rw [h2, pairing_std, pairing_std, Fin.sum_univ_two, Fin.sum_univ_two] at h
  have e1 : cotangentEntry 2 0 ⟨2 - 1, by omega⟩ = 0 := by simp [cotangentEntry]
  have e2 : cotangentEntry 2 1 ⟨2 - 1, by omega⟩ = 1 := by simp [cotangentEntry]
  have e3 : cotangentEntry 2 0 ⟨2 - 2, by omega⟩ = 0 := by simp [cotangentEntry]
  have e4 : cotangentEntry 2 1 ⟨2 - 2, by omega⟩ = 0 := by simp [cotangentEntry]
  rw [e1, e2, e3, e4] at h
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1' : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h0] at h ⊢
  rw [h1'] at h1
  linear_combination h + 2 * h1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_177921.main := by
  refine ⟨fun n hn => Sol.part1 n hn, fun n c d _ => Sol.part2 n c d,
    fun n _ => ⟨Sol.invP n, mul_eq_one_comm.mp (Sol.invP n)⟩,
    fun n hn c => Sol.part4a n hn c, fun c d δ κ h1 h2 => Sol.part4b c d δ κ h1 h2⟩
