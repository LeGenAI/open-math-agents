import OMAStatements.S_mo_158286
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Fin.VecNotation

namespace Sol

open MvPolynomial OMA.S_mo_158286

/-! Two-variable telescoping identities -/

theorem tele1 {R : Type*} [CommRing R] (m x y : R) (a b : ℕ) (h : b < a) :
    (x - y) * ∑ r ∈ Finset.range (a - b), m * x ^ (a - 1 - r) * y ^ (b + r) =
      m * x ^ a * y ^ b - m * y ^ a * x ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, a = b + k := ⟨a - b, by omega⟩
  have hk : b + k - b = k := by omega
  rw [hk]
  have hsum : ∑ r ∈ Finset.range k, m * x ^ (b + k - 1 - r) * y ^ (b + r) =
      (m * x ^ b * y ^ b) * ∑ r ∈ Finset.range k, y ^ r * x ^ (k - 1 - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r < k := Finset.mem_range.mp hr
    rw [show b + k - 1 - r = b + (k - 1 - r) by omega, pow_add, pow_add]
    ring
  rw [hsum]
  linear_combination (-(m * x ^ b * y ^ b)) * geom_sum₂_mul y x k

theorem tele2 {R : Type*} [CommRing R] (m x y : R) (a b : ℕ) (h : a < b) :
    (x - y) * -∑ r ∈ Finset.range (b - a), m * x ^ (a + r) * y ^ (b - 1 - r) =
      m * x ^ a * y ^ b - m * y ^ a * x ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  have hk : a + k - a = k := by omega
  rw [hk]
  have hsum : ∑ r ∈ Finset.range k, m * x ^ (a + r) * y ^ (a + k - 1 - r) =
      (m * x ^ a * y ^ a) * ∑ r ∈ Finset.range k, x ^ r * y ^ (k - 1 - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r < k := Finset.mem_range.mp hr
    rw [show a + k - 1 - r = a + (k - 1 - r) by omega, pow_add, pow_add]
    ring
  rw [hsum]
  linear_combination (-(m * x ^ a * y ^ a)) * geom_sum₂_mul x y k

/-! The action of the adjacent transposition -/

theorem act_mul {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f * g) = actAdj i hi f * actAdj i hi g :=
  map_mul (rename (R := ℤ) ⇑(swapAdj i hi)) f g

theorem act_add {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f + g) = actAdj i hi f + actAdj i hi g :=
  map_add (rename (R := ℤ) ⇑(swapAdj i hi)) f g

theorem act_sub {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f - g) = actAdj i hi f - actAdj i hi g :=
  map_sub (rename (R := ℤ) ⇑(swapAdj i hi)) f g

theorem act_pow {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    actAdj i hi (f ^ k) = actAdj i hi f ^ k :=
  map_pow (rename (R := ℤ) ⇑(swapAdj i hi)) f k

theorem act_X {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (k : Fin n) :
    actAdj i hi (X k : MvPolynomial (Fin n) ℤ) = X (swapAdj i hi k) :=
  rename_X _ k

theorem act_act {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (actAdj i hi f) = f := by
  unfold actAdj
  rw [rename_rename]
  have h : (⇑(swapAdj i hi) ∘ ⇑(swapAdj i hi)) = id :=
    funext (fun k => Equiv.swap_apply_self i ⟨i.val + 1, hi⟩ k)
  rw [h, rename_id_apply]

theorem act_left {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    actAdj i hi (X i : MvPolynomial (Fin n) ℤ) = X ⟨i.val + 1, hi⟩ := by
  rw [act_X]
  unfold swapAdj
  rw [Equiv.swap_apply_left]

theorem act_right {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    actAdj i hi (X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) = X i := by
  rw [act_X]
  unfold swapAdj
  rw [Equiv.swap_apply_right]

theorem swap_val {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (k : Fin n) :
    (swapAdj i hi k).val =
      if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val := by
  unfold swapAdj
  by_cases h1 : k = i
  · rw [h1, Equiv.swap_apply_left, if_pos rfl]
  · have h1' : k.val ≠ i.val := fun h => h1 (Fin.ext h)
    by_cases h2 : k = ⟨i.val + 1, hi⟩
    · have h2' : k.val = i.val + 1 := by rw [h2]
      rw [if_neg h1', if_pos h2', h2, Equiv.swap_apply_right]
    · have h2' : k.val ≠ i.val + 1 := fun h => h2 (Fin.ext h)
      rw [if_neg h1', if_neg h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem swap_eq {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (k k' : Fin n)
    (h : k'.val =
      if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val) :
    swapAdj i hi k = k' :=
  Fin.ext (by rw [swap_val, h])

theorem act_comm_of {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (h : ∀ k, swapAdj i hi (swapAdj j hj k) = swapAdj j hj (swapAdj i hi k))
    (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (actAdj j hj f) = actAdj j hj (actAdj i hi f) := by
  unfold actAdj
  rw [rename_rename, rename_rename]
  have h' : (⇑(swapAdj i hi) ∘ ⇑(swapAdj j hj)) = (⇑(swapAdj j hj) ∘ ⇑(swapAdj i hi)) :=
    funext h
  rw [h']

theorem act_braid_of {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (h : ∀ k, swapAdj i hi (swapAdj j hj (swapAdj i hi k)) =
      swapAdj j hj (swapAdj i hi (swapAdj j hj k)))
    (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (actAdj j hj (actAdj i hi f)) = actAdj j hj (actAdj i hi (actAdj j hj f)) := by
  have e : ∀ (a b c : Fin n → Fin n) (p : MvPolynomial (Fin n) ℤ),
      rename a (rename b (rename c p)) = rename (fun k => a (b (c k))) p := by
    intro a b c p
    rw [rename_rename, rename_rename]
    try rfl
  unfold actAdj
  rw [e, e]
  have hfun : (fun k => swapAdj i hi (swapAdj j hj (swapAdj i hi k))) =
      (fun k => swapAdj j hj (swapAdj i hi (swapAdj j hj k))) := funext h
  rw [hfun]

/-! The fundamental identity -/

theorem mono_core {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) :
    ∃ m : MvPolynomial (Fin n) ℤ, actAdj i hi m = m ∧
      ∀ p q : ℕ, (monomial ((d.update i p).update ⟨i.val + 1, hi⟩ q) (1 : ℤ)) =
        m * X i ^ p * X ⟨i.val + 1, hi⟩ ^ q := by
  have hij : i ≠ ⟨i.val + 1, hi⟩ := by
    intro h
    have h' : i.val = i.val + 1 := congrArg Fin.val h
    omega
  refine ⟨monomial ((d.update i 0).update ⟨i.val + 1, hi⟩ 0) 1, ?_, ?_⟩
  · have hmap : Finsupp.mapDomain ⇑(swapAdj i hi) ((d.update i 0).update ⟨i.val + 1, hi⟩ 0) =
        (d.update i 0).update ⟨i.val + 1, hi⟩ 0 := by
      ext k
      rw [Finsupp.mapDomain_equiv_apply]
      simp only [swapAdj, Equiv.symm_swap, Finsupp.update_apply]
      by_cases h1 : k = i
      · rw [h1, Equiv.swap_apply_left]
        simp [hij]
      · by_cases h2 : k = ⟨i.val + 1, hi⟩
        · rw [h2, Equiv.swap_apply_right]
          simp [hij]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    unfold actAdj
    rw [rename_monomial, hmap]
  · intro p q
    have hupd : (d.update i p).update ⟨i.val + 1, hi⟩ q =
        (d.update i 0).update ⟨i.val + 1, hi⟩ 0 + Finsupp.single i p +
          Finsupp.single ⟨i.val + 1, hi⟩ q := by
      ext k
      simp only [Finsupp.update_apply, Finsupp.add_apply, Finsupp.single_apply]
      by_cases hkj : k = ⟨i.val + 1, hi⟩
      · rw [hkj]
        simp [hij]
      · by_cases hki : k = i
        · rw [hki]
          simp [hij, Ne.symm hij]
        · simp [hkj, hki, Ne.symm hki, Ne.symm hkj]
    rw [hupd, monomial_add_single, monomial_add_single]

theorem mono1 {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiffMonomial i hi d =
      monomial d 1 - actAdj i hi (monomial d 1) := by
  obtain ⟨m, hm, hmono⟩ := mono_core i hi d
  have hd : (monomial d 1 : MvPolynomial (Fin n) ℤ) =
      m * X i ^ (d i) * X ⟨i.val + 1, hi⟩ ^ (d ⟨i.val + 1, hi⟩) := by
    rw [← hmono, Finsupp.update_self, Finsupp.update_self]
  have hs : actAdj i hi (monomial d 1) =
      m * X ⟨i.val + 1, hi⟩ ^ (d i) * X i ^ (d ⟨i.val + 1, hi⟩) := by
    rw [hd, act_mul, act_mul, act_pow, act_pow, hm, act_left, act_right]
  rw [hs, hd]
  simp only [dividedDiffMonomial, hmono]
  split_ifs with h1 h2
  · exact tele1 m _ _ _ _ h1
  · exact tele2 m _ _ _ _ h2
  · have h3 : d i = d ⟨i.val + 1, hi⟩ := by omega
    rw [h3]
    ring

theorem mono_c {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) (c : ℤ) :
    (X i - X ⟨i.val + 1, hi⟩) * (C c * dividedDiffMonomial i hi d) =
      monomial d c - actAdj i hi (monomial d c) := by
  have e1 : (monomial d c : MvPolynomial (Fin n) ℤ) = C c * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  have e2 : actAdj i hi (C c * monomial d 1) = C c * actAdj i hi (monomial d 1) := by
    unfold actAdj
    rw [map_mul, rename_C]
  rw [e1, e2]
  linear_combination (C c) * mono1 i hi d

theorem dd_fund {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f = f - actAdj i hi f := by
  have h1 : f - actAdj i hi f = ∑ d ∈ f.support,
      (monomial d (coeff d f) - actAdj i hi (monomial d (coeff d f))) := by
    rw [Finset.sum_sub_distrib]
    unfold actAdj
    rw [← map_sum (rename (R := ℤ) ⇑(swapAdj i hi)), ← f.as_sum]
  rw [h1, dividedDiff, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun d _ => mono_c i hi d (coeff d f))

/-! Consequences by cancellation -/

theorem fundJ {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val = i.val + 1)
    (f : MvPolynomial (Fin n) ℤ) :
    (X i - X j) * dividedDiff i hi f = f - actAdj i hi f := by
  obtain rfl : j = ⟨i.val + 1, hi⟩ := Fin.ext hj
  exact dd_fund i hi f

theorem ne_of_val {n : ℕ} (i j : Fin n) (h : i.val ≠ j.val) :
    (X i - X j : MvPolynomial (Fin n) ℤ) ≠ 0 := by
  intro h0
  exact h (congrArg Fin.val (MvPolynomial.X_injective (sub_eq_zero.mp h0)))

theorem ddJ {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val = i.val + 1)
    (f g : MvPolynomial (Fin n) ℤ) (h : (X i - X j) * g = f - actAdj i hi f) :
    dividedDiff i hi f = g :=
  mul_left_cancel₀ (ne_of_val i j (by omega)) ((fundJ i j hi hj f).trans h.symm)

theorem act_dd {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (dividedDiff i hi f) = dividedDiff i hi f := by
  have hf := dd_fund i hi f
  have h := congrArg (actAdj i hi) hf
  simp only [act_mul, act_sub, act_act, act_left, act_right] at h
  apply mul_left_cancel₀ (ne_of_val i ⟨i.val + 1, hi⟩ (by show i.val ≠ i.val + 1; omega))
  linear_combination (-1 : MvPolynomial (Fin n) ℤ) * h - hf

theorem dd_ker {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi f = 0 ↔ actAdj i hi f = f := by
  constructor
  · intro h
    have h2 := dd_fund i hi f
    rw [h, mul_zero] at h2
    exact (sub_eq_zero.mp h2.symm).symm
  · intro h
    apply ddJ i ⟨i.val + 1, hi⟩ hi rfl
    rw [h, sub_self, mul_zero]

theorem dd_nil {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff i hi f) = 0 :=
  (dd_ker i hi _).mpr (act_dd i hi f)

theorem dd_leib {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (f * g) =
      dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g := by
  apply ddJ i ⟨i.val + 1, hi⟩ hi rfl
  rw [act_mul]
  linear_combination g * dd_fund i hi f + actAdj i hi f * dd_fund i hi g

theorem dd_pull {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ)
    (h : actAdj i hi f = f) : dividedDiff i hi (f * g) = f * dividedDiff i hi g := by
  rw [dd_leib, (dd_ker i hi f).mpr h, h, zero_mul, zero_add]

theorem dd_far {n : ℕ} (i i' j j' : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hi' : i'.val = i.val + 1) (hj' : j'.val = j.val + 1) (hij : i.val + 1 < j.val)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f) := by
  have e1 : swapAdj i hi j = j := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e2 : swapAdj i hi j' = j' := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e3 : swapAdj j hj i = i := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e4 : swapAdj j hj i' = i' := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e5 : swapAdj i hi i = i' := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e6 : swapAdj i hi i' = i := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e7 : swapAdj j hj j = j' := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e8 : swapAdj j hj j' = j := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have hperm : ∀ k, swapAdj i hi (swapAdj j hj k) = swapAdj j hj (swapAdj i hi k) := by
    intro k
    by_cases h1 : k = i
    · rw [h1]
      simp only [e1, e2, e3, e4, e5, e6, e7, e8]
    by_cases h2 : k = i'
    · rw [h2]
      simp only [e1, e2, e3, e4, e5, e6, e7, e8]
    by_cases h3 : k = j
    · rw [h3]
      simp only [e1, e2, e3, e4, e5, e6, e7, e8]
    by_cases h4 : k = j'
    · rw [h4]
      simp only [e1, e2, e3, e4, e5, e6, e7, e8]
    have f1 : swapAdj i hi k = k := swap_eq _ _ _ _ (by
      have : k.val ≠ i.val := fun h => h1 (Fin.ext h)
      have : k.val ≠ i'.val := fun h => h2 (Fin.ext h)
      split_ifs <;> omega)
    have f2 : swapAdj j hj k = k := swap_eq _ _ _ _ (by
      have : k.val ≠ j.val := fun h => h3 (Fin.ext h)
      have : k.val ≠ j'.val := fun h => h4 (Fin.ext h)
      split_ifs <;> omega)
    simp only [f1, f2]
  have hcomm := act_comm_of i j hi hj hperm f
  have a1 : actAdj i hi (X j : MvPolynomial (Fin n) ℤ) = X j := by rw [act_X, e1]
  have a2 : actAdj i hi (X j' : MvPolynomial (Fin n) ℤ) = X j' := by rw [act_X, e2]
  have a3 : actAdj j hj (X i : MvPolynomial (Fin n) ℤ) = X i := by rw [act_X, e3]
  have a4 : actAdj j hj (X i' : MvPolynomial (Fin n) ℤ) = X i' := by rw [act_X, e4]
  have E1 := fundJ i i' hi hi' (dividedDiff j hj f)
  have E2 := fundJ j j' hj hj' f
  have E3 : (X j - X j') * actAdj i hi (dividedDiff j hj f) =
      actAdj i hi f - actAdj i hi (actAdj j hj f) := by
    simpa only [act_mul, act_sub, a1, a2] using congrArg (actAdj i hi) E2
  have E4 := fundJ j j' hj hj' (dividedDiff i hi f)
  have E5 := fundJ i i' hi hi' f
  have E6 : (X i - X i') * actAdj j hj (dividedDiff i hi f) =
      actAdj j hj f - actAdj j hj (actAdj i hi f) := by
    simpa only [act_mul, act_sub, a3, a4] using congrArg (actAdj j hj) E5
  apply mul_left_cancel₀ (ne_of_val i i' (by omega))
  apply mul_left_cancel₀ (ne_of_val j j' (by omega))
  linear_combination (X j - X j') * E1 + E2 - E3 - (X i - X i') * E4 - E5 + E6 + hcomm

theorem dd_braid {n : ℕ} (i y z : Fin n) (hi1 : i.val + 1 < n) (hi2 : y.val + 1 < n)
    (hy : y.val = i.val + 1) (hz : z.val = i.val + 2) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi1 (dividedDiff y hi2 (dividedDiff i hi1 f)) =
      dividedDiff y hi2 (dividedDiff i hi1 (dividedDiff y hi2 f)) := by
  have hzy : z.val = y.val + 1 := by omega
  have e1 : swapAdj i hi1 i = y := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e2 : swapAdj i hi1 y = i := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e3 : swapAdj i hi1 z = z := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e4 : swapAdj y hi2 i = i := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e5 : swapAdj y hi2 y = z := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have e6 : swapAdj y hi2 z = y := swap_eq _ _ _ _ (by split_ifs <;> omega)
  have hperm : ∀ k, swapAdj i hi1 (swapAdj y hi2 (swapAdj i hi1 k)) =
      swapAdj y hi2 (swapAdj i hi1 (swapAdj y hi2 k)) := by
    intro k
    by_cases h1 : k = i
    · rw [h1]
      simp only [e1, e2, e3, e4, e5, e6]
    by_cases h2 : k = y
    · rw [h2]
      simp only [e1, e2, e3, e4, e5, e6]
    by_cases h3 : k = z
    · rw [h3]
      simp only [e1, e2, e3, e4, e5, e6]
    have f1 : swapAdj i hi1 k = k := swap_eq _ _ _ _ (by
      have : k.val ≠ i.val := fun h => h1 (Fin.ext h)
      have : k.val ≠ y.val := fun h => h2 (Fin.ext h)
      split_ifs <;> omega)
    have f2 : swapAdj y hi2 k = k := swap_eq _ _ _ _ (by
      have : k.val ≠ y.val := fun h => h2 (Fin.ext h)
      have : k.val ≠ z.val := fun h => h3 (Fin.ext h)
      split_ifs <;> omega)
    simp only [f1, f2]
  have hbr := act_braid_of i y hi1 hi2 hperm f
  have a1 : actAdj i hi1 (X i : MvPolynomial (Fin n) ℤ) = X y := by rw [act_X, e1]
  have a2 : actAdj i hi1 (X y : MvPolynomial (Fin n) ℤ) = X i := by rw [act_X, e2]
  have a3 : actAdj i hi1 (X z : MvPolynomial (Fin n) ℤ) = X z := by rw [act_X, e3]
  have a4 : actAdj y hi2 (X i : MvPolynomial (Fin n) ℤ) = X i := by rw [act_X, e4]
  have a5 : actAdj y hi2 (X y : MvPolynomial (Fin n) ℤ) = X z := by rw [act_X, e5]
  have a6 : actAdj y hi2 (X z : MvPolynomial (Fin n) ℤ) = X y := by rw [act_X, e6]
  -- left chain: A = ∂_s f, B = ∂_t A, C = ∂_s B
  have hA := fundJ i y hi1 hy f
  have hB := fundJ y z hi2 hzy (dividedDiff i hi1 f)
  have hC := fundJ i y hi1 hy (dividedDiff y hi2 (dividedDiff i hi1 f))
  have hsA := act_dd i hi1 f
  have htA : (X i - X z) * actAdj y hi2 (dividedDiff i hi1 f) =
      actAdj y hi2 f - actAdj y hi2 (actAdj i hi1 f) := by
    simpa only [act_mul, act_sub, a4, a5] using congrArg (actAdj y hi2) hA
  have hsB : (X i - X z) * actAdj i hi1 (dividedDiff y hi2 (dividedDiff i hi1 f)) =
      actAdj i hi1 (dividedDiff i hi1 f) -
        actAdj i hi1 (actAdj y hi2 (dividedDiff i hi1 f)) := by
    simpa only [act_mul, act_sub, a2, a3] using congrArg (actAdj i hi1) hB
  have hstA : (X y - X z) * actAdj i hi1 (actAdj y hi2 (dividedDiff i hi1 f)) =
      actAdj i hi1 (actAdj y hi2 f) - actAdj i hi1 (actAdj y hi2 (actAdj i hi1 f)) := by
    simpa only [act_mul, act_sub, a1, a3] using congrArg (actAdj i hi1) htA
  -- right chain: A' = ∂_t f, B' = ∂_s A', C' = ∂_t B'
  have hA' := fundJ y z hi2 hzy f
  have hB' := fundJ i y hi1 hy (dividedDiff y hi2 f)
  have hC' := fundJ y z hi2 hzy (dividedDiff i hi1 (dividedDiff y hi2 f))
  have htA' := act_dd y hi2 f
  have hsA' : (X i - X z) * actAdj i hi1 (dividedDiff y hi2 f) =
      actAdj i hi1 f - actAdj i hi1 (actAdj y hi2 f) := by
    simpa only [act_mul, act_sub, a2, a3] using congrArg (actAdj i hi1) hA'
  have htB' : (X i - X z) * actAdj y hi2 (dividedDiff i hi1 (dividedDiff y hi2 f)) =
      actAdj y hi2 (dividedDiff y hi2 f) -
        actAdj y hi2 (actAdj i hi1 (dividedDiff y hi2 f)) := by
    simpa only [act_mul, act_sub, a4, a5] using congrArg (actAdj y hi2) hB'
  have htsA' : (X i - X y) * actAdj y hi2 (actAdj i hi1 (dividedDiff y hi2 f)) =
      actAdj y hi2 (actAdj i hi1 f) - actAdj y hi2 (actAdj i hi1 (actAdj y hi2 f)) := by
    simpa only [act_mul, act_sub, a4, a6] using congrArg (actAdj y hi2) hsA'
  have hΔ : (X i - X y) * ((X i - X z) * (X y - X z) : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    mul_ne_zero (ne_of_val i y (by omega))
      (mul_ne_zero (ne_of_val i z (by omega)) (ne_of_val y z (by omega)))
  apply mul_left_cancel₀ hΔ
  linear_combination (X i - X z) * (X y - X z) * hC + (X i - X z) * hB - htA
    - (X y - X z) * hsB - (X y - X z) * hsA + hstA + hA
    - ((X i - X z) * (X i - X y) * hC' + (X i - X z) * hB' - hsA'
      - (X i - X y) * htB' - (X i - X y) * htA' + htsA' + hA') - hbr

/-! Explicit Schubert polynomials in `S_4` -/

theorem c4_0 (hi : (0 : Fin 4).val + 1 < 4) :
    actAdj 0 hi (X 0 : MvPolynomial (Fin 4) ℤ) = X 1 ∧
    actAdj 0 hi (X 1 : MvPolynomial (Fin 4) ℤ) = X 0 ∧
    actAdj 0 hi (X 2 : MvPolynomial (Fin 4) ℤ) = X 2 ∧
    actAdj 0 hi (X 3 : MvPolynomial (Fin 4) ℤ) = X 3 :=
  ⟨by rw [act_X, swap_eq 0 hi 0 1 (by decide)], by rw [act_X, swap_eq 0 hi 1 0 (by decide)],
   by rw [act_X, swap_eq 0 hi 2 2 (by decide)], by rw [act_X, swap_eq 0 hi 3 3 (by decide)]⟩

theorem c4_1 (hi : (1 : Fin 4).val + 1 < 4) :
    actAdj 1 hi (X 0 : MvPolynomial (Fin 4) ℤ) = X 0 ∧
    actAdj 1 hi (X 1 : MvPolynomial (Fin 4) ℤ) = X 2 ∧
    actAdj 1 hi (X 2 : MvPolynomial (Fin 4) ℤ) = X 1 ∧
    actAdj 1 hi (X 3 : MvPolynomial (Fin 4) ℤ) = X 3 :=
  ⟨by rw [act_X, swap_eq 1 hi 0 0 (by decide)], by rw [act_X, swap_eq 1 hi 1 2 (by decide)],
   by rw [act_X, swap_eq 1 hi 2 1 (by decide)], by rw [act_X, swap_eq 1 hi 3 3 (by decide)]⟩

theorem c4_2 (hi : (2 : Fin 4).val + 1 < 4) :
    actAdj 2 hi (X 0 : MvPolynomial (Fin 4) ℤ) = X 0 ∧
    actAdj 2 hi (X 1 : MvPolynomial (Fin 4) ℤ) = X 1 ∧
    actAdj 2 hi (X 2 : MvPolynomial (Fin 4) ℤ) = X 3 ∧
    actAdj 2 hi (X 3 : MvPolynomial (Fin 4) ℤ) = X 2 :=
  ⟨by rw [act_X, swap_eq 2 hi 0 0 (by decide)], by rw [act_X, swap_eq 2 hi 1 1 (by decide)],
   by rw [act_X, swap_eq 2 hi 2 3 (by decide)], by rw [act_X, swap_eq 2 hi 3 2 (by decide)]⟩

theorem dd40 (f g : MvPolynomial (Fin 4) ℤ)
    (h : ∀ hi : (0 : Fin 4).val + 1 < 4, (X 0 - X 1) * g = f - actAdj 0 hi f) : d4_0 f = g :=
  ddJ (0 : Fin 4) (1 : Fin 4) _ (by decide) f g (h _)

theorem dd41 (f g : MvPolynomial (Fin 4) ℤ)
    (h : ∀ hi : (1 : Fin 4).val + 1 < 4, (X 1 - X 2) * g = f - actAdj 1 hi f) : d4_1 f = g :=
  ddJ (1 : Fin 4) (2 : Fin 4) _ (by decide) f g (h _)

theorem dd42 (f g : MvPolynomial (Fin 4) ℤ)
    (h : ∀ hi : (2 : Fin 4).val + 1 < 4, (X 2 - X 3) * g = f - actAdj 2 hi f) : d4_2 f = g :=
  ddJ (2 : Fin 4) (3 : Fin 4) _ (by decide) f g (h _)

theorem eA1 : d4_0 staircase4 = X 0 ^ 2 * X 1 ^ 2 * X 2 := by
  apply dd40
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_0 hi
  simp only [staircase4, act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem eA2 : d4_1 staircase4 = X 0 ^ 3 * X 1 * X 2 := by
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [staircase4, act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e3241 : S4_3241 = X 0 ^ 2 * X 1 * X 2 := by
  rw [S4_3241, eA1]
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e3412 : S4_3412 = X 0 ^ 2 * X 1 ^ 2 := by
  rw [S4_3412, eA1]
  apply dd42
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_2 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e4213 : S4_4213 = X 0 ^ 3 * X 1 := by
  rw [S4_4213, eA2]
  apply dd42
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_2 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e3214 : S4_3214 = X 0 ^ 2 * X 1 := by
  rw [S4_3214, e3241]
  apply dd42
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_2 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e2341 : S4_2341 = X 0 * X 1 * X 2 := by
  rw [S4_2341, e3241]
  apply dd40
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_0 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem eA3 : d4_0 (d4_1 staircase4) = X 0 ^ 2 * X 1 * X 2 + X 0 * X 1 ^ 2 * X 2 := by
  rw [eA2]
  apply dd40
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_0 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e2413 : S4_2413 = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 := by
  rw [S4_2413, eA3]
  apply dd42
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_2 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e3142 : S4_3142 = X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 := by
  rw [S4_3142, e3412]
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e4123 : S4_4123 = X 0 ^ 3 := by
  rw [S4_4123, e4213]
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e2314 : S4_2314 = X 0 * X 1 := by
  rw [S4_2314, e3214]
  apply dd40
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_0 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e3124 : S4_3124 = X 0 ^ 2 := by
  rw [S4_3124, e3214]
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e1423 : S4_1423 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  rw [S4_1423, e4123]
  apply dd40
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_0 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e2143 : S4_2143 = X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 := by
  rw [S4_2143, e2413]
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e1324 : S4_1324 = X 0 + X 1 := by
  rw [S4_1324, e3124]
  apply dd40
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_0 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

theorem e2134 : S4_2134 = X 0 := by
  rw [S4_2134, e2314]
  apply dd41
  intro hi
  obtain ⟨e0, e1, e2, e3⟩ := c4_1 hi
  simp only [act_mul, act_pow, act_add, e0, e1, e2, e3]
  ring

/-! Explicit Schubert polynomials in `S_3` -/

theorem c3_0 (hi : (0 : Fin 3).val + 1 < 3) :
    actAdj 0 hi (X 0 : MvPolynomial (Fin 3) ℤ) = X 1 ∧
    actAdj 0 hi (X 1 : MvPolynomial (Fin 3) ℤ) = X 0 ∧
    actAdj 0 hi (X 2 : MvPolynomial (Fin 3) ℤ) = X 2 :=
  ⟨by rw [act_X, swap_eq 0 hi 0 1 (by decide)], by rw [act_X, swap_eq 0 hi 1 0 (by decide)],
   by rw [act_X, swap_eq 0 hi 2 2 (by decide)]⟩

theorem c3_1 (hi : (1 : Fin 3).val + 1 < 3) :
    actAdj 1 hi (X 0 : MvPolynomial (Fin 3) ℤ) = X 0 ∧
    actAdj 1 hi (X 1 : MvPolynomial (Fin 3) ℤ) = X 2 ∧
    actAdj 1 hi (X 2 : MvPolynomial (Fin 3) ℤ) = X 1 :=
  ⟨by rw [act_X, swap_eq 1 hi 0 0 (by decide)], by rw [act_X, swap_eq 1 hi 1 2 (by decide)],
   by rw [act_X, swap_eq 1 hi 2 1 (by decide)]⟩

theorem dd30 (f g : MvPolynomial (Fin 3) ℤ)
    (h : ∀ hi : (0 : Fin 3).val + 1 < 3, (X 0 - X 1) * g = f - actAdj 0 hi f) : d3_0 f = g :=
  ddJ (0 : Fin 3) (1 : Fin 3) _ (by decide) f g (h _)

theorem dd31 (f g : MvPolynomial (Fin 3) ℤ)
    (h : ∀ hi : (1 : Fin 3).val + 1 < 3, (X 1 - X 2) * g = f - actAdj 1 hi f) : d3_1 f = g :=
  ddJ (1 : Fin 3) (2 : Fin 3) _ (by decide) f g (h _)

theorem e321 : S3_321 = X 0 ^ 2 * X 1 := rfl

theorem e231 : S3_231 = X 0 * X 1 := by
  rw [S3_231, e321]
  apply dd30
  intro hi
  obtain ⟨e0, e1, e2⟩ := c3_0 hi
  simp only [act_mul, act_pow, e0, e1, e2]
  ring

theorem e312 : S3_312 = X 0 ^ 2 := by
  rw [S3_312, e321]
  apply dd31
  intro hi
  obtain ⟨e0, e1, e2⟩ := c3_1 hi
  simp only [act_mul, act_pow, e0, e1, e2]
  ring

theorem e213 : S3_213 = X 0 := by
  rw [S3_213, e231]
  apply dd31
  intro hi
  obtain ⟨e0, e1, e2⟩ := c3_1 hi
  simp only [act_mul, act_pow, e0, e1, e2]
  ring

theorem e132 : S3_132 = X 0 + X 1 := by
  rw [S3_132, e312]
  apply dd30
  intro hi
  obtain ⟨e0, e1, e2⟩ := c3_0 hi
  simp only [act_mul, act_pow, e0, e1, e2]
  ring

theorem e123 : S3_123 = 1 := by
  rw [S3_123, e213]
  apply dd30
  intro hi
  obtain ⟨e0, e1, e2⟩ := c3_0 hi
  simp only [e0, e1, e2]
  ring

theorem lin_indep (c₁ c₂ c₃ c₄ c₅ c₆ : ℤ)
    (h : C c₁ * S3_123 + C c₂ * S3_213 + C c₃ * S3_132 + C c₄ * S3_231 +
      C c₅ * S3_312 + C c₆ * S3_321 = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 := by
  rw [e123, e213, e132, e231, e312, e321] at h
  have h1 := congrArg (MvPolynomial.eval ![(0 : ℤ), 0, 0]) h
  have h2 := congrArg (MvPolynomial.eval ![(0 : ℤ), 1, 0]) h
  have h3 := congrArg (MvPolynomial.eval ![(1 : ℤ), 0, 0]) h
  have h4 := congrArg (MvPolynomial.eval ![(-1 : ℤ), 0, 0]) h
  have h5 := congrArg (MvPolynomial.eval ![(1 : ℤ), 1, 0]) h
  have h6 := congrArg (MvPolynomial.eval ![(-1 : ℤ), 1, 0]) h
  norm_num at h1 h2 h3 h4 h5 h6
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_158286.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n i hi f
    exact Sol.dd_fund i hi f
  · intro n i hi f
    exact Sol.dd_ker i hi f
  · intro n i hi f
    exact Sol.dd_nil i hi f
  · intro n i hi f g
    exact Sol.dd_leib i hi f g
  · intro n i hi f g h
    exact Sol.dd_pull i hi f g h
  · intro n i j hi hj hij f
    exact Sol.dd_far i ⟨i.val + 1, hi⟩ j ⟨j.val + 1, hj⟩ hi hj rfl rfl hij f
  · intro n i hi1 hi2 f
    exact Sol.dd_braid i ⟨i.val + 1, hi1⟩ ⟨i.val + 2, hi2⟩ hi1 hi2 rfl rfl f
  · rw [Sol.e2134, Sol.e1324, Sol.e2314, Sol.e3124]
    ring
  · rw [Sol.e1324, Sol.e1423, Sol.e2314]
    ring
  · rw [Sol.e1324, Sol.e2143, Sol.e2341, Sol.e2413, Sol.e3142, Sol.e4123]
    ring
  · rw [Sol.e2143, Sol.e2314, Sol.e3241, Sol.e3412, Sol.e4213]
    ring
  · exact Sol.lin_indep
