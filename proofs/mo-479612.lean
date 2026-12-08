import OMAStatements.S_mo_479612

namespace O2TensorProof

open OMA.S_mo_479612

private theorem rep_ext {x y : RepO2} (hp : x.m0p = y.m0p)
    (hm : x.m0m = y.m0m) (hs : x.mspin = y.mspin) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

private theorem add_fields (x y : RepO2) :
    x + y = ⟨x.m0p + y.m0p, x.m0m + y.m0m, x.mspin + y.mspin⟩ := rfl

private theorem zsmul_fields (r : ℤ) (x : RepO2) :
    r • x = ⟨r * x.m0p, r * x.m0m, r • x.mspin⟩ := rfl

private theorem rep_induction (P : RepO2 → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (r : ℤ) x, P x → P (r • x))
    (hp : P rep0p) (hm : P rep0m) (hb : ∀ k, P (repSpin k)) (x : RepO2) : P x := by
  have hf : ∀ f : ℕ →₀ ℤ, P ⟨0, 0, f⟩ := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => exact hz
    | add f g ihf ihg =>
      have h : (⟨0, 0, f⟩ : RepO2) + ⟨0, 0, g⟩ = ⟨0, 0, f + g⟩ := by
        simp only [add_fields, add_zero]
      rw [← h]
      exact ha _ _ ihf ihg
    | single k c =>
      have h : c • repSpin k = ⟨0, 0, Finsupp.single k c⟩ := by
        simp only [zsmul_fields, repSpin, mul_zero, Finsupp.smul_single_one]
      rw [← h]
      exact hs c _ (hb k)
  cases x with
  | mk p q f =>
    have h : p • rep0p + q • rep0m + (⟨0, 0, f⟩ : RepO2) = ⟨p, q, f⟩ := by
      simp only [add_fields, zsmul_fields, rep0p, rep0m, mul_one, mul_zero,
        smul_zero, zero_add, add_zero]
    rw [← h]
    exact ha _ _ (ha _ _ (hs p _ hp) (hs q _ hm)) (hf f)

private abbrev Laurent := AddMonoidAlgebra ℤ ℤ

private noncomputable def weightPair (k : ℕ) (c : ℤ) : Laurent :=
  AddMonoidAlgebra.single ((k + 1 : ℕ) : ℤ) c +
    AddMonoidAlgebra.single (-((k + 1 : ℕ) : ℤ)) c

private theorem weightPair_zero (k : ℕ) : weightPair k 0 = 0 := by
  simp only [weightPair, AddMonoidAlgebra.single_zero, add_zero]

private noncomputable def spinCharacter (f : ℕ →₀ ℤ) : Laurent :=
  f.sum weightPair

private theorem spinCharacter_add (f g : ℕ →₀ ℤ) :
    spinCharacter (f + g) = spinCharacter f + spinCharacter g := by
  unfold spinCharacter
  refine Finsupp.sum_add_index' (h := weightPair) weightPair_zero ?_
  intro k a b
  simp only [weightPair, AddMonoidAlgebra.single_add]
  abel

private theorem spinCharacter_single (k : ℕ) (c : ℤ) :
    spinCharacter (Finsupp.single k c) = weightPair k c :=
  Finsupp.sum_single_index (h := weightPair) (weightPair_zero k)

private noncomputable def rotation (x : RepO2) : Laurent :=
  (charMap x).1

private theorem rotation_def (x : RepO2) :
    rotation x = AddMonoidAlgebra.single 0 (x.m0p + x.m0m) + spinCharacter x.mspin := rfl

private theorem rotation_zero : rotation 0 = 0 := by
  change AddMonoidAlgebra.single (0 : ℤ) (0 + 0 : ℤ) + spinCharacter 0 = 0
  simp only [add_zero, AddMonoidAlgebra.single_zero, spinCharacter, Finsupp.sum_zero_index]

private theorem rotation_add (x y : RepO2) : rotation (x + y) = rotation x + rotation y := by
  simp only [rotation_def, add_fields, spinCharacter_add]
  have h : x.m0p + y.m0p + (x.m0m + y.m0m) = (x.m0p + x.m0m) + (y.m0p + y.m0m) := by
    ring
  rw [h, AddMonoidAlgebra.single_add]
  abel

private noncomputable def rotationAdd : RepO2 →+ Laurent where
  toFun := rotation
  map_zero' := rotation_zero
  map_add' := rotation_add

private theorem rotation_zsmul (r : ℤ) (x : RepO2) :
    rotation (r • x) = r • rotation x :=
  rotationAdd.map_zsmul r x

private theorem rotation_triv :
    rotation rep0p = AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ) := by
  simp only [rotation_def, rep0p, spinCharacter, Finsupp.sum_zero_index, add_zero]

private theorem rotation_det :
    rotation rep0m = AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ) := by
  simp only [rotation_def, rep0m, spinCharacter, Finsupp.sum_zero_index, add_zero, zero_add]

private theorem rotation_one : rotation (1 : RepO2) = 1 := by
  change rotation rep0p = 1
  rw [rotation_triv, AddMonoidAlgebra.one_def]

private theorem rotation_spin (k : ℕ) : rotation (repSpin k) = weightPair k 1 := by
  simp only [rotation_def, repSpin, add_zero, AddMonoidAlgebra.single_zero,
    spinCharacter_single, zero_add]

private theorem rotation_det_mul (x : RepO2) : rotation (rep0m * x) = rotation x := by
  have h : rep0m * x = ⟨x.m0m, x.m0p, x.mspin⟩ := by
    change repMul rep0m x = _
    apply rep_ext <;>
      simp only [repMul, rep0m, zero_mul, one_mul, zero_add, add_zero, one_smul, smul_zero,
        Finsupp.sum_zero_index]
  rw [h]
  simp only [rotation_def, add_comm x.m0m x.m0p]

private noncomputable def spinProduct (j k : ℕ) (c : ℤ) : ℕ →₀ ℤ :=
  Finsupp.single (j + k + 1) c +
    if j = k then 0
    else if j < k then Finsupp.single (k - j - 1) c
    else Finsupp.single (j - k - 1) c

private theorem spinProduct_zero (j k : ℕ) : spinProduct j k 0 = 0 := by
  simp only [spinProduct, Finsupp.single_zero, ite_self, add_zero]

private theorem spin_mul_fields (j k : ℕ) :
    repSpin j * repSpin k =
      ⟨if j = k then 1 else 0, if j = k then 1 else 0, spinProduct j k 1⟩ := by
  have hd : (Finsupp.single j (1 : ℤ)).sum
      (fun i c => c * Finsupp.single k (1 : ℤ) i) = if j = k then 1 else 0 := by
    rw [Finsupp.sum_single_index
      (h := fun i c => c * Finsupp.single k (1 : ℤ) i) (zero_mul _), one_mul]
    by_cases h : j = k
    · subst k
      rw [Finsupp.single_eq_same, if_pos rfl]
    · rw [Finsupp.single_eq_of_ne h, if_neg h]
  have hi (i : ℕ) (a : ℤ) :
      (Finsupp.single k (1 : ℤ)).sum (fun t b => spinProduct i t (a * b)) =
        spinProduct i k a := by
    rw [Finsupp.sum_single_index (h := fun t b => spinProduct i t (a * b))
      (by rw [mul_zero, spinProduct_zero]), mul_one]
  have hc : (Finsupp.single j (1 : ℤ)).sum (fun i a =>
      (Finsupp.single k (1 : ℤ)).sum (fun t b => spinProduct i t (a * b))) =
        spinProduct j k 1 := by
    simp only [hi]
    exact Finsupp.sum_single_index (h := fun i a => spinProduct i k a) (spinProduct_zero j k)
  change repMul (repSpin j) (repSpin k) = _
  apply rep_ext
  · simp only [repMul, repSpin, mul_zero, zero_add, hd]
  · simp only [repMul, repSpin, mul_zero, zero_add, hd]
  · change (0 + 0 : ℤ) • Finsupp.single k (1 : ℤ) +
        (0 + 0 : ℤ) • Finsupp.single j (1 : ℤ) +
        (Finsupp.single j (1 : ℤ)).sum (fun i a =>
          (Finsupp.single k (1 : ℤ)).sum (fun t b => spinProduct i t (a * b))) = _
    simpa only [add_zero, zero_smul, zero_add] using hc

private theorem rotation_spin_mul (j k : ℕ) :
    rotation (repSpin j * repSpin k) = rotation (repSpin j) * rotation (repSpin k) := by
  rw [spin_mul_fields, rotation_spin, rotation_spin, rotation_def]
  simp only [weightPair, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, mul_one]
  have hp : ((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = ((j + k + 1 + 1 : ℕ) : ℤ) := by
    omega
  have hm : -((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) = -((j + k + 1 + 1 : ℕ) : ℤ) := by
    omega
  rw [hp, hm]
  by_cases he : j = k
  · subst k
    have hs : spinProduct j j 1 = Finsupp.single (j + j + 1) 1 := by
      rw [spinProduct, if_pos (rfl : j = j), add_zero]
    rw [hs, spinCharacter_single]
    simp only [if_pos (rfl : j = j), if_true, weightPair,
      add_neg_cancel, neg_add_cancel, AddMonoidAlgebra.single_add]
    abel
  · by_cases hlt : j < k
    · have h₁ : ((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) = -((k - j - 1 + 1 : ℕ) : ℤ) := by
        omega
      have h₂ : -((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k - j - 1 + 1 : ℕ) : ℤ) := by
        omega
      rw [h₁, h₂]
      simp only [spinProduct, if_neg he, if_pos hlt, add_zero, AddMonoidAlgebra.single_zero,
        zero_add, spinCharacter_add, spinCharacter_single, weightPair]
      abel
    · have h₁ : ((j + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) = ((j - k - 1 + 1 : ℕ) : ℤ) := by
        omega
      have h₂ : -((j + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = -((j - k - 1 + 1 : ℕ) : ℤ) := by
        omega
      rw [h₁, h₂]
      simp only [spinProduct, if_neg he, if_neg hlt, add_zero, AddMonoidAlgebra.single_zero,
        zero_add, spinCharacter_add, spinCharacter_single, weightPair]
      abel

private theorem rotation_mul_of_spins (x : RepO2)
    (hspin : ∀ k, rotation (x * repSpin k) = rotation x * rotation (repSpin k))
    (y : RepO2) : rotation (x * y) = rotation x * rotation y := by
  refine rep_induction (fun y => rotation (x * y) = rotation x * rotation y)
    ?_ ?_ ?_ ?_ ?_ hspin y
  · simp only [mul_zero, rotation_zero]
  · intro a b ha hb
    simp only [mul_add, rotation_add, ha, hb]
  · intro r a ha
    simp only [mul_smul_comm, rotation_zsmul, ha]
  · change rotation (x * 1) = rotation x * rotation 1
    simp only [mul_one, rotation_one]
  · have h : rotation rep0m = 1 :=
      rotation_det.trans AddMonoidAlgebra.one_def.symm
    rw [mul_comm x rep0m, rotation_det_mul, h, mul_one]

private theorem rotation_mul (x y : RepO2) : rotation (x * y) = rotation x * rotation y := by
  refine rotation_mul_of_spins x (fun k => ?_) y
  rw [mul_comm x (repSpin k), rotation_mul_of_spins (repSpin k) (rotation_spin_mul k) x,
    mul_comm (rotation (repSpin k)) (rotation x)]

private noncomputable def reflection (x : RepO2) : ℤ := (charMap x).2

private theorem reflection_add (x y : RepO2) :
    reflection (x + y) = reflection x + reflection y := by
  change (x.m0p + y.m0p) - (x.m0m + y.m0m) = (x.m0p - x.m0m) + (y.m0p - y.m0m)
  ring

private theorem reflection_mul (x y : RepO2) :
    reflection (x * y) = reflection x * reflection y := by
  change (repMul x y).m0p - (repMul x y).m0m = (x.m0p - x.m0m) * (y.m0p - y.m0m)
  simp only [repMul]
  ring

private theorem res_succ (l : ℕ) (b : Bool) :
    resO3ToO2 (l + 1) b = resO3ToO2 l b + repSpin l := by
  simp only [resO3ToO2, Finset.sum_range_succ, add_assoc]

private theorem rotation_res (l : ℕ) (b : Bool) :
    rotation (resO3ToO2 l b) =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), AddMonoidAlgebra.single k (1 : ℤ) := by
  induction l with
  | zero =>
    cases b <;>
      simp only [resO3ToO2, Finset.sum_range_zero, add_zero, Nat.cast_zero, neg_zero,
        Finset.Icc_self, Finset.sum_singleton, Bool.false_eq_true, if_false, if_pos rfl, if_true,
        rotation_triv, rotation_det]
  | succ l ih =>
    let a : ℤ := (l : ℤ)
    let v : ℤ := ((l + 1 : ℕ) : ℤ)
    have hv : v = a + 1 := by simp only [v, a, Nat.cast_add, Nat.cast_one]
    have hi : Finset.Icc (-v) v = insert v (insert (-v) (Finset.Icc (-a) a)) := by
      apply Finset.ext
      intro k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      rw [hv]
      change -((l : ℤ) + 1) ≤ k ∧ k ≤ (l : ℤ) + 1 ↔
        k = (l : ℤ) + 1 ∨ k = -((l : ℤ) + 1) ∨ -(l : ℤ) ≤ k ∧ k ≤ (l : ℤ)
      omega
    have hn : -v ∉ Finset.Icc (-a) a := by
      simp only [Finset.mem_Icc, hv, a]
      omega
    have hp : v ∉ insert (-v) (Finset.Icc (-a) a) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, hv, a]
      omega
    change rotation (resO3ToO2 (l + 1) b) =
      ∑ k ∈ Finset.Icc (-v) v, AddMonoidAlgebra.single k (1 : ℤ)
    rw [res_succ, rotation_add, ih, rotation_spin, hi, Finset.sum_insert hp, Finset.sum_insert hn]
    change (∑ k ∈ Finset.Icc (-a) a, AddMonoidAlgebra.single k (1 : ℤ)) +
        (AddMonoidAlgebra.single v 1 + AddMonoidAlgebra.single (-v) 1) =
      AddMonoidAlgebra.single v 1 + (AddMonoidAlgebra.single (-v) 1 +
        ∑ k ∈ Finset.Icc (-a) a, AddMonoidAlgebra.single k (1 : ℤ))
    abel

private def paritySign (b : Bool) : ℤ := if b then 1 else -1

private theorem reflection_res (l : ℕ) (b : Bool) :
    reflection (resO3ToO2 l b) = paritySign b := by
  induction l with
  | zero =>
    cases b <;>
      simp only [resO3ToO2, Finset.sum_range_zero, add_zero,
        Bool.false_eq_true, if_false, if_pos rfl, paritySign] <;>
      rfl
  | succ l ih =>
    have h : reflection (repSpin l) = 0 := rfl
    rw [res_succ, reflection_add, ih, h, add_zero]

private theorem coeff_sum {α : Type*} (s : Finset α) (f : α → Laurent) (m : ℤ) :
    (∑ k ∈ s, f k).coeff m = ∑ k ∈ s, (f k).coeff m := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

private theorem rotation_coeff (x : RepO2) (m : ℤ) :
    (rotation x).coeff m = Finsupp.single 0 (x.m0p + x.m0m) m +
      x.mspin.sum (fun k c => (weightPair k c).coeff m) := by
  simp only [rotation_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, spinCharacter, AddMonoidAlgebra.coeff_finsuppSum,
    Finsupp.sum_apply]

private theorem rotation_coeff_zero (x : RepO2) :
    (rotation x).coeff 0 = x.m0p + x.m0m := by
  rw [rotation_coeff, Finsupp.single_eq_same]
  have hz : x.mspin.sum (fun k c => (weightPair k c).coeff 0) = 0 := by
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro k _
    simp only [weightPair, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (show (0 : ℤ) ≠ ((k + 1 : ℕ) : ℤ) by omega),
      Finsupp.single_eq_of_ne (show (0 : ℤ) ≠ -((k + 1 : ℕ) : ℤ) by omega), zero_add]
  rw [hz, add_zero]

private theorem rotation_coeff_pos (x : RepO2) (n : ℕ) :
    (rotation x).coeff ((n + 1 : ℕ) : ℤ) = x.mspin n := by
  have hterm (k : ℕ) (c : ℤ) : (weightPair k c).coeff ((n + 1 : ℕ) : ℤ) =
      if k = n then c else 0 := by
    simp only [weightPair, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (show ((n + 1 : ℕ) : ℤ) ≠ -((k + 1 : ℕ) : ℤ) by omega), add_zero]
    by_cases h : k = n
    · subst k
      rw [Finsupp.single_eq_same, if_pos rfl]
    · rw [Finsupp.single_eq_of_ne (show ((n + 1 : ℕ) : ℤ) ≠ ((k + 1 : ℕ) : ℤ) by omega),
        if_neg h]
  rw [rotation_coeff,
    Finsupp.single_eq_of_ne (show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega), zero_add]
  simp_rw [hterm]
  rw [Finsupp.sum, Finset.sum_ite_eq']
  by_cases h : n ∈ x.mspin.support
  · rw [if_pos h]
  · rw [if_neg h, Finsupp.notMem_support_iff.mp h]

private noncomputable def tensor (xs : List (ℕ × Bool)) : RepO2 :=
  (xs.map fun p => resO3ToO2 p.1 p.2).prod

private noncomputable def signProduct (xs : List (ℕ × Bool)) : ℤ :=
  (xs.map fun p => paritySign p.2).prod

private theorem tensor_reflection (xs : List (ℕ × Bool)) :
    reflection (tensor xs) = signProduct xs := by
  induction xs with
  | nil =>
    change (1 : ℤ) - 0 = 1
    exact sub_zero _
  | cons p xs ih =>
    change reflection (resO3ToO2 p.1 p.2 * tensor xs) = paritySign p.2 * signProduct xs
    rw [reflection_mul, reflection_res, ih]

private theorem sign_cases (xs : List (ℕ × Bool)) :
    signProduct xs = 1 ∨ signProduct xs = -1 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons p xs ih =>
    change paritySign p.2 * signProduct xs = 1 ∨ paritySign p.2 * signProduct xs = -1
    rcases ih with h | h <;> rw [h] <;> cases p.2 <;> decide

private theorem tensor_coeff (xs : List (ℕ × Bool)) (m : ℤ) :
    (rotation (tensor xs)).coeff m = (weightCount (xs.map Prod.fst) m : ℤ) := by
  induction xs generalizing m with
  | nil =>
    change (rotation (1 : RepO2)).coeff m = (weightCount [] m : ℤ)
    rw [rotation_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    by_cases h : m = 0
    · subst m
      simp only [Finsupp.single_eq_same, weightCount, if_pos rfl, if_true, Nat.cast_one]
    · simp only [Finsupp.single_eq_of_ne h, weightCount, if_neg h, Nat.cast_zero]
  | cons p xs ih =>
    change (rotation (resO3ToO2 p.1 p.2 * tensor xs)).coeff m =
      (weightCount (p.1 :: xs.map Prod.fst) m : ℤ)
    rw [rotation_mul, rotation_res, Finset.sum_mul, coeff_sum, weightCount, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, show -k + m = m - k by omega, ih]

private theorem weight_above (ls : List ℕ) (m : ℤ) (h : (ls.sum : ℤ) < m) :
    weightCount ls m = 0 := by
  induction ls generalizing m with
  | nil =>
    have hm : m ≠ 0 := by
      simpa only [List.sum_nil, Nat.cast_zero] using ne_of_gt h
    simp only [weightCount, if_neg hm]
  | cons l ls ih =>
    rw [weightCount]
    apply Finset.sum_eq_zero
    intro k hk
    apply ih
    have hk' := (Finset.mem_Icc.mp hk).2
    simp only [List.sum_cons, Nat.cast_add] at h
    omega

private noncomputable def spinWeight (ls : List ℕ) (k : ℕ) : ℤ :=
  (weightCount ls ((k + 1 : ℕ) : ℤ) : ℤ)

private theorem range_spin_apply (ls : List ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range ls.sum, Finsupp.single k (spinWeight ls k)) n = spinWeight ls n := by
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases h : n ∈ Finset.range ls.sum
  · rw [if_pos h]
  · have hge : ls.sum ≤ n := Nat.le_of_not_gt (fun hh => h (Finset.mem_range.mpr hh))
    have hzero : weightCount ls ((n + 1 : ℕ) : ℤ) = 0 := weight_above ls _ (by omega)
    rw [if_neg h, spinWeight, hzero, Nat.cast_zero]

private theorem general_formula (xs : List (ℕ × Bool)) :
    Odd (weightCount (xs.map Prod.fst) 0) ∧
      tensor xs = explicitDecomp xs ∧
      2 * (tensor xs).m0p = (weightCount (xs.map Prod.fst) 0 : ℤ) + signProduct xs := by
  let x := tensor xs
  let ls := xs.map Prod.fst
  let s := signProduct xs
  change Odd (weightCount ls 0) ∧ x = explicitDecomp xs ∧
    2 * x.m0p = (weightCount ls 0 : ℤ) + s
  have hc : x.m0p + x.m0m = (weightCount ls 0 : ℤ) :=
    (rotation_coeff_zero x).symm.trans (tensor_coeff xs 0)
  have hd : x.m0p - x.m0m = s := tensor_reflection xs
  have hp : 2 * x.m0p = (weightCount ls 0 : ℤ) + s := by omega
  have hm : 2 * x.m0m = (weightCount ls 0 : ℤ) - s := by omega
  refine ⟨?_, ?_, hp⟩
  · rw [Nat.odd_iff]
    rcases sign_cases xs with h | h
    · change s = 1 at h
      omega
    · change s = -1 at h
      omega
  · apply rep_ext
    · change x.m0p = ((weightCount ls 0 : ℤ) + s) / 2
      omega
    · change x.m0m = ((weightCount ls 0 : ℤ) - s) / 2
      omega
    · apply Finsupp.ext
      intro n
      change x.mspin n = (∑ k ∈ Finset.range ls.sum, Finsupp.single k (spinWeight ls k)) n
      rw [range_spin_apply, ← rotation_coeff_pos x n]
      exact tensor_coeff xs ((n + 1 : ℕ) : ℤ)

private theorem power_fields (l n : ℕ) (b : Bool) :
    resO3ToO2 l b ^ n =
      ⟨((weightCount (List.replicate n l) 0 : ℤ) + paritySign b ^ n) / 2,
       ((weightCount (List.replicate n l) 0 : ℤ) - paritySign b ^ n) / 2,
       ∑ k ∈ Finset.range (List.replicate n l).sum, Finsupp.single k
         (spinWeight (List.replicate n l) k)⟩ := by
  have h := (general_formula (List.replicate n (l, b))).2.1
  simpa only [tensor, explicitDecomp, paritySign, List.map_replicate, List.prod_replicate,
    spinWeight] using h

private theorem ofNat_mul_fields (n : ℕ) [Nat.AtLeastTwo n] (x : RepO2) :
    (ofNat(n) : RepO2) * x =
      ⟨(n : ℤ) * x.m0p, (n : ℤ) * x.m0m, (n : ℤ) • x.mspin⟩ := by
  change (n : RepO2) * x = _
  exact (nsmul_eq_mul n x).symm

private theorem spins_one_three :
    (∑ k ∈ Finset.range 3, Finsupp.single k (spinWeight [1, 1, 1] k)) =
      Finsupp.single 0 6 + Finsupp.single 1 3 + Finsupp.single 2 1 := by
  rw [Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1,
    Finset.sum_range_succ _ 0,
    Finset.sum_range_zero, zero_add,
    show spinWeight [1, 1, 1] 0 = 6 by decide,
    show spinWeight [1, 1, 1] 1 = 3 by decide,
    show spinWeight [1, 1, 1] 2 = 1 by decide]

private theorem power_one_three (b : Bool) :
    (resO3ToO2 1 b) ^ 3 =
      ⟨if b then 4 else 3, if b then 3 else 4,
       Finsupp.single 0 6 + Finsupp.single 1 3 + Finsupp.single 2 1⟩ := by
  rw [power_fields]
  exact rep_ext (by cases b <;> decide) (by cases b <;> decide) spins_one_three

private theorem spins_one_four :
    (∑ k ∈ Finset.range 4, Finsupp.single k (spinWeight [1, 1, 1, 1] k)) =
      Finsupp.single 0 16 + Finsupp.single 1 10 + Finsupp.single 2 4 +
        Finsupp.single 3 1 := by
  rw [Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1,
    Finset.sum_range_succ _ 0,
    Finset.sum_range_zero, zero_add,
    show spinWeight [1, 1, 1, 1] 0 = 16 by decide,
    show spinWeight [1, 1, 1, 1] 1 = 10 by decide,
    show spinWeight [1, 1, 1, 1] 2 = 4 by decide,
    show spinWeight [1, 1, 1, 1] 3 = 1 by decide]

private theorem power_one_four (b : Bool) :
    (resO3ToO2 1 b) ^ 4 =
      ⟨10, 9,
       Finsupp.single 0 16 + Finsupp.single 1 10 + Finsupp.single 2 4 +
         Finsupp.single 3 1⟩ := by
  rw [power_fields]
  exact rep_ext (by cases b <;> decide) (by cases b <;> decide) spins_one_four

private theorem spins_two_three :
    (∑ k ∈ Finset.range 6, Finsupp.single k (spinWeight [2, 2, 2] k)) =
      Finsupp.single 0 18 + Finsupp.single 1 15 + Finsupp.single 2 10 +
        Finsupp.single 3 6 + Finsupp.single 4 3 + Finsupp.single 5 1 := by
  rw [Finset.sum_range_succ _ 5,
    Finset.sum_range_succ _ 4,
    Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1,
    Finset.sum_range_succ _ 0,
    Finset.sum_range_zero, zero_add,
    show spinWeight [2, 2, 2] 0 = 18 by decide,
    show spinWeight [2, 2, 2] 1 = 15 by decide,
    show spinWeight [2, 2, 2] 2 = 10 by decide,
    show spinWeight [2, 2, 2] 3 = 6 by decide,
    show spinWeight [2, 2, 2] 4 = 3 by decide,
    show spinWeight [2, 2, 2] 5 = 1 by decide]

private theorem power_two_three (b : Bool) :
    (resO3ToO2 2 b) ^ 3 =
      ⟨if b then 10 else 9, if b then 9 else 10,
       Finsupp.single 0 18 + Finsupp.single 1 15 + Finsupp.single 2 10 +
         Finsupp.single 3 6 + Finsupp.single 4 3 + Finsupp.single 5 1⟩ := by
  rw [power_fields]
  exact rep_ext (by cases b <;> decide) (by cases b <;> decide) spins_two_three

private theorem spins_two_four :
    (∑ k ∈ Finset.range 8, Finsupp.single k (spinWeight [2, 2, 2, 2] k)) =
      Finsupp.single 0 80 + Finsupp.single 1 68 + Finsupp.single 2 52 +
        Finsupp.single 3 35 + Finsupp.single 4 20 + Finsupp.single 5 10 +
        Finsupp.single 6 4 + Finsupp.single 7 1 := by
  rw [Finset.sum_range_succ _ 7,
    Finset.sum_range_succ _ 6,
    Finset.sum_range_succ _ 5,
    Finset.sum_range_succ _ 4,
    Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1,
    Finset.sum_range_succ _ 0,
    Finset.sum_range_zero, zero_add,
    show spinWeight [2, 2, 2, 2] 0 = 80 by decide,
    show spinWeight [2, 2, 2, 2] 1 = 68 by decide,
    show spinWeight [2, 2, 2, 2] 2 = 52 by decide,
    show spinWeight [2, 2, 2, 2] 3 = 35 by decide,
    show spinWeight [2, 2, 2, 2] 4 = 20 by decide,
    show spinWeight [2, 2, 2, 2] 5 = 10 by decide,
    show spinWeight [2, 2, 2, 2] 6 = 4 by decide,
    show spinWeight [2, 2, 2, 2] 7 = 1 by decide]

private theorem power_two_four (b : Bool) :
    (resO3ToO2 2 b) ^ 4 =
      ⟨43, 42,
       Finsupp.single 0 80 + Finsupp.single 1 68 + Finsupp.single 2 52 +
         Finsupp.single 3 35 + Finsupp.single 4 20 + Finsupp.single 5 10 +
         Finsupp.single 6 4 + Finsupp.single 7 1⟩ := by
  rw [power_fields]
  exact rep_ext (by cases b <;> decide) (by cases b <;> decide) spins_two_four

theorem main_proof :
    (∀ ρs : List (ℕ × Bool),
      let ls := ρs.map Prod.fst
      let sgn : ℤ := (ρs.map fun p => if p.2 then (1 : ℤ) else -1).prod
      Odd (weightCount ls 0) ∧
      (ρs.map fun p => resO3ToO2 p.1 p.2).prod = explicitDecomp ρs ∧
      2 * ((ρs.map fun p => resO3ToO2 p.1 p.2).prod).m0p = (weightCount ls 0 : ℤ) + sgn) ∧
    ((resO3ToO2 1 true) ^ 3 =
      4 * rep0p + 3 * rep0m + 6 * repSpin 0 + 3 * repSpin 1 + 1 * repSpin 2 ∧
      ((resO3ToO2 1 true) ^ 3).m0p = 4) ∧
    ((resO3ToO2 1 false) ^ 3 =
      3 * rep0p + 4 * rep0m + 6 * repSpin 0 + 3 * repSpin 1 + 1 * repSpin 2 ∧
      ((resO3ToO2 1 false) ^ 3).m0p = 3) ∧
    ((resO3ToO2 1 true) ^ 4 =
      10 * rep0p + 9 * rep0m + 16 * repSpin 0 + 10 * repSpin 1 + 4 * repSpin 2 + 1 * repSpin 3 ∧
      ((resO3ToO2 1 true) ^ 4).m0p = 10) ∧
    ((resO3ToO2 1 false) ^ 4 =
      10 * rep0p + 9 * rep0m + 16 * repSpin 0 + 10 * repSpin 1 + 4 * repSpin 2 + 1 * repSpin 3 ∧
      ((resO3ToO2 1 false) ^ 4).m0p = 10) ∧
    ((resO3ToO2 2 true) ^ 3 =
      10 * rep0p + 9 * rep0m + 18 * repSpin 0 + 15 * repSpin 1 + 10 * repSpin 2 +
        6 * repSpin 3 + 3 * repSpin 4 + 1 * repSpin 5 ∧
      ((resO3ToO2 2 true) ^ 3).m0p = 10) ∧
    ((resO3ToO2 2 false) ^ 3 =
      9 * rep0p + 10 * rep0m + 18 * repSpin 0 + 15 * repSpin 1 + 10 * repSpin 2 +
        6 * repSpin 3 + 3 * repSpin 4 + 1 * repSpin 5 ∧
      ((resO3ToO2 2 false) ^ 3).m0p = 9) ∧
    ((resO3ToO2 2 true) ^ 4 =
      43 * rep0p + 42 * rep0m + 80 * repSpin 0 + 68 * repSpin 1 + 52 * repSpin 2 +
        35 * repSpin 3 + 20 * repSpin 4 + 10 * repSpin 5 + 4 * repSpin 6 + 1 * repSpin 7 ∧
      ((resO3ToO2 2 true) ^ 4).m0p = 43) ∧
    ((resO3ToO2 2 false) ^ 4 =
      43 * rep0p + 42 * rep0m + 80 * repSpin 0 + 68 * repSpin 1 + 52 * repSpin 2 +
        35 * repSpin 3 + 20 * repSpin 4 + 10 * repSpin 5 + 4 * repSpin 6 + 1 * repSpin 7 ∧
      ((resO3ToO2 2 false) ^ 4).m0p = 43) := by
  refine ⟨general_formula, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | rw [power_one_three true]
    | rw [power_one_three false]
    | rw [power_one_four true]
    | rw [power_one_four false]
    | rw [power_two_three true]
    | rw [power_two_three false]
    | rw [power_two_four true]
    | rw [power_two_four false]
    constructor <;>
      simp only [ofNat_mul_fields, add_fields, one_mul, rep0p, rep0m, repSpin,
        mul_zero, mul_one, zero_add, add_zero, smul_zero, Finsupp.smul_single_one,
        Nat.cast_ofNat, Bool.false_eq_true, if_false, if_pos rfl, if_true]

end O2TensorProof

theorem OMA.solution : type_of% @OMA.S_mo_479612.main := O2TensorProof.main_proof

