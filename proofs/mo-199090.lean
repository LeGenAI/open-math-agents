import OMAStatements.S_mo_199090

namespace MultipartitionBoundProof

open OMA.S_mo_199090

private abbrev Tuples (k n : ℕ) :=
  {f : Fin k → Σ a : ℕ, Nat.Partition a // ∑ i, (f i).1 = n}

private theorem size_le {k n : ℕ} (f : Tuples k n) (i : Fin k) : (f.val i).1 ≤ n := by
  calc
    (f.val i).1 ≤ ∑ j : Fin k, (f.val j).1 :=
      Finset.single_le_sum (f := fun j : Fin k => (f.val j).1)
        (fun j _ => Nat.zero_le (f.val j).1) (Finset.mem_univ i)
    _ = n := f.property

private theorem count_le_size {a : ℕ} (p : Nat.Partition a) (m : ℕ) :
    p.parts.count m ≤ a := by
  have hcard : p.parts.card ≤ a := by
    simpa only [Nat.nsmul_eq_mul, mul_one, p.parts_sum] using
      (Multiset.card_nsmul_le_sum (a := (1 : ℕ)) (s := p.parts)
        (fun _ hi => p.parts_pos hi))
  exact (Multiset.count_le_card m p.parts).trans hcard

private def multiplicities {k n : ℕ} (f : Tuples k n) (p : Fin k × Fin n) : Fin (n + 1) :=
  ⟨(f.val p.1).2.parts.count (p.2.val + 1),
    Nat.lt_succ_of_le ((count_le_size (f.val p.1).2 _).trans (size_le f p.1))⟩

private theorem sigma_eq_of_parts_eq {x y : Σ a : ℕ, Nat.Partition a}
    (h : x.2.parts = y.2.parts) : x = y := by
  rcases x with ⟨a, p⟩
  rcases y with ⟨b, q⟩
  change p.parts = q.parts at h
  have hab : a = b := p.parts_sum.symm.trans ((congrArg Multiset.sum h).trans q.parts_sum)
  subst b
  exact congrArg (fun r : Nat.Partition a => (⟨a, r⟩ : Σ a : ℕ, Nat.Partition a))
    (Nat.Partition.ext h)

private theorem multiplicities_injective (k n : ℕ) :
    Function.Injective (multiplicities (k := k) (n := n)) := by
  intro f g h
  apply Subtype.ext
  funext i
  apply sigma_eq_of_parts_eq
  apply Multiset.ext.mpr
  intro m
  by_cases hm : 0 < m ∧ m ≤ n
  · have hm0 := hm.1
    have hmn := hm.2
    let j : Fin n := ⟨m - 1, by omega⟩
    have hj : j.val + 1 = m := by
      change m - 1 + 1 = m
      omega
    have hval := congrArg (fun v : Fin k × Fin n → Fin (n + 1) => (v (i, j)).val) h
    change (f.val i).2.parts.count (j.val + 1) =
      (g.val i).2.parts.count (j.val + 1) at hval
    simpa only [hj] using hval
  · have hnone (u : Tuples k n) : m ∉ (u.val i).2.parts := by
      intro hmem
      exact hm ⟨(u.val i).2.parts_pos hmem, (Nat.Partition.le_of_mem_parts hmem).trans (size_le u i)⟩
    rw [Multiset.count_eq_zero_of_notMem (hnone f), Multiset.count_eq_zero_of_notMem (hnone g)]

private theorem sum_partition_counts {a n : ℕ} (p : Nat.Partition a) (ha : a ≤ n) :
    (∑ m : Fin n, p.parts.count (m.val + 1) * (m.val + 1)) = a := by
  let e : Fin n → ℕ := fun m => m.val + 1
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    change i.val + 1 = j.val + 1 at hij
    omega
  have hsub : p.parts.toFinset ⊆ (Finset.univ : Finset (Fin n)).image e := by
    intro m hm
    have hm' := Multiset.mem_toFinset.mp hm
    have hpos : 0 < m := p.parts_pos hm'
    have hle : m ≤ n := (Nat.Partition.le_of_mem_parts hm').trans ha
    refine Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change m - 1 + 1 = m
    omega
  have hsum := Finset.sum_multiset_count_of_subset p.parts _ hsub
  rw [Finset.sum_image he.injOn] at hsum
  simpa only [Nat.nsmul_eq_mul, p.parts_sum, e] using hsum.symm

private theorem sum_multiplicities {k n : ℕ} (f : Tuples k n) :
    (∑ p : Fin k × Fin n, (multiplicities f p).val * (p.2.val + 1)) = n := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin k, (f.val i).1 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact sum_partition_counts (f.val i).2 (size_le f i)
    _ = n := f.property

private noncomputable def base (t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-((m : ℝ) + 1) * t)

private theorem base_pos (t : ℝ) (m : ℕ) : 0 < base t m := Real.exp_pos _

private theorem base_lt_one {t : ℝ} (ht : 0 < t) (m : ℕ) : base t m < 1 := by
  change Real.exp (-((m : ℝ) + 1) * t) < 1
  apply Real.exp_lt_one_iff.mpr
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [neg_mul, neg_lt_zero]
  exact mul_pos hm ht

private theorem finite_geom_le (L : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ c : Fin L, r ^ c.val) ≤ (1 - r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun c : ℕ => r ^ c) L]
  exact sum_le_hasSum (Finset.range L) (fun j _ => pow_nonneg hr j)
    (hasSum_geometric_of_lt_one hr hr')

private theorem weight_of_tuple {k n : ℕ} (f : Tuples k n) (t : ℝ) :
    (∏ p : Fin k × Fin n, base t p.2.val ^ (multiplicities f p).val) =
      Real.exp (-(n : ℝ) * t) := by
  calc
    _ = ∏ p : Fin k × Fin n,
        Real.exp (-(((multiplicities f p).val * (p.2.val + 1) : ℕ) : ℝ) * t) := by
      refine Finset.prod_congr rfl ?_
      intro p _
      simp only [base, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
        sum_multiplicities]

private theorem weighted_bound (k n : ℕ) {t : ℝ} (ht : 0 < t) :
    (multipartition k n : ℝ) * Real.exp (-(n : ℝ) * t) ≤
      (∏ m : Fin n, (1 - base t m.val)⁻¹) ^ k := by
  classical
  let e : Tuples k n → (Fin k × Fin n → Fin (n + 1)) := multiplicities
  have he : Function.Injective e := multiplicities_injective k n
  letI : Fintype (Tuples k n) := Fintype.ofInjective e he
  let w (v : Fin k × Fin n → Fin (n + 1)) : ℝ :=
    ∏ p : Fin k × Fin n, base t p.2.val ^ (v p).val
  have hw (f : Tuples k n) : w (e f) = Real.exp (-(n : ℝ) * t) := weight_of_tuple f t
  calc
    (multipartition k n : ℝ) * Real.exp (-(n : ℝ) * t) = ∑ f : Tuples k n, w (e f) := by
      change (Nat.card (Tuples k n) : ℝ) * Real.exp (-(n : ℝ) * t) = _
      rw [Nat.card_eq_fintype_card]
      simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ v ∈ (Finset.univ : Finset (Tuples k n)).image e, w v :=
      (Finset.sum_image he.injOn).symm
    _ ≤ ∑ v, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
        Finset.prod_nonneg fun p _ => pow_nonneg (base_pos t p.2.val).le (v p).val
    _ = ∏ p : Fin k × Fin n, ∑ c : Fin (n + 1), base t p.2.val ^ c.val :=
      (Fintype.prod_sum (fun (p : Fin k × Fin n) (c : Fin (n + 1)) =>
        base t p.2.val ^ c.val)).symm
    _ ≤ ∏ p : Fin k × Fin n, (1 - base t p.2.val)⁻¹ := by
      refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun c _ =>
        pow_nonneg (base_pos t p.2.val).le c.val) ?_
      intro p _
      exact finite_geom_le (n + 1) (base_pos t p.2.val).le (base_lt_one ht p.2.val)
    _ = (∏ m : Fin n, (1 - base t m.val)⁻¹) ^ k := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_base_powers_le (n j : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ m : Fin n, base t m.val ^ (j + 1)) ≤ 1 / (((j : ℝ) + 1) * t) := by
  let u : ℝ := ((j : ℝ) + 1) * t
  let r := Real.exp (-u)
  have hu : 0 < u := by
    dsimp only [u]
    positivity
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hexp : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  calc
    _ = ∑ m : Fin n, r ^ (m.val + 1) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      simp only [base, r, u, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring
    _ = r * (∑ m : Fin n, r ^ m.val) := by
      simp only [Finset.mul_sum, pow_succ']
    _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (finite_geom_le n hr.le hr1) hr.le
    _ = 1 / (Real.exp u - 1) := by
      rw [← div_eq_mul_inv]
      apply (div_eq_div_iff (sub_pos.mpr hr1).ne' (hu.trans_le hexp).ne').mpr
      have hcancel : r * Real.exp u = 1 := by
        dsimp only [r]
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero u)]
      rw [mul_sub, hcancel, mul_one, one_mul]
    _ ≤ 1 / u := div_le_div_of_nonneg_left zero_le_one hu hexp

private theorem product_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∏ m : Fin n, (1 - base t m.val)⁻¹) ≤ Real.exp (Real.pi ^ 2 / 6 / t) := by
  have hlog (m : Fin n) : |base t m.val| < 1 := by
    rw [abs_of_pos (base_pos t m.val)]
    exact base_lt_one ht m.val
  have hseries : HasSum (fun j : ℕ => ∑ m : Fin n, base t m.val ^ (j + 1) / ((j : ℝ) + 1))
      (∑ m : Fin n, -Real.log (1 - base t m.val)) :=
    hasSum_sum fun m _ => Real.hasSum_pow_div_log_of_abs_lt_one (hlog m)
  have hzeta : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      div_zero, sub_zero, Nat.cast_add, Nat.cast_one] using h
  have hsum : (∑ m : Fin n, -Real.log (1 - base t m.val)) ≤ Real.pi ^ 2 / 6 / t := by
    refine hasSum_le (fun j => ?_) hseries (hzeta.div_const t)
    calc
      _ = (∑ m : Fin n, base t m.val ^ (j + 1)) / ((j : ℝ) + 1) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ (1 / (((j : ℝ) + 1) * t)) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right (sum_base_powers_le n j ht) (by positivity)
      _ = (1 / ((j : ℝ) + 1) ^ 2) / t := by
        simp only [div_div]
        congr 1 <;> ring
  calc
    _ = Real.exp (∑ m : Fin n, -Real.log (1 - base t m.val)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl ?_
      intro m _
      rw [Real.exp_neg, Real.exp_log (sub_pos.mpr (base_lt_one ht m.val))]
    _ ≤ _ := Real.exp_le_exp.mpr hsum

private theorem exponential_bound (k n : ℕ) {t : ℝ} (ht : 0 < t) :
    (multipartition k n : ℝ) ≤ Real.exp ((n : ℝ) * t + (k : ℝ) * (Real.pi ^ 2 / 6 / t)) := by
  have hp : 0 ≤ ∏ m : Fin n, (1 - base t m.val)⁻¹ :=
    Finset.prod_nonneg fun m _ => inv_nonneg.mpr (sub_nonneg.mpr (base_lt_one ht m.val).le)
  have h := (weighted_bound k n ht).trans (pow_le_pow_left₀ hp (product_bound n ht) k)
  rw [← Real.exp_nat_mul] at h
  calc
    _ = ((multipartition k n : ℝ) * Real.exp (-(n : ℝ) * t)) * Real.exp ((n : ℝ) * t) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp ((k : ℝ) * (Real.pi ^ 2 / 6 / t)) * Real.exp ((n : ℝ) * t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

private theorem card_le_one_of_no_indices {k n : ℕ}
    (h : ∀ p : Fin k × Fin n, False) : multipartition k n ≤ 1 := by
  change Nat.card (Tuples k n) ≤ 1
  have hc : Nat.card (Tuples k n) ≤ Nat.card Unit :=
    Nat.card_le_card_of_injective (fun _ : Tuples k n => ()) fun _ _ _ =>
      multiplicities_injective k n (funext fun p => (h p).elim)
  simpa only [Nat.card_unique] using hc

theorem main_proof : ∀ k n : ℕ,
    (multipartition k n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * k * n / 3)) := by
  intro k n
  by_cases hk : k = 0
  · subst k
    have h := card_le_one_of_no_indices (k := 0) (n := n) (fun p => Fin.elim0 p.1)
    have hr : (multipartition 0 n : ℝ) ≤ 1 := by exact_mod_cast h
    simpa only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sqrt_zero, Real.exp_zero] using hr
  by_cases hn : n = 0
  · subst n
    have h := card_le_one_of_no_indices (k := k) (n := 0) (fun p => Fin.elim0 p.2)
    have hr : (multipartition k 0 : ℝ) ≤ 1 := by exact_mod_cast h
    simpa only [Nat.cast_zero, mul_zero, zero_div, Real.sqrt_zero, Real.exp_zero] using hr
  have hkr : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  let s := Real.sqrt (2 * (k : ℝ) * n / 3)
  have hrad : 0 < 2 * (k : ℝ) * n / 3 :=
    div_pos (mul_pos (mul_pos (by norm_num) hkr) hnr) (by norm_num)
  have hspos : 0 < s := Real.sqrt_pos.mpr hrad
  have hs : s ^ 2 = 2 * (k : ℝ) * n / 3 := Real.sq_sqrt hrad.le
  let t := Real.pi * s / (2 * (n : ℝ))
  have ht : 0 < t := div_pos (mul_pos Real.pi_pos hspos) (mul_pos (by norm_num) hnr)
  have htn : t * (n : ℝ) = Real.pi * s / 2 := by
    calc
      t * (n : ℝ) = (Real.pi * s / 2 / (n : ℝ)) * (n : ℝ) := by
        simp only [t, div_div]
      _ = _ := div_mul_cancel₀ _ hnr.ne'
  have hterm : (k : ℝ) * (Real.pi ^ 2 / 6 / t) = Real.pi * s / 2 := by
    rw [← mul_div_assoc]
    apply (div_eq_iff ht.ne').mpr
    apply mul_right_cancel₀ hnr.ne'
    calc
      _ = Real.pi ^ 2 * (2 * (k : ℝ) * n / 3) / 4 := by ring
      _ = (Real.pi * s / 2) * (Real.pi * s / 2) := by rw [← hs] <;> ring
      _ = _ := by rw [mul_assoc, htn]
  refine (exponential_bound k n ht).trans (Real.exp_le_exp.mpr ?_)
  change (n : ℝ) * t + (k : ℝ) * (Real.pi ^ 2 / 6 / t) ≤ Real.pi * s
  rw [mul_comm (n : ℝ) t, htn, hterm]
  linarith

end MultipartitionBoundProof

theorem OMA.solution : type_of% @OMA.S_mo_199090.main := MultipartitionBoundProof.main_proof
