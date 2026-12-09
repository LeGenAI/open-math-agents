import OMAStatements.S_mo_397823

namespace DiscreteGibbsProof

open OMA.S_mo_397823

private noncomputable def coordinate (N : ℕ) (i : Fin (2 * N + 1)) : ℝ :=
  (((i : ℕ) : ℝ) - N) / N

private theorem exists_positive_tilt {ι : Type*} [Fintype ι] (e s : ι → ℝ)
    (j : ι) (hj : 0 < s j) :
    ∃ b : ℝ, 0 ≤ b ∧ 0 < ∑ i, s i * Real.exp (e i + b * s i) := by
  let C : ℝ := ∑ i, |s i| * Real.exp (e i)
  let d : ℝ := s j * Real.exp (e j)
  let b : ℝ := (C / d) / s j
  have hd : 0 < d := mul_pos hj (Real.exp_pos _)
  have hbase (i : ι) : 0 ≤ |s i| * Real.exp (e i) :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hbase i
  have hb : 0 ≤ b := div_nonneg (div_nonneg hC hd.le) hj.le
  have hbj : b * s j = C / d := div_mul_cancel₀ _ hj.ne'
  have hcancel : d * (C / d) = C :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hd.ne')
  have hlarge : C < s j * Real.exp (e j + b * s j) := by
    rw [Real.exp_add, ← mul_assoc, hbj]
    change C < d * Real.exp (C / d)
    calc
      C < C + d := by linarith only [hd]
      _ = d * (C / d + 1) := by rw [mul_add, hcancel, mul_one]
      _ ≤ d * Real.exp (C / d) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hd.le
  have hterms (i : ι) :
      0 ≤ s i * Real.exp (e i + b * s i) + |s i| * Real.exp (e i) := by
    by_cases hi : 0 ≤ s i
    · exact add_nonneg (mul_nonneg hi (Real.exp_pos _).le) (hbase i)
    · have hsi : s i ≤ 0 := (lt_of_not_ge hi).le
      have he : Real.exp (b * s i) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb hsi)
      have hmul := mul_le_mul_of_nonpos_left he
        (mul_nonpos_of_nonpos_of_nonneg hsi (Real.exp_pos (e i)).le)
      simp only [mul_one] at hmul
      rw [Real.exp_add, ← mul_assoc, abs_of_nonpos hsi, neg_mul, ← sub_eq_add_neg]
      exact sub_nonneg.mpr hmul
  have hbound :
      s j * Real.exp (e j + b * s j) + |s j| * Real.exp (e j) ≤
        ∑ i, (s i * Real.exp (e i + b * s i) + |s i| * Real.exp (e i)) :=
    Finset.single_le_sum (fun i _ => hterms i) (Finset.mem_univ j)
  rw [Finset.sum_add_distrib] at hbound
  change _ ≤ (∑ i, s i * Real.exp (e i + b * s i)) + C at hbound
  exact ⟨b, hb, by linarith only [hbound, hlarge, hbase j]⟩

private theorem exists_centered_root {ι : Type*} [Fintype ι] (e s : ι → ℝ)
    (j k : ι) (hj : s j < 0) (hk : 0 < s k) :
    ∃ b : ℝ, (∑ i, s i * Real.exp (e i + b * s i)) = 0 := by
  let f : ℝ → ℝ := fun t => ∑ i, s i * Real.exp (e i + t * s i)
  obtain ⟨u, hu, hfu⟩ := exists_positive_tilt e s k hk
  obtain ⟨v, hv, hfv⟩ := exists_positive_tilt e (fun i => -s i) j (neg_pos.mpr hj)
  have hlow : f (-v) < 0 := by
    have hneg : 0 < -(f (-v)) := by
      simpa only [f, mul_neg, neg_mul, Finset.sum_neg_distrib] using hfv
    linarith only [hneg]
  have hcont : Continuous f := by
    change Continuous (fun t : ℝ => ∑ i, s i * Real.exp (e i + t * s i))
    refine continuous_finsetSum Finset.univ ?_
    intro i _
    have hline : Continuous (fun t : ℝ => e i + t * s i) :=
      continuous_const.add (continuous_id'.mul continuous_const)
    exact continuous_const.mul (Real.continuous_exp.comp hline)
  have huv : -v ≤ u := by linarith only [hu, hv]
  have hmem : (0 : ℝ) ∈ Set.Icc (f (-v)) (f u) := ⟨hlow.le, hfu.le⟩
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc huv hcont.continuousOn hmem
  exact ⟨b, hb⟩

private theorem exists_feasible_gibbs (N : ℕ) (hN : 0 < N)
    (e : Fin (2 * N + 1) → ℝ) (x : ℝ) (hx0 : -1 < x) (hx1 : x < 1) :
    ∃ (q : Fin (2 * N + 1) → ℝ) (a b : ℝ), Feasible x q ∧
      ∀ i, q i = Real.exp (e i + a + b * coordinate N i) := by
  let j : Fin (2 * N + 1) := ⟨0, by omega⟩
  let k : Fin (2 * N + 1) := ⟨2 * N, by omega⟩
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj : coordinate N j = -1 := by
    change (((0 : ℕ) : ℝ) - N) / N = -1
    rw [Nat.cast_zero, zero_sub, neg_div_self hNreal.ne']
  have hk : coordinate N k = 1 := by
    change (((2 * N : ℕ) : ℝ) - N) / N = 1
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ) * (N : ℝ) - N = N by ring, div_self hNreal.ne']
  have hlo : coordinate N j - x < 0 := by
    rw [hj]
    exact sub_neg.mpr hx0
  have hhi : 0 < coordinate N k - x := by
    rw [hk]
    exact sub_pos.mpr hx1
  obtain ⟨b, hb⟩ := exists_centered_root e (fun i => coordinate N i - x) j k hlo hhi
  let w : Fin (2 * N + 1) → ℝ := fun i => Real.exp (e i + b * (coordinate N i - x))
  let Z : ℝ := ∑ i, w i
  let q : Fin (2 * N + 1) → ℝ := fun i => w i / Z
  let a : ℝ := -Real.log Z - b * x
  have hw (i : Fin (2 * N + 1)) : 0 < w i := Real.exp_pos _
  have hZ : 0 < Z :=
    lt_of_lt_of_le (hw j) (Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ j))
  have hmass : (∑ i, q i) = 1 := by
    change (∑ i, w i / Z) = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hwcenter : (∑ i, (coordinate N i - x) * w i) = 0 := hb
  have hcenter : (∑ i, (coordinate N i - x) * q i) = 0 := by
    change (∑ i, (coordinate N i - x) * (w i / Z)) = 0
    simp only [← mul_div_assoc, ← Finset.sum_div, hwcenter, zero_div]
  have hmean : (∑ i, coordinate N i * q i) = x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, mul_one] at hcenter
    exact sub_eq_zero.mp hcenter
  refine ⟨q, a, b, ⟨fun i => (div_pos (hw i) hZ).le, hmass, hmean⟩, ?_⟩
  intro i
  calc
    q i = Real.exp (e i + b * (coordinate N i - x) - Real.log Z) := by
      simp only [q, w, Real.exp_sub, Real.exp_log hZ]
    _ = Real.exp (e i + a + b * coordinate N i) := by
      apply congrArg Real.exp
      dsimp [a]
      ring

private noncomputable def gibbsGap (p q : ℝ) : ℝ :=
  p * (Real.log p - Real.log q) - (p - q)

private theorem gibbsGap_self (q : ℝ) : gibbsGap q q = 0 := by
  simp only [gibbsGap, sub_self, mul_zero, sub_zero]

private theorem gibbsGap_pos {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    0 < gibbsGap p q := by
  by_cases hp0 : p = 0
  · simpa only [gibbsGap, hp0, zero_mul, zero_sub, neg_neg] using hq
  have hp1 : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hdiv : q / p ≠ 1 := by
    intro h
    have heq : q = p := by simpa only [one_mul] using (div_eq_iff hp0).mp h
    exact hne heq.symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp1) hdiv
  have hmul := mul_lt_mul_of_pos_right hlog hp1
  have hcancel : q / p * p = q := div_mul_cancel₀ q hp0
  simp only [Real.log_div hq.ne' hp0, sub_mul, hcancel, one_mul] at hmul
  rw [gibbsGap, mul_sub, mul_comm p (Real.log p), mul_comm p (Real.log q)]
  linarith only [hmul]

private theorem gibbsGap_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ gibbsGap p q := by
  by_cases h : p = q
  · simpa only [h, gibbsGap_self] using (le_refl (0 : ℝ))
  · exact (gibbsGap_pos hp hq h).le

private theorem obj_eq_sub_gap {N : ℕ} {e p q : Fin (2 * N + 1) → ℝ} {x a b : ℝ}
    (hp : Feasible x p) (hq : Feasible x q)
    (hlog : ∀ i, Real.log (q i) = e i + a + b * coordinate N i) :
    obj e p = -a - b * x - ∑ i, gibbsGap (p i) (q i) := by
  have hpmean : (∑ i, coordinate N i * p i) = x := hp.2.2
  calc
    obj e p = ∑ i, ((-a) * p i - b * (coordinate N i * p i) -
        (p i - q i) - gibbsGap (p i) (q i)) := by
      unfold obj
      apply Finset.sum_congr rfl
      intro i _
      rw [gibbsGap, hlog i]
      ring
    _ = -a - b * x - ∑ i, gibbsGap (p i) (q i) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2.1, hq.2.1, hpmean,
        mul_one, sub_self, sub_zero]

theorem main_proof : ∀ (N : ℕ), 0 < N → ∀ (e : Fin (2 * N + 1) → ℝ) (x : ℝ), -1 < x → x < 1 →
    ∃ q : Fin (2 * N + 1) → ℝ, Feasible x q ∧
      (∀ q' : Fin (2 * N + 1) → ℝ, Feasible x q' →
        obj e q' ≤ obj e q ∧ (obj e q' = obj e q → q' = q)) ∧
      ∃ a b : ℝ, ∀ i, q i = Real.exp (e i + a + b * ((((i : ℕ) : ℝ) - N) / N)) := by
  intro N hN e x hx0 hx1
  obtain ⟨q, a, b, hq, hform⟩ := exists_feasible_gibbs N hN e x hx0 hx1
  refine ⟨q, hq, ?_, ⟨a, b, hform⟩⟩
  have hqpos (i : Fin (2 * N + 1)) : 0 < q i := by
    rw [hform i]
    exact Real.exp_pos _
  have hlog (i : Fin (2 * N + 1)) : Real.log (q i) = e i + a + b * coordinate N i := by
    rw [hform i, Real.log_exp]
  have hobj : obj e q = -a - b * x := by
    simpa only [gibbsGap_self, Finset.sum_const_zero, sub_zero] using
      (obj_eq_sub_gap hq hq hlog)
  intro p hp
  have hobjp := obj_eq_sub_gap hp hq hlog
  have hterms (i : Fin (2 * N + 1)) : 0 ≤ gibbsGap (p i) (q i) :=
    gibbsGap_nonneg (hp.1 i) (hqpos i)
  have hsum : 0 ≤ ∑ i, gibbsGap (p i) (q i) := Finset.sum_nonneg (fun i _ => hterms i)
  refine ⟨by linarith only [hobj, hobjp, hsum], ?_⟩
  intro heq
  have hzero : (∑ i, gibbsGap (p i) (q i)) = 0 := by linarith only [heq, hobj, hobjp]
  have heach : ∀ i ∈ (Finset.univ : Finset (Fin (2 * N + 1))), gibbsGap (p i) (q i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterms i)).mp hzero
  funext i
  by_cases hi : p i = q i
  · exact hi
  · exact False.elim ((ne_of_gt (gibbsGap_pos (hp.1 i) (hqpos i) hi))
      (heach i (Finset.mem_univ i)))

end DiscreteGibbsProof

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := DiscreteGibbsProof.main_proof
