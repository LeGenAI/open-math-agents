import OMAStatements.S_mo_415025_c2

namespace OMA.S_mo_415025_c2

open Filter Topology MeasureTheory
open scoped ContDiff

/- Both evaluations will satisfy u k = 1 + binTotal (k+1) u. -/

private def abSeq (s d : ℤ) : ℕ → ℤ
  | 0 => s
  | k + 1 =>
      abSeq s d k - (∑ j : Fin k.succ, ((k + 1).choose j : ℤ) * abSeq s d j) - d

private lemma abSeq_zero (s d : ℤ) : abSeq s d 0 = s := by
  rw [abSeq]

private lemma abSeq_succ (s d : ℤ) (k : ℕ) :
    abSeq s d (k + 1) = abSeq s d k -
      (∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : ℤ) * abSeq s d j) - d := by
  rw [abSeq, ← Fin.sum_univ_eq_sum_range]

section Recurrence

variable {R : Type} [CommRing R]

private def binTotal (n : ℕ) (u : ℕ → R) : R :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * u j

private lemma binTotal_succ (n : ℕ) (u : ℕ → R) :
    binTotal (n + 1) u = binTotal n u + binTotal n (fun j => u (j + 1)) :=
  Finset.sum_choose_succ_mul (fun j _ => u j) n

private lemma rec_step (u : ℕ → R) (h : ∀ k, u k = 1 + binTotal (k + 1) u) (k : ℕ) :
    u (k + 1) = u k -
      (∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * u j) - 1 := by
  rw [h k, binTotal, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  ring

private lemma rec_sum (u : ℕ → R) (k : ℕ)
    (ih : ∀ j ≤ k, u j = (abSeq 0 1 j : R) + (abSeq 1 0 j : R) * u 0) :
    (∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * u j) =
      (∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * (abSeq 0 1 j : R)) +
      (∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * (abSeq 1 0 j : R)) * u 0 := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [ih j (Finset.mem_range_succ_iff.mp hj)]
  ring

private lemma rec_solution (u : ℕ → R) (h : ∀ k, u k = 1 + binTotal (k + 1) u) (k : ℕ) :
    u k = (abSeq 0 1 k : R) + (abSeq 1 0 k : R) * u 0 := by
  induction k using Nat.case_strong_induction_on with
  | hz => rw [abSeq_zero, abSeq_zero, Int.cast_zero, Int.cast_one, one_mul, zero_add]
  | hi k ih =>
    rw [rec_step u h k, rec_sum u k ih, ih k le_rfl,
      abSeq_succ 0 1 k, abSeq_succ 1 0 k]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      Int.cast_zero]
    ring

end Recurrence

/- Divisibility suffices for convergence, with no valuation formula needed. -/

section PadicSums

variable (p : ℕ) [hp : Fact p.Prime]

private noncomputable def pTerm (k n : ℕ) : ℚ_[p] :=
  ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p])

private noncomputable def pSum (k : ℕ) : ℚ_[p] := ∑' n, pTerm p k n

private lemma pTerm_bound (k m n : ℕ) (hn : p ^ m ≤ n) :
    ‖pTerm p k n‖ ≤ ‖(p : ℚ_[p])‖ ^ m := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (pow_pos hp.out.pos m)
    (show p ^ m ≤ n + 1 by omega)
  have he : pTerm p k n = (p : ℚ_[p]) ^ m * (((n + 1) ^ k * q : ℕ) : ℚ_[p]) := by
    rw [pTerm, hq]
    simp only [Nat.cast_mul, Nat.cast_pow]
    ring
  rw [he, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg (p : ℚ_[p])) m)
    (IsUltrametricDist.norm_natCast_le_one ℚ_[p] ((n + 1) ^ k * q))

private lemma pTerm_summable (k : ℕ) : Summable (pTerm p k) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  refine ⟨p ^ m, ?_⟩
  intro n hn
  rw [dist_zero_right]
  exact lt_of_le_of_lt (pTerm_bound p k m n hn) hm

private lemma pTerm_first (k : ℕ) : pTerm p k 0 = 1 := by
  simp only [pTerm, zero_add, Nat.factorial_one, Nat.cast_one, one_pow, one_mul]

private lemma pTerm_shift (k n : ℕ) :
    pTerm p k (n + 1) = ∑ j ∈ Finset.range (k + 1 + 1),
      ((k + 1).choose j : ℚ_[p]) * pTerm p j n := by
  unfold pTerm
  rw [Nat.factorial_succ (n + 1), Nat.cast_mul, ← mul_assoc, ← pow_succ,
    Nat.cast_add (n + 1) 1, Nat.cast_one, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [one_pow]
  ring

private lemma pSum_law (k : ℕ) : pSum p k = 1 + binTotal (k + 1) (pSum p) := by
  have ht : HasSum (fun n => pTerm p k (n + 1)) (binTotal (k + 1) (pSum p)) := by
    simp_rw [pTerm_shift p k]
    unfold binTotal
    refine hasSum_sum (f := fun j n => ((k + 1).choose j : ℚ_[p]) * pTerm p j n)
      (a := fun j => ((k + 1).choose j : ℚ_[p]) * pSum p j) ?_
    intro j hj
    exact (pTerm_summable p j).hasSum.mul_left ((k + 1).choose j : ℚ_[p])
  have hs := HasSum.zero_add (f := pTerm p k) ht
  rw [pTerm_first] at hs
  exact hs.tsum_eq

private lemma pSum_zero : pSum p 0 = ∑' n : ℕ, ((n + 1).factorial : ℚ_[p]) := by
  simp only [pSum, pTerm, pow_zero, one_mul]

end PadicSums

/- Shift the pole to zero. The two kernels have a continuous difference there. -/

private noncomputable def upKernel (s : ℝ) := Real.exp s / s
private noncomputable def downKernel (s : ℝ) := Real.exp (-s) / s

private noncomputable def pairKernel : ℝ → ℝ :=
  dslope (fun s : ℝ => Real.exp s - Real.exp (-s)) 0

private lemma pair_diff (x : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => Real.exp s - Real.exp (-s)) x := by
  have hi : DifferentiableAt ℝ (fun s : ℝ => s) x := differentiableAt_id
  exact hi.exp.sub hi.neg.exp

private lemma pair_cont : Continuous pairKernel := by
  unfold pairKernel
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr (pair_diff 0)
  · exact (continuousAt_dslope_of_ne hx).mpr (pair_diff x).continuousAt

private lemma pair_eq {s : ℝ} (hs : 0 < s) :
    pairKernel s = upKernel s - downKernel s := by
  rw [pairKernel, dslope_of_ne _ hs.ne', slope_def_field]
  simp only [neg_zero, sub_self, sub_zero, upKernel, downKernel, div_eq_mul_inv]
  ring

private lemma up_smooth : ContDiffOn ℝ ∞ upKernel (Set.Ioi 0) := by
  have hi : ContDiffOn ℝ ∞ (fun s : ℝ => s) (Set.Ioi 0) := contDiffOn_id
  exact hi.exp.div hi (fun s hs => (show 0 < s from hs).ne')

private lemma down_cont : ContinuousOn downKernel (Set.Ioi 0) := by
  have hi : ContDiffOn ℝ ∞ (fun s : ℝ => s) (Set.Ioi 0) := contDiffOn_id
  exact (hi.neg.exp.div hi (fun s hs => (show 0 < s from hs).ne')).continuousOn

private lemma pos_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) :=
  Set.ordConnected_Ioi.uIcc_subset ha hb

private lemma up_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable upKernel volume a b :=
  (up_smooth.continuousOn.mono (pos_interval ha hb)).intervalIntegrable

private lemma down_int {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn downKernel (Set.Ioi ε) := by
  have hc : ContinuousOn downKernel (Set.Ioi ε) :=
    down_cont.mono (fun _ hs => lt_trans hε hs)
  have hd : Integrable (fun s : ℝ => Real.exp (-s) / ε) (volume.restrict (Set.Ioi ε)) :=
    Integrable.div_const (integrableOn_exp_neg_Ioi ε) ε
  refine hd.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := ε))] with s hs
  have h : ε < s := hs
  rw [downKernel, Real.norm_of_nonneg (div_pos (Real.exp_pos _) (lt_trans hε h)).le]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hε h.le

private lemma pair_int {ε : ℝ} (hε : 0 < ε) :
    (∫ s in ε..1, pairKernel s) =
      (∫ s in ε..1, upKernel s) - ∫ s in ε..1, downKernel s := by
  have hd : IntervalIntegrable downKernel volume ε 1 :=
    (down_cont.mono (pos_interval hε zero_lt_one)).intervalIntegrable
  rw [← intervalIntegral.integral_sub (up_int hε zero_lt_one) hd]
  apply intervalIntegral.integral_congr
  intro s hs
  exact pair_eq (pos_interval hε zero_lt_one hs)

/- Translation on the half line is obtained by translating the indicator. -/

private lemma translate_tail (f : ℝ → ℝ) (u ε : ℝ) :
    (∫ t in Set.Ioi (u + ε), f (t - u)) = ∫ s in Set.Ioi ε, f s := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  rw [← integral_sub_right_eq_self (μ := volume) ((Set.Ioi ε).indicator f) u]
  apply integral_congr_ae
  filter_upwards with t
  have h : t ∈ Set.Ioi (u + ε) ↔ t - u ∈ Set.Ioi ε := by
    change u + ε < t ↔ ε < t - u
    constructor <;> intro ht <;> linarith
  by_cases ht : t ∈ Set.Ioi (u + ε)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (h.mp ht)]
  · have ht' : t - u ∉ Set.Ioi ε := fun h' => ht (h.mpr h')
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']

private lemma left_integrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.exp (-t) / (1 - x * t) =
      x⁻¹ * Real.exp (-x⁻¹) * upKernel (x⁻¹ - t) := by
  have hd : 1 - x * t = x * (x⁻¹ - t) := by
    rw [mul_sub, mul_inv_cancel₀ hx.ne']
  have he : Real.exp (-t) = Real.exp (-x⁻¹) * Real.exp (x⁻¹ - t) := by
    rw [← Real.exp_add, show -x⁻¹ + (x⁻¹ - t) = -t by ring]
  rw [hd, he, upKernel, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  ring

private lemma right_integrand {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.exp (-t) / (1 - x * t) =
      -(x⁻¹ * Real.exp (-x⁻¹)) * downKernel (t - x⁻¹) := by
  have h (s : ℝ) : upKernel (-s) = -downKernel s := by
    rw [upKernel, downKernel, div_neg]
  rw [left_integrand hx, show x⁻¹ - t = -(t - x⁻¹) by ring, h]
  ring

private lemma cut_left {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    (∫ t in (0 : ℝ)..(x⁻¹ - ε), Real.exp (-t) / (1 - x * t)) =
      x⁻¹ * Real.exp (-x⁻¹) * ∫ s in ε..x⁻¹, upKernel s := by
  simp_rw [left_integrand hx]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left upKernel,
    show x⁻¹ - (x⁻¹ - ε) = ε by ring, sub_zero]

private lemma cut_right {x : ℝ} (hx : 0 < x) (ε : ℝ) :
    (∫ t in Set.Ioi (x⁻¹ + ε), Real.exp (-t) / (1 - x * t)) =
      -(x⁻¹ * Real.exp (-x⁻¹)) * ∫ s in Set.Ioi ε, downKernel s := by
  simp_rw [right_integrand hx]
  rw [MeasureTheory.integral_const_mul, translate_tail downKernel x⁻¹ ε]

private noncomputable def offset (ε : ℝ) : ℝ :=
  (∫ s in ε..1, pairKernel s) - ∫ s in Set.Ioi (1 : ℝ), downKernel s

private noncomputable def primitive (u : ℝ) : ℝ :=
  offset 0 + ∫ s in (1 : ℝ)..u, upKernel s

private noncomputable def profile (u : ℝ) : ℝ :=
  u * Real.exp (-u) * primitive u

private noncomputable def realValue (x : ℝ) : ℝ := profile x⁻¹

private lemma split_kernels {ε u : ℝ} (hε : 0 < ε) (hu : 0 < u) :
    (∫ s in ε..u, upKernel s) - (∫ s in Set.Ioi ε, downKernel s) =
      offset ε + ∫ s in (1 : ℝ)..u, upKernel s := by
  rw [offset, pair_int hε, ← intervalIntegral.integral_add_adjacent_intervals
    (up_int hε zero_lt_one) (up_int zero_lt_one hu),
    ← intervalIntegral.integral_Ioi_sub_Ioi' (down_int hε) (down_int zero_lt_one)]
  ring

private lemma cut_formula {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    cutIntegral x ε = x⁻¹ * Real.exp (-x⁻¹) *
      (offset ε + ∫ s in (1 : ℝ)..x⁻¹, upKernel s) := by
  rw [cutIntegral, one_div, cut_left hx, cut_right hx, ← split_kernels hε (inv_pos.mpr hx)]
  ring

private lemma offset_cont : ContinuousAt offset 0 := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (pair_cont.intervalIntegrable 0 1)
    (pair_cont.stronglyMeasurableAtFilter volume (𝓝 0)) pair_cont.continuousAt
  exact h.continuousAt.sub (continuousAt_const
    (y := ∫ s in Set.Ioi (1 : ℝ), downKernel s))

private lemma cut_limit (x : ℝ) (hx : 0 < x) :
    Tendsto (cutIntegral x) (𝓝[>] 0) (𝓝 (realValue x)) := by
  have hc : ContinuousAt (fun ε => x⁻¹ * Real.exp (-x⁻¹) *
      (offset ε + ∫ s in (1 : ℝ)..x⁻¹, upKernel s)) 0 :=
    (offset_cont.add (continuousAt_const
      (y := ∫ s in (1 : ℝ)..x⁻¹, upKernel s))).const_mul (x⁻¹ * Real.exp (-x⁻¹))
  refine (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cut_formula hx hε).symm

/- Smoothness and the differential equation on the positive half line. -/

private lemma primitive_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt primitive (upKernel u) u := by
  have hc := up_smooth.continuousOn
  exact (intervalIntegral.integral_hasDerivAt_right (up_int zero_lt_one hu)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc u hu)
    (hc.continuousAt (Ioi_mem_nhds hu))).const_add (offset 0)

private lemma primitive_smooth : ContDiffOn ℝ ∞ primitive (Set.Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  constructor
  · intro u hu
    exact (primitive_deriv hu).differentiableAt.differentiableWithinAt
  · exact up_smooth.congr (fun _ hu => (primitive_deriv hu).deriv)

private lemma value_smooth : ContDiffOn ℝ ∞ realValue (Set.Ioi 0) := by
  have hi : ContDiffOn ℝ ∞ (fun u : ℝ => u) (Set.Ioi 0) := contDiffOn_id
  have hp : ContDiffOn ℝ ∞ profile (Set.Ioi 0) :=
    (hi.mul hi.neg.exp).mul primitive_smooth
  have hinv : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Set.Ioi 0) :=
    hi.inv (fun x hx => (show 0 < x from hx).ne')
  exact hp.comp hinv (fun x hx => Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp hx)))

private lemma profile_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt profile (Real.exp (-u) * (1 - u) * primitive u + 1) u := by
  have hw : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) (Real.exp (-u) * (1 - u)) u := by
    rw [show Real.exp (-u) * (1 - u) =
      1 * Real.exp (-u) + u * (Real.exp (-u) * (-1)) by ring]
    exact (hasDerivAt_id' u).mul (hasDerivAt_neg' u).exp
  have hc : u * Real.exp (-u) * upKernel u = 1 := by
    rw [upKernel, Real.exp_neg]
    field_simp [hu.ne', Real.exp_ne_zero u] <;> ring
  have hd := hw.mul (primitive_deriv hu)
  rw [hc] at hd
  exact hd

private lemma value_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt realValue
      ((Real.exp (-x⁻¹) * (1 - x⁻¹) * primitive x⁻¹ + 1) * (-(x ^ 2)⁻¹)) x :=
  (profile_deriv (inv_pos.mpr hx)).comp x (hasDerivAt_inv hx.ne')

private lemma value_ode {x : ℝ} (hx : 0 < x) :
    realValue x - 1 =
      x * (1 + ((realValue x - 1) + xDeriv (fun t => realValue t - 1) x)) := by
  rw [xDeriv, deriv_sub_const, (value_deriv hx).deriv, realValue, profile]
  field_simp [hx.ne'] <;> ring

/- Iterating x d/dx on the equation introduces Pascal's rule. -/

private noncomputable def moment (j : ℕ) : ℝ → ℝ :=
  xDeriv^[j] (fun x => realValue x - 1)

private lemma moment_zero : moment 0 = fun x => realValue x - 1 := rfl

private lemma moment_succ (j : ℕ) : moment (j + 1) = xDeriv (moment j) :=
  Function.iterate_succ_apply' xDeriv j (fun x => realValue x - 1)

private lemma moment_smooth (j : ℕ) : ContDiffOn ℝ ∞ (moment j) (Set.Ioi 0) := by
  induction j with
  | zero =>
    rw [moment_zero]
    exact value_smooth.sub (contDiffOn_const (c := (1 : ℝ)))
  | succ j ih =>
    have hi : ContDiffOn ℝ ∞ (fun x : ℝ => x) (Set.Ioi 0) := contDiffOn_id
    rw [moment_succ]
    exact hi.mul ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ih).2

private lemma moment_diff (j : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (moment j) x := by
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp (moment_smooth j)).1
  exact hd.differentiableAt (Ioi_mem_nhds hx)

private noncomputable def momentSum (n : ℕ) (x : ℝ) : ℝ :=
  binTotal n (fun j => moment j x)

private lemma momentSum_one (x : ℝ) : momentSum 1 x = moment 0 x + moment 1 x := by
  rw [momentSum, binTotal, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, one_mul]

private lemma momentSum_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (momentSum n) (binTotal n (fun j => deriv (moment j) x)) x := by
  refine HasDerivAt.fun_sum (u := Finset.range (n + 1)) (x := x)
    (A := fun j y => (n.choose j : ℝ) * moment j y)
    (A' := fun j => (n.choose j : ℝ) * deriv (moment j) x) ?_
  intro j hj
  exact (moment_diff j hx).hasDerivAt.const_mul (n.choose j : ℝ)

private lemma momentSum_succ (n : ℕ) (x : ℝ) :
    momentSum (n + 1) x =
      momentSum n x + x * binTotal n (fun j => deriv (moment j) x) := by
  unfold momentSum
  rw [binTotal_succ]
  congr 1
  unfold binTotal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  beta_reduce
  rw [moment_succ, xDeriv]
  ring

private lemma moment_step (k : ℕ) (x : ℝ) (hx : 0 < x)
    (ih : ∀ y : ℝ, 0 < y → moment k y = y * (1 + momentSum (k + 1) y)) :
    moment (k + 1) x = x * (1 + momentSum (k + 1 + 1) x) := by
  have he : moment k =ᶠ[𝓝 x] (fun y => y * (1 + momentSum (k + 1) y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ih y hy
  have hd : HasDerivAt (moment k) (1 * (1 + momentSum (k + 1) x) +
      x * binTotal (k + 1) (fun j => deriv (moment j) x)) x :=
    ((hasDerivAt_id' x).mul ((momentSum_deriv (k + 1) hx).const_add 1)).congr_of_eventuallyEq he
  rw [moment_succ k, xDeriv, hd.deriv, momentSum_succ (k + 1)]
  ring

private lemma moment_identity (k : ℕ) :
    ∀ x : ℝ, 0 < x → moment k x = x * (1 + momentSum (k + 1) x) := by
  induction k with
  | zero =>
    intro x hx
    change moment 0 x = x * (1 + momentSum 1 x)
    rw [momentSum_one, moment_succ 0, moment_zero]
    exact value_ode hx
  | succ k ih => exact fun x hx => moment_step k x hx ih

private lemma real_law (k : ℕ) :
    moment k 1 = 1 + binTotal (k + 1) (fun j => moment j 1) := by
  rw [moment_identity k 1 zero_lt_one, one_mul, momentSum]

theorem main_proof :
    ∃ F : ℝ → ℝ,
      (∀ x : ℝ, 0 < x → Tendsto (cutIntegral x) (𝓝[>] 0) (𝓝 (F x))) ∧
      ContDiffOn ℝ ∞ F (Set.Ioi 0) ∧
      ∃ a b : ℕ → ℤ,
        (a 0 = 0 ∧ ∀ k, a (k + 1) = a k - ∑ j ∈ Finset.range (k + 1), (k + 1).choose j * a j - 1) ∧
        (b 0 = 1 ∧ ∀ k, b (k + 1) = b k - ∑ j ∈ Finset.range (k + 1), (k + 1).choose j * b j) ∧
        ∀ k : ℕ,
          (∀ (p : ℕ) [Fact p.Prime],
            Summable (fun n : ℕ => ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p])) ∧
            ∑' n : ℕ, ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]) =
              a k + b k * ∑' n : ℕ, ((n + 1).factorial : ℚ_[p])) ∧
          xDeriv^[k] (fun x => F x - 1) 1 = a k + b k * (F 1 - 1) := by
  refine ⟨realValue, cut_limit, value_smooth, abSeq 0 1, abSeq 1 0,
    ⟨abSeq_zero 0 1, abSeq_succ 0 1⟩, ⟨abSeq_zero 1 0, ?_⟩, ?_⟩
  · intro k
    rw [abSeq_succ 1 0 k, sub_zero]
  · intro k
    constructor
    · intro p hp
      refine ⟨pTerm_summable p k, ?_⟩
      have he := rec_solution (pSum p) (pSum_law p) k
      rw [pSum_zero p] at he
      exact he
    · exact rec_solution (fun j => moment j 1) real_law k

end OMA.S_mo_415025_c2

theorem OMA.solution : type_of% @OMA.S_mo_415025_c2.main := OMA.S_mo_415025_c2.main_proof
