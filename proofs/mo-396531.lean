import OMAStatements.S_mo_396531

namespace Sol

open OMA.S_mo_396531 Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate

/-! ## Measure theory of pair sets -/

theorem ie_identity (W E : Set ℝ) (hE : MeasurableSet E) (d : ℝ) :
    overlap E W d + volume (domain W d) =
      (volume (domain W d ∩ E) + volume (domain W d ∩ ((fun t => t + d) ⁻¹' E))) +
        volume {t | t ∈ W \ E ∧ t + d ∈ W \ E} := by
  have hPm : MeasurableSet ((fun t : ℝ => t + d) ⁻¹' E) := hE.preimage (measurable_add_const d)
  set D := domain W d with hD
  set P := (fun t : ℝ => t + d) ⁻¹' E with hP
  have h1 := measure_inter_add_diff (μ := volume) D hE
  have h2 := measure_inter_add_diff (μ := volume) (D ∩ E) hPm
  have h3 := measure_inter_add_diff (μ := volume) (D \ E) hPm
  have h4 := measure_inter_add_diff (μ := volume) (D ∩ P) hE
  have e1 : overlap E W d = volume (D ∩ E ∩ P) := by
    unfold overlap; congr 1; ext t
    simp only [hD, hP, domain, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto
  have e2 : D ∩ P ∩ E = D ∩ E ∩ P := by
    ext t; simp only [mem_inter_iff]; tauto
  have e3 : (D ∩ P) \ E = (D \ E) ∩ P := by
    ext t; simp only [mem_inter_iff, mem_diff]; tauto
  have e4 : {t | t ∈ W \ E ∧ t + d ∈ W \ E} = (D \ E) \ P := by
    ext t; simp only [hD, hP, domain, mem_setOf_eq, mem_diff, mem_preimage]; tauto
  rw [e1, e4, ← h1, ← h2, ← h3, ← h4, e2, e3]
  ring

theorem pair_le (L T : Set ℝ) (d : ℝ) :
    volume {t | t ∈ L ∧ t + d ∈ L} ≤ volume {t | t ∈ T ∧ t + d ∈ T} + 2 * volume (L \ T) := by
  have hsub : {t | t ∈ L ∧ t + d ∈ L} ⊆
      ({t | t ∈ T ∧ t + d ∈ T} ∪ (L \ T)) ∪ ((fun t => t + d) ⁻¹' (L \ T)) := by
    rintro t ⟨h1, h2⟩
    by_cases a : t ∈ T
    · by_cases b : t + d ∈ T
      · exact Or.inl (Or.inl ⟨a, b⟩)
      · exact Or.inr (show t + d ∈ L \ T from ⟨h2, b⟩)
    · exact Or.inl (Or.inr ⟨h1, a⟩)
  calc volume {t | t ∈ L ∧ t + d ∈ L}
      ≤ volume (({t | t ∈ T ∧ t + d ∈ T} ∪ (L \ T)) ∪ ((fun t => t + d) ⁻¹' (L \ T))) :=
        measure_mono hsub
    _ ≤ volume ({t | t ∈ T ∧ t + d ∈ T} ∪ (L \ T)) + volume ((fun t => t + d) ⁻¹' (L \ T)) :=
        measure_union_le _ _
    _ ≤ (volume {t | t ∈ T ∧ t + d ∈ T} + volume (L \ T)) + volume (L \ T) := by
        rw [measure_preimage_add_right]
        exact add_le_add (measure_union_le _ _) le_rfl
    _ = volume {t | t ∈ T ∧ t + d ∈ T} + 2 * volume (L \ T) := by
        rw [two_mul, add_assoc]

theorem tube_pair_vol (r d x y : ℝ) :
    volume (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) = ENNReal.ofReal (2*r - |(y-x)-d|) := by
  have hset : tube r x ∩ (fun t => t + d) ⁻¹' tube r y =
      Ioo (max (x - r) (y - r - d)) (min (x + r) (y + r - d)) := by
    ext t
    simp only [tube, mem_inter_iff, mem_preimage, mem_Ioo, max_lt_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
  rw [hset, Real.volume_Ioo]
  congr 1
  rcases le_total x (y - d) with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem tubes_pair_set (S : Finset ℝ) (r d : ℝ) :
    {t | t ∈ tubes S r ∧ t + d ∈ tubes S r} =
      ⋃ x ∈ S, ⋃ y ∈ S, (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) := by
  ext t
  simp only [tubes, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
  constructor
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    exact ⟨x, hx, y, hy, h1, h2⟩
  · rintro ⟨x, hx, y, hy, h1, h2⟩
    exact ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩

theorem tubes_pair_le (S : Finset ℝ) (r d : ℝ) :
    volume {t | t ∈ tubes S r ∧ t + d ∈ tubes S r} ≤ tents S r d := by
  rw [tubes_pair_set]
  refine (measure_biUnion_finset_le S _).trans ?_
  unfold tents
  refine Finset.sum_le_sum fun x _ => ?_
  refine (measure_biUnion_finset_le S _).trans ?_
  refine Finset.sum_le_sum fun y _ => ?_
  rw [tube_pair_vol]

theorem tubes_pair_eq_tents (S : Finset ℝ) (r d : ℝ)
    (hS : (↑S : Set ℝ).PairwiseDisjoint (tube r)) :
    volume {t | t ∈ tubes S r ∧ t + d ∈ tubes S r} = tents S r d := by
  rw [tubes_pair_set]
  have hm : ∀ x y : ℝ, MeasurableSet (tube r x ∩ (fun t => t + d) ⁻¹' tube r y) := fun x y =>
    measurableSet_Ioo.inter (measurableSet_Ioo.preimage (measurable_add_const d))
  rw [measure_biUnion_finset]
  · unfold tents
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun y _ => tube_pair_vol r d x y
    · intro y hy y' hy' hne
      have hd : Disjoint (tube r y) (tube r y') := hS hy hy' hne
      exact Disjoint.mono inter_subset_right inter_subset_right (Disjoint.preimage _ hd)
    · intro y _
      exact hm x y
  · intro x hx x' hx' hne
    have hd : Disjoint (tube r x) (tube r x') := hS hx hx' hne
    refine Disjoint.mono ?_ ?_ hd
    · exact iUnion₂_subset fun y _ => inter_subset_left
    · exact iUnion₂_subset fun y _ => inter_subset_left
  · intro x _
    exact Finset.measurableSet_biUnion S fun y _ => hm x y

theorem comparison_of (W : Set ℝ) (h : ℝ) (S : Finset ℝ) (hE : MeasurableSet (high h)) :
    comparison W h S := by
  refine ⟨fun r _ d => ?_, fun r _ hS d => ?_⟩
  · rw [ie_identity W (high h) hE d]
    have h1 := pair_le (W \ high h) (tubes S r) d
    have h2 := tubes_pair_le S r d
    have h3 : volume {t | t ∈ W \ high h ∧ t + d ∈ W \ high h} ≤
        tents S r d + 2 * volume ((W \ high h) \ tubes S r) :=
      h1.trans (add_le_add h2 le_rfl)
    unfold margins
    rw [add_assoc _ (tents S r d)]
    exact add_le_add le_rfl h3
  · rw [ie_identity W (high h) hE d]
    have h1 := pair_le (tubes S r) (W \ high h) d
    rw [tubes_pair_eq_tents S r d hS] at h1
    unfold margins
    rw [add_assoc _ (volume {t | t ∈ W \ high h ∧ t + d ∈ W \ high h})]
    exact add_le_add le_rfl h1

theorem weighted_of (W : Set ℝ) (h : ℝ) (Z : Finset ℝ) (hE : MeasurableSet (high h))
    (hpos : ∀ x ∈ Z, 1 ≤ countAt riemannZeta x) : weightedComparison W h Z := by
  have hc := comparison_of W h Z hE
  refine ⟨fun r hr d => (hc.1 r hr d).trans ?_, fun r hr hS d => ?_⟩
  · refine add_le_add (add_le_add le_rfl ?_) le_rfl
    unfold tents weightedTents
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    have h1 : 1 ≤ countAt riemannZeta x * countAt riemannZeta y := by
      have := Nat.mul_le_mul (hpos x hx) (hpos y hy)
      simpa using this
    have h2 : (1 : ℝ≥0∞) ≤ ((countAt riemannZeta x * countAt riemannZeta y : ℕ) : ℝ≥0∞) := by
      exact_mod_cast h1
    exact le_mul_of_one_le_left (by positivity) h2
  · have hw : weightedTents Z r d ≤
        ((Z.sup (countAt riemannZeta) ^ 2 : ℕ) : ℝ≥0∞) * tents Z r d := by
      unfold weightedTents tents
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have h1 := Finset.le_sup (f := countAt riemannZeta) hx
      have h2 := Finset.le_sup (f := countAt riemannZeta) hy
      have h3 : countAt riemannZeta x * countAt riemannZeta y ≤
          Z.sup (countAt riemannZeta) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h1 h2
      have h4 : ((countAt riemannZeta x * countAt riemannZeta y : ℕ) : ℝ≥0∞) ≤
          ((Z.sup (countAt riemannZeta) ^ 2 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast h3
      exact mul_le_mul' h4 le_rfl
    calc ((Z.sup (countAt riemannZeta) ^ 2 : ℕ) : ℝ≥0∞) * margins W h d + weightedTents Z r d
        ≤ ((Z.sup (countAt riemannZeta) ^ 2 : ℕ) : ℝ≥0∞) * margins W h d +
            ((Z.sup (countAt riemannZeta) ^ 2 : ℕ) : ℝ≥0∞) * tents Z r d :=
          add_le_add le_rfl hw
      _ = ((Z.sup (countAt riemannZeta) ^ 2 : ℕ) : ℝ≥0∞) * (margins W h d + tents Z r d) :=
          (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul' le_rfl (hc.2 r hr hS d)

/-! ## Zeta on the critical line -/

theorem line_re (t : ℝ) : (line t).re = 1/2 := rfl

theorem line_im (t : ℝ) : (line t).im = t := rfl

theorem mem_strip {z : ℂ} : z ∈ strip ↔ 0 < z.re ∧ z.re < 1 := Iff.rfl

theorem line_mem_strip (t : ℝ) : line t ∈ strip := by
  rw [mem_strip, line_re]; norm_num

theorem strip_ne_one {z : ℂ} (hz : z ∈ strip) : z ≠ 1 := by
  intro h
  have := (mem_strip.mp hz).2
  rw [h, Complex.one_re] at this
  exact lt_irrefl _ this

theorem strip_one_sub_ne_one {z : ℂ} (hz : z ∈ strip) : 1 - z ≠ 1 := by
  intro h
  have h0 : z = 0 := by linear_combination -h
  have := (mem_strip.mp hz).1
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl _ this

theorem strip_ne_neg_nat {s : ℂ} (hs : s ∈ strip) (n : ℕ) : s ≠ -n := by
  intro h
  have h1 : s.re = -(n:ℝ) := by rw [h]; simp
  have h2 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith [(mem_strip.mp hs).1]

theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_preconnected : IsPreconnected strip := by
  have : Convex ℝ strip := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  exact this.isPreconnected

theorem line_eq (t : ℝ) : line t = ((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [line]

theorem continuous_line : Continuous line := by
  have : line = fun t : ℝ => ((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := funext line_eq
  rw [this]; fun_prop

theorem continuous_zl : Continuous fun t => riemannZeta (line t) := by
  rw [continuous_iff_continuousAt]; intro t
  exact (differentiableAt_riemannZeta (strip_ne_one (line_mem_strip t))).continuousAt.comp
    continuous_line.continuousAt

theorem high_eq (b : ℝ) : high b = {t | Real.exp b < ‖riemannZeta (line t)‖} := by
  ext t
  simp only [high, mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1⟩
    exact (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr h0)).mp h1
  · intro h
    have hpos : 0 < ‖riemannZeta (line t)‖ := (Real.exp_pos b).trans h
    exact ⟨norm_pos_iff.mp hpos, (Real.lt_log_iff_exp_lt hpos).mpr h⟩

theorem high_sq (b : ℝ) : high b = {t | Real.exp (2*b) < ‖riemannZeta (line t)‖ ^ 2} := by
  rw [high_eq]; ext t; simp only [mem_setOf_eq]
  have : Real.exp (2*b) = Real.exp b ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  rw [this, sq_lt_sq₀ (Real.exp_pos b).le (norm_nonneg _)]

theorem isOpen_high (b : ℝ) : IsOpen (high b) := by
  rw [high_eq]; exact isOpen_lt continuous_const (continuous_norm.comp continuous_zl)

/-! ## Finiteness of zeros and analytic orders -/

theorem zeros_finite (a b : ℝ) : {z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}.Finite := by
  have hK : IsCompact (Complex.reProdIm (Icc (0:ℝ) 1) (Icc a b)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (hK.inter_riemannZetaZeros_finite).subset ?_
  rintro z ⟨hz, hi, h0⟩
  refine ⟨⟨⟨(mem_strip.mp hz).1.le, (mem_strip.mp hz).2.le⟩, hi⟩, h0⟩

theorem zeta_order_ne_top {z : ℂ} (hz : z ≠ 1) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h20 : analyticOrderAt riemannZeta 2 = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h2)
  refine analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected (x := 2)
    (by norm_num) hz ?_
  rw [h20]; exact ENat.zero_ne_top

theorem zeta_orderNat_pos {z : ℂ} (hz : z ≠ 1) (h0 : riemannZeta z = 0) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  have han : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz
  have hne : analyticOrderAt riemannZeta z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨han, h0⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (zeta_order_ne_top hz)
  rw [← hn] at hne
  have hn0 : n ≠ 0 := fun h => hne (by simp [h])
  unfold analyticOrderNatAt
  rw [← hn, ENat.toNat_coe]
  omega

theorem weight_support_finite (t : ℝ) : (Function.support (weight riemannZeta t)).Finite := by
  have hfin := zeros_finite t t
  have hinj : Set.InjOn (fun x : ℝ => (⟨x, t⟩ : ℂ))
      ((fun x : ℝ => (⟨x, t⟩ : ℂ)) ⁻¹' {z ∈ strip | z.im ∈ Icc t t ∧ riemannZeta z = 0}) := by
    intro x _ y _ hxy
    exact congrArg Complex.re hxy
  refine (hfin.preimage hinj).subset ?_
  intro x hx
  simp only [Function.mem_support, weight] at hx
  split_ifs at hx with hxs
  · refine ⟨hxs, ⟨le_rfl, le_rfl⟩, ?_⟩
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hx
  · exact absurd rfl hx

theorem countAt_pos {t : ℝ} {z : ℂ} (hz : z ∈ strip) (hzt : z.im = t)
    (h0 : riemannZeta z = 0) : 1 ≤ countAt riemannZeta t := by
  subst hzt
  have hz' : 0 < z.re ∧ z.re < 1 := hz
  have hw : weight riemannZeta z.im z.re = analyticOrderNatAt riemannZeta z := by
    show (if 0 < z.re ∧ z.re < 1 then analyticOrderNatAt riemannZeta ⟨z.re, z.im⟩ else 0) = _
    rw [if_pos hz']
  calc 1 ≤ analyticOrderNatAt riemannZeta z := zeta_orderNat_pos (strip_ne_one hz) h0
    _ = weight riemannZeta z.im z.re := hw.symm
    _ ≤ countAt riemannZeta z.im :=
      single_le_finsum z.re (weight_support_finite z.im) (fun j => Nat.zero_le _)

theorem Zset_finite (lo hi : ℝ) :
    {t | t ∈ Ioo lo hi ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0}.Finite := by
  refine ((zeros_finite lo hi).image Complex.im).subset ?_
  rintro t ⟨ht, z, hz, hzt, h0⟩
  refine ⟨z, ⟨hz, ?_, h0⟩, hzt⟩
  rw [hzt]; exact ⟨ht.1.le, ht.2.le⟩

theorem Cset_finite (lo hi : ℝ) :
    {t | t ∈ Ioo lo hi ∧ riemannZeta (line t) = 0}.Finite :=
  (Zset_finite lo hi).subset (fun t ht => ⟨ht.1, line t, line_mem_strip t, rfl, ht.2⟩)

/-! ## Overlap positivity and activity -/

theorem pos_overlap (E U : Set ℝ) (t0 ε : ℝ) (hε : 0 < ε)
    (hsub : Ioo (t0 - ε) (t0 + ε) ⊆ U ∩ E) : 0 < overlap E U ε := by
  have hs : Ioo (t0 - ε) t0 ⊆ {t | t ∈ U ∧ t + ε ∈ U ∧ t ∈ E ∧ t + ε ∈ E} := by
    intro t ht
    have h1 : t ∈ Ioo (t0 - ε) (t0 + ε) := ⟨ht.1, by linarith [ht.2]⟩
    have h2 : t + ε ∈ Ioo (t0 - ε) (t0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨(hsub h1).1, (hsub h2).1, (hsub h1).2, (hsub h2).2⟩
  have : 0 < volume (Ioo (t0 - ε) t0) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact this.trans_le (measure_mono hs)

theorem active_iff (lo hi h : ℝ) : active (Ioo lo hi) h ↔ (Ioo lo hi ∩ high h).Nonempty := by
  constructor
  · rintro ⟨d, _, hpos⟩
    unfold overlap at hpos
    obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨t, ht.1, ht.2.2.1⟩
  · rintro ⟨t0, ht0⟩
    have hO : IsOpen (Ioo lo hi ∩ high h) := isOpen_Ioo.inter (isOpen_high h)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t0 ht0
    rw [Real.ball_eq_Ioo] at hball
    exact ⟨ε, hε, pos_overlap _ _ t0 ε hε hball⟩

theorem exists_active (lo hi : ℝ) (hlt : lo < hi) : ∃ h, active (Ioo lo hi) h := by
  obtain ⟨t, htW, htC⟩ := ((Set.Ioo_infinite hlt).diff (Cset_finite lo hi)).nonempty
  have hne : riemannZeta (line t) ≠ 0 := fun h0 => htC ⟨htW, h0⟩
  refine ⟨Real.log ‖riemannZeta (line t)‖ - 1, (active_iff lo hi _).mpr ⟨t, htW, hne, ?_⟩⟩
  linarith

/-! ## The fitting function `ζ(s) ζ(1-s)` -/

/-- The candidate field `ζ(s) ζ(1 - s)`. -/
noncomputable def F0 (s : ℂ) : ℂ := riemannZeta s * riemannZeta (1 - s)

/-- The factor in the functional equation `ζ(1 - s) = u(s) ζ(s)`. -/
noncomputable def u (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

theorem zeta_one_sub_strip {s : ℂ} (hs : s ∈ strip) :
    riemannZeta (1 - s) = u s * riemannZeta s := by
  rw [riemannZeta_one_sub (strip_ne_neg_nat hs) (strip_ne_one hs)]
  rfl

theorem u_differentiableAt {s : ℂ} (hs : s ∈ strip) : DifferentiableAt ℂ u s := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl hpi)
  have h2 : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s (strip_ne_neg_nat hs)
  have h3 : DifferentiableAt ℂ (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * s / 2)) s := by
    fun_prop
  exact (((differentiableAt_const 2).mul h1).mul h2).mul h3

theorem u_analytic : AnalyticOnNhd ℂ u strip :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (u_differentiableAt hs).differentiableWithinAt)
    isOpen_strip

theorem u_ne_zero {s : ℂ} (hs : s ∈ strip) : u s ≠ 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold u
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_)
    (Complex.Gamma_ne_zero (strip_ne_neg_nat hs))) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  · rw [Complex.cos_ne_zero_iff]
    intro k hk
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h' : (Real.pi : ℂ) * (s - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact hπ h0
    · have hsk : s.re = 2 * (k:ℝ) + 1 := by
        have := congrArg Complex.re (sub_eq_zero.mp h0)
        simpa using this
      have a1 := (mem_strip.mp hs).1
      have a2 := (mem_strip.mp hs).2
      rw [hsk] at a1 a2
      have k1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
      have k2 : k < 0 := by exact_mod_cast (show (k:ℝ) < 0 by linarith)
      omega

theorem F0_analytic : AnalyticOnNhd ℂ F0 strip := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_strip
  have hd1 := differentiableAt_riemannZeta (strip_ne_one hz)
  have hd2 : DifferentiableAt ℂ (fun s => riemannZeta (1 - s)) z :=
    (differentiableAt_riemannZeta (strip_one_sub_ne_one hz)).comp z
      ((differentiableAt_const 1).sub differentiableAt_id)
  exact (hd1.mul hd2).differentiableWithinAt

theorem one_sub_line (t : ℝ) : 1 - line t = conj (line t) := by
  apply Complex.ext <;> simp [line] <;> norm_num

theorem F0_line (t : ℝ) : F0 (line t) = ((‖riemannZeta (line t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [F0, one_sub_line, riemannZeta_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem fits_F0 (W : Set ℝ) (h : ℝ) : fits W h F0 := by
  refine ⟨F0_analytic, fun t => by rw [F0_line, Complex.ofReal_im], ?_⟩
  intro b _ U _ _ d _
  have : {t | Real.exp (2*b) < (F0 (line t)).re} = high b := by
    rw [high_sq]; ext t; simp only [mem_setOf_eq, F0_line, Complex.ofReal_re]
  rw [this]

theorem F0_order (z : ℂ) (hz : z ∈ strip) :
    analyticOrderNatAt F0 z = 2 * analyticOrderNatAt riemannZeta z := by
  have hz1 : z ≠ 1 := strip_ne_one hz
  have hζ : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hz1
  have hu : AnalyticAt ℂ u z := u_analytic z hz
  have hg : AnalyticAt ℂ (u * riemannZeta) z := hu.mul hζ
  have heq : F0 =ᶠ[𝓝 z] (riemannZeta * (u * riemannZeta)) := by
    filter_upwards [isOpen_strip.mem_nhds hz] with s hs
    simp only [F0, Pi.mul_apply, zeta_one_sub_strip hs]
  have hu0 : analyticOrderAt u z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr (u_ne_zero hz))
  have h1 : analyticOrderAt F0 z = analyticOrderAt riemannZeta z + analyticOrderAt riemannZeta z := by
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul hζ hg, analyticOrderAt_mul hu hζ, hu0,
      zero_add]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (zeta_order_ne_top hz1)
  simp only [analyticOrderNatAt, h1, ← hn]
  rw [← Nat.cast_add, ENat.toNat_coe, ENat.toNat_coe]
  ring

/-! ## Uniqueness of the fitting function -/

theorem no_split (W : Set ℝ) (hW : IsOpen W) (P Q : ℝ → ℝ) (hP : Continuous P)
    (hQ : Continuous Q) (t0 c : ℝ) (ht0 : t0 ∈ W) (h1 : Q t0 < c) (h2 : c < P t0) :
    ∃ U : Set ℝ, IsOpen U ∧ U ⊆ W ∧ ∃ d : ℝ, 0 < d ∧
      overlap {t | c < P t} U d ≠ overlap {t | c < Q t} U d := by
  have hO : IsOpen (W ∩ {t | c < P t} ∩ {t | Q t < c}) :=
    (hW.inter (isOpen_lt continuous_const hP)).inter (isOpen_lt hQ continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO t0 ⟨⟨ht0, h2⟩, h1⟩
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨Ioo (t0 - ε) (t0 + ε), isOpen_Ioo, fun t ht => (hball ht).1.1, ε, hε, ?_⟩
  have hpos : 0 < overlap {t | c < P t} (Ioo (t0 - ε) (t0 + ε)) ε :=
    pos_overlap _ _ t0 ε hε (fun t ht => ⟨ht, (hball ht).1.2⟩)
  have hzero : overlap {t | c < Q t} (Ioo (t0 - ε) (t0 + ε)) ε = 0 := by
    unfold overlap
    refine measure_mono_null ?_ measure_empty
    rintro t ⟨htU, -, htE, -⟩
    exact absurd (show c < Q t from htE) (not_lt.mpr (hball htU).2.le)
  rw [hzero]; exact hpos.ne'

theorem fit_eq_on (W : Set ℝ) (hW : IsOpen W) (h : ℝ) (F : ℂ → ℂ) (hF : fits W h F)
    (t0 : ℝ) (ht0 : t0 ∈ W) (hg : Real.exp (2*h) < ‖riemannZeta (line t0)‖ ^ 2) :
    F (line t0) = F0 (line t0) := by
  obtain ⟨hFa, hFim, hFo⟩ := hF
  have hGc : Continuous fun t => (F (line t)).re :=
    Complex.continuous_re.comp
      (hFa.continuousOn.comp_continuous continuous_line (fun t => line_mem_strip t))
  have hgc : Continuous fun t => ‖riemannZeta (line t)‖ ^ 2 :=
    (continuous_norm.comp continuous_zl).pow 2
  have key : ∀ c, Real.exp (2*h) < c → ∀ U, IsOpen U → U ⊆ W → ∀ d, 0 < d →
      overlap {t | c < (F (line t)).re} U d =
        overlap {t | c < ‖riemannZeta (line t)‖ ^ 2} U d := by
    intro c hc U hU hUW d hd
    have hcpos : 0 < c := (Real.exp_pos _).trans hc
    have hb : Real.exp (2 * (Real.log c / 2)) = c := by
      have : 2 * (Real.log c / 2) = Real.log c := by ring
      rw [this, Real.exp_log hcpos]
    have hhb : h ≤ Real.log c / 2 := by
      have : 2*h < Real.log c := (Real.lt_log_iff_exp_lt hcpos).mpr hc
      linarith
    have := hFo (Real.log c / 2) hhb U hU hUW d hd
    rw [hb, high_sq, hb] at this
    exact this
  have hGg : (F (line t0)).re = ‖riemannZeta (line t0)‖ ^ 2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc1 : (F (line t0)).re < (max (F (line t0)).re (Real.exp (2*h)) +
          ‖riemannZeta (line t0)‖ ^ 2) / 2 := by
        have := le_max_left (F (line t0)).re (Real.exp (2*h))
        have := max_lt hlt hg
        linarith
      have hc2 : (max (F (line t0)).re (Real.exp (2*h)) + ‖riemannZeta (line t0)‖ ^ 2) / 2 <
          ‖riemannZeta (line t0)‖ ^ 2 := by
        have := max_lt hlt hg
        linarith
      have hc3 : Real.exp (2*h) < (max (F (line t0)).re (Real.exp (2*h)) +
          ‖riemannZeta (line t0)‖ ^ 2) / 2 := by
        have := le_max_right (F (line t0)).re (Real.exp (2*h))
        have := max_lt hlt hg
        linarith
      obtain ⟨U, hU, hUW, d, hd, hne'⟩ := no_split W hW _ _ hgc hGc t0 _ ht0 hc1 hc2
      exact hne' (key _ hc3 U hU hUW d hd).symm
    · have hc1 : ‖riemannZeta (line t0)‖ ^ 2 <
          (‖riemannZeta (line t0)‖ ^ 2 + (F (line t0)).re) / 2 := by linarith
      have hc2 : (‖riemannZeta (line t0)‖ ^ 2 + (F (line t0)).re) / 2 < (F (line t0)).re := by
        linarith
      have hc3 : Real.exp (2*h) < (‖riemannZeta (line t0)‖ ^ 2 + (F (line t0)).re) / 2 := by
        linarith
      obtain ⟨U, hU, hUW, d, hd, hne'⟩ := no_split W hW _ _ hGc hgc t0 _ ht0 hc1 hc2
      exact hne' (key _ hc3 U hU hUW d hd)
  apply Complex.ext
  · rw [F0_line, Complex.ofReal_re]; exact hGg
  · rw [F0_line, Complex.ofReal_im]; exact hFim t0

theorem fit_eq_F0 (lo hi h : ℝ) (hact : (Ioo lo hi ∩ high h).Nonempty) (F : ℂ → ℂ)
    (hF : fits (Ioo lo hi) h F) : EqOn F F0 strip := by
  obtain ⟨t0, ht0W, ht0h⟩ := hact
  have hV : IsOpen (Ioo lo hi ∩ high h) := isOpen_Ioo.inter (isOpen_high h)
  have hev : ∀ᶠ t in 𝓝 t0, t ∈ Ioo lo hi ∩ high h := hV.mem_nhds ⟨ht0W, ht0h⟩
  have hfreq : ∃ᶠ t in 𝓝[≠] t0, F (line t) = F0 (line t) := by
    refine (eventually_nhdsWithin_of_eventually_nhds hev).frequently.mono ?_
    rintro t ⟨htW, hth⟩
    rw [high_sq] at hth
    exact fit_eq_on _ isOpen_Ioo h F hF t htW hth
  have htend : Tendsto line (𝓝[≠] t0) (𝓝[≠] (line t0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact continuous_line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro heq
      exact ht (congrArg Complex.im heq)
  have hfz : ∃ᶠ z in 𝓝[≠] (line t0), F z = F0 z :=
    htend.frequently (p := fun z => F z = F0 z) hfreq
  exact hF.1.eqOn_of_preconnected_of_frequently_eq F0_analytic strip_preconnected
    (line_mem_strip t0) hfz

theorem countAt_fit (F : ℂ → ℂ) (hF : EqOn F F0 strip) (t : ℝ) :
    countAt F t = 2 * countAt riemannZeta t := by
  have hw : ∀ x, weight F t x = 2 * weight riemannZeta t x := by
    intro x
    simp only [weight]
    split_ifs with hx
    · have hz : (⟨x, t⟩ : ℂ) ∈ strip := hx
      have heq : F =ᶠ[𝓝 (⟨x, t⟩ : ℂ)] F0 := Filter.eventuallyEq_of_mem (isOpen_strip.mem_nhds hz) hF
      have : analyticOrderNatAt F ⟨x, t⟩ = analyticOrderNatAt F0 ⟨x, t⟩ := by
        simp only [analyticOrderNatAt, analyticOrderAt_congr heq]
      rw [this, F0_order _ hz]
    · rfl
  unfold countAt
  rw [mul_finsum' (weight riemannZeta t) 2 (weight_support_finite t)]
  exact finsum_congr hw

theorem recovered_fit (F : ℂ → ℂ) (hF : EqOn F F0 strip) :
    recovered F = countAt riemannZeta := by
  funext t
  unfold recovered
  rw [countAt_fit F hF t]
  omega

/-! ## Small radii -/

theorem eventually_disjoint (S : Finset ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (↑S : Set ℝ).PairwiseDisjoint (tube r) := by
  have : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (tube r x) (tube r y) := by
    rw [eventually_all_finset]; intro x _
    rw [eventually_all_finset]; intro y _
    by_cases hxy : x = y
    · exact Eventually.of_forall fun r h => absurd hxy h
    · have hpos : 0 < |x - y| / 2 := by
        have := abs_pos.mpr (sub_ne_zero.mpr hxy); linarith
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hpos)]
        with r hr _
      rw [Set.disjoint_left]
      intro t h1 h2
      simp only [tube, mem_Ioo] at h1 h2
      rcases abs_cases (x - y) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] at hr <;>
        linarith [h1.1, h1.2, h2.1, h2.2]
  filter_upwards [this] with r hr
  intro x hx y hy hxy
  exact hr x hx y hy hxy

theorem eventually_tubes_sub (lo hi h : ℝ) (C : Finset ℝ)
    (hC : ∀ x ∈ C, x ∈ Ioo lo hi ∧ riemannZeta (line x) = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), tubes C r ⊆ Ioo lo hi \ high h := by
  have : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ C, tube r x ⊆ Ioo lo hi \ high h := by
    rw [eventually_all_finset]; intro x hx
    obtain ⟨hxW, hx0⟩ := hC x hx
    have hO : IsOpen (Ioo lo hi ∩ {t | ‖riemannZeta (line t)‖ < Real.exp h}) :=
      isOpen_Ioo.inter (isOpen_lt (continuous_norm.comp continuous_zl) continuous_const)
    have hxO : x ∈ Ioo lo hi ∩ {t | ‖riemannZeta (line t)‖ < Real.exp h} := by
      refine ⟨hxW, ?_⟩
      show ‖riemannZeta (line x)‖ < Real.exp h
      rw [hx0, norm_zero]; exact Real.exp_pos h
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hxO
    rw [Real.ball_eq_Ioo] at hball
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)] with r hr
    intro t ht
    have ht' : t ∈ Ioo (x - ε) (x + ε) := by
      simp only [tube, mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨htW, htlow⟩ := hball ht'
    refine ⟨htW, fun hth => ?_⟩
    rw [high_eq] at hth
    exact absurd (show Real.exp h < ‖riemannZeta (line t)‖ from hth)
      (not_lt.mpr (show ‖riemannZeta (line t)‖ < Real.exp h from htlow).le)
  filter_upwards [this] with r hr
  exact iUnion₂_subset hr

/-! ## Assembly -/

theorem part1 (lo hi : ℝ) :
    ∃ Z C : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ Ioo lo hi ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) ∧
      (∀ t, t ∈ C ↔ t ∈ Ioo lo hi ∧ riemannZeta (line t) = 0) ∧
      ∀ h : ℝ, comparison (Ioo lo hi) h Z ∧ weightedComparison (Ioo lo hi) h Z ∧
        comparison (Ioo lo hi) h C ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ), (↑Z : Set ℝ).PairwiseDisjoint (tube r) ∧
          ∀ d : ℝ, margins (Ioo lo hi) h d + tents C r d ≤
            overlap (high h) (Ioo lo hi) d + volume (domain (Ioo lo hi) d) := by
  have hZ := Zset_finite lo hi
  have hC := Cset_finite lo hi
  refine ⟨hZ.toFinset, hC.toFinset, fun t => hZ.mem_toFinset, fun t => hC.mem_toFinset,
    fun h => ?_⟩
  have hE : MeasurableSet (high h) := (isOpen_high h).measurableSet
  refine ⟨comparison_of _ h _ hE, weighted_of _ h _ hE ?_, comparison_of _ h _ hE, ?_⟩
  · intro x hx
    obtain ⟨_, z, hz, hzx, h0⟩ := hZ.mem_toFinset.mp hx
    exact countAt_pos hz hzx h0
  · have hCx : ∀ x ∈ hC.toFinset, x ∈ Ioo lo hi ∧ riemannZeta (line x) = 0 :=
      fun x hx => hC.mem_toFinset.mp hx
    filter_upwards [eventually_disjoint hZ.toFinset, eventually_disjoint hC.toFinset,
      eventually_tubes_sub lo hi h hC.toFinset hCx] with r hZd hCd hsub
    refine ⟨hZd, fun d => ?_⟩
    rw [ie_identity _ _ hE d, ← tubes_pair_eq_tents hC.toFinset r d hCd]
    unfold margins
    exact add_le_add le_rfl (measure_mono fun t ht => ⟨hsub ht.1, hsub ht.2⟩)

theorem mainW (lo hi : ℝ) (hlt : lo < hi) :
    let W := Ioo lo hi
    (∃ Z C : Finset ℝ,
      (∀ t, t ∈ Z ↔ t ∈ W ∧ ∃ z ∈ strip, z.im = t ∧ riemannZeta z = 0) ∧
      (∀ t, t ∈ C ↔ t ∈ W ∧ riemannZeta (line t) = 0) ∧
      ∀ h : ℝ, comparison W h Z ∧ weightedComparison W h Z ∧ comparison W h C ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ), (↑Z : Set ℝ).PairwiseDisjoint (tube r) ∧
          ∀ d : ℝ, margins W h d + tents C r d ≤
            overlap (high h) W d + volume (domain W d)) ∧
    (∀ h, active W h ↔ (W ∩ high h).Nonempty) ∧
    (∃ h, active W h) ∧
    (montgomery (countAt riemannZeta) ↔
      ∃ h F, active W h ∧ fits W h F ∧ montgomery (recovered F)) ∧
    (∀ a b : ℝ, {z ∈ strip | z.im ∈ Icc a b ∧ riemannZeta z = 0}.Finite) ∧
    (∀ h, active W h →
      (∃ F, fits W h F) ∧
      (∀ F, fits W h F →
        (∀ b, high b = {t | Real.exp (2*b) < (F (line t)).re}) ∧
        (∀ t, countAt F t = 2 * countAt riemannZeta t) ∧
        (∀ K, pairs (countAt riemannZeta) W K = pairs (recovered F) W K)) ∧
      (montgomery (countAt riemannZeta) ↔ ∃ F, fits W h F ∧ montgomery (recovered F))) := by
  intro W
  have hrec0 : recovered F0 = countAt riemannZeta := recovered_fit F0 (fun _ _ => rfl)
  refine ⟨part1 lo hi, fun h => active_iff lo hi h, exists_active lo hi hlt, ?_, zeros_finite,
    fun h hact => ?_⟩
  · constructor
    · intro hm
      obtain ⟨h, hact⟩ := exists_active lo hi hlt
      exact ⟨h, F0, hact, fits_F0 _ h, by rwa [hrec0]⟩
    · rintro ⟨h, F, hact, hF, hm⟩
      rwa [recovered_fit F (fit_eq_F0 lo hi h ((active_iff lo hi h).mp hact) F hF)] at hm
  · have hne := (active_iff lo hi h).mp hact
    refine ⟨⟨F0, fits_F0 _ h⟩, fun F hF => ?_, ?_⟩
    · have hEq := fit_eq_F0 lo hi h hne F hF
      refine ⟨fun b => ?_, fun t => countAt_fit F hEq t, fun K => by rw [recovered_fit F hEq]⟩
      rw [high_sq]; ext t
      simp only [mem_setOf_eq, hEq (line_mem_strip t), F0_line, Complex.ofReal_re]
    · constructor
      · intro hm; exact ⟨F0, fits_F0 _ h, by rwa [hrec0]⟩
      · rintro ⟨F, hF, hm⟩
        rwa [recovered_fit F (fit_eq_F0 lo hi h hne F hF)] at hm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_396531.main := by
  intro T θ y hT _ _
  have hc : 0 < (Real.log T) ^ θ := Real.rpow_pos_of_pos (Real.log_pos hT) θ
  exact Sol.mainW (y - (Real.log T) ^ θ / 2) (y + (Real.log T) ^ θ / 2) (by linarith)
