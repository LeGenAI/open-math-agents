import OMAStatements.S_mo_435361_c2

namespace OMA.S_mo_435361_c2

open Real MeasureTheory

noncomputable section

/- The same quadratic expansion applies to planar distances and to
   projections of three-dimensional vectors. -/
section Moments

variable {E : Type} [MeasureSpace E]

private def moment (C : Set E) (f g : E → ℝ) : ℝ :=
  ∫ x in C, f x * g x

variable [TopologicalSpace E] [T2Space E] [OpensMeasurableSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)] {C : Set E}

private theorem compactInt (hC : IsCompact C) {f : E → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict C) :=
  (hf.continuousOn.integrableOn_compact (μ := volume) hC).integrable

set_option maxHeartbeats 400000 in
private theorem mix_square (hC : IsCompact C) {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ x in C, (a * f x + b * g x) ^ 2) =
      a ^ 2 * moment C f f + b ^ 2 * moment C g g + (2 * a * b) * moment C f g := by
  unfold moment
  calc
    _ = ∫ x in C, a ^ 2 * (f x * f x) + b ^ 2 * (g x * g x) +
          (2 * a * b) * (f x * g x) := by
      apply setIntegral_congr_fun hC.measurableSet
      intro x _
      ring
    _ = _ := by
      rw [integral_add, integral_add, integral_const_mul (a ^ 2),
        integral_const_mul (b ^ 2), integral_const_mul (2 * a * b)]
      all_goals
        apply compactInt hC
        fun_prop

set_option maxHeartbeats 400000 in
private theorem shift_moment (hC : IsCompact C) {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) {s t : ℝ}
    (hs : (∫ x in C, f x - s) = 0) (ht : (∫ x in C, g x - t) = 0) (u v : ℝ) :
    moment C (fun x => f x - u) (fun x => g x - v) =
      moment C (fun x => f x - s) (fun x => g x - t) + volume.real C * (u - s) * (v - t) := by
  unfold moment
  calc
    _ = ∫ x in C, (f x - s) * (g x - t) + (t - v) * (f x - s) +
          (s - u) * (g x - t) + (u - s) * (v - t) := by
      apply setIntegral_congr_fun hC.measurableSet
      intro x _
      ring
    _ = _ := by
      rw [integral_add, integral_add, integral_add, integral_const_mul (t - v),
        integral_const_mul (s - u), hs, ht, setIntegral_const, smul_eq_mul]
      · ring
      all_goals
        apply compactInt hC
        fun_prop

end Moments

/- Distinct representatives in the half-open interval give independent
   equations after the angle is doubled. -/
private theorem angle_system {a b u v : ℝ} (hu : u ∈ Set.Ico 0 (π / 2))
    (hv : v ∈ Set.Ico 0 (π / 2)) (huv : u < v)
    (h : a * cos (2 * u) + b * sin (2 * u) = 0)
    (k : a * cos (2 * v) + b * sin (2 * v) = 0) : a = 0 ∧ b = 0 := by
  have hd : sin (2 * v - 2 * u) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (x := 2 * v - 2 * u) (by linarith only [huv])
      (by linarith only [hu.1, hv.2])).ne'
  constructor
  · apply (mul_eq_zero_iff_right hd).mp
    rw [sin_sub]
    linear_combination sin (2 * v) * h - sin (2 * u) * k
  · apply (mul_eq_zero_iff_right hd).mp
    rw [sin_sub]
    linear_combination cos (2 * u) * k - cos (2 * v) * h

private def dx (p : ℝ × ℝ) : ℝ × ℝ → ℝ := fun x => x.1 - p.1
private def dy (p : ℝ × ℝ) : ℝ × ℝ → ℝ := fun x => x.2 - p.2

section Plane

variable {C : Set (ℝ × ℝ)}

private theorem inertia_formula (hC : IsCompact C) (p : ℝ × ℝ) (u : ℝ) :
    inertia C p u =
      (-sin u) ^ 2 * moment C (dx p) (dx p) + cos u ^ 2 * moment C (dy p) (dy p) +
        (2 * (-sin u) * cos u) * moment C (dx p) (dy p) := by
  have hx : Continuous (dx p) := by
    unfold dx
    fun_prop
  have hy : Continuous (dy p) := by
    unfold dy
    fun_prop
  rw [← mix_square hC hx hy (-sin u) (cos u)]
  unfold inertia dx dy
  apply setIntegral_congr_fun hC.measurableSet
  intro x _
  ring

private theorem pair_equation (hC : IsCompact C) (p : ℝ × ℝ) (u : ℝ) :
    inertia C p u = inertia C p (u + π / 2) ↔
      (moment C (dx p) (dx p) - moment C (dy p) (dy p)) * cos (2 * u) +
        (2 * moment C (dx p) (dy p)) * sin (2 * u) = 0 := by
  rw [inertia_formula hC, inertia_formula hC, sin_add_pi_div_two, cos_add_pi_div_two,
    cos_two_mul', sin_two_mul]
  constructor <;> intro h <;> linarith only [h]

private theorem many_iff (hC : IsCompact C) (p : ℝ × ℝ) :
    ManyPairs C p ↔
      moment C (dx p) (dx p) - moment C (dy p) (dy p) = 0 ∧
        2 * moment C (dx p) (dy p) = 0 := by
  constructor
  · rintro ⟨u, hu, v, hv, huv, h, k⟩
    rw [pair_equation hC] at h k
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact angle_system hu hv hlt h k
    · exact angle_system hv hu hgt k h
  · rintro ⟨h, k⟩
    have he (u : ℝ) : inertia C p u = inertia C p (u + π / 2) := by
      rw [pair_equation hC, h, k]
      ring
    exact ⟨0, ⟨le_rfl, pi_div_two_pos⟩, π / 4,
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
      by linarith [pi_pos], he 0, he (π / 4)⟩

private theorem centered_equations (hC : IsCompact C) (c p : ℝ × ℝ)
    (hx : (∫ x in C, x.1 - c.1) = 0) (hy : (∫ x in C, x.2 - c.2) = 0) :
    ManyPairs C p ↔
      (moment C (dx c) (dx c) + volume.real C * (p.1 - c.1) * (p.1 - c.1)) -
      (moment C (dy c) (dy c) + volume.real C * (p.2 - c.2) * (p.2 - c.2)) = 0 ∧
      2 * (moment C (dx c) (dy c) + volume.real C * (p.1 - c.1) * (p.2 - c.2)) = 0 := by
  rw [many_iff hC]
  unfold dx dy
  rw [shift_moment hC continuous_fst continuous_fst hx hx p.1 p.1,
    shift_moment hC continuous_snd continuous_snd hy hy p.2 p.2,
    shift_moment hC continuous_fst continuous_snd hx hy p.1 p.2]

private theorem center_integrals (hC : IsCompact C) :
    (∫ x in C, x.1 - (⨍ y in C, y).1) = 0 ∧
    (∫ x in C, x.2 - (⨍ y in C, y).2) = 0 := by
  have hz : (∫ x in C, x - (⨍ y in C, y)) = 0 :=
    setAverage_sub_setAverage (μ := volume) (s := C) hC.measure_ne_top (fun x => x)
  have hc : Continuous (fun x : ℝ × ℝ => x - (⨍ y in C, y)) := by fun_prop
  have hi : Integrable (fun x : ℝ × ℝ => x - (⨍ y in C, y)) (volume.restrict C) :=
    (hc.continuousOn.integrableOn_compact (μ := volume) hC).integrable
  constructor
  · exact (fst_integral hi).symm.trans (congrArg Prod.fst hz)
  · exact (snd_integral hi).symm.trans (congrArg Prod.snd hz)

private theorem area_ne_zero (hC : IsBody C) : volume.real C ≠ 0 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume hC.2.2).ne' hC.2.1.measure_ne_top).ne'

end Plane

/- Solve both real equations at once. The two signs may coincide. -/
private theorem complex_square_iff (x y a b : ℝ) :
    (x ^ 2 - y ^ 2 = a ∧ 2 * x * y = b) ↔
      (Complex.mk x y) ^ 2 = Complex.mk a b := by
  rw [pow_two (Complex.mk x y), Complex.mk_mul_mk]
  constructor
  · rintro ⟨hr, hi⟩
    apply Complex.ext
    · change x * x - y * y = a
      linarith only [hr]
    · change x * y + y * x = b
      linarith only [hi]
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    change x * x - y * y = a at hr
    change x * y + y * x = b at hi
    constructor <;> linarith only [hr, hi]

private theorem complex_diff_iff (p c : ℝ × ℝ) (z : ℂ) :
    Complex.mk (p.1 - c.1) (p.2 - c.2) = z ↔ p = c + (z.re, z.im) := by
  constructor
  · intro h
    have hr : p.1 - c.1 = z.re := congrArg Complex.re h
    have hi : p.2 - c.2 = z.im := congrArg Complex.im h
    apply Prod.ext
    · change p.1 = c.1 + z.re
      linarith only [hr]
    · change p.2 = c.2 + z.im
      linarith only [hi]
  · rintro rfl
    apply Complex.ext
    · change c.1 + z.re - c.1 = z.re
      ring
    · change c.2 + z.im - c.2 = z.im
      ring

private theorem two_roots (c : ℝ × ℝ) (a b : ℝ) :
    ∃ q : ℝ × ℝ, ∀ p : ℝ × ℝ,
      ((p.1 - c.1) ^ 2 - (p.2 - c.2) ^ 2 = a ∧
        2 * (p.1 - c.1) * (p.2 - c.2) = b) ↔ p = c + q ∨ p = c - q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.mk a b) (n := 2) (by norm_num)
  refine ⟨(z.re, z.im), fun p => ?_⟩
  rw [complex_square_iff, ← hz, sq_eq_sq_iff_eq_or_eq_neg, complex_diff_iff,
    complex_diff_iff, sub_eq_add_neg c (z.re, z.im)] <;> rfl

set_option maxHeartbeats 400000 in
private theorem planar_result (C : Set (ℝ × ℝ)) (hC : IsBody C) :
    ∃ q : ℝ × ℝ, ∀ p : ℝ × ℝ,
        ManyPairs C p ↔ p = (⨍ x in C, x) + q ∨ p = (⨍ x in C, x) - q := by
  let c := ⨍ x in C, x
  have hv := area_ne_zero hC
  obtain ⟨hx, hy⟩ := center_integrals hC.2.1
  obtain ⟨q, hq⟩ := two_roots c
    ((moment C (dy c) (dy c) - moment C (dx c) (dx c)) / volume.real C)
    (-(2 * moment C (dx c) (dy c)) / volume.real C)
  refine ⟨q, fun p => ?_⟩
  change ManyPairs C p ↔ p = c + q ∨ p = c - q
  rw [centered_equations hC.2.1 c p hx hy, ← hq p, eq_div_iff hv, eq_div_iff hv]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k]

/- Explicit product integrals for the two examples. -/
private def box2 (a : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-a) a ×ˢ Set.Icc (-1) 1

private theorem box_body {a : ℝ} (ha : 0 < a) : IsBody (box2 a) := by
  unfold box2
  have hx : Convex ℝ (Set.Icc (-a) a) := convex_Icc _ _
  have hy : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc _ _
  refine ⟨hx.prod hy, isCompact_Icc.prod isCompact_Icc, ?_⟩
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  refine ⟨(0, 0), ?_⟩
  change (-a < 0 ∧ 0 < a) ∧ ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 1)
  exact ⟨⟨by linarith, ha⟩, by norm_num⟩

private theorem box_symmetric (a : ℝ) : ∀ x ∈ box2 a, -x ∈ box2 a := by
  intro x hx
  change (-a ≤ x.1 ∧ x.1 ≤ a) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1) at hx
  change (-a ≤ -x.1 ∧ -x.1 ≤ a) ∧ (-1 ≤ -x.2 ∧ -x.2 ≤ 1)
  rcases hx with ⟨⟨h, k⟩, ⟨u, v⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem interval_first {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Icc (-a) a, x) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show -a ≤ a by linarith), integral_id]
  ring

private theorem interval_second {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Icc (-a) a, x * x) = 2 * a ^ 3 / 3 := by
  simp only [← pow_two]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show -a ≤ a by linarith), integral_pow]
  norm_num <;> ring

private theorem interval_mass {a : ℝ} (ha : 0 < a) :
    volume.real (Set.Icc (-a) a) = 2 * a := by
  rw [Real.volume_real_Icc_of_le (show -a ≤ a by linarith)]
  ring

private theorem box_integral (a : ℝ) (f g : ℝ → ℝ) :
    (∫ x in box2 a, f x.1 * g x.2) =
      (∫ x in Set.Icc (-a) a, f x) * (∫ y in Set.Icc (-1 : ℝ) 1, g y) := by
  unfold box2
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact setIntegral_prod_mul (μ := volume) (ν := volume) f g
    (Set.Icc (-a) a) (Set.Icc (-1) 1)

private theorem box_center {a : ℝ} (ha : 0 < a) :
    (∫ x in box2 a, x.1 - (0 : ℝ × ℝ).1) = 0 ∧
    (∫ x in box2 a, x.2 - (0 : ℝ × ℝ).2) = 0 := by
  have h := box_integral a (fun x => x) (fun _ => 1)
  have k := box_integral a (fun _ => 1) (fun x => x)
  change (∫ x in box2 a, x.1 - 0) = 0 ∧ (∫ x in box2 a, x.2 - 0) = 0
  simp only [mul_one, interval_first ha, zero_mul] at h
  simp only [one_mul, interval_first (show (0 : ℝ) < 1 by norm_num), mul_zero] at k
  simp only [sub_zero]
  exact ⟨h, k⟩

private theorem box_moments {a : ℝ} (ha : 0 < a) :
    moment (box2 a) (dx 0) (dx 0) = 4 * a ^ 3 / 3 ∧
    moment (box2 a) (dy 0) (dy 0) = 4 * a / 3 ∧
    moment (box2 a) (dx 0) (dy 0) = 0 := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h := box_integral a (fun x => x * x) (fun _ => 1)
  have k := box_integral a (fun _ => 1) (fun x => x * x)
  have j := box_integral a (fun x => x) (fun y => y)
  simp only [mul_one, interval_second ha, setIntegral_const, smul_eq_mul, interval_mass h1] at h
  simp only [one_mul, interval_second h1, setIntegral_const, smul_eq_mul, interval_mass ha] at k
  simp only [interval_first ha, zero_mul] at j
  have ex : dx 0 = fun x => x.1 := by
    funext x
    exact sub_zero x.1
  have ey : dy 0 = fun x => x.2 := by
    funext x
    exact sub_zero x.2
  rw [ex, ey]
  unfold moment
  refine ⟨?_, ?_, j⟩
  · rw [h]
    ring
  · rw [k]
    ring

private theorem box_equations {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    ManyPairs (box2 a) p ↔
      4 * a ^ 3 / 3 + 4 * a * p.1 * p.1 - (4 * a / 3 + 4 * a * p.2 * p.2) = 0 ∧
      2 * (4 * a * p.1 * p.2) = 0 := by
  obtain ⟨hx, hy⟩ := box_center ha
  obtain ⟨h, k, j⟩ := box_moments ha
  have hv : volume.real (box2 a) = 4 * a := by
    unfold box2
    rw [Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod, interval_mass ha,
      interval_mass (show (0 : ℝ) < 1 by norm_num)]
    ring
  rw [centered_equations (box_body ha).2.1 0 p hx hy, h, k, j, hv]
  have hx0 : (0 : ℝ × ℝ).1 = 0 := rfl
  have hy0 : (0 : ℝ × ℝ).2 = 0 := rfl
  simp only [hx0, hy0, sub_zero, zero_add]

private theorem box_two_iff (p : ℝ × ℝ) :
    ManyPairs (box2 2) p ↔ p = (0, 1) ∨ p = (0, -1) := by
  rw [box_equations (show (0 : ℝ) < 2 by norm_num)]
  constructor
  · rintro ⟨h, k⟩
    have hxy : p.1 * p.2 = 0 := by linarith only [k]
    have hx : p.1 = 0 := by
      rcases mul_eq_zero.mp hxy with hx | hy
      · exact hx
      · rw [hy] at h
        linarith only [h, sq_nonneg p.1]
    rw [hx] at h
    have hs : p.2 ^ 2 = (1 : ℝ) ^ 2 := by linarith only [h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy | hy
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Prod.ext hx hy)
  · rintro (rfl | rfl) <;> norm_num

private theorem two_inside :
    ∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ¬ ManyPairs C 0 ∧
        {p ∈ C | ManyPairs C p}.ncard = 2 := by
  refine ⟨box2 2, box_body (show (0 : ℝ) < 2 by norm_num), box_symmetric 2, ?_, ?_⟩
  · intro h
    rcases (box_two_iff 0).mp h with h | h
    · have he : (0 : ℝ) = 1 := congrArg Prod.snd h
      norm_num at he
    · have he : (0 : ℝ) = -1 := congrArg Prod.snd h
      norm_num at he
  · have he : {p ∈ box2 2 | ManyPairs (box2 2) p} = {(0, 1), (0, -1)} := by
      apply Set.ext
      intro p
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      change (p ∈ box2 2 ∧ ManyPairs (box2 2) p) ↔ _
      rw [box_two_iff]
      constructor
      · exact fun hp => hp.2
      · intro hp
        refine ⟨?_, hp⟩
        rcases hp with rfl | rfl <;> norm_num [box2, Set.mem_prod, Set.mem_Icc]
    rw [he]
    apply Set.ncard_pair
    intro h
    have he' : (1 : ℝ) = -1 := congrArg Prod.snd h
    norm_num at he'

private theorem none_inside :
    ∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ∀ p ∈ C, ¬ ManyPairs C p := by
  refine ⟨box2 3, box_body (show (0 : ℝ) < 3 by norm_num), box_symmetric 3, ?_⟩
  intro p hp h
  have hy : -1 ≤ p.2 ∧ p.2 ≤ 1 := hp.2
  have hb : 0 ≤ (p.2 + 1) * (1 - p.2) :=
    mul_nonneg (by linarith only [hy.1]) (by linarith only [hy.2])
  have he := ((box_equations (show (0 : ℝ) < 3 by norm_num) p).mp h).1
  linarith only [he, hb, sq_nonneg p.1]

/- A point on the line realizes the infimum at the scalar projection. -/
private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private def projection (P e : Space3) : Space3 → ℝ := fun x => inner ℝ (x - P) e

private def energy (C : Set Space3) (P e : Space3) :=
  moment C (projection P e) (projection P e)

private theorem projection_continuous (P e : Space3) : Continuous (projection P e) := by
  unfold projection
  fun_prop

private theorem distance_square (x P e : Space3) (he : ‖e‖ = 1) (t : ℝ) :
    dist x (P + t • e) ^ 2 =
      ‖x - P‖ ^ 2 - projection P e x ^ 2 + (t - projection P e x) ^ 2 := by
  rw [dist_eq_norm_sub, sub_add_eq_sub_sub, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  unfold projection
  ring

private theorem infimum_square (x P e : Space3) (he : ‖e‖ = 1) :
    (Metric.infDist x {y | ∃ t : ℝ, y = P + t • e}) ^ 2 =
      ‖x - P‖ ^ 2 - projection P e x * projection P e x := by
  let S := {y : Space3 | ∃ t : ℝ, y = P + t • e}
  have hp : P + projection P e x • e ∈ S := ⟨projection P e x, rfl⟩
  have hd : Metric.infDist x S = dist x (P + projection P e x • e) := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hp) ?_
    apply (Metric.le_infDist (show S.Nonempty from ⟨_, hp⟩)).mpr
    rintro y ⟨t, rfl⟩
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [distance_square x P e he, distance_square x P e he]
    linarith only [sq_nonneg (t - projection P e x)]
  change Metric.infDist x S ^ 2 = _
  rw [hd, distance_square x P e he]
  ring

private theorem line_formula {C : Set Space3} (hC : IsCompact C) (P e : Space3)
    (he : ‖e‖ = 1) :
    lineInertia C P e = (∫ x in C, ‖x - P‖ ^ 2) - energy C P e := by
  unfold lineInertia energy moment
  calc
    _ = ∫ x in C, ‖x - P‖ ^ 2 - projection P e x * projection P e x := by
      apply setIntegral_congr_fun hC.measurableSet
      intro x _
      exact infimum_square x P e he
    _ = _ := by
      have hn : Continuous (fun x : Space3 => ‖x - P‖ ^ 2) := by fun_prop
      have hp := projection_continuous P e
      exact integral_sub (compactInt hC hn) (compactInt hC (hp.mul hp))

/- Cyclically permuting the frame puts the desired pair in the first
   two slots. The third vector stays fixed during each rotation. -/
private def frame (a b c : Space3) : Prop :=
  inner ℝ a a = 1 ∧ inner ℝ b b = 1 ∧ inner ℝ c c = 1 ∧
    inner ℝ a b = 0 ∧ inner ℝ b c = 0 ∧ inner ℝ c a = 0

private theorem cycle_frame {a b c : Space3} (h : frame a b c) : frame b c a := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  exact ⟨hb, hc, ha, hbc, hca, hab⟩

private def combine (a b : Space3) (r s : ℝ) := r • a + s • b

set_option maxHeartbeats 400000 in
private theorem rotate_frame {a b c : Space3} (hf : frame a b c) (t : ℝ) :
    frame (combine a b (cos t) (sin t)) (combine a b (-sin t) (cos t)) c := by
  rcases hf with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hba : inner ℝ b a = 0 := (real_inner_comm a b).trans hab
  have hac : inner ℝ a c = 0 := (real_inner_comm c a).trans hca
  have hcb : inner ℝ c b = 0 := (real_inner_comm b c).trans hbc
  refine ⟨?_, ?_, hc, ?_, ?_, ?_⟩
  all_goals
    simp only [combine, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ha, hb, hab, hba, hbc, hcb, hac, hca]
    <;> linarith only [sin_sq_add_cos_sq t]

section Rotation

variable {C : Set Space3}

private theorem energy_mix (hC : IsCompact C) (P a b : Space3) (r s : ℝ) :
    energy C P (combine a b r s) =
      r ^ 2 * energy C P a + s ^ 2 * energy C P b +
        (2 * r * s) * moment C (projection P a) (projection P b) := by
  calc
    _ = ∫ x in C, (r * projection P a x + s * projection P b x) ^ 2 := by
      unfold energy moment
      apply setIntegral_congr_fun hC.measurableSet
      intro x _
      simp only [projection, combine, inner_add_right, real_inner_smul_right, pow_two]
    _ = _ := mix_square hC (projection_continuous P a) (projection_continuous P b) r s

private theorem rotation_sum (hC : IsCompact C) (P a b : Space3) (t : ℝ) :
    energy C P (combine a b (cos t) (sin t)) +
      energy C P (combine a b (-sin t) (cos t)) = energy C P a + energy C P b := by
  rw [energy_mix hC, energy_mix hC]
  linear_combination (energy C P a + energy C P b) * sin_sq_add_cos_sq t

private theorem rotation_value (hC : IsCompact C) (P a b : Space3) {m : ℝ}
    (hm : m ∈ Set.uIcc (energy C P a) (energy C P b)) :
    ∃ t : ℝ, energy C P (combine a b (cos t) (sin t)) = m := by
  let f := fun t : ℝ => energy C P (combine a b (cos t) (sin t))
  have hf : Continuous f := by
    simp only [f, energy_mix hC]
    fun_prop
  have h0 : f 0 = energy C P a := by
    dsimp only [f]
    rw [energy_mix hC, cos_zero, sin_zero]
    ring
  have h1 : f (π / 2) = energy C P b := by
    dsimp only [f]
    rw [energy_mix hC, cos_pi_div_two, sin_pi_div_two]
    ring
  have hi : m ∈ Set.uIcc (f 0) (f (π / 2)) := by
    rw [h0, h1]
    exact hm
  obtain ⟨t, _, ht⟩ :=
    intermediate_value_uIcc (a := 0) (b := π / 2) (f := f) hf.continuousOn hi
  exact ⟨t, ht⟩

private theorem rotate_to (hC : IsCompact C) (P : Space3) {a b c : Space3}
    (hf : frame a b c) {m : ℝ} (hm : m ∈ Set.uIcc (energy C P a) (energy C P b)) :
    ∃ u v : Space3, frame u v c ∧ energy C P u = m ∧
      energy C P u + energy C P v = energy C P a + energy C P b := by
  obtain ⟨t, ht⟩ := rotation_value hC P a b hm
  exact ⟨combine a b (cos t) (sin t), combine a b (-sin t) (cos t),
    rotate_frame hf t, ht, rotation_sum hC P a b t⟩

private theorem mean_between_two {x y m : ℝ} (h : x + y = 2 * m) :
    m ∈ Set.uIcc x y := by
  rcases le_total x m with hx | hx
  · exact Set.mem_uIcc_of_le hx (by linarith)
  · exact Set.mem_uIcc_of_ge (by linarith) hx

private theorem mean_between_three {x y z m : ℝ} (h : x + y + z = 3 * m) :
    m ∈ Set.uIcc x y ∨ m ∈ Set.uIcc y z := by
  rcases le_total x m with hx | hx
  · rcases le_total m y with hy | hy
    · exact Or.inl (Set.mem_uIcc_of_le hx hy)
    · exact Or.inr (Set.mem_uIcc_of_le hy (by linarith))
  · rcases le_total y m with hy | hy
    · exact Or.inl (Set.mem_uIcc_of_ge hy hx)
    · exact Or.inr (Set.mem_uIcc_of_ge (by linarith) hy)

private theorem equalize (hC : IsCompact C) (P : Space3) {a b c : Space3}
    (hf : frame a b c) {m : ℝ}
    (hs : energy C P a + energy C P b + energy C P c = 3 * m)
    (hm : m ∈ Set.uIcc (energy C P a) (energy C P b)) :
    ∃ u v w : Space3, frame u v w ∧
      energy C P u = m ∧ energy C P v = m ∧ energy C P w = m := by
  obtain ⟨u, v, huv, hu, hsum⟩ := rotate_to hC P hf hm
  have hr : energy C P v + energy C P c = 2 * m := by linarith only [hs, hu, hsum]
  obtain ⟨w, z, hwz, hw, hsum'⟩ :=
    rotate_to hC P (cycle_frame huv) (mean_between_two hr)
  exact ⟨w, z, u, hwz, hw, by linarith only [hr, hw, hsum'], hu⟩

private theorem equal_frame (hC : IsCompact C) (P : Space3) :
    ∃ (m : ℝ) (u v w : Space3), frame u v w ∧
      energy C P u = m ∧ energy C P v = m ∧ energy C P w = m := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h01 : (0 : Fin 3) ≠ 1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have h12 : (1 : Fin 3) ≠ 2 := by
    intro h
    have : (1 : ℕ) = 2 := congrArg Fin.val h
    omega
  have h20 : (2 : Fin 3) ≠ 0 := by
    intro h
    have : (2 : ℕ) = 0 := congrArg Fin.val h
    omega
  have hf : frame (b 0) (b 1) (b 2) :=
    ⟨b.inner_eq_one 0, b.inner_eq_one 1, b.inner_eq_one 2,
      b.inner_eq_zero h01, b.inner_eq_zero h12, b.inner_eq_zero h20⟩
  let m := (energy C P (b 0) + energy C P (b 1) + energy C P (b 2)) / 3
  have hs : energy C P (b 0) + energy C P (b 1) + energy C P (b 2) = 3 * m := by
    unfold m
    ring
  refine ⟨m, ?_⟩
  rcases mean_between_three hs with h | h
  · exact equalize hC P hf hs h
  · exact equalize hC P (cycle_frame hf) (by linarith only [hs]) h

end Rotation

set_option maxHeartbeats 400000 in
private theorem frame_orthonormal {a b c : Space3} (hf : frame a b c) :
    Orthonormal ℝ (![a, b, c] : Fin 3 → Space3) := by
  rcases hf with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hba : inner ℝ b a = 0 := (real_inner_comm a b).trans hab
  have hac : inner ℝ a c = 0 := (real_inner_comm c a).trans hca
  have hcb : inner ℝ c b = 0 := (real_inner_comm b c).trans hbc
  have ha' : ‖a‖ = 1 := by rw [norm_eq_sqrt_real_inner, ha, Real.sqrt_one]
  have hb' : ‖b‖ = 1 := by rw [norm_eq_sqrt_real_inner, hb, Real.sqrt_one]
  have hc' : ‖c‖ = 1 := by rw [norm_eq_sqrt_real_inner, hc, Real.sqrt_one]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ha, hb, hc, hab, hba, hbc, hcb, hac, hca, ha', hb', hc']

private theorem energy_basis {C : Set Space3} (hC : IsCompact C) (P : Space3) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ Space3) (m : ℝ), ∀ i, energy C P (e i) = m := by
  obtain ⟨m, a, b, c, hf, ha, hb, hc⟩ := equal_frame hC P
  let v : Fin 3 → Space3 := ![a, b, c]
  have ho : Orthonormal ℝ v := frame_orthonormal hf
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)).symm).ge
  refine ⟨OrthonormalBasis.mk ho hsp, m, ?_⟩
  intro i
  rw [OrthonormalBasis.coe_mk]
  fin_cases i <;> simp [v, ha, hb, hc]

private theorem spatial_result (C : Set Space3) (hC : IsBody C) (P : Space3) (_hP : P ∈ C) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ Space3,
      ∀ i j, lineInertia C P (e i) = lineInertia C P (e j) := by
  obtain ⟨e, m, he⟩ := energy_basis hC.2.1 P
  refine ⟨e, ?_⟩
  intro i j
  rw [line_formula hC.2.1 P (e i) (e.norm_eq_one i),
    line_formula hC.2.1 P (e j) (e.norm_eq_one j), he i, he j]

end

theorem main_proof :
    (∀ C : Set (ℝ × ℝ), IsBody C → ∃ q : ℝ × ℝ, ∀ p : ℝ × ℝ,
        ManyPairs C p ↔ p = (⨍ x in C, x) + q ∨ p = (⨍ x in C, x) - q) ∧
    (∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ¬ ManyPairs C 0 ∧
        {p ∈ C | ManyPairs C p}.ncard = 2) ∧
    (∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ∀ p ∈ C, ¬ ManyPairs C p) ∧
    (∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsBody C → ∀ P ∈ C,
        ∃ e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
          ∀ i j, lineInertia C P (e i) = lineInertia C P (e j)) := by
  exact ⟨planar_result, two_inside, none_inside, spatial_result⟩

end OMA.S_mo_435361_c2

theorem OMA.solution : type_of% @OMA.S_mo_435361_c2.main := OMA.S_mo_435361_c2.main_proof
