import OMAStatements.S_mo_77777

open MeasureTheory Set Filter Topology

namespace Sol

open OMA.S_mo_77777

-- Basic facts on `Q` and `F`

theorem Q_mem {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    Q a b u ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hu
  have hv0 : 0 ≤ (1 - u) ^ b⁻¹ := Real.rpow_nonneg (by linarith) _
  have hv1 : (1 - u) ^ b⁻¹ ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.mpr hb.le)
  show (1 - (1 - u) ^ b⁻¹) ^ a⁻¹ ∈ Icc (0:ℝ) 1
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.mpr ha.le)⟩

theorem Q_mono {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : v ≤ 1)
    (huv : u ≤ v) : Q a b u ≤ Q a b v := by
  have h1 : (1 - v) ^ b⁻¹ ≤ (1 - u) ^ b⁻¹ :=
    Real.rpow_le_rpow (by linarith) (by linarith) (inv_nonneg.mpr hb.le)
  have h2 : (1 - u) ^ b⁻¹ ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.mpr hb.le)
  show (1 - (1 - u) ^ b⁻¹) ^ a⁻¹ ≤ (1 - (1 - v) ^ b⁻¹) ^ a⁻¹
  exact Real.rpow_le_rpow (by linarith) (by linarith) (inv_nonneg.mpr ha.le)

theorem F_mono {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hxy : x ≤ y) : F a b x ≤ F a b y := by
  have h1 : x ^ a ≤ y ^ a := Real.rpow_le_rpow hx hxy ha.le
  have h2 : y ^ a ≤ 1 := Real.rpow_le_one (by linarith) hy ha.le
  have h3 : (1 - y ^ a) ^ b ≤ (1 - x ^ a) ^ b :=
    Real.rpow_le_rpow (by linarith) (by linarith) hb.le
  show 1 - (1 - x ^ a) ^ b ≤ 1 - (1 - y ^ a) ^ b
  linarith

theorem F_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0:ℝ) 1) :
    F a b x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x ^ a ≤ 1 := Real.rpow_le_one h0 h1 ha.le
  have h3 : 0 ≤ x ^ a := Real.rpow_nonneg h0 _
  have h4 : (1 - x ^ a) ^ b ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hb.le
  have h5 : 0 ≤ (1 - x ^ a) ^ b := Real.rpow_nonneg (by linarith) _
  show 1 - (1 - x ^ a) ^ b ∈ Icc (0:ℝ) 1
  constructor <;> linarith

theorem F_Q {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    F a b (Q a b u) = u := by
  obtain ⟨h0, h1⟩ := hu
  have hv1 : (1 - u) ^ b⁻¹ ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.mpr hb.le)
  have e1 : ((1 - (1 - u) ^ b⁻¹) ^ a⁻¹) ^ a = 1 - (1 - u) ^ b⁻¹ :=
    Real.rpow_inv_rpow (by linarith) ha.ne'
  have e2 : ((1 - u) ^ b⁻¹) ^ b = 1 - u := Real.rpow_inv_rpow (by linarith) hb.ne'
  show 1 - (1 - ((1 - (1 - u) ^ b⁻¹) ^ a⁻¹) ^ a) ^ b = u
  rw [e1, sub_sub_cancel, e2, sub_sub_cancel]

theorem Q_F {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc (0:ℝ) 1) :
    Q a b (F a b x) = x := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x ^ a ≤ 1 := Real.rpow_le_one h0 h1 ha.le
  have e1 : ((1 - x ^ a) ^ b) ^ b⁻¹ = 1 - x ^ a := Real.rpow_rpow_inv (by linarith) hb.ne'
  have e2 : (x ^ a) ^ a⁻¹ = x := Real.rpow_rpow_inv h0 ha.ne'
  have e3 : 1 - (1 - (1 - x ^ a) ^ b) = (1 - x ^ a) ^ b := sub_sub_cancel _ _
  have e4 : 1 - (1 - x ^ a) = x ^ a := sub_sub_cancel _ _
  show (1 - (1 - (1 - (1 - x ^ a) ^ b)) ^ b⁻¹) ^ a⁻¹ = x
  rw [e3, e1, e4, e2]

theorem Q_le_iff {a b u x : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) : Q a b u ≤ x ↔ u ≤ F a b x := by
  constructor
  · intro h
    have := F_mono ha hb (Q_mem ha hb hu).1 hx.2 h
    rwa [F_Q ha hb hu] at this
  · intro h
    have := Q_mono ha hb hu.1 (F_mem ha hb hx).2 h
    rwa [Q_F ha hb hx] at this

theorem Q_zero {a b : ℝ} (ha : 0 < a) : Q a b 0 = 0 := by
  show (1 - (1 - 0) ^ b⁻¹) ^ a⁻¹ = 0
  rw [sub_zero, Real.one_rpow, sub_self, Real.zero_rpow (inv_ne_zero ha.ne')]

theorem Q_one {a b : ℝ} (hb : 0 < b) : Q a b 1 = 1 := by
  show (1 - (1 - 1) ^ b⁻¹) ^ a⁻¹ = 1
  rw [sub_self, Real.zero_rpow (inv_ne_zero hb.ne'), sub_zero, Real.one_rpow]

-- Iterates

theorem Qn_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (Q a b)^[n] u ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact Q_mem ha hb ih

theorem Fn_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (F a b)^[n] x ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact F_mem ha hb ih

theorem Qn_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : v ≤ 1) (huv : u ≤ v) : (Q a b)^[n] u ≤ (Q a b)^[n] v := by
  induction n with
  | zero => exact huv
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Q_mono ha hb (Qn_mem ha hb n ⟨hu, huv.trans hv⟩).1
      (Qn_mem ha hb n ⟨hu.trans huv, hv⟩).2 ih

theorem Qn_le_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {u x : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (Q a b)^[n] u ≤ x ↔ u ≤ (F a b)^[n] x := by
  induction n generalizing u with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (Q_mem ha hb hu), Function.iterate_succ_apply']
    exact Q_le_iff ha hb hu (Fn_mem ha hb n hx)

theorem Qn_zero {a b : ℝ} (ha : 0 < a) (n : ℕ) : (Q a b)^[n] 0 = 0 :=
  Function.iterate_fixed (Q_zero ha) n

theorem Qn_one {a b : ℝ} (hb : 0 < b) (n : ℕ) : (Q a b)^[n] 1 = 1 :=
  Function.iterate_fixed (Q_one hb) n

-- Continuity

theorem Q_cont_param {X : Type*} [TopologicalSpace X] {α β g : X → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (hg : Continuous g)
    (hα0 : ∀ x, 0 < α x) (hβ0 : ∀ x, 0 < β x) :
    Continuous (fun x => Q (α x) (β x) (g x)) := by
  show Continuous (fun x => (1 - (1 - g x) ^ (β x)⁻¹) ^ (α x)⁻¹)
  exact (continuous_const.sub ((continuous_const.sub hg).rpow (hβ.inv₀ fun x => (hβ0 x).ne')
    fun x => Or.inr (inv_pos.mpr (hβ0 x)))).rpow (hα.inv₀ fun x => (hα0 x).ne')
    fun x => Or.inr (inv_pos.mpr (hα0 x))

theorem Q_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Continuous (Q a b) :=
  Q_cont_param (α := fun _ : ℝ => a) (β := fun _ : ℝ => b) (g := fun u => u)
    continuous_const continuous_const continuous_id (fun _ => ha) (fun _ => hb)

theorem Qn_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : Continuous ((Q a b)^[n]) :=
  (Q_cont ha hb).iterate n

theorem Qn_cont_param {X : Type*} [TopologicalSpace X] {α β : X → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (hα0 : ∀ x, 0 < α x) (hβ0 : ∀ x, 0 < β x)
    (n : ℕ) : Continuous (fun q : X × ℝ => (Q (α q.1) (β q.1))^[n] q.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact Q_cont_param (α := fun q : X × ℝ => α q.1) (β := fun q : X × ℝ => β q.1)
      (g := fun q : X × ℝ => (Q (α q.1) (β q.1))^[n] q.2)
      (hα.comp continuous_fst) (hβ.comp continuous_fst) ih
      (fun q => hα0 q.1) (fun q => hβ0 q.1)

-- The law

theorem vol_prob : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

theorem law_prob {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IsProbabilityMeasure (law a b n) := by
  haveI := vol_prob
  exact Measure.isProbabilityMeasure_map (Qn_cont ha hb n).measurable.aemeasurable

theorem law_cdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : (law a b n).real (Iic x) = (F a b)^[n] x := by
  have hm : Measurable ((Q a b)^[n]) := (Qn_cont ha hb n).measurable
  have hF := Fn_mem ha hb n hx
  have hset : (Q a b)^[n] ⁻¹' Iic x ∩ Icc 0 1 = Icc 0 ((F a b)^[n] x) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, (Qn_le_iff ha hb n ⟨h2, h3⟩ hx).1 h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(Qn_le_iff ha hb n ⟨h1, h2.trans hF.2⟩ hx).2 h2, h1, h2.trans hF.2⟩
  unfold law
  rw [measureReal_def, Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic), hset, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hF.1]

theorem law_moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    (∫ x, x^p ∂law a b n) = moment a b n p := by
  have hm : Measurable ((Q a b)^[n]) := (Qn_cont ha hb n).measurable
  unfold law moment
  rw [integral_map hm.aemeasurable (continuous_pow p).aestronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

-- Riemann sums

theorem riemann_bounds {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1)) {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ Finset.range N, g ((i:ℝ)/N)) / N ≤ ∫ u in (0:ℝ)..1, g u ∧
    ∫ u in (0:ℝ)..1, g u ≤ (∑ i ∈ Finset.range N, g ((i:ℝ)/N)) / N + (g 1 - g 0) / N := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hmono : MonotoneOn (fun t => g (t / N)) (Icc 0 (0 + (N:ℝ))) := by
    intro s hs t ht hst
    rw [zero_add] at hs ht
    apply hg
    · exact ⟨div_nonneg hs.1 hN'.le, (div_le_one hN').mpr hs.2⟩
    · exact ⟨div_nonneg ht.1 hN'.le, (div_le_one hN').mpr ht.2⟩
    · exact div_le_div_of_nonneg_right hst hN'.le
  have hint : ∫ x in (0:ℝ)..0 + N, g (x / N) = N * ∫ u in (0:ℝ)..1, g u := by
    rw [zero_add, intervalIntegral.integral_comp_div g hN'.ne', zero_div,
      div_self hN'.ne', smul_eq_mul]
  have h1 : ∑ i ∈ Finset.range N, g ((0 + (i:ℝ)) / N) ≤ ∫ x in (0:ℝ)..0 + N, g (x / N) :=
    hmono.sum_le_integral
  have h2 : ∫ x in (0:ℝ)..0 + N, g (x / N) ≤
      ∑ i ∈ Finset.range N, g ((0 + ((i + 1 : ℕ):ℝ)) / N) :=
    hmono.integral_le_sum
  rw [hint] at h1 h2
  simp only [zero_add] at h1 h2
  have e1 : ∑ i ∈ Finset.range (N+1), g ((i:ℝ)/N) =
      ∑ i ∈ Finset.range N, g ((i:ℝ)/N) + g 1 := by
    rw [Finset.sum_range_succ, div_self hN'.ne']
  have e2 : ∑ i ∈ Finset.range (N+1), g ((i:ℝ)/N) =
      ∑ i ∈ Finset.range N, g (((i + 1 : ℕ):ℝ)/N) + g 0 := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_div]
  constructor
  · rw [div_le_iff₀ hN']; linarith
  · rw [← add_div, le_div_iff₀ hN']; linarith

theorem g_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    MonotoneOn (fun u => ((Q a b)^[n] u)^p) (Icc 0 1) := by
  intro u hu v hv huv
  exact pow_le_pow_left₀ (Qn_mem ha hb n hu).1 (Qn_mono ha hb n hu.1 hv.2 huv) p

theorem grid_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p N : ℕ) (hN : 0 < N) :
    grid a b n p N ≤ moment a b n p ∧ moment a b n p ≤ grid a b n p N + 1/N := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hr := riemann_bounds (g_mono ha hb n p) hN
  have h1 : grid a b n p N ≤ moment a b n p := hr.1
  have h2 : moment a b n p ≤ grid a b n p N +
      (((Q a b)^[n] 1)^p - ((Q a b)^[n] 0)^p) / N := hr.2
  have hg1 : ((Q a b)^[n] 1)^p = 1 := by rw [Qn_one hb n, one_pow]
  have hg0 : 0 ≤ ((Q a b)^[n] 0)^p := by rw [Qn_zero ha n]; exact pow_nonneg le_rfl p
  have h3 : (((Q a b)^[n] 1)^p - ((Q a b)^[n] 0)^p) / N ≤ 1 / N :=
    div_le_div_of_nonneg_right (by linarith) hN'.le
  exact ⟨h1, by linarith⟩

theorem grid_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p N : ℕ) :
    0 ≤ grid a b n p N := by
  unfold grid
  apply div_nonneg _ (Nat.cast_nonneg N)
  apply Finset.sum_nonneg
  intro i hi
  have hi' : i < N := Finset.mem_range.mp hi
  have hN : (0:ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le i) hi')
  have hmem : (i:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) hN.le, (div_le_one hN).mpr (by exact_mod_cast hi'.le)⟩
  exact pow_nonneg (Qn_mem ha hb n hmem).1 p

theorem moment_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) :
    0 ≤ moment a b n p ∧ moment a b n p ≤ 1 := by
  have hc : Continuous (fun u => ((Q a b)^[n] u)^p) := (Qn_cont ha hb n).pow p
  constructor
  · unfold moment
    apply intervalIntegral.integral_nonneg zero_le_one
    intro u hu
    exact pow_nonneg (Qn_mem ha hb n hu).1 p
  · have h := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable (μ := volume) 0 1)
      (continuous_const.intervalIntegrable (μ := volume) 0 1)
      (fun u hu => pow_le_one₀ (Qn_mem ha hb n hu).1 (Qn_mem ha hb n hu).2 :
        ∀ u ∈ Icc (0:ℝ) 1, ((Q a b)^[n] u)^p ≤ (1:ℝ))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
    exact h

theorem sum_range_double (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (2*N), f j = ∑ i ∈ Finset.range N, (f (2*i) + f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N+1) = 2*N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem riemann_double {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1)) {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ Finset.range N, g ((i:ℝ)/N)) / N ≤
      (∑ j ∈ Finset.range (2*N), g ((j:ℝ)/((2*N : ℕ):ℝ))) / ((2*N : ℕ):ℝ) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h2N : ((2*N : ℕ):ℝ) = 2 * N := by norm_num
  rw [sum_range_double (fun j => g ((j:ℝ)/((2*N : ℕ):ℝ))) N, h2N]
  have key : ∀ i ∈ Finset.range N, 2 * g ((i:ℝ)/N) ≤
      g (((2*i : ℕ):ℝ)/(2 * N)) + g (((2*i+1 : ℕ):ℝ)/(2*N)) := by
    intro i hi
    have hi1 : i + 1 ≤ N := Finset.mem_range.mp hi
    have hi2 : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi1
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have e1 : ((2*i : ℕ):ℝ)/(2 * N) = (i:ℝ)/N := by
      push_cast; exact mul_div_mul_left _ _ two_ne_zero
    have hle : g ((i:ℝ)/N) ≤ g (((2*i+1 : ℕ):ℝ)/(2*N)) := by
      have e2 : ((2*i+1 : ℕ):ℝ) = 2 * i + 1 := by norm_num
      rw [e2]
      apply hg
      · exact ⟨div_nonneg hi0 hN'.le, (div_le_one hN').mpr (by linarith)⟩
      · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      · rw [div_le_div_iff₀ hN' (by linarith)]; nlinarith
    rw [e1]; linarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum] at hsum
  rw [div_le_div_iff₀ hN' (by linarith)]
  have := mul_le_mul_of_nonneg_right hsum hN'.le
  nlinarith

theorem term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p m : ℕ) :
    0 ≤ term a b n p m := by
  have h := riemann_double (g_mono ha hb n p) (pow_pos (by norm_num : (0:ℕ) < 2) m)
  have e : (2:ℕ)^(m+1) = 2 * 2^m := pow_succ' 2 m
  unfold term grid
  rw [e]
  linarith

theorem term_hasSum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n p : ℕ) (hp : 0 < p) :
    HasSum (term a b n p) (moment a b n p) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (term_nonneg ha hb n p)]
  have hpart : ∀ M, ∑ m ∈ Finset.range M, term a b n p m = grid a b n p (2^M) := by
    intro M
    unfold term
    rw [Finset.sum_range_sub (fun k => grid a b n p (2^k)) M]
    have h0 : grid a b n p (2^0) = 0 := by
      unfold grid
      simp [Qn_zero ha n, zero_pow hp.ne']
    rw [h0, sub_zero]
  have hfun : (fun M => ∑ m ∈ Finset.range M, term a b n p m) =
      fun M => grid a b n p (2^M) := funext hpart
  rw [hfun]
  have hlim : Tendsto (fun M : ℕ => 1 / ((2^M : ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  have hlow : Tendsto (fun M : ℕ => moment a b n p - 1 / ((2^M : ℕ):ℝ)) atTop
      (𝓝 (moment a b n p)) := by
    have := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => moment a b n p) atTop (𝓝 (moment a b n p))).sub hlim
    rw [sub_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun M => ?_) (fun M => ?_)
  · have := (grid_bounds ha hb n p (2^M) (pow_pos (by norm_num) M)).2
    show moment a b n p - 1 / ((2^M : ℕ):ℝ) ≤ grid a b n p (2^M)
    linarith
  · exact (grid_bounds ha hb n p (2^M) (pow_pos (by norm_num) M)).1

theorem V_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n N : ℕ) (hN : 0 < N) :
    |V a b n - (grid a b n 2 N - (grid a b n 1 N)^2)| ≤ 2/N := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨h1, h2⟩ := grid_bounds ha hb n 2 N hN
  obtain ⟨h3, h4⟩ := grid_bounds ha hb n 1 N hN
  have hG1 := grid_nonneg ha hb n 1 N
  have hM1 := (moment_mem ha hb n 1).2
  have hid : V a b n - (grid a b n 2 N - (grid a b n 1 N)^2) =
      (moment a b n 2 - grid a b n 2 N) -
        (moment a b n 1 - grid a b n 1 N) * (moment a b n 1 + grid a b n 1 N) := by
    unfold V; ring
  have hε : (0:ℝ) ≤ 1 / N := by positivity
  have k1 : (moment a b n 1 - grid a b n 1 N) * (moment a b n 1 + grid a b n 1 N) ≤
      (1 / N) * 2 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hε
  have k0 : 0 ≤ (moment a b n 1 - grid a b n 1 N) * (moment a b n 1 + grid a b n 1 N) :=
    mul_nonneg (by linarith) (by linarith)
  have he : (2:ℝ) / N = 2 * (1 / N) := by ring
  rw [hid, abs_le, he]
  constructor <;> linarith

theorem stats {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) : Stats a b n :=
  ⟨law_prob ha hb n, fun x hx => law_cdf ha hb n hx, fun p => law_moment ha hb n p,
    fun p hp => ⟨term_nonneg ha hb n p, term_hasSum ha hb n p hp⟩,
    fun N hN => ⟨fun p => grid_bounds ha hb n p N hN, V_bound ha hb n N hN⟩⟩

-- Monotonicity in the iteration

theorem Q_le_self {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (hu : u ∈ Icc (0:ℝ) 1) : Q a b u ≤ u := by
  obtain ⟨h0, h1⟩ := hu
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hai : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have e1 : 1 - u ≤ (1 - u) ^ b⁻¹ := Real.self_le_rpow_of_le_one (by linarith) (by linarith) hbi
  have e2 : (1 - u) ^ b⁻¹ ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (inv_nonneg.mpr hb.le)
  have e3 : (1 - (1 - u) ^ b⁻¹) ^ a⁻¹ ≤ 1 - (1 - u) ^ b⁻¹ :=
    Real.rpow_le_self_of_le_one (by linarith) (by linarith) hai
  show (1 - (1 - u) ^ b⁻¹) ^ a⁻¹ ≤ u
  linarith

theorem self_le_Q {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : 1 ≤ a) (hb1 : b ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) : u ≤ Q a b u := by
  obtain ⟨h0, h1⟩ := hu
  have hai : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hbi : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb1
  have e1 : (1 - u) ^ b⁻¹ ≤ 1 - u := Real.rpow_le_self_of_le_one (by linarith) (by linarith) hbi
  have e0 : 0 ≤ (1 - u) ^ b⁻¹ := Real.rpow_nonneg (by linarith) _
  have e3 : 1 - (1 - u) ^ b⁻¹ ≤ (1 - (1 - u) ^ b⁻¹) ^ a⁻¹ :=
    Real.self_le_rpow_of_le_one (by linarith) (by linarith) hai
  show u ≤ (1 - (1 - u) ^ b⁻¹) ^ a⁻¹
  linarith

theorem moment_succ_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (n p : ℕ) : moment a b (n+1) p ≤ moment a b n p := by
  unfold moment
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ((Qn_cont ha hb (n+1)).pow p).intervalIntegrable 0 1
  · exact ((Qn_cont ha hb n).pow p).intervalIntegrable 0 1
  · intro u hu
    rw [Function.iterate_succ_apply']
    exact pow_le_pow_left₀ (Q_mem ha hb (Qn_mem ha hb n hu)).1
      (Q_le_self ha hb ha1 hb1 (Qn_mem ha hb n hu)) p

theorem le_moment_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha1 : 1 ≤ a) (hb1 : b ≤ 1)
    (n p : ℕ) : moment a b n p ≤ moment a b (n+1) p := by
  unfold moment
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ((Qn_cont ha hb n).pow p).intervalIntegrable 0 1
  · exact ((Qn_cont ha hb (n+1)).pow p).intervalIntegrable 0 1
  · intro u hu
    rw [Function.iterate_succ_apply']
    exact pow_le_pow_left₀ (Qn_mem ha hb n hu).1
      (self_le_Q ha hb ha1 hb1 (Qn_mem ha hb n hu)) p

-- The case `b = 1`

theorem Q_b1 (a u : ℝ) : Q a 1 u = u ^ a⁻¹ := by
  show (1 - (1 - u) ^ (1:ℝ)⁻¹) ^ a⁻¹ = u ^ a⁻¹
  rw [inv_one, Real.rpow_one, sub_sub_cancel]

theorem Qn_b1 (a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : (Q a 1)^[n] u = u ^ ((a⁻¹)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Q_b1, ← Real.rpow_mul hu, pow_succ]

theorem moment_b1 {a : ℝ} (ha : 0 < a) (n p : ℕ) : moment a 1 n p = a^n / (a^n + p) := by
  have han : 0 < a^n := pow_pos ha n
  have hc : 0 ≤ (a⁻¹)^n * (p:ℝ) := by positivity
  unfold moment
  rw [intervalIntegral.integral_congr (g := fun u : ℝ => u ^ ((a⁻¹)^n * (p:ℝ))) ?_]
  · have hne : (a⁻¹)^n * (p:ℝ) + 1 ≠ 0 := by positivity
    have e : (a⁻¹)^n * (p:ℝ) + 1 = (a^n + p) / a^n := by
      rw [inv_pow, div_eq_mul_inv, add_mul, mul_inv_cancel₀ han.ne']; ring
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow hne, sub_zero, e,
      one_div_div]
  · intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    show ((Q a 1)^[n] u)^p = u ^ ((a⁻¹)^n * (p:ℝ))
    rw [Qn_b1 a n hu.1, ← Real.rpow_natCast, ← Real.rpow_mul hu.1]

theorem V_b1 {a : ℝ} (ha : 0 < a) (n : ℕ) : V a 1 n = a^n / ((1+a^n)^2 * (2+a^n)) := by
  have hc : 0 < a^n := pow_pos ha n
  unfold V
  rw [moment_b1 ha, moment_b1 ha, div_pow, div_sub_div _ _ (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  ring

theorem V_b1_sign {a : ℝ} (ha : 0 < a) (n : ℕ) :
    V a 1 n ≤ V a 1 (n+1) ↔ 0 ≤ (a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1))) := by
  have hc : 0 < a^n := pow_pos ha n
  have hd : 0 < a^(n+1) := pow_pos ha (n+1)
  rw [V_b1 ha, V_b1 ha, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : a^(n+1) * ((1+a^n)^2 * (2+a^n)) - a^n * ((1+a^(n+1))^2 * (2+a^(n+1))) =
      a^n * ((a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1)))) := by
    ring
  constructor
  · intro h
    have : 0 ≤ a^n * ((a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1)))) := by linarith
    exact nonneg_of_mul_nonneg_right this hc
  · intro h
    have : 0 ≤ a^n * ((a-1) * (2 - a^n * a^(n+1) * (4 + a^n + a^(n+1)))) := mul_nonneg hc.le h
    linarith

-- Perturbation near `(4/5, 1)`

theorem moment_cont (n p : ℕ) :
    Continuous (fun z : ℝ × ℝ => moment (max z.1 (1/2)) (max z.2 (1/2)) n p) := by
  have h := (Qn_cont_param (α := fun z : ℝ × ℝ => max z.1 (1/2))
    (β := fun z : ℝ × ℝ => max z.2 (1/2))
    (continuous_fst.max continuous_const) (continuous_snd.max continuous_const)
    (fun z => lt_max_of_lt_right (by norm_num)) (fun z => lt_max_of_lt_right (by norm_num)) n).pow p
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (z : ℝ × ℝ) (u : ℝ) => ((Q (max z.1 (1/2)) (max z.2 (1/2)))^[n] u)^p) h 0 1

theorem V_cont (k : ℕ) :
    Continuous (fun z : ℝ × ℝ => V (max z.1 (1/2)) (max z.2 (1/2)) k) :=
  (moment_cont k 2).sub ((moment_cont k 1).pow 2)

theorem part4 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)),
    V z.1 z.2 1 < V z.1 z.2 2 ∧ V z.1 z.2 3 < V z.1 z.2 2 := by
  have m1 : max (4/5:ℝ) (1/2) = 4/5 := max_eq_left (by norm_num)
  have m2 : max (1:ℝ) (1/2) = 1 := max_eq_left (by norm_num)
  have h12 : V (max (4/5:ℝ) (1/2)) (max (1:ℝ) (1/2)) 1 <
      V (max (4/5:ℝ) (1/2)) (max (1:ℝ) (1/2)) 2 := by
    rw [m1, m2, V_b1 (by norm_num), V_b1 (by norm_num)]; norm_num
  have h32 : V (max (4/5:ℝ) (1/2)) (max (1:ℝ) (1/2)) 3 <
      V (max (4/5:ℝ) (1/2)) (max (1:ℝ) (1/2)) 2 := by
    rw [m1, m2, V_b1 (by norm_num), V_b1 (by norm_num)]; norm_num
  have e1 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)),
      V (max z.1 (1/2)) (max z.2 (1/2)) 1 < V (max z.1 (1/2)) (max z.2 (1/2)) 2 :=
    ContinuousAt.eventually_lt (x₀ := ((4/5:ℝ), (1:ℝ)))
      (V_cont 1).continuousAt (V_cont 2).continuousAt h12
  have e2 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)),
      V (max z.1 (1/2)) (max z.2 (1/2)) 3 < V (max z.1 (1/2)) (max z.2 (1/2)) 2 :=
    ContinuousAt.eventually_lt (x₀ := ((4/5:ℝ), (1:ℝ)))
      (V_cont 3).continuousAt (V_cont 2).continuousAt h32
  have e3 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)), (1/2:ℝ) < z.1 :=
    ContinuousAt.eventually_lt (x₀ := ((4/5:ℝ), (1:ℝ)))
      (f := fun _ : ℝ × ℝ => (1/2:ℝ)) (g := fun z : ℝ × ℝ => z.1)
      continuousAt_const continuous_fst.continuousAt (by norm_num)
  have e4 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((4/5:ℝ), (1:ℝ)), (1/2:ℝ) < z.2 :=
    ContinuousAt.eventually_lt (x₀ := ((4/5:ℝ), (1:ℝ)))
      (f := fun _ : ℝ × ℝ => (1/2:ℝ)) (g := fun z : ℝ × ℝ => z.2)
      continuousAt_const continuous_snd.continuousAt (by norm_num)
  filter_upwards [e1, e2, e3, e4] with z h1 h2 h3 h4
  rw [max_eq_left h3.le, max_eq_left h4.le] at h1 h2
  exact ⟨h1, h2⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  refine ⟨?_, ?_, Sol.part4⟩
  · intro a b ha hb
    refine ⟨fun n => Sol.stats ha hb n, fun ha1 hb1 p => ?_, fun ha1 hb1 p => ?_⟩
    · exact antitone_nat_of_succ_le (fun n => Sol.moment_succ_le ha hb ha1 hb1 n p)
    · exact monotone_nat_of_le_succ (fun n => Sol.le_moment_succ ha hb ha1 hb1 n p)
  · intro a ha n
    exact ⟨fun p => Sol.moment_b1 ha n p, Sol.V_b1 ha n, Sol.V_b1_sign ha n⟩
