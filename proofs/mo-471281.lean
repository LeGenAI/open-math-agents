import OMAStatements.S_mo_471281
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction

namespace Sol

open OMA.S_mo_471281

/-! Elementary sums driven by atoms `N · B(t ∧ u)` -/

noncomputable def itoA {Ω : Type*} {m d : ℕ} {ι : Type*} [Fintype ι]
    (B : ℝ → Ω → (Fin m → ℝ)) (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (ω : Ω) :
    Fin d → ℝ :=
  ∑ r, (N r).mulVec (B (min t (u r)) ω)

noncomputable def evalA {d m : ℕ} {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) (s : ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  ∑ r, if 0 < s ∧ s ≤ u r then N r else 0

theorem itoA_apply {Ω : Type*} {m d : ℕ} {ι : Type*} [Fintype ι]
    (B : ℝ → Ω → (Fin m → ℝ)) (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (ω : Ω)
    (i : Fin d) : itoA B u N t ω i = ∑ r, ∑ j, N r i j * B (min t (u r)) ω j := by
  simp [itoA, Matrix.mulVec, dotProduct, Finset.sum_apply]

theorem evalA_apply {d m : ℕ} {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) (s : ℝ) (i : Fin d) (j : Fin m) :
    evalA u N s i j = ∑ r, N r i j * (Ioc 0 (u r)).indicator (1 : ℝ → ℝ) s := by
  simp only [evalA, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : 0 < s ∧ s ≤ u r
  · have h' : s ∈ Ioc 0 (u r) := h
    simp [h, Set.indicator_of_mem h']
  · have h' : s ∉ Ioc 0 (u r) := h
    simp [h, Set.indicator_of_notMem h']

theorem itoA_measurable_gen {Ω : Type*} {m0 : MeasurableSpace Ω} {m d : ℕ}
    {B : ℝ → Ω → (Fin m → ℝ)} {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) {t : ℝ} (hBm : ∀ r, Measurable (B (min t (u r)))) :
    Measurable (itoA B u N t) := by
  refine measurable_pi_lambda _ fun i => ?_
  simp_rw [itoA_apply]
  exact Finset.measurable_sum _ fun r _ => Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp (hBm r)).const_mul _

theorem min_tt (t a b : ℝ) : min (min t a) (min t b) = min (min a b) t :=
  le_antisymm
    (le_min (le_min ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) ((min_le_left _ _).trans (min_le_left _ _)))
    (le_min (le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_left _ _)))
      (le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))))

theorem continuous_euclidSq {d : ℕ} : Continuous (fun v : Fin d → ℝ => euclidSq v) := by
  unfold euclidSq
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2

theorem euclidSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclidSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem frobSq_nonneg {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem itoA_cont_t {Ω : Type*} {m d : ℕ} {B : ℝ → Ω → (Fin m → ℝ)} {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ) (ω : Ω) (hc : Continuous fun t => B t ω) :
    Continuous fun t => itoA B u N t ω := by
  refine continuous_pi fun i => ?_
  simp_rw [itoA_apply]
  exact continuous_finset_sum _ fun r _ => continuous_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (hc.comp (continuous_id.min continuous_const)))

theorem ind_mul (a b s : ℝ) :
    (Ioc 0 a).indicator (1 : ℝ → ℝ) s * (Ioc 0 b).indicator 1 s =
      (Ioc 0 (min a b)).indicator 1 s := by
  by_cases ha : s ∈ Ioc 0 a <;> by_cases hb : s ∈ Ioc 0 b
  · have : s ∈ Ioc 0 (min a b) := ⟨ha.1, le_min ha.2 hb.2⟩
    simp [Set.indicator_of_mem ha, Set.indicator_of_mem hb, Set.indicator_of_mem this]
  · have : s ∉ Ioc 0 (min a b) := fun h => hb ⟨h.1, h.2.trans (min_le_right _ _)⟩
    simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem this]
  · have : s ∉ Ioc 0 (min a b) := fun h => ha ⟨h.1, h.2.trans (min_le_left _ _)⟩
    simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem this]
  · have : s ∉ Ioc 0 (min a b) := fun h => ha ⟨h.1, h.2.trans (min_le_left _ _)⟩
    simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem this]

theorem integral_ind (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, (Ioc 0 c).indicator (1 : ℝ → ℝ) s = min c t := by
  rw [integral_indicator_one measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc]
  have : Ioc 0 c ∩ Icc 0 t = Ioc 0 (min c t) := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2⟩, h1.le, h4⟩
  rw [this, Real.volume_real_Ioc_of_le (le_min hc ht), sub_zero]

theorem iso_rhs {d m : ℕ} {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, frobSq (evalA u N s) =
      ∑ i, ∑ j, ∑ r, ∑ r', N r i j * N r' i j * min (min (u r) (u r')) t := by
  have hint : ∀ r r' (c : ℝ), Integrable
      (fun s => c * (Ioc 0 (min (u r) (u r'))).indicator (1 : ℝ → ℝ) s)
      (volume.restrict (Icc 0 t)) := by
    intro r r' c
    exact ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul c
  have e : ∀ s, frobSq (evalA u N s) = ∑ i, ∑ j, ∑ r, ∑ r',
      N r i j * N r' i j * (Ioc 0 (min (u r) (u r'))).indicator (1 : ℝ → ℝ) s := by
    intro s
    simp only [frobSq, evalA_apply, sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [← ind_mul]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => hint r r' _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun r' _ => hint r r' _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => hint r r' _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun r' _ => hint r r' _]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [integral_const_mul, integral_ind _ _ (le_min (hu r) (hu r')) ht]

/-! Part 1. Brownian motion basics -/

section BM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : ℝ → MeasurableSpace Ω} {m : ℕ} {B : ℝ → Ω → (Fin m → ℝ)}

theorem B_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) {t : ℝ}
    (ht : 0 ≤ t) : Measurable (B t) :=
  (hB.adapted t ht).mono (hF.le t) le_rfl

theorem Bc_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin m) : Measurable (fun ω => B t ω j) :=
  (measurable_pi_apply j).comp (B_meas hF hB ht)

theorem Bc_memLp (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin m) : MemLp (fun ω => B t ω j) 2 P := by
  have h := hB.integrable_increment_mul 0 t le_rfl ht j j
  simp only [hB.zero, Pi.zero_apply, sub_zero] at h
  rw [memLp_two_iff_integrable_sq (Bc_meas hF hB ht j).aestronglyMeasurable]
  simpa [sq] using h

theorem orth (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) {s r u : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) {Y : Ω → ℝ} (hY : Measurable[ℱ s] Y) (j : Fin m) :
    ∫ ω, Y ω * (B (min r u) ω j - B (min s u) ω j) ∂P = 0 := by
  rcases le_or_gt u s with hus | hsu
  · have h1 : min r u = u := min_eq_right (hus.trans hsr)
    have h2 : min s u = u := min_eq_right hus
    simp [h1, h2]
  · have h2 : min s u = s := min_eq_left hsu.le
    have hsv : s ≤ min r u := le_min hsr hsu.le
    rw [h2]
    have hind := hB.indep_increments s (min r u) hs hsv
    have hX : Measurable[MeasurableSpace.comap (fun ω => B (min r u) ω - B s ω) inferInstance]
        (fun ω => B (min r u) ω j - B s ω j) := by
      exact (measurable_pi_apply j).comp (comap_measurable (fun ω => B (min r u) ω - B s ω))
    have hindep : IndepFun Y (fun ω => B (min r u) ω j - B s ω j) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hY.comap_le)
        hX.comap_le
    rw [hindep.integral_fun_mul_eq_mul_integral (hY.mono (hF.le s) le_rfl).aestronglyMeasurable
      ((Bc_meas hF hB (hs.trans hsv) j).sub (Bc_meas hF hB hs j)).aestronglyMeasurable,
      hB.mean_zero s (min r u) hs hsv j, mul_zero]

theorem covB_le (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (j k : Fin m) :
    ∫ ω, B u ω j * B v ω k ∂P = if j = k then u else 0 := by
  have hv : 0 ≤ v := hu.trans huv
  have e : (fun ω => B u ω j * B v ω k) = fun ω => B u ω j * B u ω k +
      B u ω j * (B (min v v) ω k - B (min u v) ω k) := by
    funext ω; rw [min_self, min_eq_left huv]; ring
  have h1 : Integrable (fun ω => B u ω j * B u ω k) P :=
    (Bc_memLp hF hB hu j).integrable_mul (Bc_memLp hF hB hu k)
  have h2 : Integrable (fun ω => B u ω j * (B (min v v) ω k - B (min u v) ω k)) P :=
    (Bc_memLp hF hB hu j).integrable_mul
      ((Bc_memLp hF hB (le_min hv hv) k).sub (Bc_memLp hF hB (le_min hu hv) k))
  have hY : Measurable[ℱ u] (fun ω => B u ω j) := (measurable_pi_apply j).comp (hB.adapted u hu)
  have h0 : ∫ ω, B u ω j * (B (min v v) ω k - B (min u v) ω k) ∂P = 0 := orth hF hB hu huv hY k
  rw [e, integral_add h1 h2, h0, add_zero]
  have h := hB.cov_increment 0 u le_rfl hu j k
  simpa [hB.zero] using h

theorem covB (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (j k : Fin m) :
    ∫ ω, B u ω j * B v ω k ∂P = if j = k then min u v else 0 := by
  rcases le_total u v with h | h
  · rw [covB_le hF hB hu h, min_eq_left h]
  · rw [show (fun ω => B u ω j * B v ω k) = fun ω => B v ω k * B u ω j from
      funext fun ω => mul_comm _ _, covB_le hF hB hv h, min_eq_right h]
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk, Ne.symm hjk]

variable {d : ℕ}

theorem itoA_coord_memLp (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    MemLp (fun ω => itoA B u N t ω i) 2 P := by
  simp_rw [itoA_apply]
  exact memLp_finsetSum _ fun r _ => memLp_finsetSum _ fun j _ =>
    (Bc_memLp hF hB (le_min ht (hu r)) j).const_mul _

theorem itoA_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) : Measurable (itoA B u N t) :=
  itoA_measurable_gen u N fun r => B_meas hF hB (le_min ht (hu r))

theorem itoA_adapted (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) : Measurable[ℱ t] (itoA B u N t) :=
  itoA_measurable_gen (m0 := ℱ t) u N fun r =>
    (hB.adapted _ (le_min ht (hu r))).mono (hF.mono _ _ (min_le_left _ _)) le_rfl

theorem euclidSq_itoA_integrable (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => euclidSq (itoA B u N t ω)) P := by
  show Integrable (fun ω => ∑ i, (itoA B u N t ω i) ^ 2) P
  exact integrable_finsetSum _ fun i _ => (itoA_coord_memLp hF hB u N hu ht i).integrable_sq

theorem iso_lhs (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, euclidSq (itoA B u N t ω) ∂P =
      ∑ i, ∑ j, ∑ r, ∑ r', N r i j * N r' i j * min (min (u r) (u r')) t := by
  have hX : ∀ r j, MemLp (fun ω => B (min t (u r)) ω j) 2 P := fun r j =>
    Bc_memLp hF hB (le_min ht (hu r)) j
  have hint : ∀ r r' j k (c : ℝ),
      Integrable (fun ω => c * (B (min t (u r)) ω j * B (min t (u r')) ω k)) P :=
    fun r r' j k c => ((hX r j).integrable_mul (hX r' k)).const_mul c
  have e : ∀ ω i, (itoA B u N t ω i) ^ 2 = ∑ r, ∑ r', ∑ j, ∑ k,
      N r i j * N r' i k * (B (min t (u r)) ω j * B (min t (u r')) ω k) := by
    intro ω i
    rw [itoA_apply, sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hcoord : ∀ i, ∫ ω, (itoA B u N t ω i) ^ 2 ∂P =
      ∑ j, ∑ r, ∑ r', N r i j * N r' i j * min (min (u r) (u r')) t := by
    intro i
    simp_rw [e _ i]
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint r r' j k _]
    have step : ∀ r r', ∫ ω, ∑ j, ∑ k,
        N r i j * N r' i k * (B (min t (u r)) ω j * B (min t (u r')) ω k) ∂P =
        ∑ j, N r i j * N r' i j * min (min (u r) (u r')) t := by
      intro r r'
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint r r' j k _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hint r r' j k _]
      simp_rw [integral_const_mul]
      simp_rw [covB hF hB (le_min ht (hu r)) (le_min ht (hu r')), mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, min_tt]
    rw [Finset.sum_congr rfl fun r _ => (integral_finsetSum _ fun r' _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint r r' j k _)]
    simp_rw [step]
    exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm
  show ∫ ω, ∑ i, (itoA B u N t ω i) ^ 2 ∂P = _
  rw [integral_finsetSum _ fun i _ => (itoA_coord_memLp hF hB u N hu ht i).integrable_sq]
  exact Finset.sum_congr rfl fun i _ => hcoord i

theorem iso (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, euclidSq (itoA B u N t ω) ∂P = ∫ s in Icc 0 t, frobSq (evalA u N s) := by
  rw [iso_lhs hF hB u N hu ht, iso_rhs u N hu ht]

theorem orth_ito (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {τ T' : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T') {Y : Ω → ℝ}
    (hY : Measurable[ℱ τ] Y) (hY2 : MemLp Y 2 P) (i : Fin d) :
    ∫ ω, Y ω * (itoA B u N T' ω i - itoA B u N τ ω i) ∂P = 0 := by
  have e : ∀ ω, Y ω * (itoA B u N T' ω i - itoA B u N τ ω i) = ∑ r, ∑ j,
      N r i j * (Y ω * (B (min T' (u r)) ω j - B (min τ (u r)) ω j)) := by
    intro ω
    rw [itoA_apply, itoA_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [e]
  have hint : ∀ r j, Integrable (fun ω =>
      N r i j * (Y ω * (B (min T' (u r)) ω j - B (min τ (u r)) ω j))) P := fun r j =>
    (hY2.integrable_mul ((Bc_memLp hF hB (le_min (hτ.trans hτT) (hu r)) j).sub
      (Bc_memLp hF hB (le_min hτ (hu r)) j))).const_mul _
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun j _ => hint r j]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [integral_finsetSum _ fun j _ => hint r j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul, orth hF hB hτ hτT hY j, mul_zero]

theorem step_ineq (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {τ T' : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T') {A : Set Ω}
    (hA : MeasurableSet[ℱ τ] A) :
    ∫ ω in A, euclidSq (itoA B u N τ ω) ∂P ≤ ∫ ω in A, euclidSq (itoA B u N T' ω) ∂P := by
  have hT' : 0 ≤ T' := hτ.trans hτT
  have hAm : MeasurableSet A := hF.le τ A hA
  have hcross : ∀ i, ∫ ω in A, itoA B u N τ ω i * (itoA B u N T' ω i - itoA B u N τ ω i) ∂P
      = 0 := by
    intro i
    rw [← integral_indicator hAm]
    have : (A.indicator fun ω => itoA B u N τ ω i * (itoA B u N T' ω i - itoA B u N τ ω i)) =
        fun ω => A.indicator (fun ω => itoA B u N τ ω i) ω *
          (itoA B u N T' ω i - itoA B u N τ ω i) := by
      funext ω; by_cases h : ω ∈ A <;> simp [h]
    rw [this]
    exact orth_ito hF hB u N hu hτ hτT
      (((measurable_pi_apply i).comp (itoA_adapted hF hB u N hu hτ)).indicator hA)
      ((itoA_coord_memLp hF hB u N hu hτ i).indicator hAm) i
  have hint1 : ∀ i, Integrable (fun ω =>
      itoA B u N τ ω i * (itoA B u N T' ω i - itoA B u N τ ω i)) P := fun i =>
    (itoA_coord_memLp hF hB u N hu hτ i).integrable_mul
      ((itoA_coord_memLp hF hB u N hu hT' i).sub (itoA_coord_memLp hF hB u N hu hτ i))
  have hpt : ∀ ω, euclidSq (itoA B u N τ ω) +
      2 * ∑ i, itoA B u N τ ω i * (itoA B u N T' ω i - itoA B u N τ ω i) ≤
      euclidSq (itoA B u N T' ω) := by
    intro ω
    simp only [euclidSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (itoA B u N T' ω i - itoA B u N τ ω i)]
  have hI1 := euclidSq_itoA_integrable hF hB u N hu hτ
  have hI2 := euclidSq_itoA_integrable hF hB u N hu hT'
  have hI3 : Integrable (fun ω => 2 * ∑ i, itoA B u N τ ω i *
      (itoA B u N T' ω i - itoA B u N τ ω i)) P :=
    (integrable_finsetSum _ fun i _ => hint1 i).const_mul 2
  calc ∫ ω in A, euclidSq (itoA B u N τ ω) ∂P
      = ∫ ω in A, (euclidSq (itoA B u N τ ω) + 2 * ∑ i, itoA B u N τ ω i *
          (itoA B u N T' ω i - itoA B u N τ ω i)) ∂P := by
        rw [integral_add hI1.integrableOn hI3.integrableOn, integral_const_mul,
          integral_finsetSum _ fun i _ => (hint1 i).integrableOn,
          Finset.sum_eq_zero fun i _ => hcross i, mul_zero, add_zero]
    _ ≤ ∫ ω in A, euclidSq (itoA B u N T' ω) ∂P :=
        setIntegral_mono (hI1.add hI3).integrableOn hI2.integrableOn hpt

theorem kolmo_finset (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {T' c : ℝ} (hT' : 0 ≤ T') (Pf : Finset ℝ)
    (hP : ∀ τ ∈ Pf, 0 ≤ τ ∧ τ ≤ T') :
    c * P.real {ω | ∃ τ ∈ Pf, c < euclidSq (itoA B u N τ ω)} ≤
      ∫ ω, euclidSq (itoA B u N T' ω) ∂P := by
  classical
  have hfm : ∀ τ, 0 ≤ τ → Measurable[ℱ τ] (fun ω => euclidSq (itoA B u N τ ω)) :=
    fun τ hτ => continuous_euclidSq.measurable.comp (itoA_adapted hF hB u N hu hτ)
  let A : ℝ → Set Ω := fun τ => {ω | c < euclidSq (itoA B u N τ ω)} ∩
    ⋂ τ' ∈ Pf.filter (· < τ), {ω | euclidSq (itoA B u N τ' ω) ≤ c}
  have hAm : ∀ τ ∈ Pf, MeasurableSet[ℱ τ] (A τ) := by
    intro τ hτ
    refine MeasurableSet.inter (hfm τ (hP τ hτ).1 measurableSet_Ioi) ?_
    refine Finset.measurableSet_biInter _ fun τ' hτ' => ?_
    rw [Finset.mem_filter] at hτ'
    exact ((hfm τ' (hP τ' hτ'.1).1).mono (hF.mono τ' τ hτ'.2.le) le_rfl) measurableSet_Iic
  have hAm' : ∀ τ ∈ Pf, MeasurableSet (A τ) := fun τ hτ => hF.le τ _ (hAm τ hτ)
  have hdisj : (Pf : Set ℝ).PairwiseDisjoint A := by
    intro τ1 h1 τ2 h2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω1 hω2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 : euclidSq (itoA B u N τ1 ω) ≤ c :=
        (Set.mem_iInter₂.mp hω2.2) τ1 (Finset.mem_filter.mpr ⟨h1, hlt⟩)
      exact (not_lt.mpr h3) hω1.1
    · have h3 : euclidSq (itoA B u N τ2 ω) ≤ c :=
        (Set.mem_iInter₂.mp hω1.2) τ2 (Finset.mem_filter.mpr ⟨h2, hlt⟩)
      exact (not_lt.mpr h3) hω2.1
  have hunion : {ω | ∃ τ ∈ Pf, c < euclidSq (itoA B u N τ ω)} = ⋃ τ ∈ Pf, A τ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨τ, hτ, hc⟩
      obtain ⟨τ0, hτ0, hmin⟩ := (Pf.filter (fun τ => c < euclidSq (itoA B u N τ ω))).exists_min_image
        id ⟨τ, Finset.mem_filter.mpr ⟨hτ, hc⟩⟩
      rw [Finset.mem_filter] at hτ0
      refine ⟨τ0, hτ0.1, hτ0.2, ?_⟩
      refine Set.mem_iInter₂.mpr fun τ' hτ' => ?_
      rw [Finset.mem_filter] at hτ'
      show euclidSq (itoA B u N τ' ω) ≤ c
      by_contra hcon
      push_neg at hcon
      have := hmin τ' (Finset.mem_filter.mpr ⟨hτ'.1, hcon⟩)
      exact absurd hτ'.2 (not_lt.mpr this)
    · rintro ⟨τ, hτ, hω⟩
      exact ⟨τ, hτ, hω.1⟩
  have hI : ∀ τ, 0 ≤ τ → Integrable (fun ω => euclidSq (itoA B u N τ ω)) P :=
    fun τ hτ => euclidSq_itoA_integrable hF hB u N hu hτ
  rw [hunion, measureReal_biUnion_finset hdisj hAm', Finset.mul_sum]
  calc ∑ τ ∈ Pf, c * P.real (A τ) ≤ ∑ τ ∈ Pf, ∫ ω in A τ, euclidSq (itoA B u N τ ω) ∂P :=
        Finset.sum_le_sum fun τ hτ => setIntegral_ge_of_const_le_real (hAm' τ hτ)
          (measure_ne_top _ _) (fun ω hω => hω.1.le) (hI τ (hP τ hτ).1).integrableOn
    _ ≤ ∑ τ ∈ Pf, ∫ ω in A τ, euclidSq (itoA B u N T' ω) ∂P :=
        Finset.sum_le_sum fun τ hτ => step_ineq hF hB u N hu (hP τ hτ).1 (hP τ hτ).2 (hAm τ hτ)
    _ = ∫ ω in ⋃ τ ∈ Pf, A τ, euclidSq (itoA B u N T' ω) ∂P :=
        (integral_biUnion_finset Pf (fun τ hτ => hAm' τ hτ) hdisj
          (fun τ _ => (hI T' hT').integrableOn)).symm
    _ ≤ ∫ ω, euclidSq (itoA B u N T' ω) ∂P :=
        setIntegral_le_integral (hI T' hT') (Eventually.of_forall fun ω => euclidSq_nonneg _)

theorem kolmo_cont (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) {T' c : ℝ} (hT' : 0 ≤ T') (hc : 0 < c) :
    P {ω | ∃ t ∈ Icc 0 T', c < euclidSq (itoA B u N t ω)} ≤
      ENNReal.ofReal ((∫ ω, euclidSq (itoA B u N T' ω) ∂P) / c) := by
  classical
  let Pn : ℕ → Finset ℝ := fun n => (Finset.range (2 ^ n + 1)).image (fun i : ℕ => T' * i / 2 ^ n)
  have hPn : ∀ n, ∀ τ ∈ Pn n, 0 ≤ τ ∧ τ ≤ T' := by
    intro n τ hτ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hτ
    rw [Finset.mem_range] at hi
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hi' : (i : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_succ_iff.mp hi
    constructor
    · positivity
    · rw [div_le_iff₀ h2]; nlinarith
  let E : ℕ → Set Ω := fun n => {ω | ∃ τ ∈ Pn n, c < euclidSq (itoA B u N τ ω)}
  have hmono : Monotone E := by
    refine monotone_nat_of_le_succ fun n ω hω => ?_
    obtain ⟨τ, hτ, hc⟩ := hω
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hτ
    refine ⟨T' * ((2 * i : ℕ) : ℝ) / 2 ^ (n + 1), Finset.mem_image.mpr ⟨2 * i, ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_range] at hi ⊢; rw [pow_succ]; omega
    · have : T' * ((2 * i : ℕ) : ℝ) / 2 ^ (n + 1) = T' * (i : ℝ) / 2 ^ n := by
        push_cast; rw [pow_succ]; field_simp
      rw [this]; exact hc
  have hsub : {ω | ∃ t ∈ Icc 0 T', c < euclidSq (itoA B u N t ω)} ⊆ ⋃ n, E n := by
    rintro ω ⟨t, ht, hct⟩
    have hcont : Continuous (fun s => euclidSq (itoA B u N s ω)) :=
      continuous_euclidSq.comp (itoA_cont_t u N ω (hB.continuous_paths ω))
    have hopen : IsOpen {s | c < euclidSq (itoA B u N s ω)} := isOpen_lt continuous_const hcont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t hct
    rcases eq_or_lt_of_le hT' with h0 | hpos
    · have ht0 : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      refine Set.mem_iUnion.mpr ⟨0, 0, Finset.mem_image.mpr ⟨0, by simp, by simp⟩, ?_⟩
      rw [← ht0]; exact hct
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hpos) (by norm_num : (1 / 2 : ℝ) < 1)
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      set i := ⌊t * 2 ^ n / T'⌋₊ with hi
      have hx1 : (i : ℝ) ≤ t * 2 ^ n / T' := Nat.floor_le (by have := ht.1; positivity)
      have hx2 : t * 2 ^ n / T' < i + 1 := Nat.lt_floor_add_one _
      have hiT : (i : ℝ) ≤ 2 ^ n := by
        refine hx1.trans ?_
        rw [div_le_iff₀ hpos]; nlinarith [ht.2]
      have hi2 : i < 2 ^ n + 1 := by
        have : (i : ℝ) < 2 ^ n + 1 := by linarith
        exact_mod_cast this
      refine Set.mem_iUnion.mpr ⟨n, T' * i / 2 ^ n, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi2, rfl⟩, ?_⟩
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      rw [le_div_iff₀ hpos] at hx1
      rw [div_lt_iff₀ hpos] at hx2
      have hle : T' * i / 2 ^ n ≤ t := by rw [div_le_iff₀ h2n]; nlinarith
      have hgt : t - T' / 2 ^ n < T' * i / 2 ^ n := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2n]; nlinarith
      have hsmall : T' / 2 ^ n < δ := by
        have : T' * (1 / 2) ^ n < δ := by rw [lt_div_iff₀ hpos] at hn; linarith
        calc T' / 2 ^ n = T' * (1 / 2) ^ n := by rw [one_div_pow]; ring
          _ < δ := this
      rw [abs_lt]; constructor <;> linarith
  calc P {ω | ∃ t ∈ Icc 0 T', c < euclidSq (itoA B u N t ω)} ≤ P (⋃ n, E n) := measure_mono hsub
    _ = ⨆ n, P (E n) := hmono.measure_iUnion
    _ ≤ _ := by
      refine iSup_le fun n => ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hc, mul_comm]
      exact kolmo_finset hF hB u N hu hT' (Pn n) (hPn n)

end BM

/-! Interval families, simple integrands, codes -/

theorem evalA_interval {d m n : ℕ} (a b : Fin n → ℝ) (M : Fin n → Matrix (Fin d) (Fin m) ℝ)
    (hab : ∀ r, 0 ≤ a r ∧ a r ≤ b r) (s : ℝ) :
    evalA (Sum.elim b a) (Sum.elim M (fun r => -M r)) s =
      ∑ r, if a r < s ∧ s ≤ b r then M r else 0 := by
  simp only [evalA, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨h0, h1⟩ := hab r
  by_cases hs0 : 0 < s
  · by_cases hsb : s ≤ b r
    · by_cases hsa : s ≤ a r
      · have : ¬ (a r < s) := not_lt.mpr hsa
        simp [hs0, hsb, hsa, this]
      · have : a r < s := lt_of_not_ge hsa
        simp [hs0, hsb, hsa, this]
    · have : ¬ s ≤ a r := fun h => hsb (h.trans h1)
      simp [hs0, hsb, this]
  · have h2 : ¬ (a r < s) := fun h => hs0 (lt_of_le_of_lt h0 h)
    simp [hs0, h2]

theorem itoA_interval {Ω : Type*} {m d n : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (a b : Fin n → ℝ)
    (M : Fin n → Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (ω : Ω) :
    itoA B (Sum.elim b a) (Sum.elim M (fun r => -M r)) t ω =
      ∑ r, (M r).mulVec (B (min t (b r)) ω - B (min t (a r)) ω) := by
  simp only [itoA, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_sub, Matrix.neg_mulVec, sub_eq_add_neg]

theorem itoA_comb {Ω : Type*} {m d : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (u1 : ι → ℝ) (N1 : ι → Matrix (Fin d) (Fin m) ℝ) (u2 : κ → ℝ)
    (N2 : κ → Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (ω : Ω) :
    itoA B (Sum.elim u1 u2) (Sum.elim N1 (fun r => -N2 r)) t ω =
      itoA B u1 N1 t ω - itoA B u2 N2 t ω := by
  simp only [itoA, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem evalA_comb {d m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (u1 : ι → ℝ)
    (N1 : ι → Matrix (Fin d) (Fin m) ℝ) (u2 : κ → ℝ) (N2 : κ → Matrix (Fin d) (Fin m) ℝ)
    (s : ℝ) :
    evalA (Sum.elim u1 u2) (Sum.elim N1 (fun r => -N2 r)) s = evalA u1 N1 s - evalA u2 N2 s := by
  unfold evalA
  rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  show (if 0 < s ∧ s ≤ u2 r then -N2 r else 0) = -(if 0 < s ∧ s ≤ u2 r then N2 r else 0)
  split_ifs <;> simp

section SI

variable {T : ℝ} {d m : ℕ}

noncomputable def siA (g : SimpleIntegrand T d m) (r : Fin g.pieces.length) : ℝ :=
  (g.pieces[r.1]).1
noncomputable def siB (g : SimpleIntegrand T d m) (r : Fin g.pieces.length) : ℝ :=
  (g.pieces[r.1]).2.1
noncomputable def siM (g : SimpleIntegrand T d m) (r : Fin g.pieces.length) :
    Matrix (Fin d) (Fin m) ℝ :=
  (g.pieces[r.1]).2.2

theorem si_valid (g : SimpleIntegrand T d m) (r : Fin g.pieces.length) :
    0 ≤ siA g r ∧ siA g r ≤ siB g r ∧ siB g r ≤ T :=
  g.valid _ (List.getElem_mem r.2)

theorem itoSum_eq {Ω : Type*} (g : SimpleIntegrand T d m) (B : ℝ → Ω → (Fin m → ℝ)) (t : ℝ)
    (ω : Ω) : g.itoSum B t ω =
      itoA B (Sum.elim (siB g) (siA g)) (Sum.elim (siM g) (fun r => -siM g r)) t ω := by
  rw [itoA_interval, SimpleIntegrand.itoSum, ← Fin.sum_univ_fun_getElem]
  rfl

theorem eval_eq (g : SimpleIntegrand T d m) (s : ℝ) :
    g.eval s = evalA (Sum.elim (siB g) (siA g)) (Sum.elim (siM g) (fun r => -siM g r)) s := by
  rw [evalA_interval _ _ _ (fun r => ⟨(si_valid g r).1, (si_valid g r).2.1⟩),
    SimpleIntegrand.eval, ← Fin.sum_univ_fun_getElem]
  rfl

end SI

abbrev Code (d m : ℕ) := Σ n : ℕ, (Fin n → ℚ × ℚ × (Fin d → Fin m → ℚ))

noncomputable def cA (T : ℝ) {d m : ℕ} (c : Code d m) (r : Fin c.1) : ℝ :=
  T * max 0 ((c.2 r).1 : ℝ)
noncomputable def cB (T : ℝ) {d m : ℕ} (c : Code d m) (r : Fin c.1) : ℝ :=
  max (cA T c r) (T * ((c.2 r).2.1 : ℝ))
noncomputable def cM {d m : ℕ} (c : Code d m) (r : Fin c.1) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j => ((c.2 r).2.2 i j : ℝ)
noncomputable def cU (T : ℝ) {d m : ℕ} (c : Code d m) : Fin c.1 ⊕ Fin c.1 → ℝ :=
  Sum.elim (cB T c) (cA T c)
noncomputable def cN {d m : ℕ} (c : Code d m) : Fin c.1 ⊕ Fin c.1 → Matrix (Fin d) (Fin m) ℝ :=
  Sum.elim (cM c) (fun r => -cM c r)

theorem cAB {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} (c : Code d m) (r : Fin c.1) :
    0 ≤ cA T c r ∧ cA T c r ≤ cB T c r :=
  ⟨mul_nonneg hT (le_max_left _ _), le_max_left _ _⟩

theorem cU_nonneg {T : ℝ} (hT : 0 ≤ T) {d m : ℕ} (c : Code d m) : ∀ r, 0 ≤ cU T c r := by
  rintro (r | r)
  · exact (cAB hT c r).1.trans (cAB hT c r).2
  · exact (cAB hT c r).1

theorem si_nonneg {T : ℝ} {d m : ℕ} (g : SimpleIntegrand T d m) :
    ∀ r, 0 ≤ Sum.elim (siB g) (siA g) r := by
  rintro (r | r)
  · exact (si_valid g r).1.trans (si_valid g r).2.1
  · exact (si_valid g r).1

/-! Square-integrable matrix functions on `[0, T]` -/

def L2M {d m : ℕ} (T : ℝ) (h : ℝ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ i j, MemLp (fun s => h s i j) 2 (volume.restrict (Icc 0 T))

theorem L2M.sub {d m : ℕ} {T : ℝ} {f g : ℝ → Matrix (Fin d) (Fin m) ℝ} (h1 : L2M T f)
    (h2 : L2M T g) : L2M T (fun s => f s - g s) := fun i j => (h1 i j).sub (h2 i j)

theorem L2M.integrableOn {d m : ℕ} {T : ℝ} {f : ℝ → Matrix (Fin d) (Fin m) ℝ} (h : L2M T f)
    {t : ℝ} (ht : t ≤ T) : IntegrableOn (fun s => frobSq (f s)) (Icc 0 t) := by
  have : IntegrableOn (fun s => frobSq (f s)) (Icc 0 T) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).integrable_sq
  exact IntegrableOn.mono_set this (Icc_subset_Icc_right ht)

theorem L2M_evalA {d m : ℕ} {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) (T : ℝ) : L2M T (evalA u N) := by
  intro i j
  simp_rw [evalA_apply]
  exact memLp_finsetSum _ fun r _ =>
    ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc).const_mul _

theorem L2M_of_bound {d m : ℕ} {T : ℝ} (h : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (hm : ∀ i j, Measurable fun s => h s i j) (K : ℝ) (hK : ∀ s i j, |h s i j| ≤ K) :
    L2M T h := fun i j =>
  MemLp.of_bound (hm i j).aestronglyMeasurable K
    (Eventually.of_forall fun s => (Real.norm_eq_abs _).trans_le (hK s i j))

theorem frob_tri {d m : ℕ} (A B C : Matrix (Fin d) (Fin m) ℝ) :
    frobSq (A - C) ≤ 2 * frobSq (A - B) + 2 * frobSq (B - C) := by
  simp only [frobSq, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (A i j - 2 * B i j + C i j)]

theorem frob_sub_comm {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    frobSq (A - B) = frobSq (B - A) := by
  simp only [frobSq, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem integral_frob_tri {d m : ℕ} {T t : ℝ} (ht : t ≤ T) {f g h : ℝ → Matrix (Fin d) (Fin m) ℝ}
    (hf : L2M T f) (hg : L2M T g) (hh : L2M T h) :
    ∫ s in Icc 0 t, frobSq (f s - h s) ≤
      2 * (∫ s in Icc 0 t, frobSq (f s - g s)) + 2 * ∫ s in Icc 0 t, frobSq (g s - h s) := by
  have h1 := ((hf.sub hg).integrableOn ht).const_mul 2
  have h2 := ((hg.sub hh).integrableOn ht).const_mul 2
  calc ∫ s in Icc 0 t, frobSq (f s - h s)
      ≤ ∫ s in Icc 0 t, (2 * frobSq (f s - g s) + 2 * frobSq (g s - h s)) :=
        setIntegral_mono ((hf.sub hh).integrableOn ht) (h1.add h2)
          fun s => frob_tri (f s) (g s) (h s)
    _ = _ := by rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

theorem integral_frob_mono {d m : ℕ} {T t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
    {f : ℝ → Matrix (Fin d) (Fin m) ℝ} (hf : L2M T f) :
    ∫ s in Icc 0 t, frobSq (f s) ≤ ∫ s in Icc 0 T, frobSq (f s) :=
  setIntegral_mono_set (hf.integrableOn le_rfl)
    (Eventually.of_forall fun s => frobSq_nonneg _) (Icc_subset_Icc_right ht).eventuallyLE

theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]

theorem entry_sq_le {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (C : ℝ)
    (h : ∀ y : Fin d → ℝ, ∑ i, y i * ((M * M.transpose).mulVec y i) ≤ C * euclidSq y)
    (i : Fin d) (j : Fin m) : (M i j) ^ 2 ≤ C := by
  classical
  have h1 := h (Pi.single i 1)
  have e1 : ∑ i', (Pi.single i (1 : ℝ) : Fin d → ℝ) i' *
      ((M * M.transpose).mulVec (Pi.single i 1) i') = ∑ j, M i j ^ 2 := by
    simp [Matrix.mulVec_single, Matrix.mul_apply, sq, Pi.single_apply]
  have e2 : euclidSq (Pi.single i (1 : ℝ) : Fin d → ℝ) = 1 := by
    simp [euclidSq, Pi.single_apply]
  rw [e1, e2, mul_one] at h1
  exact le_trans (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun j _ => sq_nonneg (M i j))
    (Finset.mem_univ j)) h1

/-! The integrand `g_x` -/

noncomputable def gfun {T : ℝ} {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (s : ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  if hs : s ∈ Set.Icc 0 T then σ ⟨s, hs⟩ x else 0

theorem gfun_meas {T : ℝ} (hT : 0 ≤ T) {d m : ℕ}
    {σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m),
      Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j)) (i : Fin d)
    (j : Fin m) : Measurable (fun p : (Fin d → ℝ) × ℝ => gfun σ p.1 p.2 i j) := by
  have e : (fun p : (Fin d → ℝ) × ℝ => gfun σ p.1 p.2 i j) = fun p =>
      if p.2 ∈ Icc 0 T then σ (Set.projIcc 0 T hT p.2) p.1 i j else 0 := by
    funext p
    unfold gfun
    split_ifs with h
    · rw [Set.projIcc_of_mem hT h]
    · rfl
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) ?_ measurable_const
  have hp : Measurable (fun p : (Fin d → ℝ) × ℝ => (Set.projIcc 0 T hT p.2, p.1)) :=
    ((continuous_projIcc (h := hT)).measurable.comp measurable_snd).prodMk measurable_fst
  exact (hσ i j).comp hp

theorem gfun_bound {T : ℝ} {d m : ℕ}
    {σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {C : ℝ}
    (hC : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
      ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y)
    (hC0 : 0 ≤ C) (x : Fin d → ℝ) (s : ℝ) (i : Fin d) (j : Fin m) : |gfun σ x s i j| ≤ 1 + C := by
  unfold gfun
  split_ifs with h
  · exact (abs_le_one_add_sq _).trans (by linarith [entry_sq_le _ C (hC ⟨s, h⟩ x) i j])
  · simp; linarith

/-! Density of rational step functions -/

noncomputable def gridCode {d m : ℕ} (K' : ℕ) (q : Fin K' → Fin d → Fin m → ℚ) : Code d m :=
  ⟨K', fun k => ((k : ℚ) / K', ((k : ℚ) + 1) / K', q k)⟩

theorem gridCode_cA {d m : ℕ} (T : ℝ) (K' : ℕ) (q : Fin K' → Fin d → Fin m → ℚ) (k : Fin K') :
    cA T (gridCode K' q) k = T * k / K' := by
  simp only [cA, gridCode]
  push_cast
  rw [max_eq_right (by positivity)]
  ring

theorem gridCode_cB {d m : ℕ} {T : ℝ} (hT : 0 ≤ T) (K' : ℕ) (q : Fin K' → Fin d → Fin m → ℚ)
    (k : Fin K') : cB T (gridCode K' q) k = T * (k + 1) / K' := by
  simp only [cB, gridCode_cA]
  simp only [gridCode]
  push_cast
  rw [← mul_div_assoc, max_eq_right]
  gcongr
  linarith

theorem gridCode_cM {d m : ℕ} (K' : ℕ) (q : Fin K' → Fin d → Fin m → ℚ) (k : Fin K')
    (i : Fin d) (j : Fin m) : cM (gridCode K' q) k i j = q k i j := by
  simp [cM, gridCode]

theorem gridCode_eval {d m : ℕ} {T : ℝ} (hT : 0 < T) (K' : ℕ) (hK' : 0 < K')
    (q : Fin K' → Fin d → Fin m → ℚ) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ∃ k : Fin K', T * k / K' < s ∧ s ≤ T * (k + 1) / K' ∧
      ∀ i j, evalA (cU T (gridCode K' q)) (cN (gridCode K' q)) s i j = q k i j := by
  classical
  have hK : (0 : ℝ) < K' := by exact_mod_cast hK'
  set x : ℝ := s * K' / T with hx
  have hx0 : 0 < x := by have := hs.1; positivity
  have hxK : x ≤ K' := by rw [hx, div_le_iff₀ hT]; nlinarith [hs.2]
  have hn0pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hn0K : ⌈x⌉₊ ≤ K' := Nat.ceil_le.mpr hxK
  have key : ∀ k : ℕ, (T * k / K' < s ∧ s ≤ T * (k + 1) / K') ↔ ⌈x⌉₊ = k + 1 := by
    intro k
    rw [Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [hx, div_lt_iff₀ hK, lt_div_iff₀ hT, le_div_iff₀ hK, div_le_iff₀ hT]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  let k0 : Fin K' := ⟨⌈x⌉₊ - 1, by omega⟩
  have hk0 : T * (k0 : ℕ) / K' < s ∧ s ≤ T * ((k0 : ℕ) + 1) / K' :=
    (key (⌈x⌉₊ - 1)).mpr (by omega)
  refine ⟨k0, hk0.1, hk0.2, fun i j => ?_⟩
  have hcond : ∀ k : Fin K', (cA T (gridCode K' q) k < s ∧ s ≤ cB T (gridCode K' q) k) ↔
      k = k0 := by
    intro k
    rw [gridCode_cA, gridCode_cB hT.le, key]
    constructor
    · intro h; ext; simp only [k0]; omega
    · rintro rfl; simp only [k0]; omega
  have hsum : (∑ r : Fin K', if cA T (gridCode K' q) r < s ∧ s ≤ cB T (gridCode K' q) r
      then cM (gridCode K' q) r else 0) = cM (gridCode K' q) k0 := by
    rw [Finset.sum_eq_single k0]
    · rw [if_pos ((hcond k0).mpr rfl)]
    · intro b _ hb; rw [if_neg (fun h => hb ((hcond b).mp h))]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hE : evalA (cU T (gridCode K' q)) (cN (gridCode K' q)) s = cM (gridCode K' q) k0 := by
    unfold cU cN
    rw [evalA_interval _ _ _ (fun r => cAB hT.le _ r)]
    exact hsum
  rw [hE, gridCode_cM]

theorem integral_sq_tri {f g h : ℝ → ℝ} {μ : Measure ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) :
    ∫ s, (f s - h s) ^ 2 ∂μ ≤ 2 * (∫ s, (f s - g s) ^ 2 ∂μ) + 2 * ∫ s, (g s - h s) ^ 2 ∂μ := by
  have h1 : Integrable (fun s => 2 * (f s - g s) ^ 2) μ := (hf.sub hg).integrable_sq.const_mul 2
  have h2 : Integrable (fun s => 2 * (g s - h s) ^ 2) μ := (hg.sub hh).integrable_sq.const_mul 2
  have h3 : Integrable (fun s => (f s - h s) ^ 2) μ := (hf.sub hh).integrable_sq
  calc ∫ s, (f s - h s) ^ 2 ∂μ ≤ ∫ s, (2 * (f s - g s) ^ 2 + 2 * (g s - h s) ^ 2) ∂μ :=
        integral_mono h3 (h1.add h2) fun s => by
          nlinarith [sq_nonneg (f s - 2 * g s + h s)]
    _ = _ := by rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

theorem density {d m : ℕ} {T : ℝ} (hT : 0 < T) (g : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (hgm : ∀ i j, Measurable fun s => g s i j) (K : ℝ) (hK : ∀ s i j, |g s i j| ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Code d m, ∫ s in Icc 0 T, frobSq (evalA (cU T c) (cN c) s - g s) < ε := by
  classical
  set D : ℝ := ((d * m : ℕ) : ℝ) + 1 with hDdef
  have hD : 0 < D := by positivity
  set δ : ℝ := ε / (4 * D) with hδdef
  have hδ : 0 < δ := by positivity
  have hgL : L2M T g := L2M_of_bound g hgm K hK
  have hmem : ∀ i j, MemLp (fun s => g s i j) (ENNReal.ofReal 2)
      (volume.restrict (Icc (0 : ℝ) T)) := by
    intro i j
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact hgL i j
  have happrox : ∀ (i : Fin d) (j : Fin m), ∃ φ : ℝ →ᵇ ℝ,
      ∫ s in Icc 0 T, ‖g s i j - φ s‖ ^ (2 : ℝ) ≤ δ := by
    intro i j
    obtain ⟨φ, hφ, _⟩ := (hmem i j).exists_boundedContinuous_integral_rpow_sub_le
      (by norm_num : (0 : ℝ) < 2) hδ
    exact ⟨φ, hφ⟩
  choose φ hφ using happrox
  let Φ : ℝ → (Fin d → Fin m → ℝ) := fun s i j => φ i j s
  have hΦ : Continuous Φ := continuous_pi fun i => continuous_pi fun j => (φ i j).continuous
  have huc : UniformContinuousOn Φ (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΦ.continuousOn
  set δ' : ℝ := min 1 (δ / (8 * (T + 1))) with hδ'def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨η, hη, hηΦ⟩ := Metric.uniformContinuousOn_iff.mp huc δ' hδ'
  obtain ⟨K', hK'⟩ := exists_nat_gt (T / η)
  have hK'pos : (0 : ℝ) < K' := lt_trans (div_pos hT hη) hK'
  have hK'0 : 0 < K' := by exact_mod_cast hK'pos
  have hstep : T / K' < η := by
    rw [div_lt_iff₀ hK'pos]; rw [div_lt_iff₀ hη] at hK'; linarith
  have hrat : ∀ (k : Fin K') (i : Fin d) (j : Fin m), ∃ q : ℚ,
      |(q : ℝ) - φ i j (T * ((k : ℕ) + 1) / K')| < δ' := by
    intro k i j
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn
      (show φ i j (T * ((k : ℕ) + 1) / K') - δ' < φ i j (T * ((k : ℕ) + 1) / K') + δ' by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  refine ⟨gridCode K' q, ?_⟩
  set E := evalA (cU T (gridCode K' q)) (cN (gridCode K' q)) with hEdef
  have hEL : L2M T E := L2M_evalA _ _ T
  -- pointwise closeness of the step function to `φ` on `(0, T]`
  have hclose : ∀ s ∈ Ioc 0 T, ∀ i j, |E s i j - φ i j s| < 2 * δ' := by
    intro s hs i j
    obtain ⟨k, hk1, hk2, hkE⟩ := gridCode_eval hT K' hK'0 q hs
    show |evalA (cU T (gridCode K' q)) (cN (gridCode K' q)) s i j - φ i j s| < 2 * δ'
    rw [hkE]
    set p : ℝ := T * ((k : ℕ) + 1) / K' with hp
    have hpT : p ∈ Icc 0 T := by
      constructor
      · positivity
      · rw [hp, div_le_iff₀ hK'pos]
        have : ((k : ℕ) : ℝ) + 1 ≤ K' := by exact_mod_cast k.2
        nlinarith
    have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hps : dist p s < η := by
      rw [Real.dist_eq, abs_lt]
      have : p - T / K' < s := by
        rw [hp, ← sub_div, div_lt_iff₀ hK'pos]
        rw [div_lt_iff₀ hK'pos] at hk1
        nlinarith
      constructor <;> linarith
    have hd := hηΦ p hpT s hsI hps
    have hij : |φ i j p - φ i j s| < δ' := by
      have h1 : dist (Φ p i j) (Φ s i j) ≤ dist (Φ p) (Φ s) :=
        (dist_le_pi_dist (Φ p i) (Φ s i) j).trans (dist_le_pi_dist (Φ p) (Φ s) i)
      rw [Real.dist_eq] at h1
      exact lt_of_le_of_lt h1 hd
    calc |(q k i j : ℝ) - φ i j s| = |((q k i j : ℝ) - φ i j p) + (φ i j p - φ i j s)| := by
          ring_nf
      _ ≤ |(q k i j : ℝ) - φ i j p| + |φ i j p - φ i j s| := abs_add_le _ _
      _ < δ' + δ' := add_lt_add (hq k i j) hij
      _ = 2 * δ' := by ring
  have hentry : ∀ i j, ∫ s in Icc 0 T, (E s i j - g s i j) ^ 2 ≤ 3 * δ := by
    intro i j
    have hφL : MemLp (fun s => φ i j s) 2 (volume.restrict (Icc 0 T)) :=
      MemLp.of_bound (φ i j).continuous.aestronglyMeasurable ‖φ i j‖
        (Eventually.of_forall fun s => (φ i j).norm_coe_le_norm s)
    have h1 : ∫ s in Icc 0 T, (E s i j - φ i j s) ^ 2 ≤ δ / 2 := by
      rw [integral_Icc_eq_integral_Ioc]
      have hb : ∀ s ∈ Ioc 0 T, ‖(E s i j - φ i j s) ^ 2‖ ≤ (2 * δ') ^ 2 := by
        intro s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hclose s hs i j).le 2
      have hvol : volume (Ioc (0 : ℝ) T) < ⊤ := by simp [Real.volume_Ioc]
      have h5 := norm_setIntegral_le_of_norm_le_const hvol hb
      rw [Real.volume_real_Ioc_of_le hT.le, sub_zero] at h5
      have hle : ∫ s in Ioc 0 T, (E s i j - φ i j s) ^ 2 ≤ (2 * δ') ^ 2 * T :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le h5)
      have hδ'1 : δ' ≤ 1 := min_le_left _ _
      have hδ'2 : δ' ≤ δ / (8 * (T + 1)) := min_le_right _ _
      have h4 : δ' * (8 * (T + 1)) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at hδ'2
      have a1 : δ' * δ' ≤ δ' := by nlinarith
      have a2 : δ' * δ' * T ≤ δ' * T := mul_le_mul_of_nonneg_right a1 hT.le
      have : (2 * δ') ^ 2 * T ≤ δ / 2 := by nlinarith
      linarith
    have h2 : ∫ s in Icc 0 T, (φ i j s - g s i j) ^ 2 ≤ δ := by
      have e : ∀ s, ‖g s i j - φ i j s‖ ^ (2 : ℝ) = (φ i j s - g s i j) ^ 2 := by
        intro s; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]; ring
      simpa only [e] using hφ i j
    have h3 := integral_sq_tri (hEL i j) hφL (hgL i j)
    linarith
  have hI : ∀ i j, Integrable (fun s => (E s i j - g s i j) ^ 2) (volume.restrict (Icc 0 T)) :=
    fun i j => ((hEL.sub hgL) i j).integrable_sq
  have hsplit : ∫ s in Icc 0 T, frobSq (E s - g s) =
      ∑ i, ∑ j, ∫ s in Icc 0 T, (E s i j - g s i j) ^ 2 := by
    simp only [frobSq, Matrix.sub_apply]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hI i j
  rw [hsplit]
  have hεD : ε = 4 * D * δ := by rw [hδdef]; field_simp
  calc ∑ i, ∑ j, ∫ s in Icc 0 T, (E s i j - g s i j) ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin m, 3 * δ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ((d * m : ℕ) : ℝ) * (3 * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ < ε := by rw [hεD, hDdef]; nlinarith

/-! Enumerating codes and selecting good approximations -/

theorem code_exists_surj (d m : ℕ) : ∃ f : ℕ → Code d m, Function.Surjective f :=
  @exists_surjective_nat (Code d m) ⟨⟨0, Fin.elim0⟩⟩ inferInstance

noncomputable def codeSeq (d m : ℕ) : ℕ → Code d m := Classical.choose (code_exists_surj d m)

theorem codeSeq_surj (d m : ℕ) : Function.Surjective (codeSeq d m) :=
  Classical.choose_spec (code_exists_surj d m)

noncomputable def Phi {T : ℝ} {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (n : ℕ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ s in Icc 0 T, frobSq (evalA (cU T (codeSeq d m n)) (cN (codeSeq d m n)) s - gfun σ x s)

theorem evalA_entry_meas {d m : ℕ} {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    Measurable fun s => evalA u N s i j := by
  simp_rw [evalA_apply]
  exact Finset.measurable_sum _ fun r _ =>
    measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

structure SigOK (T : ℝ) {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (C : ℝ) : Prop where
  pos : 0 < T
  C0 : 0 ≤ C
  meas : ∀ (i : Fin d) (j : Fin m),
    Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) => σ p.1 p.2 i j)
  bound : ∀ (t : Set.Icc (0 : ℝ) T) (x y : Fin d → ℝ),
    ∑ i : Fin d, y i * ((σ t x * (σ t x).transpose).mulVec y i) ≤ C * euclidSq y

section Det

variable {T : ℝ} {d m : ℕ} {σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
  {C : ℝ}

theorem SigOK.gmeas (hs : SigOK T σ C) (x : Fin d → ℝ) (i : Fin d) (j : Fin m) :
    Measurable fun s => gfun σ x s i j := by
  have hp : Measurable fun s : ℝ => (x, s) := measurable_const.prodMk measurable_id
  have := (gfun_meas hs.pos.le hs.meas i j).comp hp
  exact this

theorem SigOK.L2 (hs : SigOK T σ C) (x : Fin d → ℝ) : L2M T (gfun σ x) :=
  L2M_of_bound _ (hs.gmeas x) (1 + C) (gfun_bound hs.bound hs.C0 x)

theorem Phi_meas (hs : SigOK T σ C) (n : ℕ) : Measurable (Phi σ n) := by
  have hm : Measurable (fun p : (Fin d → ℝ) × ℝ =>
      frobSq (evalA (cU T (codeSeq d m n)) (cN (codeSeq d m n)) p.2 - gfun σ p.1 p.2)) := by
    unfold frobSq
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    simp only [Matrix.sub_apply]
    exact (((evalA_entry_meas _ _ i j).comp measurable_snd).sub
      (gfun_meas hs.pos.le hs.meas i j)).pow_const 2
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (0 : ℝ) T))).measurable

theorem Phi_small (hs : SigOK T σ C) (x : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, Phi σ n x < ε := by
  obtain ⟨c, hc⟩ := density hs.pos (gfun σ x) (hs.gmeas x) (1 + C)
    (gfun_bound hs.bound hs.C0 x) hε
  obtain ⟨n, hn⟩ := codeSeq_surj d m c
  refine ⟨n, ?_⟩
  unfold Phi
  rw [hn]
  exact hc

abbrev PhiEx (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin d → ℝ), ∃ n, Phi σ n x < (1 / 8 : ℝ) ^ k

theorem Phi_ex (hs : SigOK T σ C) : PhiEx σ :=
  fun k x => Phi_small hs x (by positivity)

noncomputable def nsel (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ) : ℕ :=
  Nat.find (h k x)

theorem nsel_spec (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ) :
    Phi σ (nsel σ h k x) x < (1 / 8 : ℝ) ^ k :=
  Nat.find_spec (h k x)

theorem nsel_meas (hs : SigOK T σ C) (h : PhiEx σ) (k : ℕ) : Measurable (nsel σ h k) :=
  measurable_find (h k) fun n => measurableSet_lt (Phi_meas hs n) measurable_const

noncomputable def cS (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ) : Code d m :=
  codeSeq d m (nsel σ h k x)

theorem sel_bound (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ) :
    ∫ s in Icc 0 T, frobSq (evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) s - gfun σ x s) <
      (1 / 8 : ℝ) ^ k :=
  nsel_spec h k x

theorem tail_bound (hs : SigOK T σ C) (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ T) :
    ∫ s in Icc 0 t, frobSq (gfun σ x s - evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) s) ≤
      (1 / 8 : ℝ) ^ k := by
  have e : ∀ s, frobSq (gfun σ x s - evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) s) =
      frobSq (evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) s - gfun σ x s) :=
    fun s => frob_sub_comm _ _
  simp_rw [e]
  exact (integral_frob_mono ht0 ht ((L2M_evalA _ _ T).sub (hs.L2 x))).trans
    (sel_bound h k x).le

theorem diff_bound (hs : SigOK T σ C) (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ) :
    ∫ s in Icc 0 T, frobSq (evalA (cU T (cS σ h (k + 1) x)) (cN (cS σ h (k + 1) x)) s -
      evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) s) ≤ 4 * (1 / 8 : ℝ) ^ k := by
  have h1 := integral_frob_tri (le_refl T)
    (L2M_evalA (cU T (cS σ h (k + 1) x)) (cN (cS σ h (k + 1) x)) T) (hs.L2 x)
    (L2M_evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) T)
  have h2 := sel_bound h (k + 1) x
  have h3 := tail_bound hs h k x hs.pos.le le_rfl
  have h4 : (1 / 8 : ℝ) ^ (k + 1) = (1 / 8) ^ k / 8 := by rw [pow_succ]; ring
  have h5 : (0 : ℝ) ≤ (1 / 8) ^ k := by positivity
  linarith

end Det

/-! The approximating processes and their limit -/

noncomputable def Bp {Ω : Type*} {m : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) (t : ℝ) (ω : Ω) :
    Fin m → ℝ :=
  B (max t 0) ω

noncomputable def Gk {Ω : Type*} {T : ℝ} {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (h : PhiEx σ)
    (B : ℝ → Ω → (Fin m → ℝ)) (k : ℕ) (t : ℝ) (x : Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  itoA (Bp B) (cU T (cS σ h k x)) (cN (cS σ h k x)) t ω

noncomputable def Fsol {Ω : Type*} {T : ℝ} {d m : ℕ}
    (σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (h : PhiEx σ)
    (B : ℝ → Ω → (Fin m → ℝ)) (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  x + limUnder atTop (fun k => Gk σ h B k t.1 x ω)

theorem itoA_Bp {Ω : Type*} {m d : ℕ} (B : ℝ → Ω → (Fin m → ℝ)) {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ) {t : ℝ} (ht : 0 ≤ t) (hu : ∀ r, 0 ≤ u r)
    (ω : Ω) : itoA (Bp B) u N t ω = itoA B u N t ω := by
  unfold itoA Bp
  exact Finset.sum_congr rfl fun r _ => by rw [max_eq_left (le_min ht (hu r))]

theorem Gk_eq {Ω : Type*} {T : ℝ} {d m : ℕ}
    {σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {h : PhiEx σ}
    {B : ℝ → Ω → (Fin m → ℝ)} {k : ℕ} {t : ℝ} {x : Fin d → ℝ} {ω : Ω} (hT : 0 ≤ T)
    (ht : 0 ≤ t) : Gk σ h B k t x ω = itoA B (cU T (cS σ h k x)) (cN (cS σ h k x)) t ω :=
  itoA_Bp B _ _ ht (cU_nonneg hT _) ω

theorem elim_nonneg {ι κ : Type*} {u1 : ι → ℝ} {u2 : κ → ℝ} (h1 : ∀ r, 0 ≤ u1 r)
    (h2 : ∀ r, 0 ≤ u2 r) : ∀ r, 0 ≤ Sum.elim u1 u2 r := by
  rintro (r | r)
  · exact h1 r
  · exact h2 r

theorem itoA_joint {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} {Bq : ℝ → Ω → (Fin m → ℝ)}
    (hBq : Measurable (Function.uncurry Bq)) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (N : ι → Matrix (Fin d) (Fin m) ℝ) :
    Measurable (fun q : ℝ × Ω => itoA Bq u N q.1 q.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  simp_rw [itoA_apply]
  refine Finset.measurable_sum _ fun r _ => Finset.measurable_sum _ fun j _ => ?_
  have : Measurable (fun q : ℝ × Ω => Bq (min q.1 (u r)) q.2) :=
    hBq.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
  exact ((measurable_pi_apply j).comp this).const_mul _

theorem lim_meas {α : Type*} {m0 : MeasurableSpace α} {d : ℕ} {f : ℕ → α → (Fin d → ℝ)}
    (hf : ∀ k, Measurable (f k)) : Measurable (fun a => limUnder atTop (fun k => f k a)) :=
  (StronglyMeasurable.limUnder (fun k => (hf k).stronglyMeasurable)).measurable

section Prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : ℝ → MeasurableSpace Ω} {m : ℕ} {B : ℝ → Ω → (Fin m → ℝ)} {d : ℕ} {T : ℝ}
  {σ : Set.Icc (0 : ℝ) T → (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {C : ℝ}

theorem Bp_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) :
    Measurable (Function.uncurry (Bp B)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => (hB.continuous_paths ω).comp (continuous_id.max continuous_const))
    (fun t => B_meas hF hB (le_max_right t 0))

noncomputable def Hq {Ω : Type*} (T : ℝ) (d m : ℕ) (B : ℝ → Ω → (Fin m → ℝ))
    (q : ℕ × (ℝ × Ω)) : Fin d → ℝ :=
  itoA (Bp B) (cU T (codeSeq d m q.1)) (cN (codeSeq d m q.1)) q.2.1 q.2.2

theorem Hq_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B) :
    Measurable (Hq T d m B) := by
  refine measurable_from_prod_countable_right fun n => ?_
  have := itoA_joint (Bp_meas hF hB) (cU T (codeSeq d m n)) (cN (codeSeq d m n))
  exact this

theorem Gk_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (k : ℕ) :
    Measurable (fun p : ℝ × (Fin d → ℝ) × Ω => Gk σ h B k p.1 p.2.1 p.2.2) := by
  have h2 : Measurable (fun p : ℝ × (Fin d → ℝ) × Ω => (nsel σ h k p.2.1, (p.1, p.2.2))) :=
    ((nsel_meas hs h k).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have e : (fun p : ℝ × (Fin d → ℝ) × Ω => Gk σ h B k p.1 p.2.1 p.2.2) =
      Hq T d m B ∘ (fun p : ℝ × (Fin d → ℝ) × Ω => (nsel σ h k p.2.1, (p.1, p.2.2))) := rfl
  rw [e]
  exact (Hq_meas hF hB).comp h2

theorem Gk_cont (hB : IsBrownianMotion P ℱ m B) (h : PhiEx σ) (k : ℕ) (x : Fin d → ℝ)
    (ω : Ω) : Continuous fun t => Gk σ h B k t x ω :=
  itoA_cont_t _ _ ω ((hB.continuous_paths ω).comp (continuous_id.max continuous_const))

theorem diff_sq (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (u1 : ι → ℝ) (N1 : ι → Matrix (Fin d) (Fin m) ℝ)
    (u2 : κ → ℝ) (N2 : κ → Matrix (Fin d) (Fin m) ℝ) (hu1 : ∀ r, 0 ≤ u1 r)
    (hu2 : ∀ r, 0 ≤ u2 r) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => euclidSq (itoA B u1 N1 t ω - itoA B u2 N2 t ω)) P ∧
    ∫ ω, euclidSq (itoA B u1 N1 t ω - itoA B u2 N2 t ω) ∂P =
      ∫ s in Icc 0 t, frobSq (evalA u1 N1 s - evalA u2 N2 s) := by
  have hu := elim_nonneg hu1 hu2
  have e : ∀ ω, itoA B u1 N1 t ω - itoA B u2 N2 t ω =
      itoA B (Sum.elim u1 u2) (Sum.elim N1 (fun r => -N2 r)) t ω :=
    fun ω => (itoA_comb B u1 N1 u2 N2 t ω).symm
  have e2 : ∀ s, evalA u1 N1 s - evalA u2 N2 s =
      evalA (Sum.elim u1 u2) (Sum.elim N1 (fun r => -N2 r)) s :=
    fun s => (evalA_comb u1 N1 u2 N2 s).symm
  simp_rw [e, e2]
  exact ⟨euclidSq_itoA_integrable hF hB _ _ hu ht, iso hF hB _ _ hu ht⟩

theorem bad_bound (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (u1 : ι → ℝ) (N1 : ι → Matrix (Fin d) (Fin m) ℝ)
    (u2 : κ → ℝ) (N2 : κ → Matrix (Fin d) (Fin m) ℝ) (hu1 : ∀ r, 0 ≤ u1 r)
    (hu2 : ∀ r, 0 ≤ u2 r) {T' β : ℝ} (hT' : 0 ≤ T') (hβ : 0 < β) :
    P {ω | ∃ t ∈ Icc 0 T', β < euclidSq (itoA B u1 N1 t ω - itoA B u2 N2 t ω)} ≤
      ENNReal.ofReal ((∫ s in Icc 0 T', frobSq (evalA u1 N1 s - evalA u2 N2 s)) / β) := by
  have hu := elim_nonneg hu1 hu2
  have e : ∀ t ω, itoA B u1 N1 t ω - itoA B u2 N2 t ω =
      itoA B (Sum.elim u1 u2) (Sum.elim N1 (fun r => -N2 r)) t ω :=
    fun t ω => (itoA_comb B u1 N1 u2 N2 t ω).symm
  rw [← (diff_sq hF hB u1 N1 u2 N2 hu1 hu2 hT').2]
  simp_rw [e]
  exact kolmo_cont hF hB _ _ hu hT' hβ

theorem conv_ae (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∃ f : C(Set.Icc (0 : ℝ) T, Fin d → ℝ), ∀ t : Set.Icc (0 : ℝ) T,
      Tendsto (fun k => Gk σ h B k t.1 x ω) atTop (𝓝 (f t)) := by
  have hT := hs.pos
  let bad : ℕ → Set Ω := fun k => {ω | ∃ t ∈ Icc 0 T,
    (1 / 4 : ℝ) ^ k < euclidSq (Gk σ h B (k + 1) t x ω - Gk σ h B k t x ω)}
  have hPbad : ∀ k, P (bad k) ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) := by
    intro k
    have e : bad k = {ω | ∃ t ∈ Icc 0 T, (1 / 4 : ℝ) ^ k <
        euclidSq (itoA B (cU T (cS σ h (k + 1) x)) (cN (cS σ h (k + 1) x)) t ω -
          itoA B (cU T (cS σ h k x)) (cN (cS σ h k x)) t ω)} := by
      ext ω
      simp only [bad, mem_setOf_eq]
      constructor
      · rintro ⟨t, ht, hlt⟩
        refine ⟨t, ht, ?_⟩
        rwa [Gk_eq hT.le ht.1, Gk_eq hT.le ht.1] at hlt
      · rintro ⟨t, ht, hlt⟩
        refine ⟨t, ht, ?_⟩
        rwa [Gk_eq hT.le ht.1, Gk_eq hT.le ht.1]
    rw [e]
    refine (bad_bound hF hB _ _ _ _ (cU_nonneg hT.le _) (cU_nonneg hT.le _) hT.le
      (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by positivity)]
    have h1 := diff_bound hs h k x
    have e2 : (4 : ℝ) * (1 / 2) ^ k * (1 / 4) ^ k = 4 * (1 / 8) ^ k := by
      rw [mul_assoc, ← mul_pow]; norm_num
    linarith
  have hsum : (∑' k, P (bad k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPbad)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hω
  let fk : ℕ → C(Set.Icc (0 : ℝ) T, Fin d → ℝ) := fun k =>
    ⟨fun t => Gk σ h B k t.1 x ω, (Gk_cont hB h k x ω).comp continuous_subtype_val⟩
  have hd : ∀ k, dist ((fun n => fk (n + k0)) k) ((fun n => fk (n + k0)) (k + 1)) ≤
      (1 / 2 : ℝ) ^ k0 * (1 / 2) ^ k := by
    intro k
    simp only []
    rw [show k + 1 + k0 = k + k0 + 1 by omega, ContinuousMap.dist_le (by positivity)]
    intro t
    have hnb : ¬ ∃ t ∈ Icc 0 T, (1 / 4 : ℝ) ^ (k + k0) <
        euclidSq (Gk σ h B (k + k0 + 1) t x ω - Gk σ h B (k + k0) t x ω) :=
      hk0 (k + k0) (by omega)
    push_neg at hnb
    have h1 := hnb t.1 t.2
    show dist (Gk σ h B (k + k0) t.1 x ω) (Gk σ h B (k + k0 + 1) t.1 x ω) ≤ _
    rw [dist_comm, dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    apply abs_le_of_sq_le_sq _ (by positivity)
    have h2 : (Gk σ h B (k + k0 + 1) t.1 x ω i - Gk σ h B (k + k0) t.1 x ω i) ^ 2 ≤
        euclidSq (Gk σ h B (k + k0 + 1) t.1 x ω - Gk σ h B (k + k0) t.1 x ω) := by
      unfold euclidSq
      exact Finset.single_le_sum
        (f := fun i' => ((Gk σ h B (k + k0 + 1) t.1 x ω - Gk σ h B (k + k0) t.1 x ω) i') ^ 2)
        (fun i' _ => sq_nonneg _) (Finset.mem_univ i)
    have key : ∀ a : ℝ, (a ^ k0 * a ^ k) ^ 2 = (a ^ 2) ^ (k + k0) := fun a => by ring
    have h3 : ((1 / 2 : ℝ) ^ k0 * (1 / 2) ^ k) ^ 2 = (1 / 4) ^ (k + k0) := by
      rw [key]; norm_num
    linarith
  have hc : CauchySeq (fun n => fk (n + k0)) :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ k0) (by norm_num) hd
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨f, fun t => ?_⟩
  have h1 : Tendsto (fun n => Gk σ h B (n + k0) t.1 x ω) atTop (𝓝 (f t)) :=
    ((continuous_eval_const t).tendsto f).comp hf
  exact (tendsto_add_atTop_iff_nat (f := fun n => Gk σ h B n t.1 x ω) k0).mp h1

theorem fatou_gen {Z W : Ω → (Fin d → ℝ)} {H : ℕ → Ω → (Fin d → ℝ)} (hZ : Measurable Z)
    (hW : Measurable W) (hH : ∀ k, Measurable (H k))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun k => H k ω) atTop (𝓝 (Z ω)))
    (hI : ∀ k, Integrable (fun ω => euclidSq (W ω - H k ω)) P) {b : ℕ → ℝ} {β : ℝ}
    (hb : ∀ k, ∫ ω, euclidSq (W ω - H k ω) ∂P ≤ b k) (hβ : Tendsto b atTop (𝓝 β)) :
    Integrable (fun ω => euclidSq (W ω - Z ω)) P ∧ ∫ ω, euclidSq (W ω - Z ω) ∂P ≤ β := by
  have hβ0 : 0 ≤ β :=
    ge_of_tendsto' hβ fun k => (integral_nonneg fun ω => euclidSq_nonneg _).trans (hb k)
  have hYm : Measurable (fun ω => euclidSq (W ω - Z ω)) :=
    continuous_euclidSq.measurable.comp (hW.sub hZ)
  have hXm : ∀ k, Measurable (fun ω => ENNReal.ofReal (euclidSq (W ω - H k ω))) := fun k =>
    ENNReal.measurable_ofReal.comp (continuous_euclidSq.measurable.comp (hW.sub (hH k)))
  have hlim : ∀ᵐ ω ∂P, liminf (fun k => ENNReal.ofReal (euclidSq (W ω - H k ω))) atTop =
      ENNReal.ofReal (euclidSq (W ω - Z ω)) := by
    filter_upwards [hconv] with ω hω
    have : Tendsto (fun k => ENNReal.ofReal (euclidSq (W ω - H k ω))) atTop
        (𝓝 (ENNReal.ofReal (euclidSq (W ω - Z ω)))) :=
      ((ENNReal.continuous_ofReal.comp continuous_euclidSq).tendsto _).comp
        (tendsto_const_nhds.sub hω)
    exact this.liminf_eq
  have hL : ∫⁻ ω, ENNReal.ofReal (euclidSq (W ω - Z ω)) ∂P ≤ ENNReal.ofReal β := by
    calc ∫⁻ ω, ENNReal.ofReal (euclidSq (W ω - Z ω)) ∂P
        = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (euclidSq (W ω - H k ω))) atTop ∂P :=
          lintegral_congr_ae (hlim.mono fun ω hω => hω.symm)
      _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (euclidSq (W ω - H k ω)) ∂P) atTop :=
          lintegral_liminf_le' fun k => (hXm k).aemeasurable
      _ ≤ liminf (fun k => ENNReal.ofReal (b k)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hI k)
            (Eventually.of_forall fun ω => euclidSq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hb k)
      _ = ENNReal.ofReal β := (ENNReal.tendsto_ofReal hβ).liminf_eq
  have hnn : 0 ≤ᵐ[P] fun ω => euclidSq (W ω - Z ω) :=
    Eventually.of_forall fun ω => euclidSq_nonneg _
  refine ⟨⟨hYm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (hL.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hYm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hβ0 hL

theorem Gk_meas_t (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (k : ℕ) (t : ℝ) (x : Fin d → ℝ) :
    Measurable (fun ω => Gk σ h B k t x ω) := by
  have hp : Measurable (fun ω : Ω => (t, x, ω)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have := (Gk_meas hF hB hs h k).comp hp
  exact this

theorem ito_bound (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (x : Fin d → ℝ) (t : Set.Icc (0 : ℝ) T)
    {ι : Type*} [Fintype ι] (u : ι → ℝ) (N : ι → Matrix (Fin d) (Fin m) ℝ)
    (hu : ∀ r, 0 ≤ u r) :
    Integrable (fun ω => euclidSq (itoA B u N t.1 ω -
      limUnder atTop (fun k => Gk σ h B k t.1 x ω))) P ∧
    ∫ ω, euclidSq (itoA B u N t.1 ω - limUnder atTop (fun k => Gk σ h B k t.1 x ω)) ∂P ≤
      2 * ∫ s in Icc 0 t.1, frobSq (evalA u N s - gfun σ x s) := by
  have hT := hs.pos
  have ht0 : 0 ≤ t.1 := t.2.1
  have hZ : Measurable (fun ω => limUnder atTop (fun k => Gk σ h B k t.1 x ω)) :=
    lim_meas fun k => Gk_meas_t hF hB hs h k t.1 x
  have hconv : ∀ᵐ ω ∂P, Tendsto
      (fun k => itoA B (cU T (cS σ h k x)) (cN (cS σ h k x)) t.1 ω) atTop
      (𝓝 (limUnder atTop (fun k => Gk σ h B k t.1 x ω))) := by
    filter_upwards [conv_ae hF hB hs h x] with ω hω
    obtain ⟨f, hf⟩ := hω
    have h1 := hf t
    have e : (fun k => itoA B (cU T (cS σ h k x)) (cN (cS σ h k x)) t.1 ω) =
        fun k => Gk σ h B k t.1 x ω := funext fun k => (Gk_eq hT.le ht0).symm
    rw [e, h1.limUnder_eq]
    exact h1
  have hb : ∀ k, ∫ ω, euclidSq (itoA B u N t.1 ω -
      itoA B (cU T (cS σ h k x)) (cN (cS σ h k x)) t.1 ω) ∂P ≤
      2 * (∫ s in Icc 0 t.1, frobSq (evalA u N s - gfun σ x s)) + 2 * (1 / 8 : ℝ) ^ k := by
    intro k
    rw [(diff_sq hF hB _ _ _ _ hu (cU_nonneg hT.le _) ht0).2]
    have h1 := integral_frob_tri t.2.2 (L2M_evalA u N T) (hs.L2 x)
      (L2M_evalA (cU T (cS σ h k x)) (cN (cS σ h k x)) T)
    have h2 := tail_bound hs h k x ht0 t.2.2
    linarith
  have hβ : Tendsto (fun k => 2 * (∫ s in Icc 0 t.1, frobSq (evalA u N s - gfun σ x s)) +
      2 * (1 / 8 : ℝ) ^ k) atTop
      (𝓝 (2 * ∫ s in Icc 0 t.1, frobSq (evalA u N s - gfun σ x s))) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).const_mul 2
    have h2 := (tendsto_const_nhds (x := 2 * ∫ s in Icc 0 t.1,
      frobSq (evalA u N s - gfun σ x s))).add h1
    rwa [mul_zero, add_zero] at h2
  exact fatou_gen hZ (itoA_meas hF hB u N hu ht0)
    (fun k => itoA_meas hF hB _ _ (cU_nonneg hT.le _) ht0) hconv
    (fun k => (diff_sq hF hB _ _ _ _ hu (cU_nonneg hT.le _) ht0).1) hb hβ

theorem Fsol_meas (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) :
    Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω => Fsol σ h B p.1 p.2.1 p.2.2) := by
  have hp : Measurable (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω => (p.1.1, p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hlim := lim_meas (fun k => (Gk_meas hF hB hs h k).comp hp)
  exact (measurable_fst.comp measurable_snd).add hlim

theorem Fsol_adapted (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    Measurable[ℱ t.1] (fun ω => Fsol σ h B t x ω) := by
  have hk : ∀ k, Measurable[ℱ t.1] (fun ω => Gk σ h B k t.1 x ω) := by
    intro k
    have e : (fun ω => Gk σ h B k t.1 x ω) =
        itoA B (cU T (cS σ h k x)) (cN (cS σ h k x)) t.1 :=
      funext fun ω => Gk_eq hs.pos.le t.2.1
    rw [e]
    exact itoA_adapted hF hB _ _ (cU_nonneg hs.pos.le _) t.2.1
  exact measurable_const.add (lim_meas (m0 := ℱ t.1) hk)

theorem Fsol_cont (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t : Set.Icc (0 : ℝ) T => Fsol σ h B t x ω) := by
  filter_upwards [conv_ae hF hB hs h x] with ω hω
  obtain ⟨f, hf⟩ := hω
  have e : (fun t : Set.Icc (0 : ℝ) T => Fsol σ h B t x ω) = fun t => x + f t :=
    funext fun t => by unfold Fsol; rw [(hf t).limUnder_eq]
  rw [e]
  exact continuous_const.add f.continuous

theorem Fsol_ito (hF : UsualConditions P ℱ) (hB : IsBrownianMotion P ℱ m B)
    (hs : SigOK T σ C) (h : PhiEx σ) (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    IsItoIntegral T B P (fun s => if hs : s ∈ Set.Icc 0 T then σ ⟨s, hs⟩ x else 0)
      t.1 (fun ω => Fsol σ h B t x ω - x) := by
  have eZ : (fun ω => Fsol σ h B t x ω - x) =
      fun ω => limUnder atTop (fun k => Gk σ h B k t.1 x ω) :=
    funext fun ω => by unfold Fsol; exact add_sub_cancel_left x _
  rw [eZ]
  show IsItoIntegral T B P (gfun σ x) t.1 _
  refine ⟨?_, ?_⟩
  · have h0 := (ito_bound hF hB hs h x t (fun _ : Fin 0 => (0 : ℝ))
      (fun _ => (0 : Matrix (Fin d) (Fin m) ℝ)) (fun _ => le_rfl)).1
    have e : ∀ ω, euclidSq (itoA B (fun _ : Fin 0 => (0 : ℝ))
        (fun _ => (0 : Matrix (Fin d) (Fin m) ℝ)) t.1 ω -
          limUnder atTop (fun k => Gk σ h B k t.1 x ω)) =
        euclidSq (limUnder atTop (fun k => Gk σ h B k t.1 x ω)) := by
      intro ω
      simp [itoA, euclidSq]
    simp_rw [e] at h0
    exact h0
  · intro gn hgn
    have hb : ∀ n, ∫ ω, euclidSq ((gn n).itoSum B t.1 ω -
        limUnder atTop (fun k => Gk σ h B k t.1 x ω)) ∂P ≤
        2 * ∫ s in Icc 0 t.1, frobSq ((gn n).eval s - gfun σ x s) := by
      intro n
      simp_rw [itoSum_eq, eval_eq]
      exact (ito_bound hF hB hs h x t _ _ (si_nonneg (gn n))).2
    refine squeeze_zero (fun n => integral_nonneg fun ω => euclidSq_nonneg _) hb ?_
    have h2 := hgn.const_mul 2
    rwa [mul_zero] at h2

end Prob

end Sol

open Sol in
theorem OMA.solution : type_of% @OMA.S_mo_471281.main := by
  intro T hT d m σ hσ hC Ω _ P _ ℱ hF B hB
  obtain ⟨C, hC0, hCb⟩ := hC
  have hs : SigOK T σ C := ⟨hT, hC0.le, hσ, fun t x y => (hCb t x y).2⟩
  have h : PhiEx σ := Phi_ex hs
  exact ⟨Fsol σ h B, Fsol_meas hF hB hs h, fun t x => Fsol_adapted hF hB hs h t x,
    fun x => Fsol_cont hF hB hs h x, fun t x => Fsol_ito hF hB hs h t x⟩
