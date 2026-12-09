import OMAStatements.S_mo_349136

namespace DobrushinProof

open OMA.S_mo_349136
open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem abs_measure_sub_le_one {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) :
    |P.real A - Q.real A| ≤ 1 := by
  have hp0 : 0 ≤ P.real A := measureReal_nonneg
  have hq0 : 0 ≤ Q.real A := measureReal_nonneg
  have hp1 : P.real A ≤ 1 := measureReal_le_one
  have hq1 : Q.real A ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tv_le_of_forall {X : Type*} [MeasurableSpace X] {P Q : Measure X} {c : ℝ}
    (h : ∀ A : Set X, MeasurableSet A → |P.real A - Q.real A| ≤ c) : tv P Q ≤ c := by
  letI : Nonempty {A : Set X // MeasurableSet A} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  unfold tv
  exact ciSup_le fun A => h A.1 A.2

private theorem measure_sub_le_dobrushin {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) [IsMarkovKernel K] (x y : X) {A : Set X} (hA : MeasurableSet A) :
    (K x).real A - (K y).real A ≤ dobrushin K := by
  have habs : |(K x).real A - (K y).real A| ≤ tv (K x) (K y) := by
    unfold tv
    have hbdd : BddAbove (Set.range (fun B : {B : Set X // MeasurableSet B} =>
        |(K x).real B.1 - (K y).real B.1|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨B, rfl⟩
      exact abs_measure_sub_le_one (K x) (K y) B.1
    exact le_ciSup hbdd ⟨A, hA⟩
  have htv : tv (K x) (K y) ≤ dobrushin K := by
    unfold dobrushin
    have hbdd : BddAbove (Set.range (fun p : X × X => tv (K p.1) (K p.2))) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact tv_le_of_forall fun B _ => abs_measure_sub_le_one (K p.1) (K p.2) B
    exact le_ciSup hbdd (x, y)
  exact (le_abs_self _).trans (habs.trans htv)

private noncomputable def resetKernel {X : Type*} [MeasurableSpace X] [Zero X]
    (δ : ℝ) : Kernel X X where
  toFun x := ENNReal.ofReal (1 - δ) • Measure.dirac x + ENNReal.ofReal δ • Measure.dirac 0
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hdirac : Measurable (fun x : X => Measure.dirac x A) :=
      (Measure.measurable_coe hA).comp Measure.measurable_dirac
    exact ((measurable_const (a := ENNReal.ofReal (1 - δ))).mul hdirac).add
      (measurable_const (a := ENNReal.ofReal δ * Measure.dirac (0 : X) A))

private theorem resetKernel_apply {X : Type*} [MeasurableSpace X] [Zero X]
    (δ : ℝ) (x : X) (A : Set X) :
    resetKernel δ x A = ENNReal.ofReal (1 - δ) * Measure.dirac x A +
      ENNReal.ofReal δ * Measure.dirac (0 : X) A := by
  change (ENNReal.ofReal (1 - δ) • Measure.dirac x +
    ENNReal.ofReal δ • Measure.dirac (0 : X)) A = _
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]

private theorem resetKernel_markov {X : Type*} [MeasurableSpace X] [Zero X]
    {δ : ℝ} (hδ : 0 ≤ δ) (hweight : 0 ≤ 1 - δ) : IsMarkovKernel (resetKernel (X := X) δ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [resetKernel_apply]
  simp only [measure_univ, mul_one, ← ENNReal.ofReal_add hweight hδ,
    sub_add_cancel, ENNReal.ofReal_one]

private theorem resetKernel_real_apply {X : Type*} [MeasurableSpace X] [Zero X]
    {δ : ℝ} (hδ : 0 ≤ δ) (hweight : 0 ≤ 1 - δ) (x : X) (A : Set X) :
    (resetKernel δ x).real A = (1 - δ) * (Measure.dirac x).real A +
      δ * (Measure.dirac (0 : X)).real A := by
  change (resetKernel δ x A).toReal = _
  have hfin (z : X) : Measure.dirac z A ≠ ∞ := measure_ne_top _ _
  rw [resetKernel_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin 0))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hweight,
    measureReal_def]

private theorem resetKernel_dobrushin_le {X : Type*} [MeasurableSpace X] [Zero X]
    {δ : ℝ} (hδ : 0 ≤ δ) (hweight : 0 ≤ 1 - δ) : dobrushin (resetKernel (X := X) δ) ≤ 1 - δ := by
  letI : Nonempty (X × X) := ⟨(0, 0)⟩
  unfold dobrushin
  apply ciSup_le
  rintro ⟨x, y⟩
  change tv (resetKernel δ x) (resetKernel δ y) ≤ 1 - δ
  apply tv_le_of_forall
  intro A _
  rw [resetKernel_real_apply hδ hweight x A, resetKernel_real_apply hδ hweight y A]
  have hcancel :
      (1 - δ) * (Measure.dirac x).real A + δ * (Measure.dirac (0 : X)).real A -
        ((1 - δ) * (Measure.dirac y).real A + δ * (Measure.dirac (0 : X)).real A) =
      (1 - δ) * ((Measure.dirac x).real A - (Measure.dirac y).real A) := by ring
  rw [hcancel, abs_mul, abs_of_nonneg hweight]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (abs_measure_sub_le_one (Measure.dirac x) (Measure.dirac y) A) hweight

private theorem outside_closedBall {E : Type*} [PseudoMetricSpace E] (x : E) (ε : ℝ) :
    {y : E | ε < dist y x} = (Metric.closedBall x ε)ᶜ := by
  apply Set.ext
  intro y
  change ε < dist y x ↔ ¬ dist y x ≤ ε
  exact not_le.symm

private theorem resetKernel_moves {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ε δ : ℝ} (hε : 0 < ε) (x : E) :
    resetKernel δ x {y | ε < dist y x} ≤ ENNReal.ofReal δ := by
  let A : Set E := {y | ε < dist y x}
  have hA : MeasurableSet A := by
    change MeasurableSet {y : E | ε < dist y x}
    rw [outside_closedBall x ε]
    exact measurableSet_closedBall.compl
  have hx : x ∉ A := by
    change ¬ ε < dist x x
    rw [dist_self]
    exact not_lt.mpr hε.le
  change resetKernel δ x A ≤ ENNReal.ofReal δ
  rw [resetKernel_apply, Measure.dirac_apply' x hA, Set.indicator_of_notMem hx, mul_zero, zero_add]
  exact mul_le_of_le_one_right' (prob_le_one (μ := Measure.dirac (0 : E)) (s := A))

private theorem dobrushin_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : Kernel E E) [IsMarkovKernel K] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (hmove : ∀ x : E, K x {y | ε < dist y x} ≤ ENNReal.ofReal δ) :
    1 - δ ≤ dobrushin K := by
  obtain ⟨u, hu⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hball (n : ℕ) : K 0 (Metric.closedBall (0 : E) (n : ℝ)) ≤
      ENNReal.ofReal (dobrushin K + δ) := by
    let A : Set E := Metric.closedBall (0 : E) (n : ℝ)
    let r : ℝ := max 0 ((n : ℝ) + ε) + 1
    let x : E := r • u
    have hr : 0 ≤ r := add_nonneg (le_max_left 0 ((n : ℝ) + ε)) zero_le_one
    have hx : (n : ℝ) + ε < dist (0 : E) x := by
      rw [dist_zero_left]
      change (n : ℝ) + ε < ‖r • u‖
      rw [norm_smul_of_nonneg hr, hu, mul_one]
      exact (le_max_right 0 ((n : ℝ) + ε)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hd : Disjoint A (Metric.closedBall x ε) := Metric.closedBall_disjoint_closedBall hx
    have hsub : A ⊆ {y : E | ε < dist y x} := by
      intro y hy
      change ε < dist y x
      exact not_le.mp (fun h => Set.disjoint_left.mp hd hy (Metric.mem_closedBall.mpr h))
    have hmass : K x A ≤ ENNReal.ofReal δ := (measure_mono (μ := K x) hsub).trans (hmove x)
    have hmassReal : (K x).real A ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ hmass
    have hA : MeasurableSet A := measurableSet_closedBall
    have hdiff := measure_sub_le_dobrushin K 0 x hA
    have hreal : (K 0).real A ≤ dobrushin K + δ := by linarith
    change K 0 A ≤ _
    calc
      K 0 A = ENNReal.ofReal ((K 0).real A) := (ofReal_measureReal (measure_ne_top (K 0) A)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have hmono : Monotone (fun n : ℕ => Metric.closedBall (0 : E) (n : ℝ)) := by
    intro m n hmn
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
  have htotal : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dobrushin K + δ) := calc
    1 = K 0 (⋃ n : ℕ, Metric.closedBall (0 : E) (n : ℝ)) := by
      rw [Metric.iUnion_closedBall_nat, measure_univ]
    _ = ⨆ n : ℕ, K 0 (Metric.closedBall (0 : E) (n : ℝ)) := hmono.measure_iUnion (μ := K 0)
    _ ≤ _ := iSup_le hball
  exact sub_le_iff_le_add.mpr (ENNReal.one_le_ofReal.mp htotal)

theorem main_proof : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (ε δ : ℝ), 0 < ε → 0 ≤ δ → δ < 1 →
    IsLeast {r : ℝ | ∃ K : Kernel E E, IsMarkovKernel K ∧
      (∀ x : E, K x {y | ε < dist y x} ≤ ENNReal.ofReal δ) ∧ r = dobrushin K} (1 - δ) := by
  intro E _ _ _ _ _ ε δ hε hδ hδ1
  have hweight : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hMarkov : IsMarkovKernel (resetKernel (X := E) δ) := resetKernel_markov hδ hweight
  letI : IsMarkovKernel (resetKernel (X := E) δ) := hMarkov
  have hmoves : ∀ x : E, resetKernel δ x {y | ε < dist y x} ≤ ENNReal.ofReal δ :=
    resetKernel_moves hε
  refine ⟨⟨resetKernel δ, hMarkov, hmoves, ?_⟩, ?_⟩
  · exact le_antisymm (dobrushin_lower (resetKernel δ) hδ hmoves)
      (resetKernel_dobrushin_le hδ hweight)
  · intro r hr
    rcases hr with ⟨K, hK, hm, rfl⟩
    letI : IsMarkovKernel K := hK
    exact dobrushin_lower K hδ hm

end DobrushinProof

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := DobrushinProof.main_proof
