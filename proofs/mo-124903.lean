import OMAStatements.S_mo_124903

namespace LiveraniProof

open OMA.S_mo_124903
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section

variable {Ω : Type} {𝓕 : MeasurableSpace Ω} {P : Measure Ω}

/-- On a measurable set, both bounds have the same factor, the square root of its measure. -/
lemma indicator_bound {f : Ω → ℝ} {C : ℝ≥0} (hf : MemLp f 2 P)
    (hC : eLpNorm f 2 P ≤ C) {s : Set Ω} (hs : MeasurableSet s) :
    eLpNorm (s.indicator f) 1 P ≤ eLpNorm (s.indicator (fun _ : Ω => (C : ℝ))) 2 P := by
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal =
      1 / (2 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    one_le_two (hf.aestronglyMeasurable.restrict (s := s))
  rw [Measure.restrict_apply_univ, hexp] at h
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs,
    eLpNorm_indicator_const (p := 2) hs two_ne_zero ENNReal.ofNat_ne_top,
    Real.enorm_eq_ofReal C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact le_trans h (mul_le_mul_left (le_trans (eLpNorm_restrict_le f 2 P s) hC) _)

lemma unifIntegrable_one [IsFiniteMeasure P] {D : ℕ → Ω → ℝ}
    (hD : ∀ n, MemLp (D n) 2 P) {C : ℝ≥0} (hC : ∀ n, eLpNorm (D n) 2 P ≤ C) :
    UnifIntegrable D 1 P := by
  have hc : MemLp (fun _ : Ω => (C : ℝ)) 2 P := memLp_const (C : ℝ)
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hc.eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top hε
  refine ⟨δ, hδ, ?_⟩
  intro n s hs hPs
  exact le_trans (indicator_bound (hD n) (hC n) hs) (hsmall s hs hPs)

lemma condExp_bound {f d : Ω → ℝ} {m : MeasurableSpace Ω}
    (hf : Integrable f P) (hd : Integrable d P) (hm : P[f | m] =ᵐ[P] 0) :
    eLpNorm (P[d | m]) 1 P ≤ eLpNorm (f - d) 1 P := by
  have heq : P[f - d | m] =ᵐ[P] (0 : Ω → ℝ) - P[d | m] :=
    (condExp_sub hf hd m).trans (hm.sub EventuallyEq.rfl)
  have h := eLpNorm_condExp_le_eLpNorm (μ := P) (m := m) (p := 1) (f - d) le_rfl
  rw [eLpNorm_congr_ae heq, zero_sub, eLpNorm_neg] at h
  exact h

end

theorem main_proof : ∀ {Ω : Type} {𝓕 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓕₁ : MeasurableSpace Ω)
    (hsub : 𝓕₁ ≤ 𝓕) (D : ℕ → Ω → ℝ) (d : Ω → ℝ)
    (hD : ∀ n, MemLp (D n) 2 P) (hd : MemLp d 2 P)
    (hbound : ∃ C : ℝ≥0, ∀ n, eLpNorm (D n) 2 P ≤ C)
    (hlim : ∀ᵐ x ∂P, Tendsto (fun n => D n x) atTop (𝓝 (d x)))
    (hmean : ∀ n, P[D n | 𝓕₁] =ᵐ[P] 0),
    P[d | 𝓕₁] =ᵐ[P] 0 := by
  intro Ω 𝓕 P _instP 𝓕₁ _hsub D d hD hd hbound hlim hmean
  obtain ⟨C, hC⟩ := hbound
  have hL1 : Tendsto (fun n => eLpNorm (D n - d) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (hD n).aestronglyMeasurable) (hd.mono_exponent one_le_two)
      (unifIntegrable_one hD hC) hlim
  have hzero : eLpNorm (P[d | 𝓕₁]) 1 P ≤ 0 :=
    ge_of_tendsto' hL1 fun n =>
      condExp_bound ((hD n).integrable one_le_two) (hd.integrable one_le_two) (hmean n)
  have hi : Integrable (P[d | 𝓕₁]) P := integrable_condExp
  exact (eLpNorm_eq_zero_iff (p := 1) hi.aestronglyMeasurable one_ne_zero).mp
    (bot_unique hzero)

end LiveraniProof

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := LiveraniProof.main_proof
