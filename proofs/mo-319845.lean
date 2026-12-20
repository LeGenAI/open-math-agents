import OMAStatements.S_mo_319845

namespace Sol

open MeasureTheory OMA.S_mo_319845

theorem width_pos {b : ℝ} (hb : 0 < b) : 0 < width b := by
  unfold width
  rw [Real.arsinh_pos_iff]
  have h : 0 < Real.sinh (b / 2) := Real.sinh_pos_iff.mpr (by linarith)
  exact one_div_pos.mpr h

theorem width_anti {l b : ℝ} (hl : 0 < l) (hlb : l ≤ b) : width b ≤ width l := by
  unfold width
  rw [Real.arsinh_le_arsinh]
  have h1 : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have h2 : Real.sinh (l / 2) ≤ Real.sinh (b / 2) := Real.sinh_le_sinh.mpr (by linarith)
  exact one_div_le_one_div_of_le h1 h2

/-- Cauchy–Schwarz on one parallel loop, for a probability measure and a constant weight. -/
theorem fiber {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (c L : ℝ) (hL : 0 ≤ L)
    (h1 : Integrable (fun z => f z * c) μ) (h2 : Integrable (fun z => (f z) ^ 2 * c) μ)
    (h3 : L ≤ ∫ z, f z * c ∂μ) : L ^ 2 ≤ c * ∫ z, (f z) ^ 2 * c ∂μ := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ z, f z * c ∂μ := ⟨_, rfl⟩
  rw [← hS] at h3
  have hpt : ∀ z, 2 * S * (f z * c) - S ^ 2 ≤ c * ((f z) ^ 2 * c) := by
    intro z
    nlinarith [sq_nonneg (f z * c - S)]
  have hi1 : Integrable (fun z => 2 * S * (f z * c) - S ^ 2) μ :=
    (h1.const_mul (2 * S)).sub (integrable_const (S ^ 2))
  have hi2 : Integrable (fun z => c * ((f z) ^ 2 * c)) μ := h2.const_mul c
  have hint := integral_mono hi1 hi2 hpt
  have e1 : ∫ z, (2 * S * (f z * c) - S ^ 2) ∂μ = 2 * S * S - S ^ 2 := by
    rw [integral_sub (h1.const_mul (2 * S)) (integrable_const (S ^ 2)), integral_const_mul,
      integral_const, probReal_univ, one_smul, ← hS]
  rw [e1, integral_const_mul] at hint
  nlinarith

theorem bound (μ : Measure I) [IsProbabilityMeasure μ] (B l L A w : ℝ) (hB : 0 < B)
    (hl : 0 < l) (hlB : l ≤ B) (hw : 0 < w) (hA : 0 < A) (hL : 0 ≤ L)
    (h : ∃ ρ : I → I → ℝ,
        (∀ᵐ t ∂μ, Integrable (fun z => ρ t z * circ l w t) μ ∧
          Integrable (fun z => (ρ t z) ^ 2 * circ l w t) μ ∧
          L ≤ ∫ z, ρ t z * circ l w t ∂μ) ∧
        Integrable (fun t => ∫ z, (ρ t z) ^ 2 * circ l w t ∂μ) μ ∧
        w * (∫ t, ∫ z, (ρ t z) ^ 2 * circ l w t ∂μ ∂μ) ≤ A) :
    L ^ 2 / A ≤ B * Real.cosh w / w := by
  obtain ⟨ρ, hae, hint, harea⟩ := h
  have hcpos : ∀ t : I, 0 < circ l w t := fun t => mul_pos hl (Real.cosh_pos _)
  have hcle : ∀ t : I, circ l w t ≤ B * Real.cosh w := by
    intro t
    unfold circ
    have ht0 : 0 ≤ t.val := t.2.1
    have ht1 : t.val ≤ 1 := t.2.2
    have h1 : Real.cosh (w * t.val) ≤ Real.cosh w := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hw.le ht0), abs_of_pos hw]
      nlinarith
    exact mul_le_mul hlB h1 (Real.cosh_pos _).le hB.le
  have hpt : ∀ᵐ t ∂μ, L ^ 2 ≤ (B * Real.cosh w) * ∫ z, (ρ t z) ^ 2 * circ l w t ∂μ := by
    filter_upwards [hae] with t ht
    obtain ⟨h1, h2, h3⟩ := ht
    have hf := fiber μ (ρ t) (circ l w t) L hL h1 h2 h3
    have hg : 0 ≤ ∫ z, (ρ t z) ^ 2 * circ l w t ∂μ :=
      integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (hcpos t).le)
    calc L ^ 2 ≤ circ l w t * ∫ z, (ρ t z) ^ 2 * circ l w t ∂μ := hf
      _ ≤ (B * Real.cosh w) * ∫ z, (ρ t z) ^ 2 * circ l w t ∂μ :=
        mul_le_mul_of_nonneg_right (hcle t) hg
  have hmono := integral_mono_ae (integrable_const (L ^ 2)) (hint.const_mul (B * Real.cosh w)) hpt
  rw [integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hK : 0 ≤ B * Real.cosh w := (mul_pos hB (Real.cosh_pos _)).le
  rw [div_le_div_iff₀ hA hw]
  have e1 := mul_le_mul_of_nonneg_right hmono hw.le
  have e2 := mul_le_mul_of_nonneg_left harea hK
  nlinarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_319845.main := by
  intro B hB
  have hw : 0 < OMA.S_mo_319845.width B := Sol.width_pos hB
  refine ⟨B * Real.cosh (OMA.S_mo_319845.width B / 2) / (OMA.S_mo_319845.width B / 2),
    div_pos (mul_pos hB (Real.cosh_pos _)) (half_pos hw), ?_⟩
  intro C P _ μ _ pants l len area hne hl harea hlen hρ
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, ?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p, rfl⟩
  have hla := hl a ha
  have hlt : OMA.S_mo_319845.width B / 2 < OMA.S_mo_319845.width (l a) :=
    lt_of_lt_of_le (half_lt_self hw) (Sol.width_anti hla.1 hla.2)
  exact Sol.bound μ B (l a) (len p a) (area p) _ hB hla.1 hla.2 (half_pos hw) (harea p)
    (hlen p a) (hρ a ha _ (half_pos hw) hlt p)
