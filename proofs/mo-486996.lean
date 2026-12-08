import OMAStatements.S_mo_486996

namespace QuasiInvariantBumpProof

open Filter Topology

theorem main_proof : ∀ {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : G → E → E) (η : G →* Circle) (X : E) (Ω : Set E),
    (∃ b : E → ℝ, ContDiff ℝ ⊤ b ∧ (∀ Y, b Y ∈ Set.Icc 0 1) ∧
      (∀ᶠ Y in 𝓝 X, b Y = 1) ∧ tsupport b ⊆ Ω ∧ ∀ g Y, b (act g Y) = b Y) →
    ((∃ f : E → ℂ, ContDiff ℝ ⊤ f ∧
      (∀ Y, f Y ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∧
      (∀ᶠ Y in 𝓝 X, f Y = 1) ∧ tsupport f ⊆ Ω ∧
      ∀ g Y, f (act g Y) = (η g : ℂ) * f Y) ↔ ∀ g, η g = 1) := by
  intro G E _ _ _ act η X Ω ⟨b, hb, hb01, hb1, hbs, hbi⟩
  constructor
  · rintro ⟨f, -, hf01, hf1, -, hfi⟩ g
    have hX : f X = 1 := hf1.self_of_nhds
    have h := hfi g X
    rw [hX, mul_one] at h
    obtain ⟨r, hr, hrf⟩ := hf01 (act g X)
    rw [h] at hrf
    have habs := Circle.norm_coe (η g)
    rw [← hrf, Complex.norm_real, Real.norm_of_nonneg hr.1] at habs
    apply Circle.ext
    rw [Circle.coe_one, ← hrf, habs, Complex.ofReal_one]
  · intro hη
    refine ⟨fun Y => (b Y : ℂ), ?_, fun Y => ⟨b Y, hb01 Y, rfl⟩, ?_, ?_, ?_⟩
    · exact Complex.ofRealCLM.contDiff.comp hb
    · filter_upwards [hb1] with Y hY
      simp [hY]
    · have hs : tsupport (fun Y => (b Y : ℂ)) = tsupport b := by
        unfold tsupport
        congr 1
        ext Y
        simp [Function.mem_support]
      rw [hs]
      exact hbs
    · intro g Y
      simp [hη g, hbi g Y]

end QuasiInvariantBumpProof

theorem OMA.solution : type_of% @OMA.S_mo_486996.main := QuasiInvariantBumpProof.main_proof
