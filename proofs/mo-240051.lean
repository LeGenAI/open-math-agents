import OMAStatements.S_mo_240051

namespace HomeoMetricProof

open OMA.S_mo_240051 MeasureTheory Set

/-- The set of points of `[0,1] ⊆ ℝ` where two homeomorphisms differ. -/
def E (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : Set ℝ :=
  (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}

theorem d_eq (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : d f g = (volume (E f g)).toReal := rfl

theorem E_sub (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : E f g ⊆ Icc 0 1 := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

theorem vol_ne_top (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : volume (E f g) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (E_sub f g))

theorem d_eq_zero (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : d f g = 0 ↔ f = g := by
  rw [d_eq]
  constructor
  · intro h
    by_contra hfg
    have hne : ∃ x, f x ≠ g x := by
      by_contra hcon
      exact hfg (Homeomorph.ext fun x => not_not.mp fun hx => hcon ⟨x, hx⟩)
    obtain ⟨x0, hx0⟩ := hne
    have h0 : volume (E f g) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp h with h1 | h1
      · exact h1
      · exact absurd h1 (vol_ne_top f g)
    have hS : IsOpen {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} := isOpen_ne_fun f.continuous g.continuous
    obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.mp hS
    have hE : E f g = t ∩ Icc 0 1 := by
      rw [E, ← hpre, image_preimage_eq_inter_range, Subtype.range_coe]
    have hx0t : (x0 : ℝ) ∈ t := by
      have : x0 ∈ (Subtype.val ⁻¹' t) := by rw [hpre]; exact hx0
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht _ hx0t
    set δ := min ε (1 / 2) with hδ
    have hδpos : 0 < δ := lt_min hε (by norm_num)
    have hδε : δ ≤ ε := min_le_left _ _
    have hδh : δ ≤ 1 / 2 := min_le_right _ _
    have hx0a := x0.2.1
    have hx0b := x0.2.2
    have key : ∃ a, Ioo a (a + δ) ⊆ E f g := by
      rw [hE]
      by_cases hc : (x0 : ℝ) ≤ 1 / 2
      · refine ⟨x0, fun y hy => ⟨hball ?_, ?_, ?_⟩⟩
        · rw [Real.ball_eq_Ioo]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · linarith [hy.1]
        · linarith [hy.2]
      · refine ⟨x0 - δ, fun y hy => ⟨hball ?_, ?_, ?_⟩⟩
        · rw [Real.ball_eq_Ioo]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · linarith [hy.1]
        · linarith [hy.2]
    obtain ⟨a, ha⟩ := key
    have hle : volume (Ioo a (a + δ)) ≤ volume (E f g) := measure_mono ha
    rw [Real.volume_Ioo, h0] at hle
    have : a + δ - a ≤ 0 := by simpa using hle
    linarith
  · rintro rfl
    simp [E]

theorem main_proof :
    (∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, 0 ≤ d f g) ∧
    (∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, d f g = 0 ↔ f = g) ∧
    (∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, d f g = d g f) ∧
    (∀ f g h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, d f h ≤ d f g + d g h) := by
  refine ⟨fun f g => ENNReal.toReal_nonneg, d_eq_zero, ?_, ?_⟩
  · intro f g
    rw [d_eq, d_eq]
    have : E f g = E g f := by
      unfold E
      congr 1
      ext x
      exact ne_comm
    rw [this]
  · intro f g h
    rw [d_eq, d_eq, d_eq]
    have hsub : E f h ⊆ E f g ∪ E g h := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hfg : f x = g x
      · exact Or.inr ⟨x, fun h' => hx (hfg.trans h'), rfl⟩
      · exact Or.inl ⟨x, hfg, rfl⟩
    rw [← ENNReal.toReal_add (vol_ne_top f g) (vol_ne_top g h)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vol_ne_top f g, vol_ne_top g h⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))

end HomeoMetricProof

theorem OMA.solution : type_of% @OMA.S_mo_240051.main := HomeoMetricProof.main_proof
