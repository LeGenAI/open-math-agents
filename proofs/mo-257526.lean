import OMAStatements.S_mo_257526

namespace Sol

theorem section_vanishes {K : Type} [Lean.Grind.Field K] (p q : Int → K)
    (hp : ∀ i, i < 0 → p i = 0) (hq : ∀ i, i < 0 → q i = 0)
    (he : ∀ i, p i = q (-1 - i)) (i : Int) : p i = 0 ∧ q i = 0 := by
  by_cases hneg : i < 0
  · exact ⟨hp i hneg, hq i hneg⟩
  · have h1 : -1 - i < 0 := by omega
    have h2 := he (-1 - i)
    have h3 : -1 - (-1 - i) = i := by omega
    rw [h3] at h2
    exact ⟨(he i).trans (hq (-1 - i) h1), h2.symm.trans (hp (-1 - i) h1)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_257526.main := by
  intro K _
  refine ⟨fun z w h v => ?_, fun p q h => ?_⟩
  · have hwz : w * z = 1 := (Lean.Grind.CommSemiring.mul_comm w z).trans h
    rw [hwz]
  · intro hex
    obtain ⟨s, i, hi⟩ := hex
    have hs : OMA.S_mo_257526.chart (p s) ∧ OMA.S_mo_257526.chart (q s) ∧
        ∀ i, p s i = q s (-1 - i) := h s
    have hp : ∀ i, i < 0 → p s i = 0 := hs.1
    have hq : ∀ i, i < 0 → q s i = 0 := hs.2.1
    have hz := Sol.section_vanishes (p s) (q s) hp hq hs.2.2 i
    cases hi with
    | inl hi => exact hi hz.1
    | inr hi => exact hi hz.2
