import OMAStatements.S_mo_145851

theorem OMA.solution : type_of% @OMA.S_mo_145851.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t z w hzw p
    simp only [OMA.S_mo_145851.M, OMA.S_mo_145851.infinityFrame, OMA.S_mo_145851.scale,
      OMA.S_mo_145851.finiteFrame, Prod.mk.injEq]
    constructor <;> grind
  · intro t ht z w
    have h : t * t⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel ht
    refine ⟨fun q => (t⁻¹ * q.1, q.2 - z * (t⁻¹ * q.1)),
      fun q => (q.2 + w * (t⁻¹ * q.1), -(t⁻¹ * q.1)), fun p => ?_⟩
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    all_goals simp only [OMA.S_mo_145851.finiteFrame, OMA.S_mo_145851.infinityFrame]
    all_goals grind
  · intro u v r
    simp [OMA.S_mo_145851.segre]
  · intro z p
    simp only [OMA.S_mo_145851.M]
    grind
  · intro a b ha hb hab i hi
    by_cases h : i < 0
    · have h1 := ha i h
      refine ⟨h1, ?_⟩
      rw [← hab i]
      exact h1
    · have h0 : 0 < i := by omega
      have h1 := hb i h0
      refine ⟨?_, h1⟩
      rw [hab i]
      exact h1
