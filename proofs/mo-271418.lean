import OMAStatements.S_mo_271418

open OMA.S_mo_271418 in
theorem OMA.solution : type_of% @OMA.S_mo_271418.main := by
  intro K _ _ _ _ _ _ μ
  have c1 : ∀ u v : K, P u v ↔ B u v ∨ TP u v := by
    intro u v
    simp only [P, TP, B]
    grind
  have c2 : ∀ u v : K, ¬(B u v ∧ TP u v) := by
    intro u v
    simp only [TP, B, P]
    grind
  have c3 : ∀ u v : K, Q u v → RB u v := by
    intro u v
    simp only [Q, RB, B]
    grind
  refine ⟨c1, c2, c3, ?_⟩
  intro hadd hmono h1 h2 h3
  have e1 := hadd c1 c2
  have e2 := hmono c3
  grind
