import OMAStatements.S_mo_203931

namespace LeGenAI203931

open OMA.S_mo_203931

theorem main_proof : ∀ {X Y Z U : Type} (f : X → Y) (g : Y → Z) (y : U → Y),
    (∀ p : FP f y, ((f p.1.1, y p.1.2) : Y × Y) = (y p.1.2, y p.1.2)) ∧
    (∀ (w : FP (g ∘ f) (g ∘ y)) (t : Y), (f w.1.1, y w.1.2) = (t, t) →
      ∃! p : FP f y, p.1 = w.1 ∧ y p.1.2 = t) := by
  intro X Y Z U f g y
  refine ⟨fun p => by rw [p.2], fun w t h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine ⟨⟨w.1, h1.trans h2.symm⟩, ⟨rfl, h2⟩, fun p hp => ?_⟩
  exact Subtype.ext hp.1

end LeGenAI203931

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := LeGenAI203931.main_proof
