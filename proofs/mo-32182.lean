import OMAStatements.S_mo_32182

namespace QABisimulationProof

theorem main_proof :
    ∀ {A C : Type} (δ : A → Set (C × A)) (Q : C → C → Prop)
      (R : A → A → Prop), Symmetric R →
      ((∀ ⦃x y⦄, R x y → ∀ ⦃a x'⦄, (a, x') ∈ δ x →
        ∃ b y', (b, y') ∈ δ y ∧ Q a b ∧ R x' y') ↔
      ∃ γ : {p : A × A // R p.1 p.2} →
          Set ({l : C × C // Q l.1 l.2} × {p : A × A // R p.1 p.2}),
        (∀ p, (fun t => (t.1.val.1, t.2.val.1)) '' γ p = δ p.val.1) ∧
        (∀ p, (fun t => (t.1.val.2, t.2.val.2)) '' γ p ⊆ δ p.val.2)) := by
  intro A C δ Q R _
  constructor
  · intro h
    refine ⟨fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧
      (t.1.val.2, t.2.val.2) ∈ δ p.val.2}, fun p => ?_, fun p => ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.1
      · rintro ⟨a, x'⟩ hax
        obtain ⟨b, y', hby, hQ, hR⟩ := h p.property hax
        exact ⟨(⟨(a, b), hQ⟩, ⟨(x', y'), hR⟩), ⟨hax, hby⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, h1, h2⟩ x y hxy a x' hax
    have hmem : (a, x') ∈ (fun t : {l : C × C // Q l.1 l.2} × {p : A × A // R p.1 p.2} =>
        (t.1.val.1, t.2.val.1)) '' γ ⟨(x, y), hxy⟩ := by
      rw [h1]
      exact hax
    obtain ⟨t, ht, he⟩ := hmem
    simp only [Prod.mk.injEq] at he
    refine ⟨t.1.val.2, t.2.val.2, h2 ⟨(x, y), hxy⟩ ⟨t, ht, rfl⟩, ?_, ?_⟩
    · rw [← he.1]
      exact t.1.property
    · rw [← he.2]
      exact t.2.property

end QABisimulationProof

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := QABisimulationProof.main_proof
