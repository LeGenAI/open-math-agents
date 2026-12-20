import OMAStatements.S_mo_22335

open AlgebraicGeometry CategoryTheory

namespace Sol

/-- The ring map `z ↦ (z, conj z)`. -/
noncomputable def conjPair : ℂ →+* ℂ × ℂ := RingHom.prod (RingHom.id ℂ) (starRingEnd ℂ)

/-- The diagonal `ℂ → ℂ × ℂ` as a morphism of commutative rings. -/
noncomputable def diagHom : CommRingCat.of ℂ ⟶ CommRingCat.of (ℂ × ℂ) :=
  CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ))

/-- `z ↦ (z, conj z)` as a morphism of commutative rings. -/
noncomputable def conjHom : CommRingCat.of ℂ ⟶ CommRingCat.of (ℂ × ℂ) :=
  CommRingCat.ofHom conjPair

theorem flat_diag : Flat (Spec.map diagHom) :=
  Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField ℂ) _)

theorem surjective_diag : Surjective (Spec.map diagHom) := by
  constructor
  intro y
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum (ℂ × ℂ)))
  exact ⟨x, Subsingleton.elim (α := PrimeSpectrum ℂ) _ _⟩

theorem no_factor (ψ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ) (hk : ψ ≫ diagHom = conjHom) :
    False := by
  have e := congrArg (fun k : CommRingCat.of ℂ ⟶ CommRingCat.of (ℂ × ℂ) => k.hom Complex.I) hk
  change (algebraMap ℂ (ℂ × ℂ)) (ψ.hom Complex.I) = conjPair Complex.I at e
  rw [Prod.algebraMap_apply] at e
  simp only [conjPair, RingHom.prod_apply, RingHom.id_apply, Complex.conj_I,
    Algebra.algebraMap_self, Prod.ext_iff] at e
  obtain ⟨h1, h2⟩ := e
  rw [h1] at h2
  have h3 := congrArg Complex.im h2
  norm_num at h3

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22335.main) := by
  intro h
  obtain ⟨g, hg⟩ := h (Spec (CommRingCat.of (ℂ × ℂ))) (Spec (CommRingCat.of ℂ))
    (Spec.map Sol.diagHom) Sol.flat_diag Sol.surjective_diag (Spec (CommRingCat.of ℂ))
    (Spec.map Sol.conjHom)
    (fun x x' _ => Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp] at hg
  exact Sol.no_factor ψ (Spec.map_injective hg)
