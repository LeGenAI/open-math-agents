import OMAStatements.S_mo_371697

open CategoryTheory DualNumber

namespace Sol

/-- Every element `((a, y), h)` of the fibre product is the image of `(a, b)` with `f b = y.snd`. -/
theorem compare_surjective {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) :
    Function.Surjective (OMA.S_mo_371697.compare f) := by
  rintro ⟨⟨a, z⟩, hz⟩
  obtain ⟨b, hb⟩ := hf z.snd
  have h1 : f a = z.fst := hz
  refine ⟨((a, b) : A[ε]), ?_⟩
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact TrivSqZeroExt.ext h1 hb

/-- The kernel of `compare f` has square zero: its elements have vanishing first coordinate. -/
theorem compare_sq_zero {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (x y : A[ε]) (hx : OMA.S_mo_371697.compare f x = 0)
    (hy : OMA.S_mo_371697.compare f y = 0) : x * y = 0 := by
  have hx1 : x.fst = 0 := by
    have h0 := congrArg (fun t => t.val.1) hx
    exact h0
  have hy1 : y.fst = 0 := by
    have h0 := congrArg (fun t => t.val.1) hy
    exact h0
  apply TrivSqZeroExt.ext
  · simp [hx1]
  · simp [hx1, hy1]

/-- Transporting a glued object along an isomorphism keeps the gluing equation. -/
theorem glue_eq {C₀ C₁ C₂ C₃ : Type*} [Category C₀] [Category C₁] [Category C₂] [Category C₃]
    (U : C₀ ⥤ C₁) (V : C₀ ⥤ C₂) (r : C₁ ⥤ C₃) (s : C₂ ⥤ C₃) (c : V ⋙ s ≅ U ⋙ r)
    {p p' : C₀} (e : p' ≅ p) {x : C₁} {z : C₂} (a : U.obj p ≅ x) (b : V.obj p ≅ z)
    (i : s.obj z ≅ r.obj x) (h : s.mapIso b ≪≫ i = c.app p ≪≫ r.mapIso a) :
    s.mapIso (V.mapIso e ≪≫ b) ≪≫ i = c.app p' ≪≫ r.mapIso (U.mapIso e ≪≫ a) := by
  apply Iso.ext
  have h' := congrArg Iso.hom h
  have nat : s.map (V.map e.hom) ≫ c.hom.app p = c.hom.app p' ≫ r.map (U.map e.hom) :=
    c.hom.naturality e.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp,
    Category.assoc] at h' ⊢
  rw [h', ← Category.assoc (s.map (V.map e.hom)), nat, Category.assoc]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_371697.main := by
  intro A B iA aA iB aB f hf
  refine ⟨Sol.compare_surjective f hf, ?_⟩
  intro F hF U V r s q c glue x HA HB restrict classA classB H1 H2 H3 h
  obtain ⟨z, i, rfl⟩ := H1 h
  obtain ⟨p, a, b, hab⟩ := glue x z i
  obtain ⟨d, ⟨e⟩⟩ := hF (OMA.S_mo_371697.joint f) (OMA.S_mo_371697.compare f)
    (Sol.compare_surjective f hf) (Sol.compare_sq_zero f) p
  refine ⟨classA d (U.mapIso e ≪≫ a), ?_⟩
  rw [H3]
  exact H2 _ _ _ _ (V.mapIso e ≪≫ b) (Sol.glue_eq U V r s c e a b i hab)
