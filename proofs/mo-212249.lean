import OMAStatements.S_mo_212249

namespace OrbitMappingProof

open OMA.S_mo_212249

section Maps

variable (G E X : Type) [Group G] [TopologicalSpace E] [MulAction G E] [TopologicalSpace X]

abbrev Invariants :=
  {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}

def projection : C(E, MulAction.orbitRel.Quotient G E) :=
  ⟨Quotient.mk (MulAction.orbitRel G E),
    continuous_quotient_mk' (s := MulAction.orbitRel G E)⟩

def pullback (f : C(MulAction.orbitRel.Quotient G E, X)) : Invariants G E X :=
  ⟨f.comp (projection G E), by
    intro g e
    exact congrArg (fun q => f q)
      (MulAction.orbitRel.Quotient.quotient_smul_eq (g := g) (a := e))⟩

theorem respects_orbits (f : Invariants G E X) (a b : E)
    (h : MulAction.orbitRel G E a b) : f.val a = f.val b := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  exact f.property g b

def descend (f : Invariants G E X) : C(MulAction.orbitRel.Quotient G E, X) where
  toFun := Quotient.lift (fun e : E => f.val e) (respects_orbits G E X f)
  continuous_toFun :=
    Continuous.quotient_lift (s := MulAction.orbitRel G E) (f := fun e : E => f.val e)
      f.val.continuous_toFun (respects_orbits G E X f)

theorem descend_pullback (f : C(MulAction.orbitRel.Quotient G E, X)) :
    descend G E X (pullback G E X f) = f := by
  apply ContinuousMap.ext
  intro q
  induction q using Quotient.inductionOn
  rfl

theorem pullback_descend (f : Invariants G E X) :
    pullback G E X (descend G E X f) = f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro e
  rfl

theorem continuous_pullback : Continuous (pullback G E X) := by
  exact Continuous.subtype_mk
    (p := fun f : C(E, X) => ∀ (g : G) (e : E), f (g • e) = f e)
    (ContinuousMap.continuous_precomp (Z := X) (projection G E))
    (fun f => (pullback G E X f).property)

theorem continuous_descend [LocallyCompactSpace E] [ContinuousConstSMul G E] :
    Continuous (descend G E X) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  -- The product with the identity is still an open quotient map.
  have hp : IsOpenQuotientMap
      (Prod.map (id : Invariants G E X → Invariants G E X)
        (Quotient.mk (MulAction.orbitRel G E))) :=
    IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk
  apply hp.continuous_comp_iff.mp
  -- On representatives, the uncurried map is ordinary evaluation.
  change Continuous (fun p : Invariants G E X × E => p.1.val p.2)
  exact ContinuousMap.continuous_uncurry_of_continuous
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Invariants G E X, C(E, X)))

end Maps

theorem main_proof :
    ∀ (G E X : Type) [Group G] [TopologicalSpace E] [LocallyCompactSpace E]
      [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace X],
      Nonempty
        (C(MulAction.orbitRel.Quotient G E, X) ≃ₜ
          {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}) := by
  intro G E X groupG topE localE actionGE contGE topX
  exact ⟨{
    toFun := pullback G E X
    invFun := descend G E X
    left_inv := descend_pullback G E X
    right_inv := pullback_descend G E X
    continuous_toFun := continuous_pullback G E X
    continuous_invFun := continuous_descend G E X
  }⟩

end OrbitMappingProof

theorem OMA.solution : type_of% @OMA.S_mo_212249.main := OrbitMappingProof.main_proof
