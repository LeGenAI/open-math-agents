import OMAStatements.S_mo_106296

namespace SignGroup

open OMA.S_mo_106296
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

/-! ### Points of group schemes with an additive series -/

section Points

variable {X : Scheme.{u}}

theorem factor {A B Q : GroupScheme X} {i : A ⟶ B} {q : B ⟶ Q} (h : IsQuotient i q) {Y : Over X}
    (b : Y ⟶ B.X) (hb : b ≫ q.hom.hom = 1) : ∃ a : Y ⟶ A.X, a ≫ i.hom.hom = b := by
  obtain ⟨-, -, -, hp⟩ := h
  have h1 : b.left ≫ schemeHom q = Y.hom ≫ η[Q.X].left := by
    have h2 := congrArg (fun f => f.left) hb
    rw [Hom.one_def] at h2
    simp only [Over.comp_left, Over.toUnit_left] at h2
    exact h2
  refine ⟨Over.homMk (hp.lift b.left Y.hom h1) (hp.lift_snd _ _ _), ?_⟩
  ext1
  exact hp.lift_fst _ _ _

theorem factor_unique {A B Q : GroupScheme X} {i : A ⟶ B} {q : B ⟶ Q} (h : IsQuotient i q)
    {Y : Over X} (a a' : Y ⟶ A.X) (haa : a ≫ i.hom.hom = a' ≫ i.hom.hom) : a = a' := by
  obtain ⟨-, -, -, hp⟩ := h
  ext1
  refine hp.hom_ext ?_ ?_
  · exact congrArg (fun f => f.left) haa
  · exact (Over.w a).trans (Over.w a').symm

theorem no_two_torsion {B : GroupScheme X} (h : HasAdditiveSeries B) {Y : Over X}
    (h2 : IsUnit (2 : Γ(Y.left, ⊤))) : ∀ b : Y ⟶ B.X, b * b = 1 → b = 1 := by
  induction h with
  | trivial h =>
    obtain ⟨e⟩ := h
    intro b _
    have h1 : ∀ c : Y ⟶ _, c = c ≫ e.hom.hom.hom ≫ e.inv.hom.hom := fun c => by
      have h3 : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ :=
        congrArg (fun f => f.hom.hom) e.hom_inv_id
      rw [h3, Category.comp_id]
    rw [h1 b, h1 1, ← Category.assoc, ← Category.assoc]
    congr 1
    exact toUnit_unique _ _
  | step i q _ hq hQ ih =>
    intro b hb
    obtain ⟨e, -⟩ := hQ
    have h1 : b ≫ q.hom.hom = 1 := by
      have h3 : (b ≫ q.hom.hom) * (b ≫ q.hom.hom) = 1 := by
        rw [← MonObj.mul_comp, hb, MonObj.one_comp]
      have h4 := congrArg (e Y) h3
      rw [map_mul, map_one] at h4
      have h5 : (e Y (b ≫ q.hom.hom)).toAdd + (e Y (b ≫ q.hom.hom)).toAdd = 0 := h4
      rw [← two_mul] at h5
      have h6 := (h2.mul_right_eq_zero).1 h5
      refine (e Y).injective ?_
      rw [map_one]
      exact h6
    obtain ⟨a, ha⟩ := factor hq b h1
    have h3 : a * a = 1 := by
      refine factor_unique hq _ _ ?_
      rw [MonObj.mul_comp, ha, hb, MonObj.one_comp]
    rw [← ha, ih a h3, MonObj.one_comp]

end Points

/-! ### The trivial torus -/

section Trivial

variable {X : Scheme.{u}}

theorem isSplitTorus_of_subsingleton {S : GroupScheme X}
    (h : ∀ Y : Over X, Subsingleton (Y ⟶ S.X)) : IsSplitTorus S := by
  refine ⟨0, fun Y =>
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun a => (h Y).elim _ _
      right_inv := fun a => Subsingleton.elim _ _
      map_mul' := fun a b => Subsingleton.elim _ _ }, fun Y Z f p j => j.elim0⟩

theorem subsingleton_pullback {Y : Scheme.{u}} (f : Y ⟶ X) (Z : Over Y) :
    Subsingleton (Z ⟶ ((baseChange f).obj (Grp.trivial (Over X))).X) := by
  refine ⟨fun a b => ?_⟩
  apply ((Over.mapPullbackAdj f).homEquiv Z (𝟙_ (Over X))).symm.injective
  exact toUnit_unique _ _

theorem exists_unit (K : Type u) [Field K] [Infinite K] :
    ∃ a : (Γ(Spec (.of K), ⊤))ˣ, a * a ≠ 1 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  let f : K →+* Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv.hom
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (Scheme.ΓSpecIso (.of K)).hom.hom hab
    have h2 : ∀ a, (Scheme.ΓSpecIso (.of K)).hom.hom (f a) = a := fun a =>
      (Scheme.ΓSpecIso (.of K)).inv_hom_id_apply a
    rwa [h2, h2] at h1
  refine ⟨Units.map f (Units.mk0 x hx.1), fun h => ?_⟩
  have h1 : f (x * x) = f 1 := by
    have := congrArg Units.val h
    rw [map_mul, map_one]
    exact this
  rcases mul_self_eq_one_iff.1 (hf h1) with h2 | h2
  · exact hx.2.1 h2
  · exact hx.2.2 h2

/-- The trivial subgroup is a maximal torus of a group of exponent two. -/
theorem isMaximalTorus_trivial {G : GroupScheme X} (hG : (𝟙 G.X) * (𝟙 G.X) = 1)
    (i : Grp.trivial (Over X) ⟶ G) : IsMaximalTorus i := by
  refine ⟨?_, ⟨⊤, GrothendieckTopology.top_mem _ _, fun Y f _ =>
    isSplitTorus_of_subsingleton (subsingleton_pullback f)⟩, ?_⟩
  · have h1 : schemeHom i ≫ G.X.hom = 𝟙 X := Over.w i.hom.hom
    have h2 : ∀ {Z : Scheme.{u}} (a : Z ⟶ X), (a ≫ schemeHom i) ≫ G.X.hom = a := fun a =>
      (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h1).trans (Category.comp_id a))
    exact ⟨fun a b hab => (h2 a).symm.trans ((congrArg (· ≫ G.X.hom) hab).trans (h2 b))⟩
  · intro x F S j k hS hj hk
    obtain ⟨r, e, he⟩ := hS
    have hFG : ∀ {Y : Over _} (g : Y ⟶ (F.obj G).X), g * g = 1 := fun {Y} g => by
      have h1 : (𝟙 (F.obj G).X) * (𝟙 (F.obj G).X) = 1 := by
        have h2 := Functor.map_mul (Over.pullback (geometricPoint x)) (𝟙 G.X) (𝟙 G.X)
        rw [hG, Functor.map_one, CategoryTheory.Functor.map_id] at h2
        exact h2.symm
      have h3 := congrArg (g ≫ ·) h1
      simp only [MonObj.comp_mul, MonObj.comp_one, Category.comp_id] at h3
      exact h3
    have hr : r = 0 := by
      by_contra hr
      obtain ⟨a, ha⟩ := exists_unit (AlgebraicClosure (X.residueField x))
      let Y : Over (Spec (.of (AlgebraicClosure (X.residueField x)))) := 𝟙_ _
      let v : Fin r → (Γ(Y.left, ⊤))ˣ := fun _ => a
      let p : Y ⟶ S.X := (e Y).symm v
      have h1 : p * p = 1 := by
        have h2 : (p * p) ≫ j.hom.hom = 1 ≫ j.hom.hom := by
          rw [MonObj.mul_comp, hFG, MonObj.one_comp]
        ext1
        rw [← cancel_mono (schemeHom j)]
        exact congrArg (fun f => f.left) h2
      have h3 : v * v = 1 := by
        have h4 := congrArg (e Y) h1
        rw [map_mul, map_one, MulEquiv.apply_symm_apply] at h4
        exact h4
      exact ha (congrFun h3 ⟨0, Nat.pos_of_ne_zero hr⟩)
    subst hr
    have hSs : ∀ Y, Subsingleton (Y ⟶ S.X) := fun Y =>
      ⟨fun a b => (e Y).injective (Subsingleton.elim _ _)⟩
    have hT := subsingleton_pullback (X := X) (geometricPoint x)
    have : IsMonHom (1 : S.X ⟶ (F.obj (Grp.trivial (Over X))).X) :=
      ⟨(hT _).elim _ _, (hT _).elim _ _⟩
    refine ⟨Grp.homMk 1, ?_, ?_⟩
    · refine Grp.hom_ext _ _ ?_
      exact (hT _).elim _ _
    · refine Grp.hom_ext _ _ ?_
      exact (hSs _).elim _ _

end Trivial

/-! ### The group of square roots of one -/

section Roots

variable (k : Type u) [Field k] [CharZero k]

/-- The group algebra of the group with two elements. -/
abbrev Alg : Type u := MonoidAlgebra k (Multiplicative (ZMod 2))

variable {k} in
/-- The nontrivial group element. -/
noncomputable def gen : Alg k := MonoidAlgebra.of k _ (Multiplicative.ofAdd 1)

omit [CharZero k] in
theorem gen_mul_gen : (gen : Alg k) * gen = 1 := by
  exact (map_mul (MonoidAlgebra.of k (Multiplicative (ZMod 2))) _ _).symm.trans
    ((congrArg (MonoidAlgebra.of k (Multiplicative (ZMod 2)))
      (by decide : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1)).trans
      (map_one _))

omit [CharZero k] in
theorem algHom_ext' {B : Type*} [Semiring B] [Algebra k B] {f g : Alg k →ₐ[k] B}
    (h : f gen = g gen) : f = g := by
  refine MonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
  have hall : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have ha := hall a
  rcases ha with rfl | rfl
  · exact (map_one f).trans (map_one g).symm
  · exact h

theorem formallyUnramified : Algebra.FormallyUnramified k (Alg k) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g hfg
  refine algHom_ext' k ?_
  have h1 : f gen - g gen ∈ I := by
    rw [← Ideal.Quotient.eq]
    exact congrArg (fun h => h gen) hfg
  have h2 : (f gen - g gen) * (f gen - g gen) = 0 := by
    have : (f gen - g gen) * (f gen - g gen) ∈ I ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul h1 h1
    rwa [hI] at this
  have h3 : f gen * f gen = 1 := by rw [← map_mul, gen_mul_gen, map_one]
  have h4 : g gen * g gen = 1 := by rw [← map_mul, gen_mul_gen, map_one]
  have h5 : IsUnit (2 : B) := by
    have : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
    have := this.map (algebraMap k B)
    rwa [map_ofNat] at this
  have h6 : 2 * (f gen - g gen) = 0 := by
    linear_combination (f gen) * h2 - (f gen - 2 * g gen) * h3 - (f gen) * h4
  exact sub_eq_zero.1 (h5.mul_right_eq_zero.1 h6)

instance : Module.Finite k (Alg k) :=
  Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) k)

theorem smooth_alg : Algebra.Smooth k (Alg k) := by
  have := formallyUnramified k
  have : Algebra.FormallyEtale k (Alg k) := 
    Algebra.FormallyEtale.of_formallyUnramified_of_field k (Alg k)
  have : Algebra.FinitePresentation k (Alg k) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact ⟨inferInstance, inferInstance⟩

/-- The group scheme of square roots of one. -/
noncomputable def grp : GroupScheme (Spec (.of k)) :=
  ⟨(Spec (.of (Alg k))).asOver (Spec (.of k))⟩

instance : IsCommMonObj (grp k).X :=
  inferInstanceAs (IsCommMonObj ((Spec (.of (Alg k))).asOver (Spec (.of k))))

instance : Smooth (grp k).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 (smooth_alg k)

instance : QuasiCompact (grp k).X.hom := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k))))
  infer_instance

omit [CharZero k] in
theorem conv_one_gen {T : Type u} [CommRing T] [Algebra k T] :
    (1 : WithConv (Alg k →ₐ[k] T)).ofConv gen = 1 := by
  have h1 : Coalgebra.counit (R := k) (gen : Alg k) = 1 := by simp [gen]
  change algebraMap k T (Coalgebra.counit (gen : Alg k)) = 1
  rw [h1, map_one]

omit [CharZero k] in
theorem conv_mul_self {T : Type u} [CommRing T] [Algebra k T] (f : WithConv (Alg k →ₐ[k] T)) :
    f * f = 1 := by
  refine WithConv.ofConv_injective (algHom_ext' k ?_)
  have h1 : f.ofConv gen * f.ofConv gen = 1 := by rw [← map_mul, gen_mul_gen, map_one]
  have h2 : (f * f).ofConv gen = f.ofConv gen * f.ofConv gen := by
    rw [AlgHom.convMul_def]
    simp [gen]
  rw [h2, h1, conv_one_gen]

omit [CharZero k] in
theorem id_mul_id : (𝟙 (grp k).X) * (𝟙 (grp k).X) = 1 := by
  obtain ⟨f, hf⟩ := (Spec.mapMulEquiv (R := k) (S := Alg k) (T := Alg k)).surjective (𝟙 (grp k).X)
  have h1 := congrArg (Spec.mapMulEquiv (R := k) (S := Alg k) (T := Alg k)) (conv_mul_self k f)
  rw [map_mul, map_one, hf] at h1
  exact h1

omit [CharZero k] in
theorem gen_ne_one : (gen : Alg k) ≠ 1 := fun h => by
  have h1 := MonoidAlgebra.of_injective (R := k) (M := Multiplicative (ZMod 2))
    (h.trans (map_one (MonoidAlgebra.of k (Multiplicative (ZMod 2)))).symm)
  exact absurd h1 (by decide)

omit [CharZero k] in
theorem id_ne_one : (𝟙 (grp k).X) ≠ 1 := fun h => by
  have h1 : Spec.mapMulEquiv (R := k) (S := Alg k) (T := Alg k) (WithConv.toConv (AlgHom.id k _)) =
      𝟙 (grp k).X := by
    ext1
    exact Spec.map_id _
  have h2 : WithConv.toConv (AlgHom.id k (Alg k)) = 1 := by
    apply (Spec.mapMulEquiv (R := k) (S := Alg k) (T := Alg k)).injective
    rw [map_one]
    exact h1.trans h
  have h3 := congrArg (fun f => f.ofConv gen) h2
  exact gen_ne_one k (h3.trans (conv_one_gen k))

theorem isUnit_two {Z : Scheme.{u}} (t : Z ⟶ Spec (.of k)) : IsUnit (2 : Γ(Z, ⊤)) := by
  have h1 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
  have h2 := (h1.map (Scheme.ΓSpecIso (.of k)).inv.hom).map t.appTop.hom
  rwa [map_ofNat, map_ofNat] at h2

theorem no_quotient {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [IsIso f]
    (i : Grp.trivial (Over (Spec (.of k))) ⟶ grp k) {Q : GroupScheme W}
    (q : (baseChange f).obj (grp k) ⟶ Q) (hq : IsQuotient ((baseChange f).map i) q)
    (hQ : HasAdditiveSeries Q) : False := by
  let Y := ((baseChange f).obj (grp k)).X
  have h1 : (𝟙 Y) * (𝟙 Y) = 1 := by
    have h2 := Functor.map_mul (Over.pullback f) (𝟙 (grp k).X) (𝟙 (grp k).X)
    rw [id_mul_id, Functor.map_one, CategoryTheory.Functor.map_id] at h2
    exact h2.symm
  have h2 : (𝟙 Y) ≫ q.hom.hom = 1 := by
    refine no_two_torsion hQ (isUnit_two k (Y.hom ≫ f)) _ ?_
    rw [← MonObj.mul_comp, h1, MonObj.one_comp]
  obtain ⟨a, ha⟩ := factor hq (𝟙 Y) h2
  have h3 : 𝟙 Y = 1 := by
    rw [← ha, (subsingleton_pullback f Y).elim a 1, MonObj.one_comp]
  have h4 : (Over.pullback f).map (𝟙 (grp k).X) = (Over.pullback f).map 1 := by
    rw [Functor.map_one, CategoryTheory.Functor.map_id]
    exact h3
  refine id_ne_one k ?_
  ext1
  have h5 := congrArg (fun g => g.left ≫ pullback.fst _ _) h4
  simp only [Over.pullback_map_left, pullback.lift_fst] at h5
  exact (cancel_epi _).1 h5

end Roots

theorem main_disproof : ¬ (type_of% @OMA.S_mo_106296.main.{u}) := by
  intro h
  let k := ULift.{u} ℂ
  have : CharZero k := ⟨fun a b hab => Nat.cast_injective (R := ℂ) (congrArg ULift.down hab)⟩
  obtain ⟨U, hU, Q, q, hq, hQ⟩ := h (Spec (.of k)) (𝟙 _) (grp k) (Grp.trivial _) default
    (isMaximalTorus_trivial (id_mul_id k) _)
  have hU' : U = ⊤ := by
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
    refine top_le_iff.1 fun y _ => ?_
    have : y = x := Subsingleton.elim (α := PrimeSpectrum k) y x
    rw [this]
    exact hx
  subst hU'
  have : IsIso (⊤ : (Spec (.of k)).Opens).ι := (Scheme.topIso (Spec (.of k))).isIso_hom
  exact no_quotient k _ _ q hq hQ

end SignGroup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106296.main) := SignGroup.main_disproof
