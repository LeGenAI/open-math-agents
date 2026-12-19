import OMAStatements.S_mo_36450

open CategoryTheory CategoryTheory.MonoidalCategory

namespace Sol

section Unbundled

variable {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
  {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  (ρU : Representation k H U) (ρW : Representation k G W)
  (σ : Representation k G (TensorProduct k U W))

theorem rmul {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k H V)
    (a b : H) (v : V) : ρ a (ρ b v) = ρ (a * b) v := by
  rw [map_mul, Module.End.mul_apply]

theorem rinv {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k H V)
    (h : H) (v : V) : ρ h⁻¹ (ρ h v) = v := by
  rw [rmul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem rinv' {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k H V)
    (h : H) (v : V) : ρ h (ρ h⁻¹ v) = v := by
  rw [rmul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem tprodLR_apply {X : Type} [AddCommGroup X] [Module k X] (τ : Representation k G X)
    (g : G) (h : H) (x : X) :
    Representation.tprod ((Representation.leftRegular k H).comp φ) τ g
        (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) x) =
      TensorProduct.tmul k (MonoidAlgebra.single (φ g * h) (1 : k)) (τ g x) := by
  first
  | (rw [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
      Representation.ofMulAction_single, smul_eq_mul]; done)
  | simp

theorem indVMk_mul {A : Type} [AddCommGroup A] [Module k A] (ρ : Representation k G A)
    (g : G) (h : H) (a : A) :
    Representation.IndV.mk φ ρ (φ g * h) (ρ g a) = Representation.IndV.mk φ ρ h a := by
  have key := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k H).comp φ) ρ) g
    (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) a)
  rw [tprodLR_apply] at key
  exact key

theorem kH_tensor_ext {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {f g : TensorProduct k (MonoidAlgebra k H) X →ₗ[k] Y}
    (hfg : ∀ (h : H) (x : X), f (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) x) =
      g (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) x)) : f = g := by
  apply TensorProduct.ext
  apply MonoidAlgebra.lhom_ext'
  intro h
  apply LinearMap.ext_ring
  apply LinearMap.ext
  intro x
  exact hfg h x

theorem kH_tensor2_ext {Y : Type} [AddCommGroup Y] [Module k Y]
    {f g : TensorProduct k (MonoidAlgebra k H) (TensorProduct k U W) →ₗ[k] Y}
    (hfg : ∀ (h : H) (u : U) (w : W),
      f (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) (TensorProduct.tmul k u w)) =
      g (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) (TensorProduct.tmul k u w))) :
    f = g := by
  apply TensorProduct.ext
  apply MonoidAlgebra.lhom_ext'
  intro h
  apply LinearMap.ext_ring
  apply TensorProduct.ext'
  intro u w
  exact hfg h u w

theorem tensor_indV_ext {Y : Type} [AddCommGroup Y] [Module k Y]
    {f g : TensorProduct k U (Representation.IndV φ ρW) →ₗ[k] Y}
    (hfg : ∀ (u : U) (h : H) (w : W),
      f (TensorProduct.tmul k u (Representation.IndV.mk φ ρW h w)) =
      g (TensorProduct.tmul k u (Representation.IndV.mk φ ρW h w))) : f = g := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply Representation.IndV.hom_ext
  intro h
  apply LinearMap.ext
  intro w
  exact hfg u h w

theorem indV_tensor_ext {Y : Type} [AddCommGroup Y] [Module k Y]
    {f g : Representation.IndV φ σ →ₗ[k] Y}
    (hfg : ∀ (h : H) (u : U) (w : W),
      f (Representation.IndV.mk φ σ h (TensorProduct.tmul k u w)) =
      g (Representation.IndV.mk φ σ h (TensorProduct.tmul k u w))) : f = g := by
  apply Representation.IndV.hom_ext
  intro h
  apply TensorProduct.ext'
  intro u w
  exact hfg h u w

noncomputable def fwdB (h : H) : W →ₗ[k] U →ₗ[k] Representation.IndV φ σ :=
  (((TensorProduct.mk k U W).compr₂ (Representation.IndV.mk φ σ h)) ∘ₗ ρU h).flip

noncomputable def fwdPsi :
    TensorProduct k (MonoidAlgebra k H) W →ₗ[k] (U →ₗ[k] Representation.IndV φ σ) :=
  TensorProduct.lift ((Finsupp.linearCombination k (fwdB φ ρU σ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

theorem fwdPsi_single (h : H) (w : W) (u : U) :
    fwdPsi φ ρU σ (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k)) w) u =
      Representation.IndV.mk φ σ h (TensorProduct.tmul k (ρU h u) w) := by
  simp [fwdPsi, fwdB]

theorem fwdPsi_inv (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) (g : G) :
    fwdPsi φ ρU σ ∘ₗ Representation.tprod ((Representation.leftRegular k H).comp φ) ρW g =
      fwdPsi φ ρU σ := by
  apply kH_tensor_ext
  intro h w
  apply LinearMap.ext
  intro u
  rw [LinearMap.comp_apply, tprodLR_apply, fwdPsi_single, fwdPsi_single,
    ← indVMk_mul φ σ g h (TensorProduct.tmul k (ρU h u) w), hσ, TensorProduct.map_tmul,
    rmul ρU (φ g) h u]

noncomputable def fwdPhi (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) :
    Representation.IndV φ ρW →ₗ[k] (U →ₗ[k] Representation.IndV φ σ) :=
  Representation.Coinvariants.lift _ (fwdPsi φ ρU σ) (fwdPsi_inv φ ρU ρW σ hσ)

noncomputable def fwd (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) :
    TensorProduct k U (Representation.IndV φ ρW) →ₗ[k] Representation.IndV φ σ :=
  TensorProduct.lift (fwdPhi φ ρU ρW σ hσ).flip

theorem fwd_tmul_mk (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g))
    (u : U) (h : H) (w : W) :
    fwd φ ρU ρW σ hσ (TensorProduct.tmul k u (Representation.IndV.mk φ ρW h w)) =
      Representation.IndV.mk φ σ h (TensorProduct.tmul k (ρU h u) w) := by
  rw [fwd, TensorProduct.lift.tmul, LinearMap.flip_apply]
  exact fwdPsi_single φ ρU σ h w u

noncomputable def bwdC (h : H) :
    TensorProduct k U W →ₗ[k] TensorProduct k U (Representation.IndV φ ρW) :=
  TensorProduct.map (ρU h⁻¹) (Representation.IndV.mk φ ρW h)

noncomputable def bwdTheta :
    TensorProduct k (MonoidAlgebra k H) (TensorProduct k U W) →ₗ[k]
      TensorProduct k U (Representation.IndV φ ρW) :=
  TensorProduct.lift ((Finsupp.linearCombination k (bwdC φ ρU ρW)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

theorem bwdTheta_single (h : H) (u : U) (w : W) :
    bwdTheta φ ρU ρW (TensorProduct.tmul k (MonoidAlgebra.single h (1 : k))
        (TensorProduct.tmul k u w)) =
      TensorProduct.tmul k (ρU h⁻¹ u) (Representation.IndV.mk φ ρW h w) := by
  simp [bwdTheta, bwdC]

theorem bwdTheta_inv (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) (g : G) :
    bwdTheta φ ρU ρW ∘ₗ Representation.tprod ((Representation.leftRegular k H).comp φ) σ g =
      bwdTheta φ ρU ρW := by
  apply kH_tensor2_ext
  intro h u w
  rw [LinearMap.comp_apply, tprodLR_apply, hσ, TensorProduct.map_tmul, bwdTheta_single,
    bwdTheta_single, indVMk_mul φ ρW g h w, rmul ρU (φ g * h)⁻¹ (φ g) u, mul_inv_rev,
    inv_mul_cancel_right]

noncomputable def bwd (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) :
    Representation.IndV φ σ →ₗ[k] TensorProduct k U (Representation.IndV φ ρW) :=
  Representation.Coinvariants.lift _ (bwdTheta φ ρU ρW) (bwdTheta_inv φ ρU ρW σ hσ)

theorem bwd_mk (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) (h : H) (u : U) (w : W) :
    bwd φ ρU ρW σ hσ (Representation.IndV.mk φ σ h (TensorProduct.tmul k u w)) =
      TensorProduct.tmul k (ρU h⁻¹ u) (Representation.IndV.mk φ ρW h w) :=
  bwdTheta_single φ ρU ρW h u w

theorem fwd_bwd (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) :
    fwd φ ρU ρW σ hσ ∘ₗ bwd φ ρU ρW σ hσ = LinearMap.id := by
  apply indV_tensor_ext
  intro h u w
  rw [LinearMap.comp_apply, bwd_mk, fwd_tmul_mk, LinearMap.id_apply, rinv']

theorem bwd_fwd (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) :
    bwd φ ρU ρW σ hσ ∘ₗ fwd φ ρU ρW σ hσ = LinearMap.id := by
  apply tensor_indV_ext
  intro u h w
  rw [LinearMap.comp_apply, fwd_tmul_mk, bwd_mk, rinv, LinearMap.id_apply]

theorem fwd_comm (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) (x : H) :
    fwd φ ρU ρW σ hσ ∘ₗ (ρU.tprod (ρW.ind φ)) x = (σ.ind φ) x ∘ₗ fwd φ ρU ρW σ hσ := by
  apply tensor_indV_ext
  intro u h w
  rw [LinearMap.comp_apply (fwd φ ρU ρW σ hσ), LinearMap.comp_apply ((σ.ind φ) x),
    Representation.tprod_apply,
    TensorProduct.map_tmul, Representation.ind_mk, fwd_tmul_mk, fwd_tmul_mk,
    Representation.ind_mk, rmul ρU (h * x⁻¹) x u, inv_mul_cancel_right]

noncomputable def projEquiv (hσ : ∀ g, σ g = TensorProduct.map (ρU (φ g)) (ρW g)) :
    (ρU.tprod (ρW.ind φ)).Equiv (σ.ind φ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinear (fwd φ ρU ρW σ hσ) (bwd φ ρU ρW σ hσ) (fwd_bwd φ ρU ρW σ hσ)
      (bwd_fwd φ ρU ρW σ hσ))
    (fun x => fwd_comm φ ρU ρW σ hσ x)

end Unbundled

theorem part1 {k G H : Type} [CommRing k] [Group G] [Group H] (φ : G →* H)
    (U : Rep k H) (W : Rep k G) :
    ∃ e : (U ⊗ Rep.ind φ W) ≅ Rep.ind φ (Rep.res φ U ⊗ W),
      ∀ (u : U) (h : H) (w : W),
        e.hom.hom (TensorProduct.tmul k u (Representation.IndV.mk φ W.ρ h w)) =
          Representation.IndV.mk φ (Rep.res φ U ⊗ W).ρ h
            (TensorProduct.tmul k (U.ρ h u) w) := by
  refine ⟨Rep.mkIso (projEquiv φ U.ρ W.ρ (Rep.res φ U ⊗ W).ρ (fun _ => rfl)), fun u h w => ?_⟩
  exact fwd_tmul_mk φ U.ρ W.ρ (Rep.res φ U ⊗ W).ρ (fun _ => rfl) u h w

theorem tr_apply {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] (M : Rep k H) (h : H) (m : M) :
    ((Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
        (Rep.coindResAdjunction k S).counit.app M).hom
      (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ h m) = M.ρ h⁻¹ m := by
  rw [Rep.coindResAdjunction_counit_app, Iso.hom_inv_id_assoc]
  first
  | (simp [Rep.indResAdjunction]; done)
  | (simp [Rep.indResAdjunction, Rep.indResHomEquiv]; done)
  | (rw [← Adjunction.homEquiv_symm_id]; simp [Rep.indResAdjunction]; done)

theorem part2_core {k H : Type} [CommRing k] [Group H] (S : Subgroup H) (U W : Rep k H)
    (tr : ∀ M : Rep k H, Rep.ind S.subtype (Rep.res S.subtype M) ⟶ M)
    (htr : ∀ (M : Rep k H) (h : H) (m : M),
      (tr M).hom (Representation.IndV.mk S.subtype (Rep.res S.subtype M).ρ h m) = M.ρ h⁻¹ m) :
    ∃ e : (U ⊗ Rep.ind S.subtype (Rep.res S.subtype W)) ≅
        Rep.ind S.subtype (Rep.res S.subtype (U ⊗ W)),
      (U ◁ tr W = e.hom ≫ tr (U ⊗ W)) ∧
      (∀ n : ℕ,
        (groupCohomology.functor k H n).map (U ◁ tr W) =
          (groupCohomology.functor k H n).map e.hom ≫
            (groupCohomology.functor k H n).map (tr (U ⊗ W))) := by
  have hcore : U ◁ tr W = (Rep.mkIso (projEquiv S.subtype U.ρ (Rep.res S.subtype W).ρ
      (Rep.res S.subtype (U ⊗ W)).ρ (fun _ => rfl))).hom ≫ tr (U ⊗ W) := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    refine tensor_indV_ext S.subtype (Rep.res S.subtype W).ρ (fun u h w => ?_)
    calc TensorProduct.tmul k u
          ((tr W).hom (Representation.IndV.mk S.subtype (Rep.res S.subtype W).ρ h w))
        = TensorProduct.tmul k u (W.ρ h⁻¹ w) :=
          congrArg (TensorProduct.tmul k u) (htr W h w)
      _ = TensorProduct.tmul k (U.ρ h⁻¹ (U.ρ h u)) (W.ρ h⁻¹ w) :=
          congrArg (fun x => TensorProduct.tmul k x (W.ρ h⁻¹ w)) (rinv U.ρ h u).symm
      _ = (U ⊗ W).ρ h⁻¹ (TensorProduct.tmul k (U.ρ h u) w) := rfl
      _ = (tr (U ⊗ W)).hom (Representation.IndV.mk S.subtype (Rep.res S.subtype (U ⊗ W)).ρ h
            (TensorProduct.tmul k (U.ρ h u) w)) :=
          (htr (U ⊗ W) h (TensorProduct.tmul k (U.ρ h u) w)).symm
      _ = (tr (U ⊗ W)).hom (fwd S.subtype U.ρ (Rep.res S.subtype W).ρ
            (Rep.res S.subtype (U ⊗ W)).ρ (fun _ => rfl)
            (TensorProduct.tmul k u
              (Representation.IndV.mk S.subtype (Rep.res S.subtype W).ρ h w))) :=
          congrArg (tr (U ⊗ W)).hom
            (fwd_tmul_mk S.subtype U.ρ (Rep.res S.subtype W).ρ
              (Rep.res S.subtype (U ⊗ W)).ρ (fun _ => rfl) u h w).symm
  refine ⟨Rep.mkIso (projEquiv S.subtype U.ρ (Rep.res S.subtype W).ρ
      (Rep.res S.subtype (U ⊗ W)).ρ (fun _ => rfl)), hcore, fun n => ?_⟩
  exact (congrArg (groupCohomology.functor k H n).map hcore).trans
    ((groupCohomology.functor k H n).map_comp _ _)

theorem part2 {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (U W : Rep k H) :
    let tr (M : Rep k H) : Rep.ind S.subtype (Rep.res S.subtype M) ⟶ M :=
      (Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
        (Rep.coindResAdjunction k S).counit.app M
    ∃ e : (U ⊗ Rep.ind S.subtype (Rep.res S.subtype W)) ≅
        Rep.ind S.subtype (Rep.res S.subtype (U ⊗ W)),
      (U ◁ tr W = e.hom ≫ tr (U ⊗ W)) ∧
      (∀ n : ℕ,
        (groupCohomology.functor k H n).map (U ◁ tr W) =
          (groupCohomology.functor k H n).map e.hom ≫
            (groupCohomology.functor k H n).map (tr (U ⊗ W))) :=
  part2_core S U W
    (fun M => (Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
        (Rep.coindResAdjunction k S).counit.app M)
    (fun M h m => tr_apply S M h m)

theorem rho_eq_of_mk_eq {k H V : Type} [CommRing k] [Group H] [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (S : Subgroup H) (u : V) (hu : ∀ t ∈ S, ρ t u = u) (a b : H)
    (hab : (QuotientGroup.mk a : H ⧸ S) = QuotientGroup.mk b) : ρ a u = ρ b u := by
  have hmem : a⁻¹ * b ∈ S := QuotientGroup.eq.1 hab
  have hb : b = a * (a⁻¹ * b) := (mul_inv_cancel_left a b).symm
  rw [hb, ← rmul ρ a (a⁻¹ * b) u, hu _ hmem]

theorem part3 {k H : Type} [CommRing k] [Group H] (S : Subgroup H) [Fintype (H ⧸ S)]
    (s : H ⧸ S → H) (_hs : ∀ q : H ⧸ S, QuotientGroup.mk (s q) = q)
    (U W : Rep k H)
    (u : W) (_hu : u ∈ (Rep.res S.subtype W).ρ.invariants)
    (v : U) (_hv : v ∈ U.ρ.invariants) :
    (TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
      ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) ∧
    (∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v)) ∈
      (W ⊗ U).ρ.invariants := by
  have hv' : ∀ g : H, U.ρ g v = v := (Representation.mem_invariants U.ρ v).1 _hv
  have hu' : ∀ t ∈ S, W.ρ t u = u := fun t ht =>
    (Representation.mem_invariants (Rep.res S.subtype W).ρ u).1 _hu ⟨t, ht⟩
  have htens : ∀ (g : H) (a : W) (b : U),
      (W ⊗ U).ρ g (TensorProduct.tmul k a b) = TensorProduct.tmul k (W.ρ g a) (U.ρ g b) :=
    fun _ _ _ => rfl
  have hA : TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
      ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v) := by
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (congrArg (TensorProduct.tmul k (W.ρ (s q) u)) (hv' (s q))).symm.trans
      (htens (s q) u v).symm
  refine ⟨hA, ?_⟩
  rw [← hA]
  refine (Representation.mem_invariants _ _).2 (fun g => ?_)
  have hx : W.ρ g (∑ q : H ⧸ S, W.ρ (s q) u) = ∑ q : H ⧸ S, W.ρ (s q) u := by
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => ?_)
    have hq : (QuotientGroup.mk (g * s q) : H ⧸ S) = QuotientGroup.mk (s (g • q)) := by
      rw [_hs (g • q)]
      exact congrArg (fun x => g • x) (_hs q)
    rw [rmul W.ρ g (s q) u]
    exact rho_eq_of_mk_eq W.ρ S u hu' _ _ hq
  exact (htens g _ v).trans (congrArg₂ (TensorProduct.tmul k) hx (hv' g))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_36450.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k G H _ _ _ φ U W
    exact Sol.part1 φ U W
  · intro k H _ _ S _ _ U W
    exact Sol.part2 S U W
  · intro k H _ _ S _ s hs U W u hu v hv
    exact Sol.part3 S s hs U W u hu v hv
