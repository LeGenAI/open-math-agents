import OMAStatements.S_mo_208422

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Sol

variable (X : Scheme.{u})

noncomputable def idealSub (U : X.Opens) :
    (SheafOfModules.unit X.ringCatSheaf).val.Submodule where
  obj W :=
    { carrier := {s | X.basicOpen (show Γ(X, W.unop) from s) ≤ U}
      add_mem' := fun {a b} ha hb =>
        (X.basicOpen_add_le (show Γ(X, W.unop) from a) b).trans (sup_le ha hb)
      zero_mem' := by
        show X.basicOpen (0 : Γ(X, W.unop)) ≤ U
        simp
      smul_mem' := fun r s hs => by
        show X.basicOpen ((show Γ(X, W.unop) from r) * (show Γ(X, W.unop) from s)) ≤ U
        rw [Scheme.basicOpen_mul]
        exact inf_le_right.trans hs }
  map {W W'} f s hs := by
    show X.basicOpen (X.presheaf.map f (show Γ(X, W.unop) from s)) ≤ U
    rw [Scheme.basicOpen_res]
    exact inf_le_right.trans hs

lemma mem_idealSub (U : X.Opens) (W : X.Opens) (s : Γ(X, W)) :
    s ∈ (idealSub X U).obj (op W) ↔ X.basicOpen s ≤ U := Iff.rfl

lemma idealSub_isSheaf (U : X.Opens) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (idealSub X U).toPresheafOfModules.presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 ?_
  intro ι V sf hsf
  let sf' : ∀ i, Γ(X, V i) := fun i => (sf i).1
  have hc : TopCat.Presheaf.IsCompatible X.sheaf.1 V sf' := by
    intro i j
    exact congrArg Subtype.val (hsf i j)
  obtain ⟨s0, hs0, huniq⟩ := X.sheaf.existsUnique_gluing V sf' hc
  let s : Γ(X, iSup V) := s0
  have hs : ∀ i, X.presheaf.map (Opens.leSupr V i).op s = sf' i := hs0
  have hmem : X.basicOpen s ≤ U := by
    intro x hx
    have hx' : x ∈ iSup V := X.basicOpen_le s hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx'
    have : x ∈ X.basicOpen (X.presheaf.map (Opens.leSupr V i).op s) := by
      rw [Scheme.basicOpen_res]
      exact ⟨hi, hx⟩
    rw [hs i] at this
    exact (sf i).2 this
  refine ⟨⟨s, hmem⟩, fun i => Subtype.ext (hs i), ?_⟩
  intro t ht
  apply Subtype.ext
  apply huniq
  intro i
  exact congrArg Subtype.val (ht i)

noncomputable def idealSheaf (U : X.Opens) : SheafOfModules.{u} X.ringCatSheaf where
  val := (idealSub X U).toPresheafOfModules
  isSheaf := idealSub_isSheaf X U

noncomputable def idealι (U : X.Opens) :
    idealSheaf X U ⟶ SheafOfModules.unit X.ringCatSheaf :=
  ⟨(idealSub X U).ι⟩

lemma idealι_app (U W : X.Opens) (s : (idealSheaf X U).val.obj (op W)) :
    (idealι X U).val.app (op W) s = (show ↥((idealSub X U).obj (op W)) from s).1 := rfl

lemma res_top {X : Scheme.{u}} (x : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op x = x := by
  rw [show (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ from rfl, op_id, X.presheaf.map_id]
  rfl

section QC

open Limits

noncomputable def presOver {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (hV : IsAffineOpen V)
    (P : (M.restrict hV.fromSpec).Presentation) :
    ((show SheafOfModules.{u} X.ringCatSheaf from M).over V).Presentation := by
  let P1 := Scheme.Modules.presentationRestrict hV.isoSpec.hom P
  let iso1 : (M.restrict hV.fromSpec).restrict hV.isoSpec.hom ≅ M.restrict V.ι :=
    ((Scheme.Modules.restrictFunctorComp hV.isoSpec.hom hV.fromSpec).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hV.isoSpec_hom_fromSpec).app M
  haveI : IsIso (C := SheafOfModules.{u} (V : Scheme.{u}).ringCatSheaf) iso1.hom :=
    ⟨⟨iso1.inv, iso1.hom_inv_id, iso1.inv_hom_id⟩⟩
  let P2 := SheafOfModules.Presentation.ofIsIso.{u, u, u} iso1.hom P1
  let η := (TopologicalSpace.Opens.sheafOfModulesEquivOverInverseUnit V X.ringCatSheaf).symm
  let Finv : SheafOfModules.{u} (V : Scheme.{u}).ringCatSheaf ⥤
      SheafOfModules.{u} (X.ringCatSheaf.over V) := (Scheme.Modules.overEquiv V).inverse
  haveI : Limits.PreservesColimitsOfSize.{u, u} Finv :=
    (Scheme.Modules.overEquiv V).symm.toAdjunction.leftAdjoint_preservesColimits
  let P3 := P2.map Finv η
  let iso2 : (Scheme.Modules.overEquiv V).inverse.obj (M.restrict V.ι) ≅
      (show SheafOfModules.{u} X.ringCatSheaf from M).over V :=
    (Scheme.Modules.overEquiv V).inverse.mapIso
      ((Scheme.Modules.overFunctorEquiv V).app M).symm ≪≫
      ((Scheme.Modules.overEquiv V).unitIso.app _).symm
  exact SheafOfModules.Presentation.ofIsIso.{u, u, u} iso2.hom P3

theorem qc_of_affine {X : Scheme.{u}} (M : X.Modules)
    (H : ∀ (V : X.Opens) (hV : IsAffineOpen V), Nonempty (M.restrict hV.fromSpec).Presentation) :
    OMA.S_mo_208422.quasiCoherent X M := by
  have q := SheafOfModules.QuasicoherentData.mk
      (M := (show SheafOfModules.{u} X.ringCatSheaf from M))
      (I := X.affineOpens) (fun V => V.1)
      ((Opens.coversTop_iff (U := fun V : X.affineOpens => V.1)).2
        (iSup_affineOpens_eq_top X))
      (fun V => presOver M V.1 V.2 (H V.1 V.2).some)
  exact q.isQuasicoherent

end QC

section Affine

variable {R : CommRingCat.{u}}

lemma algebraMap_eq_res (W : (Spec R).Opens) (r : R) :
    (Spec R).presheaf.map (homOfLE le_top : W ⟶ ⊤).op ((Scheme.ΓSpecIso R).inv r) =
      algebraMap R Γ(Spec R, W) r := rfl

lemma spec_basicOpen_alg (W : (Spec R).Opens) (r : R) :
    (Spec R).basicOpen (algebraMap R Γ(Spec R, W) r) = W ⊓ PrimeSpectrum.basicOpen r := by
  rw [← algebraMap_eq_res, Scheme.basicOpen_res, basicOpen_eq_of_affine]

theorem idealSpec_localizing (U' : (Spec R).Opens) :
    IsLocalizing (modulesSpecToSheaf.obj (show (Spec R).Modules from idealSheaf (Spec R) U')) := by
  intro g
  let M : (Spec R).Modules := idealSheaf (Spec R) U'
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen g
  let ρ := ((modulesSpecToSheaf.obj M).obj.map D.leTop.op).hom
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have := (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) (U := D) g le_rfl).pow n
    rw [← map_pow] at this
    exact this
  · intro y
    let y' : ↥((idealSub (Spec R) U').obj (op D)) := y
    let s0 : Γ(Spec R, D) := y'.1
    have hs0 : (Spec R).basicOpen s0 ≤ U' := y'.2
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) s0
    simp only at ha
    have hmem : (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv (a * g)) ≤ U' := by
      rw [basicOpen_eq_of_affine, PrimeSpectrum.basicOpen_mul]
      have h1 := congrArg (Spec R).basicOpen ha
      rw [spec_basicOpen_alg, Scheme.basicOpen_mul] at h1
      intro z hz
      have hz' : z ∈ D ⊓ PrimeSpectrum.basicOpen a := ⟨hz.2, hz.1⟩
      rw [← h1] at hz'
      exact hs0 hz'.1
    let x1 : ↥((idealSub (Spec R) U').obj (op ⊤)) := ⟨(Scheme.ΓSpecIso R).inv (a * g), hmem⟩
    refine ⟨⟨x1, ⟨g ^ (n + 1), n + 1, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    show algebraMap R Γ(Spec R, D) (g ^ (n + 1)) * s0 =
      (Spec R).presheaf.map (homOfLE le_top : D ⟶ ⊤).op ((Scheme.ΓSpecIso R).inv (a * g))
    rw [algebraMap_eq_res, pow_succ, map_mul, map_mul, ← ha]
    ring
  · intro x1 x2 h
    let x1' : ↥((idealSub (Spec R) U').obj (op ⊤)) := x1
    let x2' : ↥((idealSub (Spec R) U').obj (op ⊤)) := x2
    let v1 : Γ(Spec R, ⊤) := x1'.1
    let v2 : Γ(Spec R, ⊤) := x2'.1
    have h' : (Spec R).presheaf.map (homOfLE le_top : D ⟶ ⊤).op v1 =
        (Spec R).presheaf.map (homOfLE le_top : D ⟶ ⊤).op v2 :=
      congrArg (fun t : ↥((idealSub (Spec R) U').obj (op D)) => t.1) h
    let r1 := (Scheme.ΓSpecIso R).hom v1
    let r2 := (Scheme.ΓSpecIso R).hom v2
    have e1 : v1 = (Scheme.ΓSpecIso R).inv r1 := ((Scheme.ΓSpecIso R).hom_inv_id_apply v1).symm
    have e2 : v2 = (Scheme.ΓSpecIso R).inv r2 := ((Scheme.ΓSpecIso R).hom_inv_id_apply v2).symm
    rw [e1, e2, algebraMap_eq_res, algebraMap_eq_res] at h'
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) h'
    refine ⟨c, ?_⟩
    apply Subtype.ext
    show algebraMap R Γ(Spec R, ⊤) (c : R) * v1 = algebraMap R Γ(Spec R, ⊤) (c : R) * v2
    rw [e1, e2, ← algebraMap_eq_res, res_top, ← map_mul, ← map_mul, hc]

noncomputable def idealSpecPres (U' : (Spec R).Opens) :
    SheafOfModules.Presentation.{u} (idealSheaf (Spec R) U') := by
  let M : (Spec R).Modules := idealSheaf (Spec R) U'
  haveI h1 : IsIso M.fromTildeΓ :=
    (isIso_fromTildeΓ_iff_isLocalizing M).2 (idealSpec_localizing U')
  let e := asIso M.fromTildeΓ
  haveI : IsIso (C := SheafOfModules.{u} (Spec R).ringCatSheaf) M.fromTildeΓ :=
    ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact SheafOfModules.Presentation.ofIsIso.{u} M.fromTildeΓ
    (presentationTilde.{u} _ Set.univ (by simp) _ (Submodule.span_eq _))

end Affine

section Restrict

variable {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] (U : Z.Opens)

lemma image_le_of_le_preimage {A : Y.Opens} (h : A ≤ f ⁻¹ᵁ U) : f ''ᵁ A ≤ U := by
  rintro _ ⟨a, ha, rfl⟩
  exact h ha

lemma le_preimage_of_image_le {A : Y.Opens} (h : f ''ᵁ A ≤ U) : A ≤ f ⁻¹ᵁ U :=
  fun a ha => h ⟨a, ha, rfl⟩

noncomputable def resFwd (W : Y.Opens) (t : ↥((idealSub Y (f ⁻¹ᵁ U)).obj (op W))) :
    ↥((idealSub Z U).obj (op (f ''ᵁ W))) :=
  ⟨(f.appIso W).inv (t.1 : Γ(Y, W)), by
    let t0 : Γ(Y, W) := t.1
    have ht0 : Y.basicOpen t0 ≤ f ⁻¹ᵁ U := t.2
    have e := Scheme.image_basicOpen f t0
    show Z.basicOpen ((f.appIso W).inv t0) ≤ U
    exact e ▸ image_le_of_le_preimage f U ht0⟩

noncomputable def resBwd (W : Y.Opens) (s : ↥((idealSub Z U).obj (op (f ''ᵁ W)))) :
    ↥((idealSub Y (f ⁻¹ᵁ U)).obj (op W)) :=
  ⟨(f.appIso W).hom (s.1 : Γ(Z, f ''ᵁ W)), by
    let s0 : Γ(Z, f ''ᵁ W) := s.1
    have hs0 : Z.basicOpen s0 ≤ U := s.2
    have e := Scheme.image_basicOpen f ((f.appIso W).hom s0)
    have e2 : (f.appIso W).inv ((f.appIso W).hom s0) = s0 := Iso.hom_inv_id_apply _ _
    rw [e2] at e
    show Y.basicOpen ((f.appIso W).hom s0) ≤ f ⁻¹ᵁ U
    apply le_preimage_of_image_le
    rw [e]
    exact hs0⟩

noncomputable def resLinEquiv (W : Y.Opensᵒᵖ) :
    (idealSheaf Y (f ⁻¹ᵁ U)).val.obj W ≃ₗ[Y.ringCatSheaf.obj.obj W]
      (Scheme.Modules.restrict (idealSheaf Z U) f).val.obj W where
  toFun t := resFwd f U W.unop t
  invFun s := resBwd f U W.unop s
  map_add' a b := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' r a := by
    let r0 : Γ(Y, W.unop) := r
    let a' : ↥((idealSub Y (f ⁻¹ᵁ U)).obj W) := a
    let a0 : Γ(Y, W.unop) := a'.1
    apply Subtype.ext
    show (f.appIso W.unop).inv (r0 * a0) = (f.appIso W.unop).inv r0 * (f.appIso W.unop).inv a0
    exact map_mul _ _ _
  left_inv a := by
    apply Subtype.ext
    exact Iso.inv_hom_id_apply _ _
  right_inv b := by
    apply Subtype.ext
    exact Iso.hom_inv_id_apply _ _

noncomputable def resIso :
    idealSheaf Y (f ⁻¹ᵁ U) ≅ Scheme.Modules.restrict (idealSheaf Z U) f :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => (resLinEquiv f U W).toModuleIso) (by
      intro W W' i
      ext t
      let t' : ↥((idealSub Y (f ⁻¹ᵁ U)).obj W) := t
      let t0 : Γ(Y, W.unop) := t'.1
      apply Subtype.ext
      show (f.appIso W'.unop).inv (Y.presheaf.map i t0) =
        Z.presheaf.map (f.opensFunctor.op.map i) ((f.appIso W.unop).inv t0)
      exact ConcreteCategory.congr_hom (f.appIso_inv_naturality i) t0))

end Restrict

section Core

open Limits

variable {X}


noncomputable def secOf (x : Γ(X, ⊤)) : (SheafOfModules.unit X.ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk
    (fun W => (X.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op x : Γ(X, W.unop)))
    (fun W W' g => by
      show X.presheaf.map g (X.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op x) =
        X.presheaf.map (homOfLE le_top : W'.unop ⟶ ⊤).op x
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl)

noncomputable def mulMap (x : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm (secOf x)

lemma mulMap_app_one (x : Γ(X, ⊤)) (W : X.Opensᵒᵖ) :
    (mulMap x).val.app W (1 : X.ringCatSheaf.obj.obj W) = (X.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op x : Γ(X, W.unop)) := by
  have := SheafOfModules.unitHomEquiv_apply_coe _ (mulMap x) W
  rw [mulMap, Equiv.apply_symm_apply] at this
  exact this.symm

lemma mulMap_app_top (x : Γ(X, ⊤)) :
    (mulMap x).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) = x := by
  rw [mulMap_app_one]
  exact res_top x

theorem core (hF : (OMA.S_mo_208422.globalSections X).Faithful)
    (hI : ∀ U : X.Opens, (idealSheaf X U).IsQuasicoherent)
    (U : X.Opens) (y : X) (hy : y ∈ U) :
    ∃ f : Γ(X, ⊤), y ∈ X.basicOpen f ∧ X.basicOpen f ≤ U := by
  by_contra hcon
  push_neg at hcon
  let P := {f : Γ(X, ⊤) // y ∉ X.basicOpen f}
  let e : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.free PUnit.{u+1} :=
    SheafOfModules.ιFree PUnit.unit
  let φ : SheafOfModules.free P ⟶ SheafOfModules.free PUnit.{u+1} :=
    Sigma.desc (fun p : P => mulMap p.1 ≫ e)
  let G := cokernel φ
  let π : SheafOfModules.free PUnit.{u+1} ⟶ G := cokernel.π φ
  have hG : G.IsQuasicoherent :=
    (SheafOfModules.presentationOfIsCokernelFree φ π (cokernel.condition φ)
      (cokernelIsCokernel φ)).isQuasicoherent
  have F1 : ∀ x : Γ(X, ⊤), y ∉ X.basicOpen x → (e ≫ π).val.app (op ⊤) x = 0 := by
    intro x hx
    have h1 : mulMap x ≫ e ≫ π = 0 := by
      have := Sigma.ι_desc (fun p : P => mulMap p.1 ≫ e) ⟨x, hx⟩
      rw [← Category.assoc, ← this, Category.assoc]
      erw [cokernel.condition φ]
      exact comp_zero
    have h3 : (e ≫ π).val.app (op ⊤)
        ((mulMap x).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) = 0 := by
      have := congrArg (fun g => g.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) h1
      exact this
    rw [mulMap_app_top] at h3
    exact h3
  let τ : idealSheaf X U ⟶ G := idealι X U ≫ e ≫ π
  have hτ : τ = 0 := by
    let A : (OMA.S_mo_208422.quasiCoherent X).FullSubcategory := ⟨idealSheaf X U, hI U⟩
    let B : (OMA.S_mo_208422.quasiCoherent X).FullSubcategory := ⟨G, hG⟩
    have : (OMA.S_mo_208422.globalSections X).map (ObjectProperty.homMk τ : A ⟶ B) =
        (OMA.S_mo_208422.globalSections X).map (ObjectProperty.homMk 0 : A ⟶ B) := by
      ext m
      let m' : ↥((idealSub X U).obj (op ⊤)) := m
      have hm : X.basicOpen (m'.1 : Γ(X, ⊤)) ≤ U := m'.2
      have hy' : y ∉ X.basicOpen (m'.1 : Γ(X, ⊤)) := fun h => hcon _ h hm
      show τ.val.app (op ⊤) m = (0 : idealSheaf X U ⟶ G).val.app (op ⊤) m
      exact (F1 _ hy').trans rfl
    exact congrArg (fun g => g.hom) (hF.map_injective this)
  let T := Spec (X.residueField y)
  let i : T ⟶ X := X.fromSpecResidueField y
  let H : SheafOfModules X.ringCatSheaf :=
    (Scheme.Modules.pushforward i).obj (SheafOfModules.unit T.ringCatSheaf)
  let oneSec : H.sections := PresheafOfModules.sectionsMk
    (fun W => (1 : Γ(T, i ⁻¹ᵁ W.unop)))
    (fun W W' g => (T.presheaf.map ((Opens.map i.base).map g.unop).op).hom.map_one)
  let k : SheafOfModules.unit X.ringCatSheaf ⟶ H := H.unitHomEquiv.symm oneSec
  have hk1 : ∀ W : X.Opensᵒᵖ, k.val.app W (1 : X.ringCatSheaf.obj.obj W) =
      (1 : Γ(T, i ⁻¹ᵁ W.unop)) := by
    intro W
    have := SheafOfModules.unitHomEquiv_apply_coe H k W
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  let h : SheafOfModules.free PUnit.{u+1} ⟶ H := Sigma.desc (fun _ => k)
  have heh : e ≫ h = k := Sigma.ι_desc _ _
  have hk0 : ∀ x : Γ(X, ⊤), y ∉ X.basicOpen x → mulMap x ≫ k = 0 := by
    intro x hx
    apply H.unitHomEquiv.injective
    ext W
    show k.val.app W ((mulMap x).val.app W (1 : X.ringCatSheaf.obj.obj W)) =
      (0 : SheafOfModules.unit X.ringCatSheaf ⟶ H).val.app W (1 : X.ringCatSheaf.obj.obj W)
    rw [mulMap_app_one]
    let r : Γ(X, W.unop) := X.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op x
    have hr : i.app W.unop r = 0 := by
      apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
      rw [← Scheme.preimage_basicOpen]
      refine eq_bot_iff.2 (fun z hz => ?_)
      have hz' : X.fromSpecResidueField y z ∈ X.basicOpen r := hz
      rw [Scheme.fromSpecResidueField_apply, Scheme.basicOpen_res] at hz'
      exact absurd hz'.2 hx
    let r' : X.ringCatSheaf.obj.obj W := r
    show k.val.app W r' = 0
    have e1 : k.val.app W r' = k.val.app W (r' • (1 : X.ringCatSheaf.obj.obj W)) :=
      congrArg (k.val.app W) (mul_one r').symm
    have e2 : k.val.app W (r' • (1 : X.ringCatSheaf.obj.obj W)) =
        r' • k.val.app W (1 : X.ringCatSheaf.obj.obj W) :=
      (k.val.app W).hom.map_smul r' (1 : X.ringCatSheaf.obj.obj W)
    have e3 : r' • k.val.app W (1 : X.ringCatSheaf.obj.obj W) = i.app W.unop r * 1 := by
      have := hk1 W
      exact congrArg (fun t => r' • t) this
    refine e1.trans (e2.trans (e3.trans ?_))
    rw [hr]
    exact zero_mul (1 : Γ(T, i ⁻¹ᵁ W.unop))
  have hφh : φ ≫ h = 0 := by
    apply Sigma.hom_ext
    intro p
    have := Sigma.ι_desc (fun p : P => mulMap p.1 ≫ e) p
    refine Eq.trans ?_ comp_zero.symm
    calc Sigma.ι (fun _ : P => SheafOfModules.unit X.ringCatSheaf) p ≫ φ ≫ h
          = (Sigma.ι (fun _ : P => SheafOfModules.unit X.ringCatSheaf) p ≫ φ) ≫ h :=
            (Category.assoc _ _ _).symm
      _ = (mulMap p.1 ≫ e) ≫ h := by rw [this]
      _ = mulMap p.1 ≫ (e ≫ h) := Category.assoc _ _ _
      _ = mulMap p.1 ≫ k := by rw [heh]
      _ = 0 := hk0 p.1 p.2
  let h' : G ⟶ H := cokernel.desc φ h hφh
  have hπh' : π ≫ h' = h := cokernel.π_desc φ h hφh
  have hfin : idealι X U ≫ e ≫ h = 0 := by
    calc idealι X U ≫ e ≫ h = idealι X U ≫ e ≫ π ≫ h' := by rw [hπh']
      _ = τ ≫ h' := by simp only [τ, Category.assoc]
      _ = 0 := by rw [hτ]; exact zero_comp
  have hU1 : X.basicOpen (1 : Γ(X, U)) ≤ U := by rw [Scheme.basicOpen_one]
  let m : (idealSheaf X U).val.obj (op U) :=
    (⟨(1 : Γ(X, U)), hU1⟩ : ↥((idealSub X U).obj (op U)))
  have h5 := congrArg (fun g => g.val.app (op U) m) hfin
  have h6 : (e ≫ h).val.app (op U) (1 : X.ringCatSheaf.obj.obj (op U)) = 0 := h5
  rw [heh, hk1] at h6
  have h6' : (1 : Γ(T, i ⁻¹ᵁ U)) = 0 := h6
  have h7 : i ⁻¹ᵁ U = ⊥ := by
    have := T.basicOpen_one (U := i ⁻¹ᵁ U)
    rw [h6', Scheme.basicOpen_zero] at this
    exact this.symm
  let z0 : T := IsLocalRing.closedPoint (X.residueField y)
  have hz0 : z0 ∈ i ⁻¹ᵁ U := by
    show X.fromSpecResidueField y z0 ∈ U
    rw [Scheme.fromSpecResidueField_apply]
    exact hy
  rw [h7] at hz0
  simp at hz0

theorem span_top (hE : (OMA.S_mo_208422.globalSections X).EssSurj)
    (a : Ideal Γ(X, ⊤)) (ha : ∀ y : X, ∃ f ∈ a, y ∈ X.basicOpen f) : a = ⊤ := by
  let N : ModuleCat.{u} Γ(X, ⊤) := ModuleCat.of Γ(X, ⊤) (Γ(X, ⊤) ⧸ a)
  let Q := (OMA.S_mo_208422.globalSections X).objPreimage N
  let eQ : (OMA.S_mo_208422.globalSections X).obj Q ≅ N :=
    (OMA.S_mo_208422.globalSections X).objObjPreimageIso N
  let q : (OMA.S_mo_208422.globalSections X).obj Q := eQ.inv (Submodule.Quotient.mk 1)
  have hfq : ∀ f ∈ a, f • q = 0 := by
    intro f hf
    have e1 : f • q = eQ.inv (f • (Submodule.Quotient.mk 1 : Γ(X, ⊤) ⧸ a)) :=
      (eQ.inv.hom.map_smul f _).symm
    rw [e1, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero a).2 hf, map_zero]
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨Q.obj.val.presheaf, Q.obj.isSheaf⟩
  have hq : q = 0 := by
    let V : {f : Γ(X, ⊤) // f ∈ a} → X.Opens := fun j => X.basicOpen j.1
    have hcover : (⊤ : X.Opens) ≤ iSup V := by
      intro y _
      obtain ⟨f, hf, hy⟩ := ha y
      exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hy⟩
    refine TopCat.Sheaf.eq_of_locally_eq' F V ⊤ (fun j => homOfLE le_top) hcover q 0 ?_
    intro j
    let ρ : (op (⊤ : X.Opens)) ⟶ op (V j) := (homOfLE le_top).op
    let q' : Q.obj.val.obj (op ⊤) := q
    let u : X.ringCatSheaf.obj.obj (op (V j)) := X.presheaf.map ρ j.1
    have hu : IsUnit u := X.toRingedSpace.isUnit_res_basicOpen j.1
    have h0 : Q.obj.val.map ρ ((show X.ringCatSheaf.obj.obj (op ⊤) from j.1) • q') = 0 := by
      have : (show X.ringCatSheaf.obj.obj (op ⊤) from j.1) • q' = 0 := hfq j.1 j.2
      rw [this, map_zero]
    rw [PresheafOfModules.map_smul] at h0
    have h0' : Q.obj.val.map ρ q' = 0 := (hu.smul_eq_zero).1 h0
    show Q.obj.val.map ρ q' = Q.obj.val.map ρ 0
    rw [h0', map_zero]
  have h1 : (Submodule.Quotient.mk 1 : Γ(X, ⊤) ⧸ a) = 0 := by
    have := congrArg eQ.hom hq
    rw [Iso.inv_hom_id_apply, map_zero] at this
    exact this
  exact (Ideal.eq_top_iff_one _).2 ((Submodule.Quotient.mk_eq_zero a).1 h1)

theorem main_of (X : Scheme.{u}) (hX : (OMA.S_mo_208422.globalSections X).IsEquivalence)
    (hI : ∀ U : X.Opens, (idealSheaf X U).IsQuasicoherent) : IsAffine X := by
  let s : Set Γ(X, ⊤) := {f | IsAffineOpen (X.basicOpen f)}
  have hs : Ideal.span s = ⊤ := by
    apply span_top inferInstance
    intro y
    obtain ⟨U, hU, hyU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨f, hyf, hfU⟩ := core inferInstance hI U y hyU
    refine ⟨f, Ideal.subset_span ?_, hyf⟩
    show IsAffineOpen (X.basicOpen f)
    have : X.basicOpen (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op f) = X.basicOpen f := by
      rw [Scheme.basicOpen_res]
      exact inf_eq_right.2 hfU
    rw [← this]
    exact hU.basicOpen _
  exact isAffine_of_isAffineOpen_basicOpen s hs (fun f hf => hf)

theorem idealSheaf_qc (X : Scheme.{u}) (U : X.Opens) : (idealSheaf X U).IsQuasicoherent := by
  refine qc_of_affine (idealSheaf X U) (fun V hV => ⟨?_⟩)
  let e := resIso hV.fromSpec U
  haveI : IsIso (C := SheafOfModules.{u} (Spec Γ(X, V)).ringCatSheaf) e.hom :=
    ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact SheafOfModules.Presentation.ofIsIso.{u} e.hom (idealSpecPres _)

end Core

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_208422.main :=
  fun X hX => Sol.main_of X hX (Sol.idealSheaf_qc X)
