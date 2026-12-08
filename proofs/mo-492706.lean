import OMAStatements.S_mo_492706
import Mathlib.RingTheory.Flat.TorsionFree

namespace SPurityProof

open OMA.S_mo_492706
open scoped TensorProduct Pointwise

variable {R : Type} [rRing : CommRing R]
variable {A B C : Type} [aGroup : AddCommGroup A] [bGroup : AddCommGroup B]
  [cGroup : AddCommGroup C] [aMod : Module R A] [bMod : Module R B] [cMod : Module R C]

private theorem exact_of_short {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : IsShortExact f g) : Function.Exact f g :=
  LinearMap.exact_iff.mpr h.2.2.symm

private theorem tensor_short {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : IsShortExact f g) (N : Type) [nGroup : AddCommGroup N] [nMod : Module R N]
    (hi : Function.Injective (f.lTensor N)) :
    IsShortExact (f.lTensor N) (g.lTensor N) :=
  ⟨hi, LinearMap.lTensor_surjective N h.2.1,
    (LinearMap.exact_iff.mp (lTensor_exact N (exact_of_short h) h.2.1)).symm⟩

private theorem kernel_short (g : B →ₗ[R] C) (hg : Function.Surjective g) :
    IsShortExact (LinearMap.ker g).subtype g :=
  ⟨Subtype.val_injective, hg, Submodule.range_subtype _⟩

private theorem pure_of_retraction {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : IsShortExact f g) (r : B →ₗ[R] A) (hr : r.comp f = LinearMap.id) :
    IsPure f g := by
  refine ⟨h, fun N _ _ => tensor_short h N ?_⟩
  have he : (r.lTensor N).comp (f.lTensor N) = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id]
  have hleft : Function.LeftInverse (r.lTensor N) (f.lTensor N) :=
    LinearMap.congr_fun he
  exact hleft.injective

private theorem tensor_interchange {D E : Type} [AddCommGroup D] [AddCommGroup E]
    [Module R D] [Module R E] (i : D →ₗ[R] E) (f : A →ₗ[R] B) (z : D ⊗[R] A) :
    f.lTensor E (i.rTensor A z) = i.rTensor B (f.lTensor D z) := by
  have hL : (f.lTensor E).comp (i.rTensor A) = TensorProduct.map i f :=
    LinearMap.lTensor_comp_rTensor (M := D) (N := A) (P := E) (Q := B) i f
  have hR : (i.rTensor B).comp (f.lTensor D) = TensorProduct.map i f :=
    LinearMap.rTensor_comp_lTensor (M := D) (N := A) (P := E) (Q := B) i f
  exact LinearMap.congr_fun (hL.trans hR.symm) z

private theorem tensor_injective_of_diagram {D E N : Type}
    [dGroup : AddCommGroup D] [eGroup : AddCommGroup E] [nGroup : AddCommGroup N]
    [dMod : Module R D] [eMod : Module R E] [nMod : Module R N]
    (i : D →ₗ[R] E) (π : E →ₗ[R] N) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hi : Function.Exact i π) (hπ : Function.Surjective π)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hinj : Function.Injective (i.rTensor C)) (hfinj : Function.Injective (f.lTensor E)) :
    Function.Injective (f.lTensor N) := by
  have hright : Function.Exact (i.rTensor B) (π.rTensor B) :=
    rTensor_exact (f := i) (g := π) B hi hπ
  have hleft : Function.Exact (f.lTensor D) (g.lTensor D) :=
    lTensor_exact (f := f) (g := g) D hfg hg
  have hzeroR : (π.rTensor A).comp (i.rTensor A) = 0 := by
    rw [← LinearMap.rTensor_comp, hi.linearMap_comp_eq_zero, LinearMap.rTensor_zero]
  have hzeroL : (g.lTensor E).comp (f.lTensor E) = 0 := by
    rw [← LinearMap.lTensor_comp, hfg.linearMap_comp_eq_zero, LinearMap.lTensor_zero]
  refine (injective_iff_map_eq_zero (f.lTensor N)).2 ?_
  intro x hx
  obtain ⟨v, hv⟩ := LinearMap.rTensor_surjective A hπ x
  have hv0 : π.rTensor B (f.lTensor E v) = 0 :=
    (tensor_interchange π f v).symm.trans ((congrArg (f.lTensor N) hv).trans hx)
  obtain ⟨y, hy⟩ := (hright (f.lTensor E v)).mp hv0
  have hy0 : g.lTensor D y = 0 := hinj (calc
    i.rTensor C (g.lTensor D y) = g.lTensor E (i.rTensor B y) :=
      (tensor_interchange i g y).symm
    _ = g.lTensor E (f.lTensor E v) := congrArg (g.lTensor E) hy
    _ = 0 := LinearMap.congr_fun hzeroL v
    _ = i.rTensor C 0 := (map_zero (i.rTensor C)).symm)
  obtain ⟨z, hz⟩ := (hleft y).mp hy0
  have hv' : i.rTensor A z = v := hfinj (calc
    f.lTensor E (i.rTensor A z) = i.rTensor B (f.lTensor D z) := tensor_interchange i f z
    _ = i.rTensor B y := congrArg (i.rTensor B) hz
    _ = f.lTensor E v := hy)
  exact hv.symm.trans ((congrArg (π.rTensor A) hv').symm.trans (LinearMap.congr_fun hzeroR z))

private theorem tensor_injective_of_flat_cover {E N : Type}
    [eGroup : AddCommGroup E] [nGroup : AddCommGroup N] [eMod : Module R E] [nMod : Module R N]
    [eFlat : Module.Flat R E] [cFlat : Module.Flat R C]
    (π : E →ₗ[R] N) (hπ : Function.Surjective π)
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : IsShortExact f g) :
    Function.Injective (f.lTensor N) := by
  have hfg : Function.Exact f g := exact_of_short (f := f) (g := g) h
  have hg : Function.Surjective g := h.2.1
  have hi : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  have hif : Function.Injective (LinearMap.ker π).subtype :=
    Submodule.injective_subtype (LinearMap.ker π)
  have hinj : Function.Injective ((LinearMap.ker π).subtype.rTensor C) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := C)
      (N := ↥(LinearMap.ker π)) (P := E) (LinearMap.ker π).subtype hif
  have hfinj : Function.Injective (f.lTensor E) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := E) (N := A) (P := B) f h.1
  exact tensor_injective_of_diagram (R := R) (rRing := rRing)
    (A := A) (B := B) (C := C) (aGroup := aGroup) (bGroup := bGroup) (cGroup := cGroup)
    (aMod := aMod) (bMod := bMod) (cMod := cMod)
    (D := ↥(LinearMap.ker π)) (E := E) (N := N)
    (dGroup := (LinearMap.ker π).addCommGroup) (eGroup := eGroup) (nGroup := nGroup)
    (dMod := (LinearMap.ker π).module) (eMod := eMod) (nMod := nMod)
    (LinearMap.ker π).subtype π f g hi hπ hfg hg hinj hfinj

private theorem flatMod_of_flat [cFlat : Module.Flat R C] : IsFlatMod R C := by
  intro K L kGroup lGroup kMod lMod f g h
  refine ⟨h, ?_⟩
  intro N nGroup nMod
  have hfree : Module.Flat R (N →₀ R) := Module.Flat.finsupp (R := R) N
  have hπ : Function.Surjective (Finsupp.linearCombination R (id : N → N)) :=
    Finsupp.linearCombination_id_surjective R N
  have hinj : Function.Injective (f.lTensor N) :=
    tensor_injective_of_flat_cover (R := R) (rRing := rRing)
      (A := K) (B := L) (C := C) (aGroup := kGroup) (bGroup := lGroup) (cGroup := cGroup)
      (aMod := kMod) (bMod := lMod) (cMod := cMod)
      (E := N →₀ R) (N := N) (nGroup := nGroup) (nMod := nMod)
      (eGroup := inferInstanceAs (AddCommGroup (N →₀ R))) (eMod := Finsupp.module (R := R) N R)
      (eFlat := hfree) (cFlat := cFlat) (Finsupp.linearCombination R (id : N → N)) hπ f g h
  exact tensor_short (R := R) (rRing := rRing) (A := K) (B := L) (C := C)
    (aGroup := kGroup) (bGroup := lGroup) (cGroup := cGroup)
    (aMod := kMod) (bMod := lMod) (cMod := cMod)
    (f := f) (g := g) h N (nGroup := nGroup) (nMod := nMod) hinj

private theorem quotient_test (I : Ideal R) (f : A →ₗ[R] B) :
    Function.Injective (f.lTensor (R ⧸ I)) ↔
      ∀ a : A, f a ∈ I • (⊤ : Submodule R B) → a ∈ I • (⊤ : Submodule R A) := by
  let qA := TensorProduct.mk R (R ⧸ I) A 1
  let qB := TensorProduct.mk R (R ⧸ I) B 1
  have hA (a : A) : qA a = 0 ↔ a ∈ I • (⊤ : Submodule R A) :=
    SetLike.ext_iff.mp (LinearMap.ker_tensorProductMk (I := I) A) a
  have hB (b : B) : qB b = 0 ↔ b ∈ I • (⊤ : Submodule R B) :=
    SetLike.ext_iff.mp (LinearMap.ker_tensorProductMk (I := I) B) b
  have hs : Function.Surjective qA :=
    TensorProduct.mk_surjective R A (R ⧸ I) (Ideal.Quotient.mk_surjective (I := I))
  have he (a : A) : (f.lTensor (R ⧸ I)) (qA a) = qB (f a) := rfl
  constructor
  · intro h a ha
    apply (hA a).mp
    apply h
    rw [he, (hB _).mpr ha, map_zero]
  · intro h
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := hs z
    rw [he] at hz
    exact (hA a).mpr (h a ((hB _).mp hz))

private theorem simple_quotient (I : Ideal R) (hI : I.IsMaximal) :
    IsSimpleModule R (R ⧸ I) :=
  isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl R (R ⧸ I)⟩⟩

private theorem spure_test {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : IsShortExact f g)
    (ht : ∀ I : Ideal R, I.IsMaximal →
      ∀ a : A, f a ∈ I • (⊤ : Submodule R B) → a ∈ I • (⊤ : Submodule R A)) :
    IsSPure f g := by
  refine ⟨h, ?_⟩
  intro S _ _ hs
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
  refine tensor_short h S ?_
  have hi := (quotient_test I f).mpr (ht I hI)
  let eA := e.rTensor A
  let eB := e.rTensor B
  have he : eB.toLinearMap.comp (f.lTensor S) =
      (f.lTensor (R ⧸ I)).comp eA.toLinearMap := by
    apply TensorProduct.ext'
    intro s a
    rfl
  intro y z hyz
  apply eA.injective
  apply hi
  exact (LinearMap.congr_fun he y).symm.trans
    ((congrArg eB hyz).trans (LinearMap.congr_fun he z))

private theorem spure_reduction {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : IsSPure f g) (I : Ideal R) (hI : I.IsMaximal) :
    ∀ a : A, f a ∈ I • (⊤ : Submodule R B) → a ∈ I • (⊤ : Submodule R A) := by
  letI := simple_quotient I hI
  exact (quotient_test I f).mp (h.2 (R ⧸ I)).1

private theorem mem_principal_smul_top (x : R) (a : A) :
    a ∈ Ideal.span ({x} : Set R) • (⊤ : Submodule R A) ↔ ∃ y : A, x • y = a := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

private theorem principal_pow_two {x : R} (hx : x ^ 2 = 0) :
    (Ideal.span ({x} : Set R)) ^ 2 = ⊥ := by
  rw [pow_two, Ideal.span_singleton_mul_span_singleton, ← pow_two, hx,
    Ideal.span_singleton_zero]

private theorem relation_obstruction (x : R) (a : A)
    (ha : ∀ r : R, r * x = 0 → r • a = 0)
    (hm : ∀ I : Ideal R, I.IsMaximal → x ∈ I → a ∈ I • (⊤ : Submodule R A))
    (hp : EverySPureIsPure R) :
    ∃ y : A, x • y = a := by
  let J : Ideal R := Ideal.span ({x} : Set R)
  let P : Submodule R (A × R) := Submodule.span R ({(a, x)} : Set (A × R))
  let q := P.mkQ
  let f : A →ₗ[R] (A × R) ⧸ P := q.comp (LinearMap.inl R A R)
  let g : ((A × R) ⧸ P) →ₗ[R] R ⧸ J :=
    Submodule.liftQSpanSingleton (a, x) (J.mkQ.comp (LinearMap.snd R A R))
      ((Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mem_span_singleton_self x))
  have hf (u : A) : f u = q (u, 0) := rfl
  have hg (u : A × R) : g (q u) = J.mkQ u.2 := rfl
  have hd {u v : A × R} (h : q u = q v) : ∃ r : R, r • (a, x) = u - v :=
    Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq P).mp h)
  have he : IsShortExact f g := by
    refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro u hu
      have hq : q (u, 0) = q (0, 0) := by
        calc
          q (u, 0) = f u := (hf u).symm
          _ = 0 := hu
          _ = q (0, 0) := (map_zero q).symm
      obtain ⟨r, hr⟩ := hd hq
      have hrx : r * x = 0 := by
        simpa using congrArg Prod.snd hr
      have hra : r • a = u := by
        simpa using congrArg Prod.fst hr
      exact hra.symm.trans (ha r hrx)
    · intro c
      obtain ⟨r, rfl⟩ := J.mkQ_surjective c
      exact ⟨q (0, r), hg (0, r)⟩
    · apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        change g (f u) = 0
        rw [hf, hg, map_zero]
      · intro b hb
        obtain ⟨⟨u, t⟩, rfl⟩ := P.mkQ_surjective b
        change g (q (u, t)) = 0 at hb
        rw [hg] at hb
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
          ((Submodule.Quotient.mk_eq_zero J).mp hb)
        refine ⟨u - r • a, ?_⟩
        rw [hf]
        apply (Submodule.Quotient.eq P).mpr
        apply Submodule.mem_span_singleton.mpr
        refine ⟨-r, Prod.ext ?_ ?_⟩
        · change (-r) • a = (u - r • a) - u
          rw [neg_smul]
          symm
          apply sub_eq_iff_eq_add.mpr
          exact (sub_eq_add_neg _ _).trans (add_comm _ _)
        · change (-r) * x = 0 - t
          rw [neg_mul, hr, zero_sub]
  have hs : IsSPure f g := spure_test he (by
    intro I hI u hu
    have hmap : (I • (⊤ : Submodule R (A × R))).map q =
        I • (⊤ : Submodule R ((A × R) ⧸ P)) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [← hmap] at hu
    obtain ⟨⟨v, t⟩, hvt, hq⟩ := hu
    have hv : v ∈ I • (⊤ : Submodule R A) := by
      have hh := Submodule.mem_map_of_mem (f := LinearMap.fst R A R) hvt
      rw [Submodule.map_smul''] at hh
      exact Submodule.smul_mono le_rfl le_top hh
    have ht : t ∈ I := by
      have hh := Submodule.mem_map_of_mem (f := LinearMap.snd R A R) hvt
      rw [Submodule.map_smul''] at hh
      have hle : I • ((⊤ : Submodule R (A × R)).map (LinearMap.snd R A R)) ≤ I :=
        Submodule.smul_le.mpr fun r hr s _ => I.mul_mem_right s hr
      exact hle hh
    obtain ⟨r, hr⟩ := hd ((hf u).symm.trans hq.symm)
    have hrx : r * x = -t := by
      simpa using congrArg Prod.snd hr
    have hra : r • a = u - v := congrArg Prod.fst hr
    have hru : r • a ∈ I • (⊤ : Submodule R A) := by
      by_cases hx : x ∈ I
      · exact Submodule.smul_mem _ r (hm I hI hx)
      · have hrI : r ∈ I := (hI.isPrime.mul_mem_iff_mem_or_mem.mp
          (hrx.symm ▸ I.neg_mem ht)).resolve_right hx
        exact Submodule.smul_mem_smul hrI Submodule.mem_top
    exact (sub_add_cancel u v) ▸ Submodule.add_mem _ (hra ▸ hru) hv)
  have hqa : q (a, x) = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.mem_span_singleton_self _)
  have hax : f a = x • (-q (0, 1)) := by
    have hc : (a, x) = (a, 0) + x • ((0, 1) : A × R) := by
      apply Prod.ext
      · change a = a + x • (0 : A)
        rw [smul_zero, add_zero]
      · change x = 0 + x * 1
        rw [zero_add, mul_one]
    rw [hc, map_add, map_smul] at hqa
    rw [hf, smul_neg]
    exact eq_neg_of_add_eq_zero_left hqa
  have hp' := (quotient_test J f).mp ((hp _ _ _ f g hs).2 (R ⧸ J)).1
  exact (mem_principal_smul_top x a).mp
    (hp' a ((mem_principal_smul_top x (f a)).mpr ⟨_, hax.symm⟩))

private theorem local_principal_square_zero [IsLocalRing R] (hp : EverySPureIsPure R) :
    ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0 := by
  let m := IsLocalRing.maximalIdeal R
  have hgen (x : R) (hx : x ∈ m) (hx0 : x ≠ 0) : m = Ideal.span ({x} : Set R) := by
    apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    intro b hb
    let H : Ideal R := LinearMap.ker ((LinearMap.lsmul R R) x)
    let J : Ideal R := Ideal.span ({b} : Set R) * H
    let a : R ⧸ J := Ideal.Quotient.mk J b
    have hkill (r : R) (hr : r * x = 0) : r • a = 0 := by
      change Ideal.Quotient.mk J (r * b) = 0
      apply (Ideal.Quotient.eq_zero_iff_mem).mpr
      refine Ideal.mem_span_singleton_mul.mpr ⟨r, ?_, mul_comm b r⟩
      change x * r = 0
      rwa [mul_comm x r]
    have hm (I : Ideal R) (hI : I.IsMaximal) (_ : x ∈ I) :
        a ∈ I • (⊤ : Submodule R (R ⧸ J)) := by
      cases IsLocalRing.eq_maximalIdeal hI
      have hba : a = b • (1 : R ⧸ J) := by
        change Ideal.Quotient.mk J b = Ideal.Quotient.mk J (b * 1)
        rw [mul_one]
      rw [hba]
      exact Submodule.smul_mem_smul hb Submodule.mem_top
    obtain ⟨y, hy⟩ := relation_obstruction x a hkill hm hp
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (x * t) = Ideal.Quotient.mk J b at hy
    have hmem : b - x * t ∈ J := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := J) b (x * t)).mp hy.symm
    obtain ⟨c, hc, hc'⟩ := Ideal.mem_span_singleton_mul.mp hmem
    have hc0 : x * c = 0 := hc
    have hcn : c ∈ nonunits R := by
      intro hcu
      apply hx0
      exact (hcu.smul_bijective (β := R)).injective
        (show c * x = c * 0 by rw [mul_comm c x, hc0, mul_zero])
    obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits c hcn
    have hmul : (↑u : R) * b = x * t := by
      rw [hu, sub_mul, one_mul]
      rw [mul_comm c b, hc', sub_sub_cancel]
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨(↑u⁻¹ : R) * t, ?_⟩
    calc
      ((↑u⁻¹ : R) * t) * x = (↑u⁻¹ : R) * (x * t) := by ac_rfl
      _ = b := by rw [← hmul, ← mul_assoc, Units.inv_mul, one_mul]
  by_cases hm : m = ⊥
  · exact ⟨0, by simpa only [Ideal.span_singleton_zero] using hm, by simp⟩
  · obtain ⟨x, hx, hx0⟩ := m.ne_bot_iff.mp hm
    refine ⟨x, hgen x hx hx0, ?_⟩
    by_contra hn
    have hxs : x ^ 2 ∈ m := by
      rw [pow_two]
      exact m.mul_mem_left x hx
    have hxx : x ∈ Ideal.span ({x ^ 2} : Set R) := hgen _ hxs hn ▸ hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxx
    have hc' : c * x ∈ m := m.mul_mem_left c hx
    have hh : (1 - c * x) * x = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← pow_two, hc, sub_self]
    have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (c * x)
      ((IsLocalRing.mem_maximalIdeal _).mp hc')
    exact hx0 ((hu.smul_bijective (β := R)).injective
      (show (1 - c * x) * x = (1 - c * x) * 0 by rw [hh, mul_zero]))

private theorem int_not_all_spure : ¬ EverySPureIsPure ℤ := by
  intro hp
  have ha (r : ℤ) (hr : r * 4 = 0) : r • (2 : ℤ) = 0 := by
    have hr0 : r = 0 := (mul_eq_zero.mp hr).resolve_right (by decide)
    rw [hr0, zero_smul]
  have hm (I : Ideal ℤ) (hI : I.IsMaximal) (h4 : (4 : ℤ) ∈ I) :
      (2 : ℤ) ∈ I • (⊤ : Submodule ℤ ℤ) := by
    have h22 : (2 : ℤ) * 2 ∈ I := by
      rw [show (2 : ℤ) * 2 = 4 by decide]
      exact h4
    have h2 : (2 : ℤ) ∈ I := (hI.isPrime.mul_mem_iff_mem_or_mem.mp h22).elim id id
    have hh := Submodule.smul_mem_smul h2 (show (1 : ℤ) ∈ (⊤ : Submodule ℤ ℤ) from trivial)
    change (2 : ℤ) * 1 ∈ I • (⊤ : Submodule ℤ ℤ) at hh
    rwa [mul_one] at hh
  obtain ⟨y, hy⟩ := relation_obstruction (4 : ℤ) (2 : ℤ) ha hm hp
  change (4 : ℤ) * y = 2 at hy
  omega

private theorem smul_eq_zero_of_reduction (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : IsShortExact f g) (r : R) (hreg : Function.Injective (fun v : B => r • v))
    (hmod : ∀ a : A, f a ∈ Ideal.span ({r} : Set R) • (⊤ : Submodule R B) →
      a ∈ Ideal.span ({r} : Set R) • (⊤ : Submodule R A)) :
    ∀ m : C, r • m = 0 → m = 0 := by
  intro m hm
  obtain ⟨v, hv⟩ := h.2.1 m
  have hv0 : g (r • v) = 0 := by rw [g.map_smul, hv, hm]
  obtain ⟨a, ha⟩ := (exact_of_short h (r • v)).mp hv0
  have ha' : f a ∈ Ideal.span ({r} : Set R) • (⊤ : Submodule R B) :=
    (mem_principal_smul_top r (f a)).mpr ⟨v, ha.symm⟩
  obtain ⟨w, hw⟩ := (mem_principal_smul_top r a).mp (hmod a ha')
  have hvw : f w = v :=
    hreg ((f.map_smul r w).symm.trans ((congrArg f hw).trans ha))
  exact hv.symm.trans ((congrArg g hvw).symm.trans ((exact_of_short h).apply_apply_eq_zero w))

private theorem finsupp_smul_injective [IsDomain R] (ι : Type) (r : R) (hr : r ≠ 0) :
    Function.Injective (fun v : ι →₀ R => r • v) := by
  intro u v h
  apply Finsupp.ext
  intro j
  exact mul_left_cancel₀ hr (congrArg (fun w : ι →₀ R => w j) h)

private theorem kills_torsion_of_test [IsDomain R] {ι : Type}
    (f : A →ₗ[R] (ι →₀ R)) (g : (ι →₀ R) →ₗ[R] C) (h : IsShortExact f g)
    (r : R) (hr : r ≠ 0) (ht : Function.Injective (f.lTensor (R ⧸ Ideal.span ({r} : Set R)))) :
    ∀ m : C, r • m = 0 → m = 0 :=
  smul_eq_zero_of_reduction f g h r (finsupp_smul_injective ι r hr)
    ((quotient_test (Ideal.span ({r} : Set R)) f).mp ht)

private theorem flatMod_kills_torsion [IsDomain R] (hM : IsFlatMod R C) (r : R) (hr : r ≠ 0) :
    ∀ m : C, r • m = 0 → m = 0 := by
  obtain ⟨π, hπ⟩ : ∃ π : (C →₀ R) →ₗ[R] C, Function.Surjective π :=
    ⟨Finsupp.linearCombination R id, Finsupp.linearCombination_id_surjective R C⟩
  have hshort := kernel_short π hπ
  have hpure := hM (LinearMap.ker π) (C →₀ R) (LinearMap.ker π).subtype π hshort
  have htest : Function.Injective
      ((LinearMap.ker π).subtype.lTensor (R ⧸ Ideal.span ({r} : Set R))) :=
    (hpure.2 (R ⧸ Ideal.span ({r} : Set R))).1
  exact kills_torsion_of_test (R := R) (A := ↥(LinearMap.ker π)) (C := C) (ι := C)
    (aGroup := (LinearMap.ker π).addCommGroup) (aMod := (LinearMap.ker π).module)
    (cGroup := cGroup) (cMod := cMod) (LinearMap.ker π).subtype π hshort r hr htest

private theorem int_sflat_flat : EverySFlatIsFlat ℤ := by
  intro M _ intModule hM
  have hmodule : intModule = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst intModule
  have hprime (r : ℤ) (hr : Irreducible r) : ∀ m : M, r • m = 0 → m = 0 := by
    obtain ⟨π, hπ⟩ : ∃ π : (M →₀ ℤ) →ₗ[ℤ] M, Function.Surjective π :=
      ⟨Finsupp.linearCombination ℤ id, Finsupp.linearCombination_id_surjective ℤ M⟩
    have hshort := kernel_short π hπ
    have hs := hM (LinearMap.ker π) (M →₀ ℤ) (LinearMap.ker π).subtype π hshort
    letI : IsSimpleModule ℤ (ℤ ⧸ Ideal.span ({r} : Set ℤ)) :=
      simple_quotient _ (PrincipalIdealRing.isMaximal_of_irreducible hr)
    have htest : Function.Injective
        ((LinearMap.ker π).subtype.lTensor (ℤ ⧸ Ideal.span ({r} : Set ℤ))) :=
      (hs.2 (ℤ ⧸ Ideal.span ({r} : Set ℤ))).1
    exact kills_torsion_of_test (R := ℤ) (A := ↥(LinearMap.ker π)) (C := M) (ι := M)
      (aGroup := (LinearMap.ker π).addCommGroup) (aMod := (LinearMap.ker π).module)
      (LinearMap.ker π).subtype π hshort r hr.ne_zero htest
  have htf : Module.IsTorsionFree ℤ M := (Module.isTorsionFree_iff_smul_eq_zero).mpr (by
    intro r
    induction r using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun _ _ => Or.inl rfl
    | unit r hu =>
      intro m hm
      obtain ⟨u, rfl⟩ := hu
      have ht : ((↑u⁻¹ : ℤ) * ↑u) • m = 0 := by
        rw [mul_zsmul, hm, zsmul_zero]
      rw [Units.inv_mul, one_zsmul] at ht
      exact Or.inr ht
    | mul a r ha hr ih =>
      intro m hm
      have hh : r • (a • m) = 0 := (mul_zsmul m r a).symm.trans hm
      exact Or.inr ((ih m (hprime r hr (a • m) hh)).resolve_left ha))
  letI := htf
  exact flatMod_of_flat

private theorem eq_of_sup_smul_eq_top (I : Ideal R) (hn : ∃ n : ℕ, I ^ n = ⊥)
    {D : Submodule R A} (hD : D ⊔ I • (⊤ : Submodule R A) = ⊤) : D = ⊤ := by
  obtain ⟨n, hn⟩ := hn
  have hi (j : ℕ) : D ⊔ I ^ j • (⊤ : Submodule R A) = ⊤ := by
    induction j with
    | zero => simp
    | succ j hj =>
      have hstep : I ^ j • (⊤ : Submodule R A) =
          I ^ j • D ⊔ I ^ (j + 1) • (⊤ : Submodule R A) := by
        calc
          _ = I ^ j • (D ⊔ I • (⊤ : Submodule R A)) := by rw [hD]
          _ = _ := by rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
      calc
        D ⊔ I ^ (j + 1) • (⊤ : Submodule R A) =
            D ⊔ (I ^ j • D ⊔ I ^ (j + 1) • (⊤ : Submodule R A)) := by
          rw [← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right (I := I ^ j) (N := D))]
        _ = ⊤ := by rw [← hstep, hj]
  simpa [hn] using hi n

private theorem eq_bot_of_smul_eq_self (I : Ideal R) (hn : ∃ n : ℕ, I ^ n = ⊥)
    (h : I • (⊤ : Submodule R A) = ⊤) : (⊤ : Submodule R A) = ⊥ := by
  obtain ⟨n, hn⟩ := hn
  have hi (j : ℕ) : I ^ j • (⊤ : Submodule R A) = ⊤ := by
    induction j with
    | zero => simp
    | succ j hj => rw [pow_succ, Submodule.mul_smul, h, hj]
  simpa [hn] using (hi n).symm

private theorem small_free_cover (I : Ideal R) (hI : I.IsMaximal)
    (hn : ∃ n : ℕ, I ^ n = ⊥) (M : Type) [AddCommGroup M] [Module R M] :
    ∃ (ι : Type) (π : (ι →₀ R) →ₗ[R] M), Function.Surjective π ∧
      LinearMap.ker π ≤ I • (⊤ : Submodule R (ι →₀ R)) := by
  classical
  letI := hI
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  let k := R ⧸ I
  let D : Submodule R M := I • ⊤
  let ι := Module.Basis.ofVectorSpaceIndex k (M ⧸ D)
  let b : Module.Basis ι k (M ⧸ D) := Module.Basis.ofVectorSpace k (M ⧸ D)
  choose v hv using fun i : ι => D.mkQ_surjective (b i)
  let π := Finsupp.linearCombination R v
  let τ : M →ₛₗ[Ideal.Quotient.mk I] (M ⧸ D) :=
    { toFun := D.mkQ
      map_add' := D.mkQ.map_add
      map_smul' := fun r w => (Module.Quotient.mk_smul_mk (M := M) (I := I) r w).symm }
  let ρ : R →ₛₗ[Ideal.Quotient.mk I] k :=
    { toFun := Ideal.Quotient.mk I
      map_add' := (Ideal.Quotient.mk I).map_add
      map_smul' := (Ideal.Quotient.mk I).map_mul }
  let δ : (ι →₀ R) →ₛₗ[Ideal.Quotient.mk I] (ι →₀ k) := Finsupp.mapRange.linearMap ρ
  have hδ : b.repr.toLinearMap.comp (τ.comp π) = δ := by
    apply Finsupp.basisSingleOne.ext
    intro i
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, LinearEquiv.coe_coe, π,
      Finsupp.linearCombination_single, one_smul]
    change b.repr (D.mkQ (v i)) =
      Finsupp.mapRange (Ideal.Quotient.mk I) (map_zero (Ideal.Quotient.mk I)) (Finsupp.single i 1)
    rw [hv, Module.Basis.repr_self, Finsupp.mapRange_single, map_one]
  have hδ' (w : ι →₀ R) : b.repr (D.mkQ (π w)) = δ w := LinearMap.congr_fun hδ w
  have hδs : Function.Surjective δ :=
    Finsupp.mapRange_surjective (Ideal.Quotient.mk I) (map_zero _) Ideal.Quotient.mk_surjective
  refine ⟨ι, π, ?_, ?_⟩
  · have hsurj : Function.Surjective (D.mkQ.comp π) := by
      intro y
      obtain ⟨w, hw⟩ := hδs (b.repr y)
      exact ⟨w, b.repr.injective ((hδ' w).trans hw)⟩
    have hmap : (LinearMap.range π).map D.mkQ = ⊤ :=
      (LinearMap.range_comp π D.mkQ).symm.trans (LinearMap.range_eq_top.mpr hsurj)
    have hsup : LinearMap.range π ⊔ D = ⊤ := by
      rw [sup_comm]
      exact (Submodule.map_mkQ_eq_top D (LinearMap.range π)).mp hmap
    exact LinearMap.range_eq_top.mp (eq_of_sup_smul_eq_top (A := M) I hn hsup)
  · intro w hw
    have hw' : δ w = 0 := by
      rw [← hδ' w, LinearMap.mem_ker.mp hw, map_zero, map_zero]
    have hwi (i : ι) : w i ∈ I := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      exact DFunLike.congr_fun hw' i
    have hsum : w.sum Finsupp.single ∈ I • (⊤ : Submodule R (ι →₀ R)) := by
      apply Submodule.sum_mem
      intro i hi
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem_smul (hwi i) Submodule.mem_top
    rwa [Finsupp.sum_single] at hsum

private theorem local_nilpotent_flat [IsLocalRing R]
    (hn : ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥) : EverySFlatIsFlat R := by
  intro M _ _ hM
  let I := IsLocalRing.maximalIdeal R
  have hI : I.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  obtain ⟨ι, π, hπ, hK⟩ := small_free_cover I hI hn M
  let K := LinearMap.ker π
  have hs := hM K (ι →₀ R) K.subtype π (kernel_short π hπ)
  have heq : I • (⊤ : Submodule R K) = ⊤ := by
    apply top_unique
    intro z _
    exact spure_reduction hs I hI z (hK z.property)
  have hbot := eq_bot_of_smul_eq_self (A := ↥K) I hn heq
  have hπi : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro z hz
    have hzTop : (⟨z, hz⟩ : K) ∈ (⊤ : Submodule R K) := Submodule.mem_top
    have hzBot : (⟨z, hz⟩ : K) ∈ (⊥ : Submodule R K) := hbot ▸ hzTop
    have hzZero : (⟨z, hz⟩ : K) = 0 := (Submodule.mem_bot R).mp hzBot
    exact (Submodule.mem_bot R).mpr (congrArg (fun y : K => (y : ι →₀ R)) hzZero)
  letI : Module.Flat R M :=
    Module.Flat.of_linearEquiv (LinearEquiv.ofBijective π ⟨hπi, hπ⟩).symm
  exact flatMod_of_flat

private noncomputable def scalarInto (x : R) (M : Type) [AddCommGroup M] [Module R M] :
    M →ₗ[R] ↥(Ideal.span ({x} : Set R) • (⊤ : Submodule R M)) :=
  (LinearMap.lsmul R M x).codRestrict _ fun z =>
    (mem_principal_smul_top x (x • z)).mpr ⟨z, rfl⟩

private theorem scalarInto_surjective (x : R) (M : Type) [AddCommGroup M] [Module R M] :
    Function.Surjective (scalarInto x M) := by
  intro z
  obtain ⟨w, hw⟩ := (mem_principal_smul_top x z.val).mp z.property
  exact ⟨w, Subtype.ext hw⟩

private theorem square_zero_semisimple (x : R) (hx : x ^ 2 = 0)
    (hI : (Ideal.span ({x} : Set R)).IsMaximal)
    (F : Type) [AddCommGroup F] [Module R F] :
    IsSemisimpleModule R ↥(Ideal.span ({x} : Set R) • (⊤ : Submodule R F)) := by
  let I : Ideal R := Ideal.span ({x} : Set R)
  let V : Submodule R F := I • ⊤
  letI := hI
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  have ht : Module.IsTorsionBySet R V (I : Set R) := by
    intro z r
    obtain ⟨w, hw⟩ := (mem_principal_smul_top x z.val).mp z.property
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp r.property
    apply Subtype.ext
    change r.val • z.val = (0 : F)
    calc
      r.val • z.val = (s * x) • (x • w) :=
        congrArg₂ (fun (a : R) (v : F) => a • v) hs.symm hw.symm
      _ = s • (x ^ 2 • w) := by rw [pow_two, mul_smul s x, mul_smul x x]
      _ = 0 := by rw [hx, zero_smul, smul_zero]
  letI := ht.module
  exact ht.isSemisimpleModule_iff.mp (inferInstance : IsSemisimpleModule (R ⧸ I) V)

private theorem exists_linear_extension {K V W : Type}
    [kGroup : AddCommGroup K] [vGroup : AddCommGroup V] [wGroup : AddCommGroup W]
    [kMod : Module R K] [vMod : Module R V] [wMod : Module R W]
    (j : K →ₗ[R] V) (d : K →ₗ[R] W) (hj : Function.Injective j)
    (hCompl : ComplementedLattice (Submodule R V)) :
    ∃ dV : V →ₗ[R] W, ∀ z : K, dV (j z) = d z := by
  obtain ⟨U', hU'⟩ := (complementedLattice_iff (Submodule R V)).mp hCompl (LinearMap.range j)
  let e : K ≃ₗ[R] ↥(LinearMap.range j) := LinearEquiv.ofInjective j hj
  let proj : V →ₗ[R] ↥(LinearMap.range j) :=
    Submodule.projectionOnto (R := R) (E := V) (LinearMap.range j) U' hU'
  let back : V →ₗ[R] K := e.symm.toLinearMap.comp proj
  refine ⟨d.comp back, fun z => ?_⟩
  have hz : proj (j z) = e z :=
    Submodule.projectionOnto_apply_left (p := LinearMap.range j) (q := U') hU' (e z)
  have hback : back (j z) = z :=
    (congrArg e.symm hz).trans (e.symm_apply_apply z)
  exact congrArg d hback

private theorem section_of_lift_annihilating_kernel {F : Type} [AddCommGroup F] [Module R F]
    (π : F →ₗ[R] C) (hπ : Function.Surjective π) (g : B →ₗ[R] C) (l : F →ₗ[R] B)
    (hker : LinearMap.ker π ≤ LinearMap.ker l) (hl : g.comp l = π) :
    ∃ s : C →ₗ[R] B, g.comp s = LinearMap.id := by
  let s : C →ₗ[R] B := ((LinearMap.ker π).liftQ l hker).comp
    (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hs (w : F) : s (π w) = l w :=
    (congrArg ((LinearMap.ker π).liftQ l hker)
      (π.quotKerEquivOfSurjective_symm_apply hπ w)).trans
      (Submodule.liftQ_apply (LinearMap.ker π) l (h := hker) w)
  refine ⟨s, LinearMap.ext ?_⟩
  intro y
  obtain ⟨w, hw⟩ := hπ y
  calc
    (g.comp s) y = g (s (π w)) := congrArg (fun a : C => g (s a)) hw.symm
    _ = g (l w) := congrArg g (hs w)
    _ = π w := LinearMap.congr_fun hl w
    _ = LinearMap.id y := hw

private theorem local_square_zero_pure [IsLocalRing R]
    (x : R) (hx : x ^ 2 = 0)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R)) : EverySPureIsPure R := by
  intro A B C _ _ _ _ _ _ f g hs
  let I : Ideal R := Ideal.span ({x} : Set R)
  have hI : I.IsMaximal := by
    change (Ideal.span ({x} : Set R)).IsMaximal
    rw [← hm]
    exact IsLocalRing.maximalIdeal.isMaximal R
  obtain ⟨ι, π, hπ, hK⟩ := small_free_cover I hI ⟨2, principal_pow_two hx⟩ C
  let F := ι →₀ R
  let K := LinearMap.ker π
  let V : Submodule R F := I • ⊤
  let W : Submodule R A := I • ⊤
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g π hs.1.2.1
  let j : K →ₗ[R] V := Submodule.inclusion hK
  have hji : Function.Injective j := Submodule.inclusion_injective hK
  have hlK (z : K) : l z.val ∈ LinearMap.range f := by
    rw [hs.1.2.2, LinearMap.mem_ker]
    exact (LinearMap.congr_fun hl z.val).trans z.property
  let e := LinearEquiv.ofInjective f hs.1.1
  let d : K →ₗ[R] A :=
    e.symm.toLinearMap.comp ((l.comp K.subtype).codRestrict _ hlK)
  have hd (z : K) : f (d z) = l z.val := by
    exact congrArg (fun y : LinearMap.range f => (y : B)) (e.apply_symm_apply ⟨l z.val, hlK z⟩)
  have hdW (z : K) : d z ∈ W := by
    apply spure_reduction hs I hI
    rw [hd]
    obtain ⟨w, hw⟩ := (mem_principal_smul_top x z.val).mp (hK z.property)
    apply (mem_principal_smul_top x (l z.val)).mpr
    exact ⟨l w, (l.map_smul x w).symm.trans (congrArg l hw)⟩
  have hCompl : ComplementedLattice (Submodule R ↥V) :=
    (isSemisimpleModule_iff R (↥V)).mp (square_zero_semisimple x hx hI F)
  let dW : K →ₗ[R] W := d.codRestrict W hdW
  obtain ⟨dV, hdV⟩ := exists_linear_extension (R := R) (rRing := rRing)
    (K := ↥K) (V := ↥V) (W := ↥W)
    (kGroup := K.addCommGroup) (vGroup := V.addCommGroup) (wGroup := W.addCommGroup)
    (kMod := K.module) (vMod := V.module) (wMod := W.module) j dW hji hCompl
  let sF : F →ₗ[R] V := scalarInto x F
  let sA : A →ₗ[R] W := scalarInto x A
  have hsA : Function.Surjective sA := scalarInto_surjective x A
  obtain ⟨c, hc⟩ := Module.projective_lifting_property
    (R := R) (M := A) (N := ↥W) (P := F) sA (dV.comp sF) hsA
  have hcz (z : K) : c z.val = d z := by
    obtain ⟨w, hw⟩ := (mem_principal_smul_top x z.val).mp (hK z.property)
    have hw' : sF w = j z := Subtype.ext hw
    have hcw : sA (c w) = dW z :=
      (LinearMap.congr_fun hc w).trans ((congrArg dV hw').trans (hdV z))
    calc
      c z.val = c (x • w) := congrArg c hw.symm
      _ = x • c w := c.map_smul x w
      _ = d z := congrArg (fun y : W => (y : A)) hcw
  let l' := l - f.comp c
  have hzero : K ≤ LinearMap.ker l' := by
    intro w hw
    let z : K := ⟨w, hw⟩
    change l z.val - f (c z.val) = 0
    rw [hcz, hd, sub_self]
  have hcorrected : g.comp l' = π := by
    apply LinearMap.ext
    intro w
    have hgf : g (f (c w)) = 0 := (exact_of_short hs.1).apply_apply_eq_zero (c w)
    change g (l w - f (c w)) = π w
    rw [map_sub, hgf, sub_zero]
    exact LinearMap.congr_fun hl w
  obtain ⟨s, hgs⟩ := section_of_lift_annihilating_kernel π hπ g l' hzero hcorrected
  have he := (exact_of_short hs.1).splitSurjectiveEquiv hs.1.1 ⟨s, hgs⟩
  let eB := he.val
  refine pure_of_retraction hs.1 ((LinearMap.fst R A C).comp eB.toLinearMap) ?_
  apply LinearMap.ext
  intro a
  change (eB (f a)).1 = a
  rw [show f = eB.symm.toLinearMap.comp (LinearMap.inl R A C) from he.property.1]
  change (eB (eB.symm (a, 0))).1 = a
  rw [eB.apply_symm_apply]

private theorem reduction_of_invertible_scalar {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : IsShortExact f g) (I : Ideal R) (t : R) (ht : t ∈ I)
    (htC : Function.Bijective (fun c : C => t • c)) :
    ∀ a : A, f a ∈ I • (⊤ : Submodule R B) → a ∈ I • (⊤ : Submodule R A) := by
  let U : Submodule R A := I • ⊤
  let V : Submodule R B := Ideal.span ({t} : Set R) • ⊤
  have htop : LinearMap.range f ⊔ V = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨c, hc⟩ := htC.surjective (g b)
    change t • c = g b at hc
    obtain ⟨w, hw⟩ := h.2.1 c
    have hb : b - t • w ∈ LinearMap.range f := by
      rw [h.2.2, LinearMap.mem_ker, map_sub, map_smul, hw, hc, sub_self]
    exact Submodule.mem_sup.mpr ⟨b - t • w, hb, t • w,
      (mem_principal_smul_top t _).mpr ⟨w, rfl⟩, sub_add_cancel _ _⟩
  have hle : I • (⊤ : Submodule R B) ≤ U.map f ⊔ V := by
    have hU : U.map f = I • LinearMap.range f := by
      dsimp only [U]
      rw [Submodule.map_smul'', Submodule.map_top]
    calc
      I • (⊤ : Submodule R B) = I • (LinearMap.range f ⊔ V) := by rw [htop]
      _ = U.map f ⊔ I • V := by rw [Submodule.smul_sup, hU]
      _ ≤ U.map f ⊔ V := sup_le_sup le_rfl (Submodule.smul_le_right (I := I) (N := V))
  intro a ha
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, huv⟩ := Submodule.mem_sup.mp (hle ha)
  obtain ⟨w, rfl⟩ := (mem_principal_smul_top t v).mp hv
  have hg0 (a' : A) : g (f a') = 0 := (exact_of_short h).apply_apply_eq_zero a'
  have htw : t • g w = 0 := by
    have hh := congrArg g huv
    simpa only [map_add, hg0, map_smul, zero_add] using hh
  have hgw : g w = 0 := htC.injective (htw.trans (smul_zero t).symm)
  obtain ⟨a', rfl⟩ := (exact_of_short h w).mp hgw
  have he : u + t • a' = a := h.1 (by rw [map_add, map_smul, huv])
  exact he ▸ U.add_mem hu (Submodule.smul_mem_smul ht Submodule.mem_top)

private theorem domain_primes_maximal [IsDomain R] (hp : EverySFlatIsFlat R)
    (p : Ideal R) (hprime : p.IsPrime) (hp0 : p ≠ ⊥) : p.IsMaximal := by
  by_contra hmax
  letI := hprime
  let M := p.ResidueField
  have hM : IsSFlatMod R M := by
    intro A B _ _ _ _ f g h
    apply spure_test h
    intro I hI
    have hIp : ¬ I ≤ p := fun hil => hmax (hI.eq_of_le hprime.ne_top hil ▸ hI)
    obtain ⟨t, ht, htp⟩ : ∃ t : R, t ∈ I ∧ t ∉ p := by
      by_contra hn
      apply hIp
      intro t ht
      by_contra htp
      exact hn ⟨t, ht, htp⟩
    apply reduction_of_invertible_scalar h I t ht
    have ht0 : algebraMap R M t ≠ 0 :=
      fun hh => htp ((Ideal.algebraMap_residueField_eq_zero (I := p)).mp hh)
    have hu : IsUnit (algebraMap R M t) := isUnit_iff_ne_zero.mpr ht0
    simp only [Algebra.smul_def]
    exact hu.smul_bijective (β := M)
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff p).mp hp0
  have hr1 : r • (1 : M) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact (Ideal.algebraMap_residueField_eq_zero (I := p)).mpr hr
  exact one_ne_zero (flatMod_kills_torsion (hp M hM) r hr0 1 hr1)

theorem main_proof :
    (∀ (R : Type) [CommRing R], EverySPureIsPure R → EverySFlatIsFlat R) ∧
    (EverySFlatIsFlat ℤ ∧ ¬ EverySPureIsPure ℤ) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      EverySPureIsPure R ↔
        ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      (∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥) → EverySFlatIsFlat R) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R],
      EverySFlatIsFlat R → ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p.IsMaximal) := by
  refine ⟨?_, ⟨int_sflat_flat, int_not_all_spure⟩, ?_, ?_, ?_⟩
  · intro R _ hp M _ _ hs A B _ _ _ _ f g h
    exact hp A B M f g (hs A B f g h)
  · intro R _ _
    exact ⟨local_principal_square_zero, fun ⟨x, hx, hx2⟩ => local_square_zero_pure x hx2 hx⟩
  · intro R _ _
    exact local_nilpotent_flat
  · intro R _ _
    exact domain_primes_maximal

end SPurityProof

theorem OMA.solution : type_of% @OMA.S_mo_492706.main := SPurityProof.main_proof
