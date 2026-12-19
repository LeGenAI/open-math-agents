import OMAStatements.S_mo_45362
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.Prod

namespace Sol

open OMA.S_mo_45362

section Loc

variable {R : Type} [CommRing R] (S : Submonoid R)
variable {A B D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D]

theorem locMap_mk (f : A →ₗ[R] B) (m : A) (s : S) :
    locMap S f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := rfl

theorem isUnit_of_smul_bij {M : Type} [AddCommMonoid M] [Module R M] (r : R)
    (h : Function.Bijective (fun x : M => r • x)) :
    IsUnit (algebraMap R (Module.End R M) r) := by
  rw [Module.End.isUnit_iff]
  have e : ⇑(algebraMap R (Module.End R M) r) = fun x : M => r • x := by
    funext x
    rfl
  rw [e]
  exact h

theorem smul_bij {M : Type} [AddCommGroup M] [Module R M] (s : S) :
    Function.Bijective (fun x : LocalizedModule S M => (s : R) • x) := by
  have h := (Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units (S := S) (f := LocalizedModule.mkLinearMap S M) s)
  have e : ⇑(algebraMap R (Module.End R (LocalizedModule S M)) (s : R)) =
      fun x : LocalizedModule S M => (s : R) • x := by
    funext x
    rfl
  rw [e] at h
  exact h

/-- Part 1: localization is exact. -/
theorem loc_exact (f : A →ₗ[R] B) (g : B →ₗ[R] D) (h : IsExact f g) :
    IsExact (locMap S f) (locMap S g) := by
  have h' : LinearMap.range f = LinearMap.ker g := h
  show LinearMap.range (locMap S f) = LinearMap.ker (locMap S g)
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    induction x using LocalizedModule.induction_on with
    | h a s =>
      have h1 : f a ∈ LinearMap.ker g := by
        rw [← h']
        exact LinearMap.mem_range_self f a
      rw [LinearMap.mem_ker] at h1
      rw [LinearMap.mem_ker, locMap_mk, locMap_mk, h1, LocalizedModule.zero_mk]
  · intro y hy
    induction y using LocalizedModule.induction_on with
    | h b s =>
      have hy' : LocalizedModule.mk (g b) s = LocalizedModule.mk (0 : D) s := by
        rw [LocalizedModule.zero_mk]
        exact hy
      rw [LocalizedModule.mk_eq] at hy'
      obtain ⟨u, hu⟩ := hy'
      simp only [Submonoid.smul_def, smul_zero] at hu
      have hc : ((u * s : S) : R) • b ∈ LinearMap.range f := by
        rw [h', LinearMap.mem_ker, map_smul, Submonoid.coe_mul, mul_smul]
        exact hu
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hc
      refine LinearMap.mem_range.mpr ⟨LocalizedModule.mk a ((u * s) * s), ?_⟩
      rw [locMap_mk, ha, ← Submonoid.smul_def, LocalizedModule.mk_cancel_common_left]

theorem ker_smul_mem (g : B →ₗ[R] D) (s : S) (y : LocalizedModule S B)
    (hy : (s : R) • y ∈ LinearMap.ker (locMap S g)) : y ∈ LinearMap.ker (locMap S g) := by
  rw [LinearMap.mem_ker] at hy ⊢
  apply (smul_bij S (M := D) s).1
  show (s : R) • locMap S g y = (s : R) • 0
  calc (s : R) • locMap S g y = locMap S g ((s : R) • y) := (map_smul _ _ _).symm
    _ = 0 := hy
    _ = (s : R) • 0 := (smul_zero _).symm

theorem range_smul_mem (f : A →ₗ[R] B) (s : S) (y : LocalizedModule S B)
    (hy : (s : R) • y ∈ LinearMap.range (locMap S f)) : y ∈ LinearMap.range (locMap S f) := by
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hy
  obtain ⟨w', hw'⟩ := (smul_bij S (M := A) s).2 w
  have hw'' : (s : R) • w' = w := hw'
  refine LinearMap.mem_range.mpr ⟨w', (smul_bij S (M := B) s).1 ?_⟩
  show (s : R) • locMap S f w' = (s : R) • y
  calc (s : R) • locMap S f w' = locMap S f ((s : R) • w') := (map_smul _ _ _).symm
    _ = locMap S f w := by rw [hw'']
    _ = (s : R) • y := hw

theorem ker_smul_bij (g : B →ₗ[R] D) (s : S) :
    Function.Bijective (fun y : LinearMap.ker (locMap S g) => (s : R) • y) := by
  constructor
  · intro y₁ y₂ h
    apply Subtype.ext
    apply (smul_bij S (M := B) s).1
    exact congrArg Subtype.val h
  · intro y
    obtain ⟨z, hz⟩ := (smul_bij S (M := B) s).2 (y : LocalizedModule S B)
    have hz' : (s : R) • z = (y : LocalizedModule S B) := hz
    have hmem : z ∈ LinearMap.ker (locMap S g) := by
      apply ker_smul_mem S g s z
      rw [hz']
      exact y.2
    exact ⟨⟨z, hmem⟩, Subtype.ext hz'⟩

theorem mk_mem_ker (g : B →ₗ[R] D) (x : B) (hx : x ∈ LinearMap.ker g) :
    LocalizedModule.mkLinearMap S B x ∈ LinearMap.ker (locMap S g) := by
  rw [LinearMap.mem_ker] at hx ⊢
  show locMap S g (LocalizedModule.mk x 1) = 0
  rw [locMap_mk, hx, LocalizedModule.zero_mk]

/-- The canonical map `ker g → ker (S⁻¹ g)`. -/
noncomputable def kerMap (g : B →ₗ[R] D) :
    LinearMap.ker g →ₗ[R] LinearMap.ker (locMap S g) :=
  (LocalizedModule.mkLinearMap S B).restrict (mk_mem_ker S g)

theorem kerMap_val (g : B →ₗ[R] D) (x : LinearMap.ker g) :
    ((kerMap S g x : LinearMap.ker (locMap S g)) : LocalizedModule S B) =
      LocalizedModule.mk (x : B) 1 := rfl

theorem kerMap_surj (g : B →ₗ[R] D) (y : LinearMap.ker (locMap S g)) :
    ∃ x : LinearMap.ker g × S, ((x.2 : S) : R) • y = kerMap S g x.1 := by
  obtain ⟨y, hy⟩ := y
  induction y using LocalizedModule.induction_on with
  | h b t =>
    have hy' : LocalizedModule.mk (g b) t = LocalizedModule.mk (0 : D) t := by
      rw [LocalizedModule.zero_mk]
      exact hy
    rw [LocalizedModule.mk_eq] at hy'
    obtain ⟨u, hu⟩ := hy'
    simp only [Submonoid.smul_def, smul_zero] at hu
    have hw : ((u * t : S) : R) • b ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_smul, Submonoid.coe_mul, mul_smul]
      exact hu
    have key : ((t * (u * t) : S) : R) • LocalizedModule.mk b t =
        LocalizedModule.mk (((u * t : S) : R) • b) 1 := by
      rw [LocalizedModule.smul'_mk, Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def,
        LocalizedModule.mk_cancel]
    exact ⟨(⟨((u * t : S) : R) • b, hw⟩, t * (u * t)), Subtype.ext key⟩

theorem kerMap_exists_of_eq (g : B →ₗ[R] D) (x₁ x₂ : LinearMap.ker g)
    (h : kerMap S g x₁ = kerMap S g x₂) : ∃ c : S, (c : R) • x₁ = (c : R) • x₂ := by
  have h' : LocalizedModule.mk (x₁ : B) 1 = LocalizedModule.mk (x₂ : B) 1 :=
    congrArg Subtype.val h
  rw [LocalizedModule.mk_eq] at h'
  obtain ⟨u, hu⟩ := h'
  simp only [Submonoid.smul_def, Submonoid.coe_one, one_smul] at hu
  exact ⟨u, Subtype.ext hu⟩

theorem kerMap_isLoc (g : B →ₗ[R] D) : IsLocalizedModule S (kerMap S g) :=
  { map_units := fun s => isUnit_of_smul_bij (s : R) (ker_smul_bij S g s)
    surj := fun y => kerMap_surj S g y
    exists_of_eq := fun h => kerMap_exists_of_eq S g _ _ h }

theorem ker_iso (g : B →ₗ[R] D) :
    Nonempty (LocalizedModule S (LinearMap.ker g) ≃ₗ[R] LinearMap.ker (locMap S g)) := by
  haveI := kerMap_isLoc S g
  exact ⟨IsLocalizedModule.iso S (kerMap S g)⟩

theorem quot_smul_bij {M : Type} [AddCommGroup M] [Module R M] (P : Submodule R M) (r : R)
    (hbij : Function.Bijective (fun x : M => r • x)) (hsat : ∀ x : M, r • x ∈ P → x ∈ P) :
    Function.Bijective (fun q : M ⧸ P => r • q) := by
  constructor
  · intro q₁ q₂ h
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective P q₁
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective P q₂
    have h' : (Submodule.Quotient.mk (r • y₁) : M ⧸ P) = Submodule.Quotient.mk (r • y₂) := by
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      exact h
    rw [Submodule.Quotient.eq, ← smul_sub] at h'
    exact (Submodule.Quotient.eq P).mpr (hsat _ h')
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P q
    obtain ⟨z, hz⟩ := hbij.2 y
    have hz' : r • z = y := hz
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    have e : (Submodule.Quotient.mk (r • z) : M ⧸ P) = Submodule.Quotient.mk y := by
      rw [hz']
    rw [Submodule.Quotient.mk_smul] at e
    exact e

theorem mk_mem_Q (f : A →ₗ[R] B) (g : B →ₗ[R] D) :
    (LinearMap.range f).comap (LinearMap.ker g).subtype ≤
      ((LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype).comap
        (kerMap S g) := by
  intro x hx
  rw [Submodule.mem_comap] at hx
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
  have ha' : f a = (x : B) := ha
  rw [Submodule.mem_comap, Submodule.mem_comap]
  refine LinearMap.mem_range.mpr ⟨LocalizedModule.mk a 1, ?_⟩
  show LocalizedModule.mk (f a) 1 = LocalizedModule.mk (x : B) 1
  rw [ha']

/-- The induced map on homology `ker g / im f → ker (S⁻¹ g) / im (S⁻¹ f)`. -/
noncomputable def homMap (f : A →ₗ[R] B) (g : B →ₗ[R] D) :
    (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) →ₗ[R]
      (LinearMap.ker (locMap S g) ⧸
        (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype) :=
  Submodule.mapQ _ _ (kerMap S g) (mk_mem_Q S f g)

theorem homMap_mk (f : A →ₗ[R] B) (g : B →ₗ[R] D) (k : LinearMap.ker g) :
    homMap S f g (Submodule.Quotient.mk k) = Submodule.Quotient.mk (kerMap S g k) := rfl

theorem Qsat (f : A →ₗ[R] B) (g : B →ₗ[R] D) (s : S) (x : LinearMap.ker (locMap S g))
    (hx : (s : R) • x ∈
      (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype) :
    x ∈ (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype := by
  rw [Submodule.mem_comap] at hx ⊢
  exact range_smul_mem S f s (x : LocalizedModule S B) hx

theorem homMap_surj (f : A →ₗ[R] B) (g : B →ₗ[R] D)
    (q : LinearMap.ker (locMap S g) ⧸
      (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype) :
    ∃ x : (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) × S,
      ((x.2 : S) : R) • q = homMap S f g x.1 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, hx⟩ := kerMap_surj S g y
  refine ⟨(Submodule.Quotient.mk x.1, x.2), ?_⟩
  have e := congrArg (Submodule.Quotient.mk (p :=
    (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype)) hx
  rw [Submodule.Quotient.mk_smul] at e
  exact e

theorem homMap_eq_zero (f : A →ₗ[R] B) (g : B →ₗ[R] D) (k : LinearMap.ker g)
    (h : homMap S f g (Submodule.Quotient.mk k) = 0) :
    ∃ c : S, (c : R) • k ∈ (LinearMap.range f).comap (LinearMap.ker g).subtype := by
  rw [homMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp h
  induction w using LocalizedModule.induction_on with
  | h a t =>
    have hw' : LocalizedModule.mk (f a) t = LocalizedModule.mk (k : B) 1 := hw
    rw [LocalizedModule.mk_eq] at hw'
    obtain ⟨u, hu⟩ := hw'
    simp only [Submonoid.smul_def, Submonoid.coe_one, one_smul] at hu
    refine ⟨u * t, ?_⟩
    rw [Submodule.mem_comap]
    refine LinearMap.mem_range.mpr ⟨(u : R) • a, ?_⟩
    have e : f ((u : R) • a) = ((u * t : S) : R) • (k : B) := by
      rw [map_smul, hu, Submonoid.coe_mul, mul_smul]
    exact e

theorem homMap_exists_of_eq (f : A →ₗ[R] B) (g : B →ₗ[R] D)
    (q₁ q₂ : LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)
    (h : homMap S f g q₁ = homMap S f g q₂) : ∃ c : S, (c : R) • q₁ = (c : R) • q₂ := by
  obtain ⟨k₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨k₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  have h0 : homMap S f g (Submodule.Quotient.mk (k₁ - k₂)) = 0 := by
    rw [Submodule.Quotient.mk_sub, map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := homMap_eq_zero S f g (k₁ - k₂) h0
  refine ⟨c, ?_⟩
  have e1 : (c : R) • k₁ - (c : R) • k₂ ∈
      (LinearMap.range f).comap (LinearMap.ker g).subtype := by
    rw [← smul_sub]
    exact hc
  have e2 := (Submodule.Quotient.eq
    ((LinearMap.range f).comap (LinearMap.ker g).subtype)).mpr e1
  rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul] at e2
  exact e2

theorem homMap_isLoc (f : A →ₗ[R] B) (g : B →ₗ[R] D) : IsLocalizedModule S (homMap S f g) :=
  { map_units := fun s => isUnit_of_smul_bij (s : R)
      (quot_smul_bij _ (s : R) (ker_smul_bij S g s) (fun x hx => Qsat S f g s x hx))
    surj := fun q => homMap_surj S f g q
    exists_of_eq := fun h => homMap_exists_of_eq S f g _ _ h }

theorem hom_iso (f : A →ₗ[R] B) (g : B →ₗ[R] D) :
    Nonempty (LocalizedModule S
        (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R]
      (LinearMap.ker (locMap S g) ⧸
        (LinearMap.range (locMap S f)).comap (LinearMap.ker (locMap S g)).subtype)) := by
  haveI := homMap_isLoc S f g
  exact ⟨IsLocalizedModule.iso S (homMap S f g)⟩

end Loc

section Five

variable {R : Type} [CommRing R]

theorem toExact {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : IsExact f g) :
    Function.Exact f g :=
  LinearMap.exact_iff.mpr (Eq.symm h)

theorem five {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
    [AddCommGroup A₅] [Module R A₅]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
    [AddCommGroup B₅] [Module R B₅]
    (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
    (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
    (α₁ : A₁ →ₗ[R] B₁) (α₂ : A₂ →ₗ[R] B₂) (α₃ : A₃ →ₗ[R] B₃)
    (α₄ : A₄ →ₗ[R] B₄) (α₅ : A₅ →ₗ[R] B₅)
    (hf₁ : IsExact f₁ f₂) (hf₂ : IsExact f₂ f₃) (hf₃ : IsExact f₃ f₄)
    (hg₁ : IsExact g₁ g₂) (hg₂ : IsExact g₂ g₃) (hg₃ : IsExact g₃ g₄)
    (hc₁ : ∀ x, g₁ (α₁ x) = α₂ (f₁ x)) (hc₂ : ∀ x, g₂ (α₂ x) = α₃ (f₂ x))
    (hc₃ : ∀ x, g₃ (α₃ x) = α₄ (f₃ x)) (hc₄ : ∀ x, g₄ (α₄ x) = α₅ (f₄ x))
    (h₁ : Function.Surjective α₁) (h₂ : Function.Bijective α₂)
    (h₄ : Function.Bijective α₄) (h₅ : Function.Injective α₅) :
    Function.Bijective α₃ :=
  LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (f₄ := f₄) (g₁ := g₁) (g₂ := g₂) (g₃ := g₃) (g₄ := g₄)
    (i₁ := α₁) (i₂ := α₂) (i₃ := α₃) (i₄ := α₄) (i₅ := α₅)
    (hc₁ := LinearMap.ext hc₁) (hc₂ := LinearMap.ext hc₂) (hc₃ := LinearMap.ext hc₃)
    (hc₄ := LinearMap.ext hc₄)
    (hf₁ := toExact hf₁) (hf₂ := toExact hf₂) (hf₃ := toExact hf₃)
    (hg₁ := toExact hg₁) (hg₂ := toExact hg₂) (hg₃ := toExact hg₃)
    (hi₁ := h₁) (hi₂ := h₂) (hi₄ := h₄) (hi₅ := h₅)

theorem bij_left {M₁ M₂ M₃ N₁ N₂ N₃ : Type}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup N₃] [Module R N₃]
    (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (g₁ : N₁ →ₗ[R] N₂) (g₂ : N₂ →ₗ[R] N₃)
    (α₁ : M₁ →ₗ[R] N₁) (α₂ : M₂ →ₗ[R] N₂) (α₃ : M₃ →ₗ[R] N₃)
    (hf : IsExact f₁ f₂) (hg : IsExact g₁ g₂)
    (hc₁ : ∀ x, g₁ (α₁ x) = α₂ (f₁ x)) (hc₂ : ∀ x, g₂ (α₂ x) = α₃ (f₂ x))
    (hf₀ : Function.Injective f₁) (hg₀ : Function.Injective g₁)
    (h₂ : Function.Bijective α₂) (h₃ : Function.Injective α₃) :
    Function.Bijective α₁ :=
  LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂) (i₁ := α₁) (i₂ := α₂) (i₃ := α₃)
    (hc₁ := LinearMap.ext hc₁) (hc₂ := LinearMap.ext hc₂)
    (hf₁ := toExact hf) (hg₁ := toExact hg)
    (hi₂ := h₂) (hi₃ := h₃) (hf₀ := hf₀) (hg₀ := hg₀)

theorem prodMap_bij {M₁ M₂ N₁ N₂ : Type}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (f : M₁ →ₗ[R] N₁) (g : M₂ →ₗ[R] N₂) (hf : Function.Bijective f)
    (hg : Function.Bijective g) : Function.Bijective (f.prodMap g) := by
  rw [LinearMap.coe_prodMap]
  exact hf.prodMap hg

end Five

section MV

variable {R : Type} [CommRing R] {X : Type} {F G : MVCohomology R X}

/-- `φ` is bijective on `U` in every degree. -/
def Good (φ : MVMorphism F G) (U : Set X) : Prop :=
  ∀ i, Function.Bijective (φ.map U i)

theorem mv_step (φ : MVMorphism F G) (U V : Set X) (hU : Good φ U) (hV : Good φ V)
    (hUV : Good φ (U ∩ V)) : Good φ (U ∪ V) := by
  letI iF : ∀ W j, AddCommGroup (F.H W j) := F.addCommGroup
  letI mF : ∀ W j, Module R (F.H W j) := F.module
  letI iG : ∀ W j, AddCommGroup (G.H W j) := G.addCommGroup
  letI mG : ∀ W j, Module R (G.H W j) := G.module
  intro i
  cases i with
  | zero =>
    exact bij_left (F.res U V 0) (F.diff U V 0) (G.res U V 0) (G.diff U V 0)
      (φ.map (U ∪ V) 0) ((φ.map U 0).prodMap (φ.map V 0)) (φ.map (U ∩ V) 0)
      (F.exact_res_diff U V 0) (G.exact_res_diff U V 0)
      (fun x => φ.comm_res U V 0 x) (fun p => φ.comm_diff U V 0 p)
      (F.res0_inj U V) (G.res0_inj U V)
      (prodMap_bij _ _ (hU 0) (hV 0)) (hUV 0).1
  | succ i =>
    exact five (F.diff U V i) (F.conn U V i) (F.res U V (i + 1)) (F.diff U V (i + 1))
      (G.diff U V i) (G.conn U V i) (G.res U V (i + 1)) (G.diff U V (i + 1))
      ((φ.map U i).prodMap (φ.map V i)) (φ.map (U ∩ V) i) (φ.map (U ∪ V) (i + 1))
      ((φ.map U (i + 1)).prodMap (φ.map V (i + 1))) (φ.map (U ∩ V) (i + 1))
      (F.exact_diff_conn U V i) (F.exact_conn_res U V i) (F.exact_res_diff U V (i + 1))
      (G.exact_diff_conn U V i) (G.exact_conn_res U V i) (G.exact_res_diff U V (i + 1))
      (fun p => φ.comm_diff U V i p) (fun x => φ.comm_conn U V i x)
      (fun x => φ.comm_res U V (i + 1) x) (fun p => φ.comm_diff U V (i + 1) p)
      (prodMap_bij _ _ (hU i) (hV i)).2 (hUV i)
      (prodMap_bij _ _ (hU (i + 1)) (hV (i + 1))) (hUV (i + 1)).1

theorem unionList_append (L M : List (Set X)) :
    unionList (L ++ M) = unionList L ∪ unionList M := by
  induction L with
  | nil => exact (Set.empty_union _).symm
  | cons V L ih =>
    show V ∪ unionList (L ++ M) = V ∪ unionList L ∪ unionList M
    rw [ih, Set.union_assoc]

theorem inter_unionList (V : Set X) (L : List (Set X)) :
    V ∩ unionList L = unionList (L.map (fun W => V ∩ W)) := by
  induction L with
  | nil => exact Set.inter_empty V
  | cons W L ih =>
    show V ∩ (W ∪ unionList L) = V ∩ W ∪ unionList (L.map (fun W => V ∩ W))
    rw [← ih]
    exact Set.inter_union_distrib_left V W (unionList L)

theorem subset_unionList (L : List (Set X)) (A : Set X) (h : A ∈ L) : A ⊆ unionList L := by
  induction L with
  | nil => simp at h
  | cons V L ih =>
    show A ⊆ V ∪ unionList L
    rcases List.mem_cons.mp h with h' | h'
    · rw [h']
      exact Set.subset_union_left
    · exact Set.Subset.trans (ih h') Set.subset_union_right

theorem tier1 (φ : MVMorphism F G) (IsAffine : Set X → Prop) (h0 : IsAffine ∅)
    (hsep : ∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
      V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂))
    (haff : ∀ U, IsAffine U → Good φ U) (U₀ : Set X) (hU₀ : IsAffine U₀) :
    ∀ (n : ℕ) (L : List (Set X)), L.length = n → (∀ V ∈ L, IsAffine V ∧ V ⊆ U₀) →
      Good φ (unionList L) := by
  intro n
  induction n with
  | zero =>
    intro L hL _
    cases L with
    | nil => exact haff ∅ h0
    | cons V L => simp at hL
  | succ n ih =>
    intro L hL hA
    cases L with
    | nil => simp at hL
    | cons V L =>
      have hlen : L.length = n := by simpa using hL
      have hV : IsAffine V ∧ V ⊆ U₀ := hA V (List.mem_cons.mpr (Or.inl rfl))
      have hL' : ∀ W ∈ L, IsAffine W ∧ W ⊆ U₀ :=
        fun W hW => hA W (List.mem_cons.mpr (Or.inr hW))
      have h1 : Good φ (unionList L) := ih L hlen hL'
      have h2 : Good φ (V ∩ unionList L) := by
        rw [inter_unionList]
        refine ih _ (by simp [hlen]) ?_
        intro W hW
        obtain ⟨W', hW', rfl⟩ := List.mem_map.mp hW
        exact ⟨hsep U₀ V W' hU₀ hV.1 (hL' W' hW').1 hV.2 (hL' W' hW').2,
          Set.Subset.trans Set.inter_subset_left hV.2⟩
      exact mv_step φ V (unionList L) (haff V hV.1) h1 h2

theorem qs_cover (IsAffine : Set X → Prop)
    (hqs : ∀ U V, IsAffine U → IsAffine V →
      ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A)
    (V : Set X) (hV : IsAffine V) : ∀ L : List (Set X), (∀ U ∈ L, IsAffine U) →
      ∃ M : List (Set X), unionList M = V ∩ unionList L ∧ ∀ A ∈ M, IsAffine A ∧ A ⊆ V := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨[], (Set.inter_empty V).symm, fun A hA => by simp at hA⟩
  | cons W L ih =>
    intro hL
    obtain ⟨M, hM, hMA⟩ := ih (fun U hU => hL U (List.mem_cons.mpr (Or.inr hU)))
    obtain ⟨N, hN, hNA⟩ := hqs V W hV (hL W (List.mem_cons.mpr (Or.inl rfl)))
    refine ⟨N ++ M, ?_, ?_⟩
    · rw [unionList_append, hN, hM]
      exact (Set.inter_union_distrib_left V W (unionList L)).symm
    · intro A hA
      rcases List.mem_append.mp hA with hA' | hA'
      · refine ⟨hNA A hA', ?_⟩
        have hsub := subset_unionList N A hA'
        rw [hN] at hsub
        exact Set.Subset.trans hsub Set.inter_subset_left
      · exact hMA A hA'

theorem tier2 (φ : MVMorphism F G) (IsAffine : Set X → Prop) (h0 : IsAffine ∅)
    (hsep : ∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
      V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂))
    (hqs : ∀ U V, IsAffine U → IsAffine V →
      ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A)
    (haff : ∀ U, IsAffine U → Good φ U) :
    ∀ L : List (Set X), (∀ U ∈ L, IsAffine U) → Good φ (unionList L) := by
  intro L
  induction L with
  | nil =>
    intro _
    exact haff ∅ h0
  | cons V L ih =>
    intro hL
    have hV : IsAffine V := hL V (List.mem_cons.mpr (Or.inl rfl))
    have hL' : ∀ U ∈ L, IsAffine U := fun U hU => hL U (List.mem_cons.mpr (Or.inr hU))
    have h1 : Good φ (unionList L) := ih hL'
    obtain ⟨M, hM, hMA⟩ := qs_cover IsAffine hqs V hV L hL'
    have h2 : Good φ (V ∩ unionList L) := by
      rw [← hM]
      exact tier1 φ IsAffine h0 hsep haff V hV M.length M rfl hMA
    exact mv_step φ V (unionList L) (haff V hV) h1 h2

end MV

theorem part1 :
    ∀ (R : Type) [CommRing R] (S : Submonoid R)
      (A B C : Type) [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      IsExact f g → IsExact (locMap S f) (locMap S g) := by
  intro R _ S A B C iA mA iB mB iC mC f g h
  exact loc_exact S f g h

theorem part2 :
    ∀ (R : Type) [CommRing R] (S : Submonoid R) (C : CochainComplexR R),
      (letI := C.addCommGroup 0; letI := C.module 0
       letI := C.addCommGroup 1; letI := C.module 1
       Nonempty (LocalizedModule S (Cohomology C 0) ≃ₗ[R]
         Cohomology (locComplex S C) 0)) ∧
      (∀ i : ℕ,
        letI := C.addCommGroup i; letI := C.module i
        letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
        letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
        Nonempty (LocalizedModule S (Cohomology C (i + 1)) ≃ₗ[R]
          Cohomology (locComplex S C) (i + 1))) := by
  intro R _ S C
  refine ⟨?_, fun i => ?_⟩
  · letI := C.addCommGroup 0
    letI := C.module 0
    letI := C.addCommGroup 1
    letI := C.module 1
    exact ker_iso S (C.d 0)
  · letI := C.addCommGroup i
    letI := C.module i
    letI := C.addCommGroup (i + 1)
    letI := C.module (i + 1)
    letI := C.addCommGroup (i + 1 + 1)
    letI := C.module (i + 1 + 1)
    exact hom_iso S (C.d i) (C.d (i + 1))

theorem part3 :
    ∀ (R : Type) [CommRing R]
      (A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type)
      [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
      [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
      [AddCommGroup A₅] [Module R A₅]
      [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
      [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
      [AddCommGroup B₅] [Module R B₅]
      (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
      (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
      (α₁ : A₁ →ₗ[R] B₁) (α₂ : A₂ →ₗ[R] B₂) (α₃ : A₃ →ₗ[R] B₃)
      (α₄ : A₄ →ₗ[R] B₄) (α₅ : A₅ →ₗ[R] B₅),
      IsExact f₁ f₂ → IsExact f₂ f₃ → IsExact f₃ f₄ →
      IsExact g₁ g₂ → IsExact g₂ g₃ → IsExact g₃ g₄ →
      (∀ x, g₁ (α₁ x) = α₂ (f₁ x)) →
      (∀ x, g₂ (α₂ x) = α₃ (f₂ x)) →
      (∀ x, g₃ (α₃ x) = α₄ (f₃ x)) →
      (∀ x, g₄ (α₄ x) = α₅ (f₄ x)) →
      Function.Surjective α₁ → Function.Bijective α₂ →
      Function.Bijective α₄ → Function.Injective α₅ →
      Function.Bijective α₃ := by
  intro R _ A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ iA₁ mA₁ iA₂ mA₂ iA₃ mA₃ iA₄ mA₄ iA₅ mA₅
    iB₁ mB₁ iB₂ mB₂ iB₃ mB₃ iB₄ mB₄ iB₅ mB₅ f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
  exact five f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅

theorem part4 :
    ∀ (R : Type) [CommRing R] (X : Type)
      (F G : MVCohomology R X) (φ : MVMorphism F G)
      (IsAffine : Set X → Prop),
      IsAffine ∅ →
      (∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
        V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂)) →
      (∀ U V, IsAffine U → IsAffine V →
        ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A) →
      (∀ U, IsAffine U → ∀ i, Function.Bijective (φ.map U i)) →
      ∀ (L : List (Set X)), (∀ U ∈ L, IsAffine U) →
        ∀ i : ℕ, Function.Bijective (φ.map (unionList L) i) := by
  intro R _ X F G φ IsAffine h0 hsep hqs haff L hL
  exact tier2 φ IsAffine h0 hsep hqs haff L hL

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_45362.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
