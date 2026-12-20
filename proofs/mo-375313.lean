import OMAStatements.S_mo_375313

namespace Sol

open NumberField groupCohomology OMA.S_mo_375313
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

noncomputable def uK : (𝓞 K)ˣ →* K :=
  (algebraMap (𝓞 K) K : 𝓞 K →* K).comp (Units.coeHom (𝓞 K))

theorem uK_apply (u : (𝓞 K)ˣ) : uK u = algebraMap (𝓞 K) K (u : 𝓞 K) := rfl

theorem uK_smul (σ : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) : uK (σ • u) = σ (uK u) := rfl

theorem uK_ne_zero (u : (𝓞 K)ˣ) : uK u ≠ 0 := ((Group.isUnit u).map uK).ne_zero

theorem uK_inj : Function.Injective (uK : (𝓞 K)ˣ →* K) :=
  fun _ _ h => Units.ext (RingOfIntegers.ext h)

theorem image_span (σ : K ≃ₐ[ℚ] K) (x : K) :
    σ '' (FractionalIdeal.spanSingleton (𝓞 K)⁰ x : Set K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (σ x) := by
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨y, ⟨a, rfl⟩, rfl⟩
    exact ⟨σ • a, by simp only [Algebra.smul_def, map_mul]; rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨(σ⁻¹ • b) • x, ⟨σ⁻¹ • b, rfl⟩, ?_⟩
    simp only [Algebra.smul_def, map_mul]
    congr 1
    change σ (σ⁻¹ (algebraMap (𝓞 K) K b)) = _
    exact σ.apply_symm_apply _

theorem mem_inv_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : I ∈ invariantPrincipalIdeals K ↔
    (I ∈ (toPrincipalIdeal (𝓞 K) K).range ∧
      ∀ σ : K ≃ₐ[ℚ] K, σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        (I : FractionalIdeal (𝓞 K)⁰ K)) := Iff.rfl

theorem units_of_mem (x : Kˣ) (hx : toPrincipalIdeal (𝓞 K) K x ∈ invariantPrincipalIdeals K)
    (σ : K ≃ₐ[ℚ] K) : ∃ u : (𝓞 K)ˣ, uK u * (x : K) = σ (x : K) := by
  have h := ((mem_inv_iff _).mp hx).2 σ
  rw [coe_toPrincipalIdeal, image_span, SetLike.coe_set_eq] at h
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h.symm
  exact ⟨u, by rw [uK_apply, ← hu, Units.smul_def, Algebra.smul_def]⟩

theorem mem_of_units (x : Kˣ)
    (h : ∀ σ : K ≃ₐ[ℚ] K, ∃ u : (𝓞 K)ˣ, uK u * (x : K) = σ (x : K)) :
    toPrincipalIdeal (𝓞 K) K x ∈ invariantPrincipalIdeals K := by
  refine (mem_inv_iff _).mpr ⟨MonoidHom.mem_range.mpr ⟨x, rfl⟩, fun σ => ?_⟩
  obtain ⟨u, hu⟩ := h σ
  rw [coe_toPrincipalIdeal, image_span, SetLike.coe_set_eq, ← hu]
  exact (FractionalIdeal.spanSingleton_eq_spanSingleton (x := (x : K)) (y := uK u * (x : K)) (S := (𝓞 K)⁰)
    |>.mpr ⟨u, by rw [uK_apply, Units.smul_def, Algebra.smul_def]⟩).symm

theorem isCocycle_of (x : Kˣ) (u : (K ≃ₐ[ℚ] K) → (𝓞 K)ˣ)
    (hu : ∀ σ, uK (u σ) * (x : K) = σ (x : K)) : IsMulCocycle₁ u := by
  intro g h
  apply uK_inj
  apply mul_right_cancel₀ x.ne_zero
  rw [hu, map_mul, uK_smul, mul_assoc, hu, ← map_mul g, hu, AlgEquiv.mul_apply]

def Good (x : Kˣ) (c : cocycles₁ (unitsRep K)) : Prop :=
  ∀ σ : K ≃ₐ[ℚ] K, uK (Additive.toMul (c σ) : (𝓞 K)ˣ) * (x : K) = σ (x : K)

theorem exists_good (x : Kˣ) (hx : toPrincipalIdeal (𝓞 K) K x ∈ invariantPrincipalIdeals K) :
    ∃ c, Good x c := by
  choose u hu using units_of_mem x hx
  exact ⟨cocyclesOfIsMulCocycle₁ (isCocycle_of x u hu), hu⟩

theorem good_mem (x : Kˣ) (c : cocycles₁ (unitsRep K)) (hc : Good x c) :
    toPrincipalIdeal (𝓞 K) K x ∈ invariantPrincipalIdeals K :=
  mem_of_units x (fun σ => ⟨Additive.toMul (c σ), hc σ⟩)

theorem good_mul (x y : Kˣ) (c c' : cocycles₁ (unitsRep K)) (hc : Good x c) (hc' : Good y c') :
    Good (x * y) (c + c') := by
  intro σ
  show uK ((Additive.toMul (c σ) : (𝓞 K)ˣ) * (Additive.toMul (c' σ) : (𝓞 K)ˣ)) * ((x * y : Kˣ) : K) =
    σ ((x * y : Kˣ) : K)
  rw [map_mul, Units.val_mul, map_mul, ← hc σ, ← hc' σ]
  ring

theorem good_rat (q : ℚˣ) : Good (Units.map (algebraMap ℚ K : ℚ →* K) q) 0 := by
  intro σ
  show uK 1 * ((Units.map (algebraMap ℚ K : ℚ →* K) q : Kˣ) : K) =
    σ ((Units.map (algebraMap ℚ K : ℚ →* K) q : Kˣ) : K)
  rw [map_one, one_mul]
  exact (σ.commutes (q : ℚ)).symm

theorem good_unique (x y : Kˣ) (c c' : cocycles₁ (unitsRep K))
    (hxy : toPrincipalIdeal (𝓞 K) K x = toPrincipalIdeal (𝓞 K) K y)
    (hc : Good x c) (hc' : Good y c') : H1π (unitsRep K) c = H1π (unitsRep K) c' := by
  have h1 := congrArg Units.val hxy
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal] at h1
  obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h1
  have hz' : uK z * (x : K) = (y : K) := by
    rw [uK_apply, ← hz, Units.smul_def, Algebra.smul_def]
  have hb : IsMulCoboundary₁
      (fun σ : K ≃ₐ[ℚ] K => (Additive.toMul (c' σ) : (𝓞 K)ˣ) / (Additive.toMul (c σ) : (𝓞 K)ˣ)) := by
    refine ⟨z, fun σ => ?_⟩
    show σ • z / z = (Additive.toMul (c' σ) : (𝓞 K)ˣ) / (Additive.toMul (c σ) : (𝓞 K)ˣ)
    rw [div_eq_div_iff_mul_eq_mul]
    apply uK_inj
    apply mul_right_cancel₀ x.ne_zero
    rw [map_mul, map_mul, uK_smul, mul_assoc (σ (uK z)), hc σ, ← map_mul σ (uK z) (x : K), hz',
      mul_assoc (uK (Additive.toMul (c' σ) : (𝓞 K)ˣ)), hz', hc' σ]
  have hmem := (coboundariesOfIsMulCoboundary₁ hb).2
  have heq : (⇑c' - ⇑c : (K ≃ₐ[ℚ] K) → unitsRep K) = (coboundariesOfIsMulCoboundary₁ hb).1 :=
    funext fun σ => rfl
  exact ((H1π_eq_iff c' c).mpr (by rw [heq]; exact hmem)).symm

theorem good_ker [IsGalois ℚ K] (x : Kˣ) (c : cocycles₁ (unitsRep K)) (hc : Good x c)
    (h0 : H1π (unitsRep K) c = 0) : toPrincipalIdeal (𝓞 K) K x ∈ rationalPrincipalIdeals K := by
  rw [H1π_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := LinearMap.mem_range.mp h0
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : (𝓞 K)ˣ, ∀ σ : K ≃ₐ[ℚ] K,
      (Additive.toMul (c σ) : (𝓞 K)ˣ) = σ • m₀ / m₀ :=
    ⟨Additive.toMul m, fun σ => (congrArg Additive.toMul (congrFun hm σ)).symm⟩
  have hK : ∀ σ : K ≃ₐ[ℚ] K, uK (Additive.toMul (c σ) : (𝓞 K)ˣ) * uK m₀ = σ (uK m₀) :=
    fun σ => by rw [← map_mul, hm₀ σ, div_mul_cancel, uK_smul]
  have hfix : ∀ σ : K ≃ₐ[ℚ] K, σ ((x : K) * (uK m₀)⁻¹) = (x : K) * (uK m₀)⁻¹ := fun σ => by
    rw [map_mul, map_inv₀, ← hc σ, ← hK σ, mul_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (uK_ne_zero (Additive.toMul (c σ) : (𝓞 K)ˣ)), one_mul]
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((x : K) * (uK m₀)⁻¹)).mpr hfix
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact mul_ne_zero x.ne_zero (inv_ne_zero (uK_ne_zero m₀)) hq.symm
  refine MonoidHom.mem_range.mpr ⟨Units.mk0 q hq0, ?_⟩
  rw [MonoidHom.comp_apply, toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal]
  refine FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨m₀, ?_⟩
  rw [Units.smul_def, Algebra.smul_def, Units.coe_map, Units.val_mk0]
  show uK m₀ * algebraMap ℚ K q = (x : K)
  rw [hq, mul_left_comm, mul_inv_cancel₀ (uK_ne_zero m₀), mul_one]

theorem good_surj (c : cocycles₁ (unitsRep K)) : ∃ x : Kˣ, Good x c := by
  have hc' : ∀ g h : K ≃ₐ[ℚ] K, (Additive.toMul (c (g * h)) : (𝓞 K)ˣ) =
      g • (Additive.toMul (c h) : (𝓞 K)ˣ) * (Additive.toMul (c g) : (𝓞 K)ˣ) :=
    fun g h => congrArg Additive.toMul ((mem_cocycles₁_iff (⇑c)).1 c.2 g h)
  have hf : IsMulCocycle₁ (fun σ : K ≃ₐ[ℚ] K =>
      Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) (Additive.toMul (c σ) : (𝓞 K)ˣ)) := by
    intro g h
    apply Units.ext
    show uK (Additive.toMul (c (g * h)) : (𝓞 K)ˣ) =
      g (uK (Additive.toMul (c h) : (𝓞 K)ˣ)) * uK (Additive.toMul (c g) : (𝓞 K)ˣ)
    rw [hc' g h, map_mul, uK_smul]
  obtain ⟨β, hβ⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hf
  refine ⟨β, fun σ => ?_⟩
  have h2 := congrArg Units.val (div_eq_iff_eq_mul.mp (hβ σ))
  exact h2.symm

theorem gen_exists (I : invariantPrincipalIdeals K) :
    ∃ x : Kˣ, toPrincipalIdeal (𝓞 K) K x = I :=
  MonoidHom.mem_range.mp ((mem_inv_iff _).mp I.2).1

noncomputable def gen (I : invariantPrincipalIdeals K) : Kˣ := (gen_exists I).choose

theorem gen_spec (I : invariantPrincipalIdeals K) : toPrincipalIdeal (𝓞 K) K (gen I) = I :=
  (gen_exists I).choose_spec

theorem coc_exists (I : invariantPrincipalIdeals K) : ∃ c, Good (gen I) c :=
  exists_good (gen I) (by rw [gen_spec]; exact I.2)

noncomputable def coc (I : invariantPrincipalIdeals K) : cocycles₁ (unitsRep K) :=
  (coc_exists I).choose

theorem coc_spec (I : invariantPrincipalIdeals K) : Good (gen I) (coc I) :=
  (coc_exists I).choose_spec

theorem coc_mul (I J : invariantPrincipalIdeals K) :
    H1π (unitsRep K) (coc (I * J)) = H1π (unitsRep K) (coc I) + H1π (unitsRep K) (coc J) := by
  have hxy : toPrincipalIdeal (𝓞 K) K (gen (I * J)) =
      toPrincipalIdeal (𝓞 K) K (gen I * gen J) := by
    rw [map_mul, gen_spec, gen_spec, gen_spec, Subgroup.coe_mul]
  rw [good_unique _ _ _ _ hxy (coc_spec (I * J)) (good_mul _ _ _ _ (coc_spec I) (coc_spec J))]
  exact map_add _ _ _

noncomputable def phi (K : Type) [Field K] [NumberField K] :
    invariantPrincipalIdeals K →* Multiplicative (groupCohomology (unitsRep K) 1) :=
  MonoidHom.mk' (fun I => Multiplicative.ofAdd (H1π (unitsRep K) (coc I))) (fun I J => by
    show Multiplicative.ofAdd (H1π (unitsRep K) (coc (I * J))) =
      Multiplicative.ofAdd (H1π (unitsRep K) (coc I) + H1π (unitsRep K) (coc J))
    rw [coc_mul])

theorem phi_ker (K : Type) [Field K] [NumberField K] :
    (rationalPrincipalIdeals K).subgroupOf (invariantPrincipalIdeals K) ≤ (phi K).ker := by
  intro I hI
  rw [Subgroup.mem_subgroupOf] at hI
  obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp hI
  rw [MonoidHom.mem_ker]
  show Multiplicative.ofAdd (H1π (unitsRep K) (coc I)) = Multiplicative.ofAdd 0
  rw [good_unique (gen I) (Units.map (algebraMap ℚ K : ℚ →* K) q) (coc I) 0
    ((gen_spec I).trans hq.symm) (coc_spec I) (good_rat q), map_zero]

noncomputable def e0 (K : Type) [Field K] [NumberField K] :
    Additive (invariantPrincipalIdeals K ⧸
      (rationalPrincipalIdeals K).subgroupOf (invariantPrincipalIdeals K)) →+
      groupCohomology (unitsRep K) 1 :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift _ (phi K) (phi_ker K))

theorem e0_mk (I : invariantPrincipalIdeals K) :
    e0 K (Additive.ofMul (QuotientGroup.mk I)) = H1π (unitsRep K) (coc I) := rfl

theorem e0_inj (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Function.Injective (e0 K) := by
  rw [injective_iff_map_eq_zero]
  have key : ∀ q : invariantPrincipalIdeals K ⧸
      (rationalPrincipalIdeals K).subgroupOf (invariantPrincipalIdeals K),
      e0 K (Additive.ofMul q) = 0 → Additive.ofMul q = 0 := by
    intro q
    refine QuotientGroup.induction_on q (fun I hq => ?_)
    have h0 : H1π (unitsRep K) (coc I) = 0 := (e0_mk I).symm.trans hq
    have hk := good_ker (gen I) (coc I) (coc_spec I) h0
    rw [gen_spec] at hk
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff I).mpr (Subgroup.mem_subgroupOf.mpr hk))
  intro a ha
  exact key (Additive.toMul a) ha

theorem e0_surj (K : Type) [Field K] [NumberField K] : Function.Surjective (e0 K) := by
  intro h
  refine H1_induction_on (C := fun h => ∃ a, e0 K a = h) h (fun c => ?_)
  obtain ⟨x, hx⟩ := good_surj c
  refine ⟨Additive.ofMul (QuotientGroup.mk ⟨toPrincipalIdeal (𝓞 K) K x, good_mem x c hx⟩), ?_⟩
  exact (e0_mk _).trans (good_unique _ _ _ _ (gen_spec _) (coc_spec _) hx)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro K _ _ _
  refine ⟨AddEquiv.ofBijective (Sol.e0 K) ⟨Sol.e0_inj K, Sol.e0_surj K⟩, fun x hx c hc => ?_⟩
  exact (Sol.e0_mk ⟨_, hx⟩).trans
    (Sol.good_unique _ _ _ _ (Sol.gen_spec ⟨_, hx⟩) (Sol.coc_spec ⟨_, hx⟩) hc)
