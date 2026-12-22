import OMAStatements.S_mo_358386

open NumberField IsDedekindDomain OMA.S_mo_358386
open scoped NumberField.AdeleRing

namespace Sol

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-! ### Basic unfolding lemmas -/

theorem ideleNorm_apply (x : 𝔸[K]ˣ) : ideleNorm K x = ‖adeleFst K x.1‖ *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖ := rfl

open scoped Classical in
theorem localFinIdele_self (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) v = (u : v.adicCompletion K) := by
  show dite (v = v) _ _ = _
  exact dif_pos rfl

open scoped Classical in
theorem localFinIdele_ne (v w : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ)
    (h : w ≠ v) : ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) w = 1 := by
  show dite (w = v) _ _ = _
  exact dif_neg h

open scoped Classical in
theorem localFinIdele_natCast (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ)
    (n : ℕ) (hu : (u : v.adicCompletion K) = n) (w : HeightOneSpectrum (𝓞 K)) :
    ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) w =
      if w = v then (n : w.adicCompletion K) else 1 := by
  by_cases h : w = v
  · subst h
    rw [if_pos rfl, localFinIdele_self, hu]
  · rw [if_neg h, localFinIdele_ne v w u h]

theorem ideleNorm_localIdele (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ideleNorm K (localIdele K v u) = ‖(u : v.adicCompletion K)‖ := by
  rw [ideleNorm_apply]
  have h1 : ‖adeleFst K (localIdele K v u).1‖ = 1 := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_eq_one fun w _ => ?_
    change ‖(1 : w.Completion)‖ ^ w.mult = 1
    simp
  have h2 : ∏ᶠ w : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (localIdele K v u).1 w : w.adicCompletion K)‖ = ‖(u : v.adicCompletion K)‖ := by
    rw [finprod_eq_single _ v]
    · exact congrArg norm (localFinIdele_self v u)
    · intro w hw
      have : (adeleSnd K (localIdele K v u).1 w : w.adicCompletion K) = 1 :=
        localFinIdele_ne v w u hw
      rw [this, norm_one]
  rw [h1, h2, one_mul]

/-! ### Norm of `p` at a place above `p` -/

theorem norm_natCast_prime (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)] :
    ‖((p : ℕ) : v.adicCompletion K)‖ *
      (p : ℝ) ^ (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) = 1 := by
  have hx : ((p : ℕ) : 𝓞 K) ≠ 0 := by
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    exact NeZero.natCast_ne p (𝓞 K)
  have h1 := NumberField.HeightOneSpectrum.embedding_mul_absNorm K v hx
  have he : FinitePlace.embedding v (algebraMap (𝓞 K) K ((p : ℕ) : 𝓞 K)) =
      ((p : ℕ) : v.adicCompletion K) := by
    simp only [map_natCast]
  rw [he] at h1
  have hspan : Ideal.span {((p : ℕ) : 𝓞 K)} = Ideal.map (algebraMap ℤ (𝓞 K)) (pIdeal p) := by
    rw [pIdeal, Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : Ideal.map (algebraMap ℤ (𝓞 K)) (pIdeal p) ≠ ⊥ := by
    rw [← hspan, Ne, Ideal.span_singleton_eq_bot]
    exact hx
  haveI hmax : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI hv' : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := hv
  rw [hspan, HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hne v,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (pIdeal p) v.asIdeal hne,
    map_pow, Ideal.absNorm_eq_pow_inertiaDeg' v.asIdeal hp.out,
    Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {((p : ℕ) : ℤ)}) v.asIdeal] at h1
  push_cast at h1
  rw [← pow_mul, mul_comm (v.asIdeal.inertiaDeg ℤ)] at h1
  exact h1

/-! ### Complex conjugation and the place `v` -/

theorem liesOver_conj [IsCMField K] (p : ℕ) (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)] :
    (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := by
  constructor
  rw [hv.over]
  ext z
  rw [Ideal.mem_under, Ideal.mem_under]
  change _ ↔ (conjIntEquiv K).symm (algebraMap ℤ (𝓞 K) z) ∈ v.asIdeal
  rw [eq_intCast (algebraMap ℤ (𝓞 K)) z, map_intCast]

theorem conj_eq_self [IsCMField K] (hK : Module.finrank ℚ K = 2) (p : ℕ) [hp : Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)]
    (hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) :
    conjHeightOne K v = v := by
  by_contra hne
  haveI : (pIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  haveI hv' : (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := liesOver_conj p v
  haveI : (conjHeightOne K v).asIdeal.IsPrime := (conjHeightOne K v).isPrime
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (pIdeal p) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  let a : (pIdeal p).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  let b : (pIdeal p).primesOver (𝓞 K) := ⟨(conjHeightOne K v).asIdeal, (conjHeightOne K v).isPrime, hv'⟩
  have hab : a ≠ b := fun h => hne (HeightOneSpectrum.ext (congrArg Subtype.val h).symm)
  have hle := Finset.sum_le_sum_of_subset
    (f := fun q : (pIdeal p).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (Finset.subset_univ {a, b})
  rw [Finset.sum_pair hab, hsum] at hle
  change v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ +
    (conjHeightOne K v).asIdeal.ramificationIdx ℤ * (conjHeightOne K v).asIdeal.inertiaDeg ℤ
      ≤ 2 at hle
  have hb1 : 0 < (conjHeightOne K v).asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ _
  have hb2 : 0 < (conjHeightOne K v).asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ _
  have hb := Nat.mul_pos hb1 hb2
  omega

theorem ideleConj_localIdele_natCast [IsCMField K] (v : HeightOneSpectrum (𝓞 K))
    (hc : conjHeightOne K v = v) (u : (v.adicCompletion K)ˣ) (n : ℕ)
    (hu : (u : v.adicCompletion K) = n) :
    ideleConj K (localIdele K v u) = localIdele K v u := by
  apply Units.ext
  change adeleConj K (localIdele K v u).1 = (localIdele K v u).1
  refine Prod.ext ?_ ?_
  · change infAdeleConj K 1 = 1
    exact map_one _
  · change finAdeleConj K ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) =
      ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K])
    ext1 w
    change adicConj K w (((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) (conjHeightOne K w)) =
      ((localFinIdele K v u : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) w
    rw [localFinIdele_natCast v u n hu, localFinIdele_natCast v u n hu]
    have hiff : conjHeightOne K w = v ↔ w = v :=
      ⟨fun h => (conjHeightOne K).injective (h.trans hc.symm), fun h => h ▸ hc⟩
    by_cases h : w = v
    · rw [if_pos (hiff.mpr h), if_pos h, map_natCast]
    · rw [if_neg (mt hiff.mp h), if_neg h, map_one]

/-! ### The key computation for a self-dual character -/

theorem zpow_neg_two_eq (p : ℕ) : (p : ℂ) ^ (-2 : ℤ) = ((((p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [zpow_neg, zpow_two]
  push_cast
  ring

theorem key [IsCMField K] (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)] (hc : conjHeightOne K v = v)
    (hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2)
    (χ : 𝔸[K]ˣ →* ℂˣ) (hχ : IsGloballySelfDual K χ) :
    ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
      (p : ℂ) ^ (-2 : ℤ) := by
  have hu : ((localUnitsMap p v (ratLocalUnit p) : (v.adicCompletion K)ˣ) : v.adicCompletion K)
      = (p : ℕ) := by
    change localRingHom p v ((p : ℕ) : (pSpec p).adicCompletion ℚ) = _
    exact map_natCast _ _
  have hconj := ideleConj_localIdele_natCast v hc (localUnitsMap p v (ratLocalUnit p)) p hu
  have h := hχ (localIdele K v (localUnitsMap p v (ratLocalUnit p)))
  rw [hconj, map_mul, Units.val_mul, ideleNorm_localIdele, hu] at h
  have hn := norm_natCast_prime (K := K) p v
  rw [hef] at hn
  have hnorm : ‖((p : ℕ) : v.adicCompletion K)‖ = ((p : ℝ) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left hn
  change ((χ (localIdele K v (localUnitsMap p v (ratLocalUnit p))) : ℂˣ) : ℂ) ^ 2 = _
  rw [sq, h, hnorm, zpow_neg_two_eq]

theorem not_quad [IsCMField K] (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)] (χ : 𝔸[K]ˣ →* ℂˣ)
    (h2 : ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
      (p : ℂ) ^ (-2 : ℤ)) :
    ¬ RestrictsToQuadraticChar p v (localComp K χ v) := by
  rintro ⟨η, hη1, hη2⟩
  rw [hη2] at h2
  have hsq : ((η (ratLocalUnit p) : ℂˣ) : ℂ) ^ 2 = 1 := by
    rcases hη1 (ratLocalUnit p) with h | h <;> rw [h] <;> norm_num
  rw [hsq] at h2
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h4 : (p : ℂ) ^ (2 : ℤ) * (p : ℂ) ^ (-2 : ℤ) = 1 := by
    rw [← zpow_add₀ hp0]
    norm_num
  rw [← h2, mul_one, zpow_two] at h4
  have h5 : ((p * p : ℕ) : ℂ) = 1 := by
    push_cast
    exact h4
  have h6 : p * p = 1 := by exact_mod_cast h5
  have h7 := hp.out.two_le
  nlinarith

/-! ### The idele norm: positivity, continuity, product formula, conjugation -/

theorem ideleNorm_nonneg (x : 𝔸[K]ˣ) : 0 ≤ ideleNorm K x := by
  rw [ideleNorm_apply, InfiniteAdeleRing.norm_def]
  exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (norm_nonneg _) _)
    (finprod_nonneg fun v => norm_nonneg _)

theorem ideleNorm_pos (x : 𝔸[K]ˣ) : 0 < ideleNorm K x := by
  have h : ideleNorm K x * ideleNorm K x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  refine lt_of_le_of_ne (ideleNorm_nonneg x) fun h0 => ?_
  rw [← h0, zero_mul] at h
  exact zero_ne_one h

theorem finprod_eq_one_of_integral (y : 𝔸[K]ˣ)
    (h1 : ∀ v : HeightOneSpectrum (𝓞 K), adeleSnd K y.1 v ∈ v.adicCompletionIntegers K)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), adeleSnd K (y⁻¹).1 v ∈ v.adicCompletionIntegers K) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K y.1 v : v.adicCompletion K)‖ = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  have hmul : (adeleSnd K y.1 v : v.adicCompletion K) * adeleSnd K (y⁻¹).1 v = 1 := by
    have h := congrArg (fun z : 𝔸[K] => (adeleSnd K z) v) y.mul_inv
    simp only [map_mul, map_one] at h
    exact h
  have ha : Valued.v (adeleSnd K y.1 v : v.adicCompletion K) ≤ 1 := h1 v
  have hb : Valued.v (adeleSnd K (y⁻¹).1 v : v.adicCompletion K) ≤ 1 := h2 v
  have hab : Valued.v (adeleSnd K y.1 v : v.adicCompletion K) *
      Valued.v (adeleSnd K (y⁻¹).1 v : v.adicCompletion K) = 1 := by
    rw [← map_mul, hmul, map_one]
  have hva : Valued.v (adeleSnd K y.1 v : v.adicCompletion K) = 1 := by
    refine le_antisymm ha ?_
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (adeleSnd K y.1 v : v.adicCompletion K) *
          Valued.v (adeleSnd K (y⁻¹).1 v : v.adicCompletion K) := hab.symm
      _ ≤ Valued.v (adeleSnd K y.1 v : v.adicCompletion K) * 1 := by gcongr
      _ = Valued.v (adeleSnd K y.1 v : v.adicCompletion K) := mul_one _
  rw [FinitePlace.norm_def, hva, map_one, NNReal.coe_one]

/-- The integral finite adeles. -/
def intSet (K : Type*) [Field K] [NumberField K] : Set 𝔸ᶠ[K] :=
  {f | ∀ v : HeightOneSpectrum (𝓞 K), f v ∈ v.adicCompletionIntegers K}

theorem isOpen_intSet : IsOpen (intSet K) :=
  RestrictedProduct.isOpen_forall_mem
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (fun v => Valued.isOpen_valuationSubring _)

/-- Ideles whose finite part is a unit of the integral finite adeles. -/
def unitNbhd (K : Type*) [Field K] [NumberField K] : Set 𝔸[K]ˣ :=
  {y | adeleSnd K y.1 ∈ intSet K ∧ adeleSnd K (y⁻¹).1 ∈ intSet K}

theorem mem_unitNbhd (y : 𝔸[K]ˣ) : y ∈ unitNbhd K ↔
    (∀ v : HeightOneSpectrum (𝓞 K), adeleSnd K y.1 v ∈ v.adicCompletionIntegers K) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), adeleSnd K (y⁻¹).1 v ∈ v.adicCompletionIntegers K) :=
  Iff.rfl

theorem isOpen_unitNbhd : IsOpen (unitNbhd K) := by
  have c1 : Continuous fun y : 𝔸[K]ˣ => adeleSnd K y.1 :=
    continuous_snd.comp Units.continuous_val
  have c2 : Continuous fun y : 𝔸[K]ˣ => adeleSnd K (y⁻¹).1 :=
    continuous_snd.comp Units.continuous_coe_inv
  exact (isOpen_intSet.preimage c1).inter (isOpen_intSet.preimage c2)

theorem one_mem_unitNbhd : (1 : 𝔸[K]ˣ) ∈ unitNbhd K := by
  rw [mem_unitNbhd, inv_one]
  exact ⟨fun v => one_mem (v.adicCompletionIntegers K), fun v => one_mem (v.adicCompletionIntegers K)⟩

theorem continuous_infNorm : Continuous fun z : InfiniteAdeleRing K => ‖z‖ := by
  have : (fun z : InfiniteAdeleRing K => ‖z‖) = fun z => ∏ w, ‖z w‖ ^ w.mult :=
    funext InfiniteAdeleRing.norm_def
  rw [this]
  exact continuous_finset_prod _ fun w _ => (continuous_norm.comp (continuous_apply w)).pow _

theorem continuous_adeleFst : Continuous (adeleFst K) := continuous_fst

theorem continuous_ideleNorm : Continuous (ideleNorm K) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have c1 : Continuous fun x : 𝔸[K]ˣ => x * x₀⁻¹ := continuous_id.mul continuous_const
  have c2 : Continuous fun x : 𝔸[K]ˣ => ((x * x₀⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) :=
    Units.continuous_val.comp c1
  have c3 : Continuous fun x : 𝔸[K]ˣ => adeleFst K ((x * x₀⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) :=
    continuous_adeleFst.comp c2
  have hcont : Continuous fun x : 𝔸[K]ˣ => ‖adeleFst K (x * x₀⁻¹).1‖ * ideleNorm K x₀ :=
    (continuous_infNorm.comp c3).mul continuous_const
  refine hcont.continuousAt.congr ?_
  have hmem : {x : 𝔸[K]ˣ | x * x₀⁻¹ ∈ unitNbhd K} ∈ nhds x₀ := by
    refine IsOpen.mem_nhds (isOpen_unitNbhd.preimage c1) ?_
    show x₀ * x₀⁻¹ ∈ unitNbhd K
    rw [mul_inv_cancel]
    exact one_mem_unitNbhd
  filter_upwards [hmem] with x hx
  have hx' := (mem_unitNbhd _).mp hx
  have hfac : ideleNorm K x = ideleNorm K (x * x₀⁻¹) * ideleNorm K x₀ := by
    rw [← map_mul, inv_mul_cancel_right]
  rw [hfac, ideleNorm_apply (x * x₀⁻¹), finprod_eq_one_of_integral _ hx'.1 hx'.2, mul_one]

theorem ideleNorm_principal (a : Kˣ) : ideleNorm K (principalIdele K a) = 1 := by
  rw [ideleNorm_apply]
  have h1 : adeleFst K (principalIdele K a).1 = algebraMap K (InfiniteAdeleRing K) (a : K) := rfl
  have h2 : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (principalIdele K a).1 v : v.adicCompletion K)‖ =
        ‖FinitePlace.embedding v (a : K)‖ := fun v => rfl
  have h3 : ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖FinitePlace.embedding v (a : K)‖ =
      ∏ᶠ w : FinitePlace K, w (a : K) :=
    finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun w : FinitePlace K => w (a : K))
  rw [h1, InfiniteAdeleRing.coe_norm_eq_abs_norm, finprod_congr h2, h3,
    FinitePlace.prod_eq_inv_abs_norm a.ne_zero]
  have hN : Algebra.norm ℚ (a : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  simp [hN]

theorem norm_withAbsConj [IsCMField K] (w : InfinitePlace K) (x : WithAbs w.1) :
    ‖WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom x‖ = ‖x‖ := by
  simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, conjRingEquiv, RingEquiv.coe_mk]
  exact IsCMField.infinitePlace_complexConj K w x.ofAbs

theorem norm_infPlaceConj [IsCMField K] (w : InfinitePlace K) (z : w.Completion) :
    ‖infPlaceConj K w z‖ = ‖z‖ := by
  have hc : Continuous (WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom) :=
    (AddMonoidHomClass.isometry_of_norm _ (norm_withAbsConj w)).continuous
  have key : ∀ t : w.1.Completion,
      ‖UniformSpace.Completion.map (WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom) t‖ = ‖t‖ := by
    intro t
    refine UniformSpace.Completion.induction_on t ?_ ?_
    · exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map)
        continuous_norm
    · intro a
      rw [UniformSpace.Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous hc),
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, norm_withAbsConj]
  have e1 : infPlaceConj K w z = InfinitePlace.Completion.ofCompletion
      (UniformSpace.Completion.map (WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom)
        z.toCompletion) := rfl
  rw [e1, InfinitePlace.Completion.norm_ofCompletion, key,
    InfinitePlace.Completion.norm_toCompletion]

theorem norm_infAdeleConj [IsCMField K] (y : InfiniteAdeleRing K) :
    ‖infAdeleConj K y‖ = ‖y‖ := by
  rw [InfiniteAdeleRing.norm_def, InfiniteAdeleRing.norm_def]
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  exact norm_infPlaceConj w (y w)

theorem valuation_conj [IsCMField K] (v : HeightOneSpectrum (𝓞 K)) : ∀ x : K,
    (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
  intro x
  have hint : ∀ r : 𝓞 K,
      (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · have hσr : conjIntEquiv K r ≠ 0 := by simp [hr]
      rw [(conjHeightOne K v).intValuation_eq_exp_neg_multiplicity hr,
        v.intValuation_eq_exp_neg_multiplicity hσr]
      have hdvd : ∀ n : ℕ,
          (conjHeightOne K v).asIdeal ^ n ∣ Ideal.span {r} ↔
            v.asIdeal ^ n ∣ Ideal.span {conjIntEquiv K r} := by
        intro n
        rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
          Ideal.span_singleton_le_iff_mem]
        have hmap : Ideal.map (conjIntEquiv K).toRingHom ((conjHeightOne K v).asIdeal ^ n) =
            v.asIdeal ^ n := by
          rw [Ideal.map_pow]
          congr 1
          change Ideal.map (conjIntEquiv K).toRingHom
            (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom) = v.asIdeal
          have hsymm : (conjIntEquiv K).symm = conjIntEquiv K := by
            ext z
            dsimp only [conjIntEquiv]
            rw [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
              NumberField.RingOfIntegers.mapRingEquiv_apply]
            change (IsCMField.complexConj K).symm (z : K) = IsCMField.complexConj K (z : K)
            rw [AlgEquiv.symm_apply_eq]
            exact (IsCMField.complexConj_apply_apply K (z : K)).symm
          rw [hsymm]
          exact Ideal.map_comap_eq_self_of_equiv (conjIntEquiv K) v.asIdeal
        constructor
        · intro h
          rw [← hmap]
          exact Ideal.mem_map_of_mem _ h
        · intro h
          rw [← hmap] at h
          rcases (Ideal.mem_map_iff_of_surjective _ (conjIntEquiv K).surjective).mp h with
            ⟨y, hy, hyr⟩
          have : y = r := (conjIntEquiv K).injective hyr
          exact this ▸ hy
      have hfm₁ : FiniteMultiplicity (conjHeightOne K v).asIdeal (Ideal.span {r}) :=
        FiniteMultiplicity.of_prime_left (conjHeightOne K v).prime
          (Submodule.span_singleton_eq_bot.mp.mt hr)
      have hfm₂ : FiniteMultiplicity v.asIdeal (Ideal.span {conjIntEquiv K r}) :=
        FiniteMultiplicity.of_prime_left v.prime (Submodule.span_singleton_eq_bot.mp.mt hσr)
      rw [WithZero.exp_inj, neg_inj, Int.natCast_inj]
      exact le_antisymm
        (hfm₂.le_multiplicity_of_pow_dvd <| (hdvd _).mp (pow_multiplicity_dvd _ _))
        (hfm₁.le_multiplicity_of_pow_dvd <| (hdvd _).mpr (pow_multiplicity_dvd _ _))
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨a, b, hb, rfl⟩
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]
  change v.intValuation (conjIntEquiv K a) / v.intValuation (conjIntEquiv K b) =
    v.valuation K (algebraMap (𝓞 K) K (conjIntEquiv K a) / algebraMap (𝓞 K) K (conjIntEquiv K b))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]

theorem absNorm_conj [IsCMField K] (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (conjHeightOne K v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (conjIntEquiv K).symm
    (Ideal.map_comap_of_surjective ((conjIntEquiv K).symm : 𝓞 K →+* 𝓞 K)
      (conjIntEquiv K).symm.surjective v.asIdeal).symm).toEquiv

theorem adicConj_embedding [IsCMField K] (v : HeightOneSpectrum (𝓞 K)) (a : K) :
    adicConj K v (FinitePlace.embedding (conjHeightOne K v) a) =
      FinitePlace.embedding v (conjRingEquiv K a) := by
  obtain ⟨H, hH⟩ : ∃ H : Continuous (withValConj K v), adicConj K v =
      (HeightOneSpectrum.adicCompletion.equiv K v).symm.toRingHom.comp
        ((UniformSpace.Completion.mapRingHom (withValConj K v) H).comp
          (HeightOneSpectrum.adicCompletion.equiv K (conjHeightOne K v)).toRingHom) :=
    ⟨_, rfl⟩
  rw [hH]
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.mapRingHom (withValConj K v) H
      ((WithVal.toVal _ a : WithVal ((conjHeightOne K v).valuation K)) :
        ((conjHeightOne K v).valuation K).Completion) =
    ((WithVal.toVal _ (conjRingEquiv K a) : WithVal (v.valuation K)) :
      (v.valuation K).Completion)
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

theorem toNNReal_congr {e e' : NNReal} (he : e ≠ 0) (he' : e' ≠ 0) (h : e = e')
    (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal he x = WithZeroMulInt.toNNReal he' x := by
  subst h
  rfl

theorem norm_adicConj [IsCMField K] (v : HeightOneSpectrum (𝓞 K))
    (z : (conjHeightOne K v).adicCompletion K) : ‖adicConj K v z‖ = ‖z‖ := by
  have hcont : Continuous (adicConj K v) :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp <|
      UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion K (conjHeightOne K v))
  refine (HeightOneSpectrum.denseRange_algebraMap (K := K) (v := conjHeightOne K v)).induction_on
    z (isClosed_eq (continuous_norm.comp hcont) continuous_norm) fun a => ?_
  show ‖adicConj K v (FinitePlace.embedding (conjHeightOne K v) a)‖ =
    ‖FinitePlace.embedding (conjHeightOne K v) a‖
  rw [adicConj_embedding, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    valuation_conj]
  congr 1
  exact toNNReal_congr _ _ (congrArg (fun n : ℕ => (n : NNReal)) (absNorm_conj v).symm) _

theorem finprod_finAdeleConj [IsCMField K] (y : 𝔸ᶠ[K]) :
    ∏ᶠ w : HeightOneSpectrum (𝓞 K), ‖(finAdeleConj K y w : w.adicCompletion K)‖ =
      ∏ᶠ w : HeightOneSpectrum (𝓞 K), ‖(y w : w.adicCompletion K)‖ := by
  have h : ∀ w : HeightOneSpectrum (𝓞 K), ‖(finAdeleConj K y w : w.adicCompletion K)‖ =
      ‖(y (conjHeightOne K w) : (conjHeightOne K w).adicCompletion K)‖ :=
    fun w => norm_adicConj w _
  rw [finprod_congr h]
  exact finprod_comp_equiv (conjHeightOne K) (f := fun w => ‖(y w : w.adicCompletion K)‖)

theorem ideleNorm_ideleConj [IsCMField K] (x : 𝔸[K]ˣ) :
    ideleNorm K (ideleConj K x) = ideleNorm K x := by
  rw [ideleNorm_apply, ideleNorm_apply]
  have h1 : adeleFst K (ideleConj K x).1 = infAdeleConj K (adeleFst K x.1) := rfl
  have h2 : adeleSnd K (ideleConj K x).1 = finAdeleConj K (adeleSnd K x.1) := rfl
  rw [h1, h2, norm_infAdeleConj, finprod_finAdeleConj]

/-! ### The character `x ↦ |x|^(1/2)` -/

/-- The square root of the idele norm, as a character. -/
def sqrtChar (K : Type*) [Field K] [NumberField K] : 𝔸[K]ˣ →* ℂˣ where
  toFun x := Units.mk0 ((Real.sqrt (ideleNorm K x) : ℝ) : ℂ) (by
    have := Real.sqrt_pos.mpr (ideleNorm_pos x)
    exact_mod_cast this.ne')
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, map_mul, Real.sqrt_mul (ideleNorm_nonneg x),
      Complex.ofReal_mul]

theorem sqrtChar_val (x : 𝔸[K]ˣ) :
    ((sqrtChar K x : ℂˣ) : ℂ) = ((Real.sqrt (ideleNorm K x) : ℝ) : ℂ) := rfl

theorem sqrtChar_continuous : Continuous (sqrtChar K) := by
  have hc : Continuous fun x : 𝔸[K]ˣ => ((Real.sqrt (ideleNorm K x) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_ideleNorm)
  rw [Units.continuous_iff]
  refine ⟨hc, ?_⟩
  have : (fun x : 𝔸[K]ˣ => (((sqrtChar K x)⁻¹ : ℂˣ) : ℂ)) =
      fun x => (((Real.sqrt (ideleNorm K x) : ℝ) : ℂ))⁻¹ := by
    funext x
    rw [Units.val_inv_eq_inv_val, sqrtChar_val]
  rw [this]
  exact hc.inv₀ fun x => by
    have := Real.sqrt_pos.mpr (ideleNorm_pos x)
    exact_mod_cast this.ne'

theorem sqrtChar_principal (a : Kˣ) : sqrtChar K (principalIdele K a) = 1 := by
  apply Units.ext
  rw [sqrtChar_val, ideleNorm_principal, Real.sqrt_one, Complex.ofReal_one, Units.val_one]

theorem sqrtChar_selfDual [IsCMField K] : IsGloballySelfDual K (sqrtChar K) := by
  intro x
  rw [sqrtChar_val, map_mul, ideleNorm_ideleConj, Real.sqrt_mul_self (ideleNorm_nonneg x)]

/-! ### The two parts of the statement -/

theorem part1 :
    (letI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
       @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
     letI : IsCMField (CyclotomicField 4 ℚ) :=
       IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) ⟨4, Set.mem_singleton 4, by norm_num⟩
     ∃ (v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ))) (_ : v.asIdeal.LiesOver (pIdeal 2))
       (χ : 𝔸[CyclotomicField 4 ℚ]ˣ →* ℂˣ),
       Continuous χ ∧
       (∀ a : (CyclotomicField 4 ℚ)ˣ, χ (principalIdele (CyclotomicField 4 ℚ) a) = 1) ∧
       IsGloballySelfDual (CyclotomicField 4 ℚ) χ ∧
       ((localComp (CyclotomicField 4 ℚ) χ v (localUnitsMap 2 v (ratLocalUnit 2)) : ℂˣ) : ℂ) =
         (1 / 2 : ℂ) ∧
       ¬ RestrictsToQuadraticChar 2 v (localComp (CyclotomicField 4 ℚ) χ v)) := by
  letI i1 : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
  letI i2 : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) ⟨4, Set.mem_singleton 4, by norm_num⟩
  haveI hK4 : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) := i1
  have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (1 + 1)) ℚ (CyclotomicField 4 ℚ)
  let v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) :=
    ⟨Ideal.span {hζ.toInteger - 1}, IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 1 hζ,
      IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 2 1 hζ⟩
  haveI hv : v.asIdeal.LiesOver (pIdeal 2) :=
    IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one 2 1 hζ
  have hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 := by
    show (Ideal.span {hζ.toInteger - 1}).ramificationIdx ℤ *
      (Ideal.span {hζ.toInteger - 1}).inertiaDeg ℤ = 2
    rw [IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one 2 1 hζ,
      IsCyclotomicExtension.Rat.inertiaDeg_span_zeta_sub_one 2 1 hζ]
    norm_num
  have hc : conjHeightOne (CyclotomicField 4 ℚ) v = v := by
    haveI hv' := liesOver_conj (K := CyclotomicField 4 ℚ) 2 v
    haveI hv'' : (conjHeightOne (CyclotomicField 4 ℚ) v).asIdeal.LiesOver
        (Ideal.span {((2 : ℕ) : ℤ)}) := hv'
    haveI : (conjHeightOne (CyclotomicField 4 ℚ) v).asIdeal.IsPrime :=
      (conjHeightOne (CyclotomicField 4 ℚ) v).isPrime
    exact HeightOneSpectrum.ext (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver 2 1
      (CyclotomicField 4 ℚ) hζ (conjHeightOne (CyclotomicField 4 ℚ) v).asIdeal)
  have h2 := key 2 v hc hef (sqrtChar (CyclotomicField 4 ℚ)) sqrtChar_selfDual
  refine ⟨v, hv, sqrtChar _, sqrtChar_continuous, fun a => sqrtChar_principal a,
    sqrtChar_selfDual, ?_, not_quad 2 v _ h2⟩
  have hval : ((localComp (CyclotomicField 4 ℚ) (sqrtChar (CyclotomicField 4 ℚ)) v
      (localUnitsMap 2 v (ratLocalUnit 2)) : ℂˣ) : ℂ) =
      ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
        (localIdele (CyclotomicField 4 ℚ) v (localUnitsMap 2 v (ratLocalUnit 2)))) : ℝ) : ℂ) :=
    rfl
  rw [hval] at h2 ⊢
  have hr : 0 ≤ Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
      (localIdele (CyclotomicField 4 ℚ) v (localUnitsMap 2 v (ratLocalUnit 2)))) :=
    Real.sqrt_nonneg _
  generalize Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
      (localIdele (CyclotomicField 4 ℚ) v (localUnitsMap 2 v (ratLocalUnit 2)))) = r at h2 hr ⊢
  rw [zpow_neg_two_eq] at h2
  have h3 : r ^ 2 = ((2 : ℝ) ^ 2)⁻¹ := by exact_mod_cast h2
  have h4 : r = 1 / 2 := by
    have h5 : (r - 1 / 2) * (r + 1 / 2) = 0 := by
      rw [show (r - 1 / 2) * (r + 1 / 2) = r ^ 2 - 1 / 4 by ring, h3]
      norm_num
    rcases mul_eq_zero.mp h5 with h | h
    · linarith
    · linarith
  rw [h4]
  push_cast
  ring

theorem part2 : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      Module.finrank ℚ K = 2 →
      ∀ (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)],
        v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 →
        ∀ (χ : 𝔸[K]ˣ →* ℂˣ), IsGloballySelfDual K χ →
          ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
            (p : ℂ) ^ (-2 : ℤ) ∧
          ¬ RestrictsToQuadraticChar p v (localComp K χ v) := by
  intro K _ _ _ hK p _ v _ hef χ hχ
  have h2 := key p v (conj_eq_self hK p v hef) hef χ hχ
  exact ⟨h2, not_quad p v χ h2⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_358386.main :=
  ⟨Sol.part1, Sol.part2⟩
