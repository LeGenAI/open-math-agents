import OMAStatements.S_mo_389735

namespace PatchingProof

open OMA.S_mo_389735

private theorem finite_of_same_generators {S R X : Type*} [CommRing S] [CommRing R]
    [AddCommGroup X] [Module S X] [Module R X] [Module.Finite S X]
    (h : ∀ s : S, ∃ r : R, ∀ x : X, s • x = r • x) : Module.Finite R X := by
  obtain ⟨t, ht, hspan⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := S) (M := X))
  refine ⟨Submodule.fg_def.mpr ⟨t, ht, top_unique ?_⟩⟩
  intro x _
  have hx : x ∈ Submodule.span S t := by
    rw [hspan]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span R t)
    (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _) ?_ ?_ hx
  · intro y z _ _ hy hz
    exact Submodule.add_mem _ hy hz
  · intro s y _ hy
    obtain ⟨r, hr⟩ := h s
    rw [hr y]
    exact Submodule.smul_mem _ r hy

private theorem variable_lift_mem_maximalIdeal {σ O R X : Type*} [CommRing O]
    [IsLocalRing O] [CommRing R] [IsLocalRing R] [AddCommGroup X] [Nontrivial X]
    [Module R X] [Module (MvPowerSeries σ O) X] [Module.Finite (MvPowerSeries σ O) X]
    (i : σ) (r : R) (h : ∀ x : X, (MvPowerSeries.X i : MvPowerSeries σ O) • x = r • x) :
    r ∈ IsLocalRing.maximalIdeal R := by
  classical
  let S := MvPowerSeries σ O
  let I := IsLocalRing.maximalIdeal S
  have hi : (MvPowerSeries.X i : S) ∈ I := by
    apply (IsLocalRing.mem_maximalIdeal _).2
    change ¬ IsUnit (MvPowerSeries.X i : S)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  by_contra hr
  obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hr
  have hle : (⊤ : Submodule S X) ≤ I • ⊤ := by
    intro x _
    have hx : (MvPowerSeries.X i : S) • ((↑u⁻¹ : R) • x) ∈ I • (⊤ : Submodule S X) :=
      Submodule.smul_mem_smul hi Submodule.mem_top
    rw [h ((↑u⁻¹ : R) • x), ← hu, ← mul_smul, Units.mul_inv, one_smul] at hx
    exact hx
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I ⊤
    Module.Finite.fg_top hle (IsLocalRing.maximalIdeal_le_jacobson _))

private theorem polynomial_algebraMap {σ O : Type*} [CommRing O] (p : MvPolynomial σ O) :
    algebraMap (MvPolynomial σ O) (MvPowerSeries σ O) p = (p : MvPowerSeries σ O) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id] <;> rfl

private theorem polynomial_action {σ O R X : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [AddCommGroup X] [Module O X] [Module R X] [IsScalarTower O R X]
    [Module (MvPowerSeries σ O) X] [IsScalarTower O (MvPowerSeries σ O) X]
    (r : σ → R) (h : ∀ (i : σ) (x : X), (MvPowerSeries.X i : MvPowerSeries σ O) • x = r i • x)
    (p : MvPolynomial σ O) (x : X) :
    (p : MvPowerSeries σ O) • x = (MvPolynomial.aeval r) p • x := by
  have hp : ∀ p : MvPolynomial σ O, ∀ x : X,
      (p : MvPowerSeries σ O) • x = (MvPolynomial.aeval r) p • x := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro x
      rw [MvPolynomial.coe_C, MvPolynomial.aeval_C, MvPowerSeries.c_eq_algebraMap,
        IsScalarTower.algebraMap_smul (MvPowerSeries σ O), IsScalarTower.algebraMap_smul R]
    | add p q hp hq =>
      intro x
      simp only [MvPolynomial.coe_add, map_add, add_smul, hp x, hq x]
    | mul_X p i hp =>
      intro x
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, MvPolynomial.aeval_X,
        mul_smul, h i x, hp]
  exact hp p x

private theorem polynomial_evaluation_mem_pow {σ O R : Type*} [CommRing O] [CommRing R]
    [Algebra O R] (I : Ideal R) (r : σ → R) (hr : ∀ i, r i ∈ I) (n : ℕ)
    {p : MvPolynomial σ O} (hp : p ∈ MvPolynomial.idealOfVars σ O ^ n) :
    (MvPolynomial.aeval r) p ∈ I ^ n := by
  let ev : MvPolynomial σ O →ₐ[O] R := MvPolynomial.aeval r
  have hm : (MvPolynomial.idealOfVars σ O).map ev ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ev (MvPolynomial.X i) ∈ I
    simpa only [ev, MvPolynomial.aeval_X] using hr i
  have hpow : ((MvPolynomial.idealOfVars σ O) ^ n).map ev ≤ I ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hm n
  exact hpow (Ideal.mem_map_of_mem ev hp)

private theorem exists_series_evaluation {σ O R : Type*} [Finite σ] [CommRing O] [CommRing R]
    [Algebra O R] (I : Ideal R) [IsAdicComplete I R] (r : σ → R) (hr : ∀ i, r i ∈ I) :
    ∃ ι : MvPowerSeries σ O →ₐ[O] R, ∀ (n : ℕ) (s : MvPowerSeries σ O),
      Ideal.Quotient.mk (I ^ n) (ι s) =
        Ideal.Quotient.mk (I ^ n) ((MvPolynomial.aeval r) (s.truncTotal n)) := by
  letI : IsScalarTower O (MvPolynomial σ O) (MvPowerSeries σ O) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [polynomial_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.coe_C,
        MvPowerSeries.c_eq_algebraMap]
  let q (n : ℕ) : MvPowerSeries σ O →ₐ[O] R ⧸ I ^ n :=
    (Ideal.Quotient.liftₐ (MvPolynomial.idealOfVars σ O ^ n)
      ((Ideal.Quotient.mkₐ O (I ^ n)).comp (MvPolynomial.aeval r))
      (fun p hp ↦ (Ideal.Quotient.eq_zero_iff_mem (I := I ^ n)).2
        (polynomial_evaluation_mem_pow I r hr n hp))).comp
      ((MvPowerSeries.truncTotalAlgHom σ O n).restrictScalars O)
  have hq (n : ℕ) (s : MvPowerSeries σ O) :
      q n s = Ideal.Quotient.mk (I ^ n) ((MvPolynomial.aeval r) (s.truncTotal n)) := rfl
  have hcompatible : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right (I := I) hmn)).comp (q n) = q m := by
    intro m n hmn
    apply AlgHom.ext
    intro s
    rw [AlgHom.comp_apply, hq n s, hq m s]
    change Ideal.Quotient.mk (I ^ m) ((MvPolynomial.aeval r) (s.truncTotal n)) =
      Ideal.Quotient.mk (I ^ m) ((MvPolynomial.aeval r) (s.truncTotal m))
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I ^ m) _ _).2
    rw [← map_sub]
    exact polynomial_evaluation_mem_pow I r hr m
      (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hmn le_rfl s)
  refine ⟨IsAdicComplete.liftAlgHom I q hcompatible, fun n s ↦ ?_⟩
  exact (IsAdicComplete.mk_liftAlgHom I q hcompatible n s).trans (hq n s)

private theorem truncation_remainder {σ O : Type*} [Finite σ] [CommRing O]
    (n : ℕ) (s : MvPowerSeries σ O) :
    s - (s.truncTotal n : MvPowerSeries σ O) ∈
      (MvPolynomial.idealOfVars σ O ^ n • ⊤ : Submodule (MvPolynomial σ O) (MvPowerSeries σ O)) := by
  let P := MvPolynomial σ O
  let S := MvPowerSeries σ O
  let J := MvPolynomial.idealOfVars σ O
  let e := MvPowerSeries.toAdicCompletionAlgEquiv σ O
  let t : S := s - (s.truncTotal n : S)
  change t ∈ (J ^ n • ⊤ : Submodule P S)
  have hprojection : AdicCompletion.eval J P n (e s) =
      AdicCompletion.eval J P n (e (s.truncTotal n : S)) := by
    change (MvPowerSeries.toAdicCompletion σ O s).val n =
      (MvPowerSeries.toAdicCompletion σ O (s.truncTotal n : S)).val n
    rw [MvPowerSeries.toAdicCompletion_coe (s.truncTotal n)] <;>
      exact MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal
  have he : e t ∈ (J ^ n • ⊤ : Submodule P (AdicCompletion J P)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ O),
      LinearMap.mem_ker]
    change AdicCompletion.eval J P n (e (s - (s.truncTotal n : S))) = 0
    simpa only [map_sub, sub_eq_zero] using hprojection
  have hb : e.symm (e t) ∈ (J ^ n • ⊤ : Submodule P S) := by
    refine Submodule.smul_induction_on
      (p := fun z ↦ e.symm z ∈ (J ^ n • ⊤ : Submodule P S)) he ?_ ?_
    · intro p hp z _
      rw [map_smul]
      exact Submodule.smul_mem_smul hp Submodule.mem_top
    · intro z w hz hw
      rw [map_add]
      exact Submodule.add_mem _ hz hw
  simpa only [AlgEquiv.symm_apply_apply] using hb

private theorem series_action {σ O R X : Type*} [Finite σ] [CommRing O] [CommRing R]
    [Algebra O R] [AddCommGroup X] [Module O X] [Module R X] [IsScalarTower O R X]
    [Module (MvPowerSeries σ O) X] [IsScalarTower O (MvPowerSeries σ O) X]
    (I : Ideal R) [IsHausdorff I X] (r : σ → R) (hr : ∀ i, r i ∈ I)
    (h : ∀ (i : σ) (x : X), (MvPowerSeries.X i : MvPowerSeries σ O) • x = r i • x)
    (ι : MvPowerSeries σ O →ₐ[O] R)
    (hι : ∀ (n : ℕ) (s : MvPowerSeries σ O), Ideal.Quotient.mk (I ^ n) (ι s) =
      Ideal.Quotient.mk (I ^ n) ((MvPolynomial.aeval r) (s.truncTotal n)))
    (s : MvPowerSeries σ O) (x : X) : s • x = ι s • x := by
  apply sub_eq_zero.mp
  have hsep := (inferInstance : IsHausdorff I X).iInf_pow_smul
  have hm : s • x - ι s • x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R X) := by
    apply (Submodule.mem_iInf _).2
    intro n
    let N : Submodule R X := I ^ n • ⊤
    have hs : (s - (s.truncTotal n : MvPowerSeries σ O)) • x ∈ N := by
      refine Submodule.smul_induction_on
        (p := fun t : MvPowerSeries σ O ↦ t • x ∈ N) (truncation_remainder n s) ?_ ?_
      · intro p hp t _
        rw [Algebra.smul_def p t, polynomial_algebraMap, mul_smul, polynomial_action r h]
        exact Submodule.smul_mem_smul (polynomial_evaluation_mem_pow I r hr n hp) Submodule.mem_top
      · intro t u ht hu
        rw [add_smul]
        exact N.add_mem ht hu
    have ht : (ι s - (MvPolynomial.aeval r) (s.truncTotal n)) • x ∈ N :=
      Submodule.smul_mem_smul ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I ^ n) _ _).1 (hι n s))
        Submodule.mem_top
    simpa only [sub_smul, polynomial_action r h, sub_sub_sub_cancel_right] using N.sub_mem hs ht
  rw [hsep] at hm
  exact (Submodule.mem_bot R).mp hm

theorem main_proof : ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (R : Type) [CommRing R] [Algebra O R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsLocalHom (algebraMap O R)]
    (g : ℕ) (X : Type) [AddCommGroup X] [Module O X] [Module R X] [IsScalarTower O R X]
    [Module (MvPowerSeries (Fin g) O) X] [IsScalarTower O (MvPowerSeries (Fin g) O) X],
    Module.Finite (MvPowerSeries (Fin g) O) X →
    (∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x) →
    Module.Finite R X ∧
      ∃ ι : MvPowerSeries (Fin g) O →ₐ[O] R, ∀ (s : MvPowerSeries (Fin g) O) (x : X),
        s • x = ι s • x := by
  classical
  intro O _ _ _ _ R _ _ _ _ _ _ g X _ _ _ _ _ _ hfinite h
  letI : Module.Finite (MvPowerSeries (Fin g) O) X := hfinite
  letI : Module.Finite R X := finite_of_same_generators h
  refine ⟨inferInstance, ?_⟩
  obtain ⟨r, hr, hact⟩ : ∃ r : Fin g → R, (∀ i, r i ∈ IsLocalRing.maximalIdeal R) ∧
      (∀ (i : Fin g) (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x) := by
    rcases subsingleton_or_nontrivial X with hX | hX
    · exact ⟨fun _ ↦ 0, fun _ ↦ (IsLocalRing.maximalIdeal R).zero_mem,
        fun _ _ ↦ @Subsingleton.elim X hX _ _⟩
    · letI : Nontrivial X := hX
      choose r hr using (fun i : Fin g ↦ h (MvPowerSeries.X i))
      exact ⟨r, fun i ↦ variable_lift_mem_maximalIdeal i (r i) (hr i), hr⟩
  obtain ⟨ι, hι⟩ := exists_series_evaluation (O := O) (IsLocalRing.maximalIdeal R) r hr
  exact ⟨ι, series_action (O := O) (X := X) (IsLocalRing.maximalIdeal R) r hr hact ι hι⟩

end PatchingProof

theorem OMA.solution : type_of% @OMA.S_mo_389735.main := PatchingProof.main_proof
