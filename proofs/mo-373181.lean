import OMAStatements.S_mo_373181

namespace Sol

open NumberField

theorem cyc_inst (m : ℕ) [NeZero m] (inst : Algebra ℚ (CyclotomicField m ℚ)) :
    @IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) _ _ inst := by
  rw [Subsingleton.elim inst (CyclotomicField.algebra m ℚ)]
  first
    | exact CyclotomicField.isCyclotomicExtension m ℚ
    | exact inferInstance

theorem frob_zeta (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ)]
    (p : ℕ) (hpm : ¬ p ∣ m)
    (Q : Ideal (𝓞 (CyclotomicField m ℚ)))
    (hQp : Q.under ℤ = Ideal.span {(p : ℤ)})
    (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) (hσ : IsArithFrobAt ℤ σ Q) :
    σ (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) =
      (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) ^ p := by
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hmQ : ((m : ℕ) : 𝓞 (CyclotomicField m ℚ)) ∉ Q := by
    intro h
    have hmem : ((m : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact h
    rw [hQp, Ideal.mem_span_singleton] at hmem
    exact hpm (Int.natCast_dvd_natCast.mp hmem)
  have h1 := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ
    hζ.toInteger_isPrimitiveRoot.pow_eq_one hmQ
  rw [hQp, Int.card_ideal_quot] at h1
  have h2 := congrArg (algebraMap (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ)) h1
  rw [map_pow] at h2
  first
    | exact h2
    | simpa using h2

theorem algEquiv_eq_of_zeta (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ)]
    (σ τ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
    (h : σ (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) =
      τ (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ))) : σ = τ := by
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top htop
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  first
    | exact h
    | simpa using h

theorem main_proof : ∀ (m : ℕ), 0 < m → ∀ (p q : ℕ), p.Prime → q.Prime → ¬ p ∣ m → ¬ q ∣ m →
    ∀ (Q Q' : Ideal (𝓞 (CyclotomicField m ℚ))), Q.IsPrime → Q'.IsPrime →
    Q.under ℤ = Ideal.span {(p : ℤ)} → Q'.under ℤ = Ideal.span {(q : ℤ)} →
    ∀ (σ τ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ),
    IsArithFrobAt ℤ σ Q → IsArithFrobAt ℤ τ Q' →
    (σ = τ ↔ p ≡ q [MOD m]) := by
  intro m hm p q _ _ hpm hqm Q Q' _ _ hQp hQq σ τ hσ hτ
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := cyc_inst m _
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hσζ := frob_zeta m p hpm Q hQp σ hσ
  have hτζ := frob_zeta m q hqm Q' hQq τ hτ
  have hfin := hζ.isOfFinOrder (NeZero.ne m)
  have hord : orderOf (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) = m :=
    hζ.eq_orderOf.symm
  constructor
  · intro h
    have hpow : (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) ^ p =
        (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) ^ q := by
      rw [← hσζ, ← hτζ, h]
    rw [hfin.pow_eq_pow_iff_modEq, hord] at hpow
    exact hpow
  · intro h
    apply algEquiv_eq_of_zeta m σ τ
    rw [hσζ, hτζ, hfin.pow_eq_pow_iff_modEq, hord]
    exact h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  exact Sol.main_proof
