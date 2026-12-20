import OMAStatements.S_mo_350789
import Mathlib.Analysis.Complex.CauchyIntegral

theorem OMA.solution : type_of% @OMA.S_mo_350789.main := by
  intro Γ _ k hk F _ _ f R hR r
  have key : ∀ n : ℕ, OMA.S_mo_350789.moment f (k / 2) R n =
      (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) •
        iteratedDeriv n (ModularForm.Λ hk f) (k / 2) := by
    intro n
    unfold OMA.S_mo_350789.moment
    rw [← CuspForm.Λ_eq_mellin hk f]
    exact ((CuspForm.differentiable_Λ hk f).differentiableOn).circleIntegral_one_div_sub_center_pow_smul
      hR n
  have hne : ∀ n : ℕ, (2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) ≠ 0 := by
    intro n
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
    have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    exact div_ne_zero h1 h2
  constructor
  · intro h n hn
    rw [key, h n hn, smul_zero]
  · intro h n hn
    have h' := h n hn
    rw [key, smul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left (hne n)
