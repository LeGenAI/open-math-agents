import OMAStatements.S_mo_478904

namespace Sol

open MatrixGroups

/-- An element of `SL(2, ℤ)` fixing the point `(1 + i) / 2`, with automorphy factor `i`. -/
def Mfix : SL(2, ℤ) :=
  ⟨!![1, -1; 2, -1], by
    first
      | norm_num [Matrix.det_fin_two_of]
      | simp [Matrix.det_fin_two]
      | decide⟩

lemma Mfix_00 : Mfix 0 0 = 1 := by
  first
    | rfl
    | simp [Mfix]

lemma Mfix_01 : Mfix 0 1 = -1 := by
  first
    | rfl
    | simp [Mfix]

lemma Mfix_10 : Mfix 1 0 = 2 := by
  first
    | rfl
    | simp [Mfix]

lemma Mfix_11 : Mfix 1 1 = -1 := by
  first
    | rfl
    | simp [Mfix]

lemma tau_coe : ((OMA.S_mo_478904.tau : UpperHalfPlane) : ℂ) = (1 + Complex.I) / 2 := rfl

lemma Mfix_smul_tau : Mfix • OMA.S_mo_478904.tau = OMA.S_mo_478904.tau := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, Mfix_00, Mfix_01, Mfix_10, Mfix_11, tau_coe]
  have e1 : ((algebraMap ℤ ℝ 1 : ℝ) : ℂ) = 1 := by simp
  have e2 : ((algebraMap ℤ ℝ (-1) : ℝ) : ℂ) = -1 := by simp
  have e3 : ((algebraMap ℤ ℝ 2 : ℝ) : ℂ) = 2 := by simp
  rw [e1, e2, e3]
  have hden : (2 : ℂ) * ((1 + Complex.I) / 2) + -1 = Complex.I := by ring
  have hne : (2 : ℂ) * ((1 + Complex.I) / 2) + -1 ≠ 0 := by
    rw [hden]; exact Complex.I_ne_zero
  rw [div_eq_iff hne]
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

lemma denom_Mfix :
    UpperHalfPlane.denom (Mfix : GL (Fin 2) ℝ) (OMA.S_mo_478904.tau : ℂ) = Complex.I := by
  first
    | (rw [ModularGroup.denom_apply, Mfix_10, Mfix_11, tau_coe]; push_cast; ring)
    | (simp [UpperHalfPlane.denom, Mfix_10, Mfix_11, tau_coe]; ring)
    | (simp [UpperHalfPlane.denom, Mfix, tau_coe]; ring)

lemma E6_tau : ModularForm.E₆ OMA.S_mo_478904.tau = 0 := by
  have hM : (Mfix : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨Mfix, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ hM OMA.S_mo_478904.tau
  have hfix : (Mfix : GL (Fin 2) ℝ) • OMA.S_mo_478904.tau = OMA.S_mo_478904.tau := by
    first
      | exact Mfix_smul_tau
      | simpa using Mfix_smul_tau
  rw [hfix, denom_Mfix] at h
  have hI6 : Complex.I ^ (6 : ℕ) = -1 := by
    linear_combination (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  have h' : ModularForm.E₆ OMA.S_mo_478904.tau = -ModularForm.E₆ OMA.S_mo_478904.tau := by
    first
      | (rw [zpow_ofNat, hI6] at h; linear_combination h)
      | (rw [zpow_natCast, hI6] at h; linear_combination h)
      | (simp only [zpow_ofNat, zpow_natCast, Nat.cast_ofNat, hI6] at h; linear_combination h)
  linear_combination h' / 2

lemma j_tau : OMA.S_mo_478904.j₁A OMA.S_mo_478904.tau = 1728 := by
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq OMA.S_mo_478904.tau
  have hne := ModularForm.discriminant_ne_zero OMA.S_mo_478904.tau
  have hdef : ModularForm.discriminant OMA.S_mo_478904.tau =
      ModularForm.eta (OMA.S_mo_478904.tau : ℂ) ^ 24 := rfl
  rw [E6_tau] at hD
  have hD' : ModularForm.discriminant OMA.S_mo_478904.tau =
      ModularForm.E₄ OMA.S_mo_478904.tau ^ 3 / 1728 := by
    rw [hD]; ring
  have hj : OMA.S_mo_478904.j₁A OMA.S_mo_478904.tau =
      ModularForm.E₄ OMA.S_mo_478904.tau ^ 3 / ModularForm.discriminant OMA.S_mo_478904.tau := by
    rw [hdef]
    unfold OMA.S_mo_478904.j₁A
    ring
  have hne' : ModularForm.E₄ OMA.S_mo_478904.tau ^ 3 / 1728 ≠ 0 := by
    rw [← hD']; exact hne
  rw [hj, hD', eq_comm, eq_div_iff hne']
  ring

lemma alpha_tau : OMA.S_mo_478904.alpha₁ OMA.S_mo_478904.tau = 1 / 2 := by
  unfold OMA.S_mo_478904.alpha₁
  rw [j_tau]
  have h1 : (1 : ℂ) - 1728 / 1728 = 0 := by norm_num
  rw [h1, Complex.zero_cpow (by norm_num)]
  norm_num

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478904.main) := by
  intro h
  have h1 : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  have hsq : ((1 + Complex.I) / 2) ^ 2 = Complex.I / 2 := by
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  rw [Sol.alpha_tau, h1, Sol.tau_coe, hsq] at h
  by_cases hF : OMA.S_mo_478904.F (1 / 2) = 0
  · rw [hF, div_zero] at h
    have hI : Complex.I = 0 := by linear_combination 2 * h
    exact Complex.I_ne_zero hI
  · rw [div_self hF] at h
    have h5 : (5 : ℂ) = 0 := by
      linear_combination Complex.I_sq - 2 * (Complex.I - 2) * h
    norm_num at h5
