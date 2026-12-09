import OMAStatements.S_mo_111199

namespace ZetaQuotientsProof

open OMA.S_mo_111199

private noncomputable def zetaRatio (s : ℂ) : ℂ :=
  riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s)

private theorem zetaRatio_conj (s : ℂ) :
    starRingEnd ℂ (zetaRatio s) = riemannZeta s / riemannZeta (1 - starRingEnd ℂ s) := by
  rw [zetaRatio, map_div₀, ← riemannZeta_conj (starRingEnd ℂ s), starRingEnd_self_apply,
    ← riemannZeta_conj (1 - s), map_sub, map_one]

private theorem gPlus_eq (s : ℂ) : gPlus s = zetaRatio s + starRingEnd ℂ (zetaRatio s) := by
  rw [zetaRatio_conj, gPlus, zetaRatio]

private theorem gMinus_eq (s : ℂ) : gMinus s = zetaRatio s - starRingEnd ℂ (zetaRatio s) := by
  rw [zetaRatio_conj, gMinus, zetaRatio]

private theorem zeta_eq_chi_mul (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) :
    riemannZeta s = chi s * riemannZeta (1 - s) := by
  have hneg (n : ℕ) : 1 - s ≠ -(n : ℂ) := by
    intro h
    apply hs (n + 1)
    rw [Nat.cast_add_one]
    linear_combination -h
  have hone : 1 - s ≠ 1 := by
    intro h
    apply hs 0
    rw [Nat.cast_zero]
    linear_combination -h
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 =
      (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      (Complex.cos_pi_div_two_sub ((Real.pi : ℂ) * s / 2))
  have hpow : ((2 : ℂ) * (Real.pi : ℂ)) ^ (s - 1) =
      (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    simpa only [Complex.ofReal_ofNat] using
      (Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num)
        Real.pi_pos.le (s - 1))
  have htwo : (2 : ℂ) ^ (s - 1) * 2 = (2 : ℂ) ^ s := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    rw [Complex.cpow_sub s 1 h2, Complex.cpow_one, div_mul_cancel₀ _ h2]
  calc
    riemannZeta s =
        2 * ((2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1)) * Complex.Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta (1 - s) := by
      simpa only [sub_sub_cancel, neg_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, hpow, hcos]
        using (riemannZeta_one_sub hneg hone)
    _ = chi s * riemannZeta (1 - s) := by
      unfold chi
      rw [← htwo]
      ring

private theorem norm_zetaRatio (s : ℂ) (hs : ∀ n : ℕ, s ≠ n)
    (hdenom : riemannZeta (1 - s) ≠ 0) : ‖zetaRatio s‖ = ‖chi s‖ := by
  have hquot : riemannZeta s / riemannZeta (1 - s) = chi s := by
    rw [zeta_eq_chi_mul s hs, mul_div_cancel_right₀ _ hdenom]
  calc
    ‖zetaRatio s‖ = ‖riemannZeta s‖ / ‖riemannZeta (1 - s)‖ := by
      rw [zetaRatio, riemannZeta_conj, norm_div, Complex.norm_conj]
    _ = ‖chi s‖ := by rw [← norm_div, hquot]

private theorem norm_sq_sum_sub (w : ℂ) :
    ‖w + starRingEnd ℂ w‖ ^ 2 + ‖w - starRingEnd ℂ w‖ ^ 2 = 4 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem zetaRatio_one_sub (s : ℂ) :
    zetaRatio (1 - s) = 1 / starRingEnd ℂ (zetaRatio s) := by
  rw [zetaRatio_conj, zetaRatio, sub_sub_cancel, map_sub, map_one, one_div_div]

private theorem reflection_zeros (s : ℂ) (hs : riemannZeta s ≠ 0)
    (hdenom : riemannZeta (1 - s) ≠ 0) :
    (gMinus (1 - s) = 0 ↔ gMinus s = 0) ∧ (gPlus (1 - s) = 0 ↔ gPlus s = 0) := by
  have hw : zetaRatio s ≠ 0 := by
    rw [zetaRatio, riemannZeta_conj, starRingEnd_apply]
    exact div_ne_zero (star_ne_zero.mpr hs) hdenom
  have hwc : starRingEnd ℂ (zetaRatio s) ≠ 0 := by
    rw [starRingEnd_apply]
    exact star_ne_zero.mpr hw
  have hprod : starRingEnd ℂ (zetaRatio s) * zetaRatio s ≠ 0 := mul_ne_zero hwc hw
  have hconj : starRingEnd ℂ (zetaRatio (1 - s)) = 1 / zetaRatio s := by
    rw [zetaRatio_one_sub, map_div₀, map_one, starRingEnd_self_apply]
  have hminus : gMinus (1 - s) = gMinus s / (starRingEnd ℂ (zetaRatio s) * zetaRatio s) := by
    rw [gMinus_eq (1 - s), gMinus_eq s, hconj, zetaRatio_one_sub s, div_sub_div _ _ hwc hw,
      one_mul, mul_one]
  have hplus : gPlus (1 - s) = gPlus s / (starRingEnd ℂ (zetaRatio s) * zetaRatio s) := by
    rw [gPlus_eq (1 - s), gPlus_eq s, hconj, zetaRatio_one_sub s, div_add_div _ _ hwc hw,
      one_mul, mul_one]
  constructor <;> simp only [hminus, hplus, div_eq_zero_iff, hprod, or_false]

theorem main_proof : ∀ s : ℂ, (∀ n : ℕ, s ≠ n) → riemannZeta (1 - s) ≠ 0 →
    ((gPlus s).im = 0 ∧ (gMinus s).re = 0 ∧
      ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2) ∧
    (gMinus s = 0 ↔ ‖gPlus s‖ = 2 * ‖chi s‖) ∧
    (gPlus (starRingEnd ℂ s) = gPlus s ∧ gMinus (starRingEnd ℂ s) = - gMinus s) ∧
    (riemannZeta s ≠ 0 →
      ((gMinus (1 - s) = 0 ↔ gMinus s = 0) ∧ (gPlus (1 - s) = 0 ↔ gPlus s = 0))) ∧
    (s.re = 1 / 2 → gMinus s = 0) := by
  intro s hs hdenom
  have hsq : ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2 := by
    rw [gPlus_eq, gMinus_eq, ← norm_zetaRatio s hs hdenom]
    exact norm_sq_sum_sub (zetaRatio s)
  refine ⟨⟨?_, ?_, hsq⟩, ?_, ?_, fun h => reflection_zeros s h hdenom, ?_⟩
  · rw [gPlus_eq, Complex.add_im, Complex.conj_im, add_neg_cancel]
  · rw [gMinus_eq, Complex.sub_re, Complex.conj_re, sub_self]
  · constructor
    · intro hzero
      have hsq' : ‖gPlus s‖ ^ 2 = (2 * ‖chi s‖) ^ 2 := by
        calc
          ‖gPlus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2 := by
            simpa only [hzero, norm_zero, zero_pow two_ne_zero, add_zero] using hsq
          _ = (2 * ‖chi s‖) ^ 2 := by ring
      exact (sq_eq_sq₀ (norm_nonneg (gPlus s)) (by positivity : 0 ≤ 2 * ‖chi s‖)).mp hsq'
    · intro heq
      rw [heq] at hsq
      have hzero : ‖gMinus s‖ ^ 2 = 0 := by
        linear_combination hsq
      exact Complex.norm_eq_zero_iff.mp (sq_eq_zero_iff.mp hzero)
  · constructor
    · simp only [gPlus, starRingEnd_self_apply]
      exact add_comm _ _
    · simp only [gMinus, starRingEnd_self_apply, neg_sub]
  · intro hre
    have hline : 1 - s = starRingEnd ℂ s := by
      apply Complex.ext
      · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
        linarith only [hre]
      · rw [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
    have hw : zetaRatio s = 1 := by
      rw [zetaRatio, ← hline, div_self hdenom]
    rw [gMinus_eq, hw, map_one, sub_self]

end ZetaQuotientsProof

theorem OMA.solution : type_of% @OMA.S_mo_111199.main := ZetaQuotientsProof.main_proof
