import OMAStatements.S_mo_307106

namespace JarlskogProof

open OMA.S_mo_307106

private lemma diag_mul_apply (d : Fin 3 → ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (Matrix.diagonal d * X) i j = d i * X i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply, if_pos rfl]
  · intro k _ hki
    rw [Matrix.diagonal_apply, if_neg hki.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma mul_diag_apply (X : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ) (i j : Fin 3) :
    (X * Matrix.diagonal d) i j = X i j * d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply, if_pos rfl]
  · intro k _ hkj
    rw [Matrix.diagonal_apply, if_neg hkj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma B_apply (U : Matrix (Fin 3) (Fin 3) ℂ) (b : Fin 3 → ℝ) (i j : Fin 3) :
    (U * Matrix.diagonal (fun k => (b k : ℂ)) * U.conjTranspose) i j =
      (b 0 : ℂ) * U i 0 * star (U j 0) +
      (b 1 : ℂ) * U i 1 * star (U j 1) +
      (b 2 : ℂ) * U i 2 * star (U j 2) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [mul_diag_apply, Matrix.conjTranspose_apply]
  ring

private lemma comm_apply (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (Matrix.diagonal (fun k => (a k : ℂ)) * B - B * Matrix.diagonal (fun k => (a k : ℂ))) i j =
      ((a i : ℂ) - (a j : ℂ)) * B i j := by
  rw [Matrix.sub_apply, diag_mul_apply, mul_diag_apply]
  ring

private lemma det_comm (a : Fin 3 → ℝ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.det (Matrix.diagonal (fun i => (a i : ℂ)) * B - B * Matrix.diagonal (fun i => (a i : ℂ))) =
      ((a 0 : ℂ) - (a 1 : ℂ)) * ((a 1 : ℂ) - (a 2 : ℂ)) * ((a 2 : ℂ) - (a 0 : ℂ)) *
        (B 0 1 * B 1 2 * B 2 0 - B 0 2 * B 2 1 * B 1 0) := by
  rw [Matrix.det_fin_three]
  simp only [comm_apply]
  ring

private lemma B_offdiag (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U * U.conjTranspose = 1)
    (b : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    (U * Matrix.diagonal (fun k => (b k : ℂ)) * U.conjTranspose) i j =
      ((b 0 : ℂ) - (b 2 : ℂ)) * (U i 0 * star (U j 0)) +
      ((b 1 : ℂ) - (b 2 : ℂ)) * (U i 1 * star (U j 1)) := by
  have hrow : U i 0 * star (U j 0) + U i 1 * star (U j 1) + U i 2 * star (U j 2) = 0 := by
    have h := congr_fun (congr_fun hU i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_three, if_neg hij] at h
    exact h
  have hrew :
      (b 0 : ℂ) * U i 0 * star (U j 0) +
      (b 1 : ℂ) * U i 1 * star (U j 1) +
      (b 2 : ℂ) * U i 2 * star (U j 2) =
        ((b 0 : ℂ) - (b 2 : ℂ)) * (U i 0 * star (U j 0)) +
        ((b 1 : ℂ) - (b 2 : ℂ)) * (U i 1 * star (U j 1)) +
        (b 2 : ℂ) * (U i 0 * star (U j 0) + U i 1 * star (U j 1) + U i 2 * star (U j 2)) := by
    ring
  rw [B_apply, hrew, hrow]
  ring

private lemma col_eq (U : Matrix (Fin 3) (Fin 3) ℂ) (hU' : U.conjTranspose * U = 1)
    (i j : Fin 3) :
    star (U 0 i) * U 0 j + star (U 1 i) * U 1 j + star (U 2 i) * U 2 j =
      if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun hU' i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fin.sum_univ_three] at h
  exact h

private lemma coeff_x0_sq_x1 {R : Type*} [CommRing R]
    (u00 u01 u10 u11 u20 u21 v00 v01 v10 v11 v20 v21 : R)
    (hc00 : v00 * u00 + v10 * u10 + v20 * u20 = 1)
    (hc01 : v00 * u01 + v10 * u11 + v20 * u21 = 0)
    (hc10 : v01 * u00 + v11 * u10 + v21 * u20 = 0) :
    (u00 * v10) * (u10 * v20) * (u21 * v01) +
    (u00 * v10) * (u11 * v21) * (u20 * v00) +
    (u01 * v11) * (u10 * v20) * (u20 * v00) -
    ((u00 * v20) * (u20 * v10) * (u11 * v01) +
     (u00 * v20) * (u21 * v11) * (u10 * v00) +
     (u01 * v21) * (u20 * v10) * (u10 * v00)) =
      -(u00 * u11 * v01 * v10 - v00 * v11 * u01 * u10) := by
  have h :
      (u00 * v10) * (u10 * v20) * (u21 * v01) +
      (u00 * v10) * (u11 * v21) * (u20 * v00) +
      (u01 * v11) * (u10 * v20) * (u20 * v00) -
      ((u00 * v20) * (u20 * v10) * (u11 * v01) +
       (u00 * v20) * (u21 * v11) * (u10 * v00) +
       (u01 * v21) * (u20 * v10) * (u10 * v00)) =
        (v10 * u10 * u00 * v01 - v00 * u00 * u10 * v11) *
          (v00 * u01 + v10 * u11 + v20 * u21) +
        (v00 * u00 * v10 * u11 - v10 * u10 * v00 * u01) *
          (v01 * u00 + v11 * u10 + v21 * u20) -
        (v00 * u00 + v10 * u10 + v20 * u20) *
          (u00 * u11 * v01 * v10 - v00 * v11 * u01 * u10) := by
    ring
  rw [h, hc01, hc10, hc00]
  ring

private lemma cubic_diff_identity {R : Type*} [CommRing R]
    (u00 u01 u10 u11 u20 u21 v00 v01 v10 v11 v20 v21 x0 x1 : R)
    (hc00 : v00 * u00 + v10 * u10 + v20 * u20 = 1)
    (hc11 : v01 * u01 + v11 * u11 + v21 * u21 = 1)
    (hc01 : v00 * u01 + v10 * u11 + v20 * u21 = 0)
    (hc10 : v01 * u00 + v11 * u10 + v21 * u20 = 0) :
    (x0 * (u00 * v10) + x1 * (u01 * v11)) *
      (x0 * (u10 * v20) + x1 * (u11 * v21)) *
      (x0 * (u20 * v00) + x1 * (u21 * v01)) -
    (x0 * (u00 * v20) + x1 * (u01 * v21)) *
      (x0 * (u20 * v10) + x1 * (u21 * v11)) *
      (x0 * (u10 * v00) + x1 * (u11 * v01)) =
      x0 * x1 * (x1 - x0) * (u00 * u11 * v01 * v10 - v00 * v11 * u01 * u10) := by
  have h1 := coeff_x0_sq_x1 u00 u01 u10 u11 u20 u21 v00 v01 v10 v11 v20 v21 hc00 hc01 hc10
  have h2 := coeff_x0_sq_x1 u01 u00 u11 u10 u21 u20 v01 v00 v11 v10 v21 v20 hc11 hc10 hc01
  have hexp :
      (x0 * (u00 * v10) + x1 * (u01 * v11)) *
        (x0 * (u10 * v20) + x1 * (u11 * v21)) *
        (x0 * (u20 * v00) + x1 * (u21 * v01)) -
      (x0 * (u00 * v20) + x1 * (u01 * v21)) *
        (x0 * (u20 * v10) + x1 * (u21 * v11)) *
        (x0 * (u10 * v00) + x1 * (u11 * v01)) =
        x0 ^ 2 * x1 *
          ((u00 * v10) * (u10 * v20) * (u21 * v01) +
           (u00 * v10) * (u11 * v21) * (u20 * v00) +
           (u01 * v11) * (u10 * v20) * (u20 * v00) -
           ((u00 * v20) * (u20 * v10) * (u11 * v01) +
            (u00 * v20) * (u21 * v11) * (u10 * v00) +
            (u01 * v21) * (u20 * v10) * (u10 * v00))) +
        x0 * x1 ^ 2 *
          ((u01 * v11) * (u11 * v21) * (u20 * v00) +
           (u01 * v11) * (u10 * v20) * (u21 * v01) +
           (u00 * v10) * (u11 * v21) * (u21 * v01) -
           ((u01 * v21) * (u21 * v11) * (u10 * v00) +
            (u01 * v21) * (u20 * v10) * (u11 * v01) +
            (u00 * v20) * (u21 * v11) * (u11 * v01))) := by
    ring
  rw [hexp, h1, h2]
  ring

private lemma star_jarlskog_term (U : Matrix (Fin 3) (Fin 3) ℂ) :
    star (U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)) =
      star (U 0 0) * star (U 1 1) * U 0 1 * U 1 0 := by
  simp only [star_mul, star_star]
  ring

private lemma sub_star_eq (z : ℂ) : z - star z = 2 * Complex.I * (z.im : ℂ) := by
  have hre : (star z).re = z.re := by
    rw [← starRingEnd_apply, Complex.conj_re]
  have him : (star z).im = -z.im := by
    rw [← starRingEnd_apply, Complex.conj_im]
  have h2 : (2 : ℂ) = 1 + 1 := by ring
  rw [h2]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hre]
    ring
  · simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, him]
    ring

theorem main_proof : ∀ (U : Matrix (Fin 3) (Fin 3) ℂ), U ∈ Matrix.unitaryGroup (Fin 3) ℂ →
    ∀ (a b : Fin 3 → ℝ),
    Matrix.det (Matrix.diagonal (fun i => (a i : ℂ)) * (U * Matrix.diagonal (fun i => (b i : ℂ)) * U.conjTranspose)
        - (U * Matrix.diagonal (fun i => (b i : ℂ)) * U.conjTranspose) * Matrix.diagonal (fun i => (a i : ℂ)))
      = 2 * Complex.I
        * ((U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im : ℂ)
        * (((a 0 - a 1) * (a 1 - a 2) * (a 2 - a 0) : ℝ) : ℂ)
        * (((b 0 - b 1) * (b 1 - b 2) * (b 2 - b 0) : ℝ) : ℂ) := by
  intro U hU a b
  have hU_mul : U * U.conjTranspose = 1 := by
    have h := hU
    rw [Matrix.mem_unitaryGroup_iff] at h
    exact h
  have hU_mul' : U.conjTranspose * U = 1 := by
    have h := hU
    rw [Matrix.mem_unitaryGroup_iff'] at h
    exact h
  have hc00 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 + star (U 2 0) * U 2 0 = 1 := by
    have h := col_eq U hU_mul' 0 0
    rw [if_pos rfl] at h
    exact h
  have hc11 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 + star (U 2 1) * U 2 1 = 1 := by
    have h := col_eq U hU_mul' 1 1
    rw [if_pos rfl] at h
    exact h
  have hc01 : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 + star (U 2 0) * U 2 1 = 0 := by
    have h := col_eq U hU_mul' 0 1
    rw [if_neg (by decide : (0 : Fin 3) ≠ 1)] at h
    exact h
  have hc10 : star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0 + star (U 2 1) * U 2 0 = 0 := by
    have h := col_eq U hU_mul' 1 0
    rw [if_neg (by decide : (1 : Fin 3) ≠ 0)] at h
    exact h
  rw [det_comm]
  rw [B_offdiag U hU_mul b (by decide : (0 : Fin 3) ≠ 1),
      B_offdiag U hU_mul b (by decide : (1 : Fin 3) ≠ 2),
      B_offdiag U hU_mul b (by decide : (2 : Fin 3) ≠ 0),
      B_offdiag U hU_mul b (by decide : (0 : Fin 3) ≠ 2),
      B_offdiag U hU_mul b (by decide : (2 : Fin 3) ≠ 1),
      B_offdiag U hU_mul b (by decide : (1 : Fin 3) ≠ 0)]
  rw [cubic_diff_identity
        (U 0 0) (U 0 1) (U 1 0) (U 1 1) (U 2 0) (U 2 1)
        (star (U 0 0)) (star (U 0 1)) (star (U 1 0)) (star (U 1 1)) (star (U 2 0)) (star (U 2 1))
        ((b 0 : ℂ) - (b 2 : ℂ)) ((b 1 : ℂ) - (b 2 : ℂ))
        hc00 hc11 hc01 hc10]
  rw [← star_jarlskog_term U, sub_star_eq]
  have hb :
      ((b 0 : ℂ) - (b 2 : ℂ)) * ((b 1 : ℂ) - (b 2 : ℂ)) *
        (((b 1 : ℂ) - (b 2 : ℂ)) - ((b 0 : ℂ) - (b 2 : ℂ))) =
      ((b 0 : ℂ) - (b 1 : ℂ)) * ((b 1 : ℂ) - (b 2 : ℂ)) * ((b 2 : ℂ) - (b 0 : ℂ)) := by
    ring
  rw [hb]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  ring

end JarlskogProof

theorem OMA.solution : type_of% @OMA.S_mo_307106.main := JarlskogProof.main_proof
