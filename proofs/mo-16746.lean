import OMAStatements.S_mo_16746

namespace AngularMomentumLaplacianProof

open OMA.S_mo_16746

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨_ + 3, h⟩ => omega

private lemma single_apply_eq (i j : Fin 3) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

private noncomputable def stdBasis :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  { repr := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) }

private lemma stdBasis_apply (i : Fin 3) :
    stdBasis i = EuclideanSpace.single i 1 := by
  ext j
  have h1 : (stdBasis i) j = if j = i then 1 else 0 :=
    (stdBasis.repr_apply_apply (stdBasis i) j).trans
      ((orthonormal_iff_ite.mp stdBasis.orthonormal) j i)
  have h2 : (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 :=
    single_apply_eq i j
  exact h1.trans h2.symm

private lemma norm_sq_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1
    (fun x => by
      change ‖x i‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq, Real.norm_eq_abs, sq_abs]
        revert i
        refine fin3_cases ?_ ?_ ?_
        · linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
        · linarith [sq_nonneg (x 0), sq_nonneg (x 2)]
        · linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      by_contra h
      have hlt : ‖x‖ < ‖x i‖ := lt_of_not_ge h
      have hpos1 : 0 < ‖x i‖ - ‖x‖ := sub_pos.mpr hlt
      have hpos2 : 0 < ‖x i‖ + ‖x‖ := by linarith [norm_nonneg x]
      have hprod : 0 < (‖x i‖ - ‖x‖) * (‖x i‖ + ‖x‖) := mul_pos hpos1 hpos2
      have hdiff : ‖x i‖ ^ 2 - ‖x‖ ^ 2 = (‖x i‖ - ‖x‖) * (‖x i‖ + ‖x‖) := by ring
      linarith)

private lemma coordCLM_single (i j : Fin 3) :
    coordCLM i (EuclideanSpace.single j 1) = if i = j then 1 else 0 :=
  single_apply_eq j i

private lemma hasFDerivAt_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma D_eq_of_hasFDerivAt {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : HasFDerivAt g g' x) (j : Fin 3) :
    D g j x = g' (EuclideanSpace.single j 1) := by
  rw [D, hg.fderiv]

private lemma hasFDerivAt_D (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (D f j) ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf.contDiffAt : ContDiffAt ℝ 2 f x).fderiv_right le_rfl
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ f) x := hf'.differentiableAt one_ne_zero
  have h := hdiff'.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
  change HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) _ x
  refine h.congr_fderiv ?_
  ext w
  simp

private lemma D_D_eq (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (D f j) i x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [D_eq_of_hasFDerivAt (hasFDerivAt_D f hf j x) i, ContinuousLinearMap.flip_apply]

private lemma D_D_comm (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (D f j) i x = D (D f i) j x := by
  rw [D_D_eq f hf i j x, D_D_eq f hf j i x]
  have hdiff : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    ((hf.contDiffAt : ContDiffAt ℝ 2 f y).differentiableAt two_ne_zero).hasFDerivAt
  have hdiff' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (((hf.contDiffAt : ContDiffAt ℝ 2 f x).fderiv_right le_rfl :
        ContDiffAt ℝ 1 (fderiv ℝ f) x).differentiableAt one_ne_zero).hasFDerivAt
  exact second_derivative_symmetric_of_eventually_of_real
    (Filter.Eventually.of_forall hdiff) hdiff'
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma iteratedFDeriv_two_diag (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fderiv ℝ f) x v v := by
  rw [iteratedFDeriv_two_apply]
  simp

private lemma laplacian_eq_sum (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian f x =
      ∑ i : Fin 3,
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have h := congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f stdBasis) x
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stdBasis_apply, iteratedFDeriv_two_diag]

private lemma laplacian_eq_sum_D (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian f x = D (D f 0) 0 x + D (D f 1) 1 x + D (D f 2) 2 x := by
  rw [laplacian_eq_sum, Fin.sum_univ_three,
      D_D_eq f hf 0 0 x, D_D_eq f hf 1 1 x, D_D_eq f hf 2 2 x]

private lemma D_add {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : DifferentiableAt ℝ g₁ x) (h₂ : DifferentiableAt ℝ g₂ x) (j : Fin 3) :
    D (fun y => g₁ y + g₂ y) j x = D g₁ j x + D g₂ j x := by
  refine (D_eq_of_hasFDerivAt (h₁.hasFDerivAt.add h₂.hasFDerivAt) j).trans ?_
  rw [D_eq_of_hasFDerivAt h₁.hasFDerivAt j, D_eq_of_hasFDerivAt h₂.hasFDerivAt j,
    ContinuousLinearMap.add_apply]

private lemma D_sub {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : DifferentiableAt ℝ g₁ x) (h₂ : DifferentiableAt ℝ g₂ x) (j : Fin 3) :
    D (fun y => g₁ y - g₂ y) j x = D g₁ j x - D g₂ j x := by
  refine (D_eq_of_hasFDerivAt (h₁.hasFDerivAt.sub h₂.hasFDerivAt) j).trans ?_
  rw [D_eq_of_hasFDerivAt h₁.hasFDerivAt j, D_eq_of_hasFDerivAt h₂.hasFDerivAt j,
    ContinuousLinearMap.sub_apply]

private lemma D_coord_mul {g : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g x) (i j : Fin 3) :
    D (fun y => y i * g y) j x =
      (if i = j then 1 else 0) * g x + x i * D g j x := by
  refine (D_eq_of_hasFDerivAt ((hasFDerivAt_coord i x).mul hg.hasFDerivAt) j).trans ?_
  rw [D_eq_of_hasFDerivAt hg.hasFDerivAt j]
  by_cases hij : i = j <;> simp [coordCLM_single, hij] <;> ring

private lemma differentiableAt_coord_mul_D (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ContDiff ℝ 2 f) (i k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y => y i * D f k y) x :=
  ((hasFDerivAt_coord i x).mul (hasFDerivAt_D f hf k x)).differentiableAt

private lemma Eul_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Eul f x = x 0 * D f 0 x + x 1 * D f 1 x + x 2 * D f 2 x :=
  Fin.sum_univ_three (fun i => x i * D f i x)

private lemma Eul_eq (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Eul f = fun y => y 0 * D f 0 y + y 1 * D f 1 y + y 2 * D f 2 y := by
  funext y
  exact Eul_apply f y

private lemma D_Eul (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (Eul f) j x =
      D f j x + x 0 * D (D f 0) j x + x 1 * D (D f 1) j x + x 2 * D (D f 2) j x := by
  have h0 : DifferentiableAt ℝ (fun y => y 0 * D f 0 y) x :=
    differentiableAt_coord_mul_D f hf 0 0 x
  have h1 : DifferentiableAt ℝ (fun y => y 1 * D f 1 y) x :=
    differentiableAt_coord_mul_D f hf 1 1 x
  have h2 : DifferentiableAt ℝ (fun y => y 2 * D f 2 y) x :=
    differentiableAt_coord_mul_D f hf 2 2 x
  have h01 : DifferentiableAt ℝ (fun y => y 0 * D f 0 y + y 1 * D f 1 y) x :=
    h0.add h1
  have hstep :
      D (Eul f) j x =
        D (fun y => y 0 * D f 0 y) j x + D (fun y => y 1 * D f 1 y) j x +
          D (fun y => y 2 * D f 2 y) j x := by
    calc D (Eul f) j x
        = D (fun y => y 0 * D f 0 y + y 1 * D f 1 y + y 2 * D f 2 y) j x := by rw [Eul_eq]
      _ = D (fun y => y 0 * D f 0 y + y 1 * D f 1 y) j x +
            D (fun y => y 2 * D f 2 y) j x := D_add h01 h2 j
      _ = D (fun y => y 0 * D f 0 y) j x + D (fun y => y 1 * D f 1 y) j x +
            D (fun y => y 2 * D f 2 y) j x :=
          congrArg (· + D (fun y => y 2 * D f 2 y) j x) (D_add h0 h1 j)
  rw [hstep,
      D_coord_mul (hasFDerivAt_D f hf 0 x).differentiableAt 0 j,
      D_coord_mul (hasFDerivAt_D f hf 1 x).differentiableAt 1 j,
      D_coord_mul (hasFDerivAt_D f hf 2 x).differentiableAt 2 j]
  clear h0 h1 h2 h01 hstep
  revert j
  refine fin3_cases ?_ ?_ ?_
  · rw [if_pos (rfl : (0 : Fin 3) = 0),
        if_neg (by decide : (1 : Fin 3) ≠ 0),
        if_neg (by decide : (2 : Fin 3) ≠ 0)]
    ring
  · rw [if_neg (by decide : (0 : Fin 3) ≠ 1),
        if_pos (rfl : (1 : Fin 3) = 1),
        if_neg (by decide : (2 : Fin 3) ≠ 1)]
    ring
  · rw [if_neg (by decide : (0 : Fin 3) ≠ 2),
        if_neg (by decide : (1 : Fin 3) ≠ 2),
        if_pos (rfl : (2 : Fin 3) = 2)]
    ring

private lemma Eul_Eul (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Eul (Eul f) x =
      x 0 * D f 0 x + x 1 * D f 1 x + x 2 * D f 2 x +
      x 0 ^ 2 * D (D f 0) 0 x + x 1 ^ 2 * D (D f 1) 1 x + x 2 ^ 2 * D (D f 2) 2 x +
      2 * x 0 * x 1 * D (D f 0) 1 x + 2 * x 1 * x 2 * D (D f 1) 2 x +
      2 * x 2 * x 0 * D (D f 2) 0 x := by
  rw [Eul_apply (Eul f) x]
  rw [D_Eul f hf 0 x, D_Eul f hf 1 x, D_Eul f hf 2 x]
  rw [D_D_comm f hf 0 1 x, D_D_comm f hf 1 2 x, D_D_comm f hf 2 0 x]
  ring

private lemma D_L (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    (i j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (L i j f) k x =
      ((if i = k then 1 else 0) * D f j x + x i * D (D f j) k x) -
      ((if j = k then 1 else 0) * D f i x + x j * D (D f i) k x) := by
  have h1 : DifferentiableAt ℝ (fun y => y i * D f j y) x :=
    differentiableAt_coord_mul_D f hf i j x
  have h2 : DifferentiableAt ℝ (fun y => y j * D f i y) x :=
    differentiableAt_coord_mul_D f hf j i x
  calc D (L i j f) k x
      = D (fun y => y i * D f j y - y j * D f i y) k x := rfl
    _ = D (fun y => y i * D f j y) k x - D (fun y => y j * D f i y) k x := D_sub h1 h2 k
    _ = ((if i = k then 1 else 0) * D f j x + x i * D (D f j) k x) -
        ((if j = k then 1 else 0) * D f i x + x j * D (D f i) k x) := by
        rw [D_coord_mul (hasFDerivAt_D f hf j x).differentiableAt i k,
            D_coord_mul (hasFDerivAt_D f hf i x).differentiableAt j k]

private lemma L_L_of_ne (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f)
    {i j : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin 3)) :
    L i j (L i j f) x =
      x i ^ 2 * D (D f j) j x + x j ^ 2 * D (D f i) i x -
      2 * x i * x j * D (D f i) j x - x i * D f i x - x j * D f j x := by
  change x i * D (L i j f) j x - x j * D (L i j f) i x = _
  rw [D_L f hf i j j x, D_L f hf i j i x]
  rw [if_neg hij, if_pos (rfl : j = j), if_pos (rfl : i = i), if_neg hij.symm]
  rw [D_D_comm f hf i j x]
  ring

theorem main_proof : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ 2 f →
    ∀ x : EuclideanSpace ℝ (Fin 3),
      L 0 1 (L 0 1 f) x + L 1 2 (L 1 2 f) x + L 2 0 (L 2 0 f) x =
        ‖x‖ ^ 2 * Laplacian.laplacian f x - Eul (Eul f) x - Eul f x := by
  intro f hf x
  rw [L_L_of_ne f hf (by decide : (0 : Fin 3) ≠ 1) x,
      L_L_of_ne f hf (by decide : (1 : Fin 3) ≠ 2) x,
      L_L_of_ne f hf (by decide : (2 : Fin 3) ≠ 0) x,
      norm_sq_eq x,
      laplacian_eq_sum_D f hf x,
      Eul_Eul f hf x,
      Eul_apply f x]
  ring

end AngularMomentumLaplacianProof

theorem OMA.solution : type_of% @OMA.S_mo_16746.main := AngularMomentumLaplacianProof.main_proof
