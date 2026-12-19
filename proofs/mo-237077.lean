import OMAStatements.S_mo_237077

namespace Sol

open OMA.S_mo_237077

noncomputable section

/-- A function on `SL(2,R)` depending only on the first row `(a, b)`. -/
def frow (P : ℝ → ℝ → ℝ) (h : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℝ := P (h 0 0) (h 0 1)

def P1 (a b : ℝ) : ℝ := 1 / (a ^ 2 + b ^ 2)
def QH (a b : ℝ) : ℝ := -2 * (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) ^ 2
def QE (a b : ℝ) : ℝ := -2 * (a * b) / (a ^ 2 + b ^ 2) ^ 2
def P2 (a b : ℝ) : ℝ := a * b
def Z2 (_a _b : ℝ) : ℝ := 0
def SA (a _b : ℝ) : ℝ := a ^ 2
def SB (_a b : ℝ) : ℝ := b ^ 2

/-! First-row entries along the three one-parameter subgroups. -/
theorem mulH_00 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    (g * expH t) 0 0 = g 0 0 * Real.exp t := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expH, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulH_01 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    (g * expH t) 0 1 = g 0 1 * Real.exp (-t) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expH, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulE_00 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    (g * expE t) 0 0 = g 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expE, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulE_01 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    (g * expE t) 0 1 = g 0 0 * t + g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expE, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulF_00 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    (g * expF t) 0 0 = g 0 0 + g 0 1 * t := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expF, Matrix.mul_apply, Fin.sum_univ_two]

theorem mulF_01 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (t : ℝ) :
    (g * expF t) 0 1 = g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expF, Matrix.mul_apply, Fin.sum_univ_two]

theorem one00 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 0 = 1 := by
  simp [Matrix.one_apply]

theorem one01 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 1 = 0 := by
  simp [Matrix.one_apply]

theorem e00 : (expE 1) 0 0 = 1 := by
  simp [expE]

theorem e01 : (expE 1) 0 1 = 1 := by
  simp [expE]

theorem row_ne (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : g 0 0 ^ 2 + g 0 1 ^ 2 ≠ 0 := by
  intro h
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h1 := g.2
    rw [Matrix.det_fin_two] at h1
    exact h1
  have ha : g 0 0 ^ 2 = 0 := by linarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have hb : g 0 1 ^ 2 = 0 := by linarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have ha' : g 0 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp ha
  have hb' : g 0 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hb
  rw [ha', hb'] at hd
  norm_num at hd

/-! The vector fields on functions of the first row. -/

theorem lieH_row (P : ℝ → ℝ → ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expH (frow P) g = deriv (fun t => P (g 0 0 * Real.exp t) (g 0 1 * Real.exp (-t))) 0 := by
  show deriv (fun t => P ((g * expH t) 0 0) ((g * expH t) 0 1)) 0 = _
  simp only [mulH_00, mulH_01]

theorem lieE_row (P : ℝ → ℝ → ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expE (frow P) g = deriv (fun t => P (g 0 0) (g 0 0 * t + g 0 1)) 0 := by
  show deriv (fun t => P ((g * expE t) 0 0) ((g * expE t) 0 1)) 0 = _
  simp only [mulE_00, mulE_01]

theorem lieF_row (P : ℝ → ℝ → ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expF (frow P) g = deriv (fun t => P (g 0 0 + g 0 1 * t) (g 0 1)) 0 := by
  show deriv (fun t => P ((g * expF t) 0 0) ((g * expF t) 0 1)) 0 = _
  simp only [mulF_00, mulF_01]

/-! One-variable derivatives. -/

theorem dH1 (a : ℝ) : HasDerivAt (fun t => a * Real.exp t) a 0 := by
  refine ((Real.hasDerivAt_exp 0).const_mul a).congr_deriv ?_
  simp

theorem dH2 (b : ℝ) : HasDerivAt (fun t => b * Real.exp (-t)) (-b) 0 := by
  refine (((hasDerivAt_neg' (x := (0:ℝ))).exp).const_mul b).congr_deriv ?_
  simp

theorem dLin (a b : ℝ) : HasDerivAt (fun t => a * t + b) a 0 := by
  refine (((hasDerivAt_id' (x := (0:ℝ))).const_mul a).fun_add
    (hasDerivAt_const (x := (0:ℝ)) (c := b))).congr_deriv ?_
  simp

theorem dLinF (a b : ℝ) : HasDerivAt (fun t => a + b * t) b 0 := by
  refine ((hasDerivAt_const (x := (0:ℝ)) (c := a)).fun_add
    ((hasDerivAt_id' (x := (0:ℝ))).const_mul b)).congr_deriv ?_
  simp

theorem dsq {α : ℝ → ℝ} {α' t : ℝ} (h : HasDerivAt α α' t) :
    HasDerivAt (fun s => α s ^ 2) (2 * α t * α') t := by
  refine (h.fun_pow 2).congr_deriv ?_
  norm_num

theorem dr {α β : ℝ → ℝ} {α' β' t : ℝ} (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun s => α s ^ 2 + β s ^ 2) (2 * α t * α' + 2 * β t * β') t :=
  (dsq hα).fun_add (dsq hβ)

theorem dP1 {α β : ℝ → ℝ} {α' β' t : ℝ} (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t)
    (hne : α t ^ 2 + β t ^ 2 ≠ 0) :
    HasDerivAt (fun s => P1 (α s) (β s))
      (-(2 * α t * α' + 2 * β t * β') / (α t ^ 2 + β t ^ 2) ^ 2) t := by
  have h := (hasDerivAt_const (x := t) (c := (1:ℝ))).fun_div (dr hα hβ) hne
  refine h.congr_deriv ?_
  field_simp <;> ring

theorem dQH {α β : ℝ → ℝ} {α' β' t : ℝ} (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t)
    (hne : α t ^ 2 + β t ^ 2 ≠ 0) :
    HasDerivAt (fun s => QH (α s) (β s))
      (-2 * ((2 * α t * α' - 2 * β t * β') * (α t ^ 2 + β t ^ 2)
        - 2 * (α t ^ 2 - β t ^ 2) * (2 * α t * α' + 2 * β t * β')) / (α t ^ 2 + β t ^ 2) ^ 3) t := by
  have hn := ((dsq hα).fun_sub (dsq hβ)).const_mul (-2 : ℝ)
  have hd := dsq (dr hα hβ)
  have h := hn.fun_div hd (pow_ne_zero 2 hne)
  refine h.congr_deriv ?_
  field_simp <;> ring

theorem dQE {α β : ℝ → ℝ} {α' β' t : ℝ} (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t)
    (hne : α t ^ 2 + β t ^ 2 ≠ 0) :
    HasDerivAt (fun s => QE (α s) (β s))
      (-2 * ((α' * β t + α t * β') * (α t ^ 2 + β t ^ 2)
        - 2 * (α t * β t) * (2 * α t * α' + 2 * β t * β')) / (α t ^ 2 + β t ^ 2) ^ 3) t := by
  have hn := (hα.fun_mul hβ).const_mul (-2 : ℝ)
  have hd := dsq (dr hα hβ)
  have h := hn.fun_div hd (pow_ne_zero 2 hne)
  refine h.congr_deriv ?_
  field_simp <;> ring

/-! First witness: `1 / (a^2 + b^2)`. -/

theorem lieH_P1 : lie expH (frow P1) = frow QH := by
  funext g
  rw [lieH_row]
  have hne := row_ne g
  have h := dP1 (dH1 (g 0 0)) (dH2 (g 0 1)) (by simpa using hne)
  refine h.deriv.trans ?_
  simp only [frow, QH, neg_zero, Real.exp_zero, mul_one]
  field_simp <;> ring

theorem lieE_P1 : lie expE (frow P1) = frow QE := by
  funext g
  rw [lieE_row]
  have hne := row_ne g
  have h := dP1 (hasDerivAt_const (x := (0:ℝ)) (c := g 0 0)) (dLin (g 0 0) (g 0 1))
    (by simpa using hne)
  refine h.deriv.trans ?_
  simp only [frow, QE, mul_zero, zero_add]
  field_simp <;> ring

theorem lieF_P1 : lie expF (frow P1) = frow QE := by
  funext g
  rw [lieF_row]
  have hne := row_ne g
  have h := dP1 (dLinF (g 0 0) (g 0 1)) (hasDerivAt_const (x := (0:ℝ)) (c := g 0 1))
    (by simpa using hne)
  refine h.deriv.trans ?_
  simp only [frow, QE, mul_zero, add_zero]
  field_simp <;> ring

theorem lieH_QH (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expH (frow QH) g = -4 * ((g 0 0 ^ 2 + g 0 1 ^ 2) ^ 2
      - 2 * (g 0 0 ^ 2 - g 0 1 ^ 2) ^ 2) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  rw [lieH_row]
  have hne := row_ne g
  have h := dQH (dH1 (g 0 0)) (dH2 (g 0 1)) (by simpa using hne)
  refine h.deriv.trans ?_
  simp only [neg_zero, Real.exp_zero, mul_one]
  field_simp <;> ring

theorem lieE_QE (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expE (frow QE) g = -2 * g 0 0 ^ 2 * (g 0 0 ^ 2 - 3 * g 0 1 ^ 2)
      / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  rw [lieE_row]
  have hne := row_ne g
  have h := dQE (hasDerivAt_const (x := (0:ℝ)) (c := g 0 0)) (dLin (g 0 0) (g 0 1))
    (by simpa using hne)
  refine h.deriv.trans ?_
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  field_simp <;> ring

theorem lieF_QE (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expF (frow QE) g = -2 * g 0 1 ^ 2 * (g 0 1 ^ 2 - 3 * g 0 0 ^ 2)
      / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  rw [lieF_row]
  have hne := row_ne g
  have h := dQE (dLinF (g 0 0) (g 0 1)) (hasDerivAt_const (x := (0:ℝ)) (c := g 0 1))
    (by simpa using hne)
  refine h.deriv.trans ?_
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  field_simp <;> ring

theorem casimir_P1 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : casimir (frow P1) g = 0 := by
  have hne := row_ne g
  show (1 / 2) * lie expH (lie expH (frow P1)) g + lie expE (lie expF (frow P1)) g
    + lie expF (lie expE (frow P1)) g = 0
  rw [lieH_P1, lieE_P1, lieF_P1, lieH_QH, lieE_QE, lieF_QE]
  field_simp <;> ring

theorem laplacian_P1_one : laplacian (frow P1) 1 ≠ 0 := by
  show lie expH (lie expH (frow P1)) 1 + lie expE (lie expE (frow P1)) 1
    + lie expF (lie expF (frow P1)) 1 ≠ 0
  rw [lieH_P1, lieE_P1, lieF_P1, lieH_QH, lieE_QE, lieF_QE, one00, one01] <;> norm_num

/-! Second witness: `a * b`. -/

theorem lieH_P2 : lie expH (frow P2) = frow Z2 := by
  funext g
  rw [lieH_row]
  refine ((dH1 (g 0 0)).fun_mul (dH2 (g 0 1))).deriv.trans ?_
  simp only [frow, Z2, neg_zero, Real.exp_zero, mul_one]
  ring

theorem lieE_P2 : lie expE (frow P2) = frow SA := by
  funext g
  rw [lieE_row]
  refine ((hasDerivAt_const (x := (0:ℝ)) (c := g 0 0)).fun_mul
    (dLin (g 0 0) (g 0 1))).deriv.trans ?_
  simp only [frow, SA]
  ring

theorem lieF_P2 : lie expF (frow P2) = frow SB := by
  funext g
  rw [lieF_row]
  refine ((dLinF (g 0 0) (g 0 1)).fun_mul
    (hasDerivAt_const (x := (0:ℝ)) (c := g 0 1))).deriv.trans ?_
  simp only [frow, SB]
  ring

theorem lieH_Z2 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : lie expH (frow Z2) g = 0 := by
  rw [lieH_row]
  exact deriv_const (x := (0:ℝ)) (c := (0:ℝ))

theorem lieE_SA (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : lie expE (frow SA) g = 0 := by
  rw [lieE_row]
  exact deriv_const (x := (0:ℝ)) (c := g 0 0 ^ 2)

theorem lieF_SB (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : lie expF (frow SB) g = 0 := by
  rw [lieF_row]
  exact deriv_const (x := (0:ℝ)) (c := g 0 1 ^ 2)

theorem lieE_SB (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expE (frow SB) g = 2 * g 0 0 * g 0 1 := by
  rw [lieE_row]
  refine (dsq (dLin (g 0 0) (g 0 1))).deriv.trans ?_
  ring

theorem lieF_SA (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    lie expF (frow SA) g = 2 * g 0 0 * g 0 1 := by
  rw [lieF_row]
  refine (dsq (dLinF (g 0 0) (g 0 1))).deriv.trans ?_
  ring

theorem laplacian_P2 (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : laplacian (frow P2) g = 0 := by
  show lie expH (lie expH (frow P2)) g + lie expE (lie expE (frow P2)) g
    + lie expF (lie expF (frow P2)) g = 0
  rw [lieH_P2, lieE_P2, lieF_P2, lieH_Z2, lieE_SA, lieF_SB] <;> norm_num

theorem casimir_P2 : casimir (frow P2) (expE 1) ≠ 0 := by
  show (1 / 2) * lie expH (lie expH (frow P2)) (expE 1) + lie expE (lie expF (frow P2)) (expE 1)
    + lie expF (lie expE (frow P2)) (expE 1) ≠ 0
  rw [lieH_P2, lieE_P2, lieF_P2, lieH_Z2, lieE_SB, lieF_SA, e00, e01] <;> norm_num

/-! Smoothness of the two witnesses. -/

theorem cd_e (i j : Fin 2) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun m : Fin 2 → Fin 2 → ℝ => m i j) := by
  first
  | exact contDiff_apply_apply ℝ ℝ i j
  | fun_prop

theorem cd1 {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun m : Fin 2 → Fin 2 → ℝ => 1 / (m 0 0 ^ 2 + m 0 1 ^ 2))
      {m | m 0 0 ^ 2 + m 0 1 ^ 2 ≠ 0} := by
  have h0 : ContDiff ℝ n (fun m : Fin 2 → Fin 2 → ℝ => m 0 0 ^ 2 + m 0 1 ^ 2) :=
    ((cd_e 0 0).pow 2).add ((cd_e 0 1).pow 2)
  exact (contDiffOn_const (c := (1:ℝ))).fun_div h0.contDiffOn (fun m hm => hm)

theorem cd2 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun m : Fin 2 → Fin 2 → ℝ => m 0 0 * m 0 1) :=
  (cd_e 0 0).mul (cd_e 0 1)

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_237077.main := by
  refine ⟨⟨fun m => 1 / (m 0 0 ^ 2 + m 0 1 ^ 2), Sol.cd1, fun g => Sol.casimir_P1 g, 1,
      Sol.laplacian_P1_one⟩,
    ⟨fun m => m 0 0 * m 0 1, Sol.cd2, fun g => Sol.laplacian_P2 g, OMA.S_mo_237077.expE 1,
      Sol.casimir_P2⟩⟩
