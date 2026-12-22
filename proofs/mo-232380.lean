import OMAStatements.S_mo_232380
import Mathlib

namespace Sol

open OMA.S_mo_232380 Polynomial

universe u

section Infra

variable {K : Type u} [Field K]

/-- Substitute a matrix of univariate polynomials into a matrix of polynomials. -/
noncomputable def evP {n d : ℕ} (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (M : Matrix (Fin n) (Fin n) K[X]) : Matrix (Fin d) (Fin d) K[X] :=
  fun r c => MvPolynomial.eval₂ Polynomial.C (fun p : Fin n × Fin n => M p.1 p.2) (P r c)

/-- The affine line `A + t Y`. -/
noncomputable def lineM {n : ℕ} (A Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K[X] :=
  fun i j => C (A i j) + C (Y i j) * X

/-- The curve `1 + t^2 W`. -/
noncomputable def sqM {n : ℕ} (W : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K[X] :=
  fun i j => C ((1 : Matrix (Fin n) (Fin n) K) i j) + C (W i j) * X ^ 2

/-- Coefficient matrix. -/
noncomputable def cf {a b : ℕ} (k : ℕ) (F : Matrix (Fin a) (Fin b) K[X]) :
    Matrix (Fin a) (Fin b) K :=
  fun i j => (F i j).coeff k

theorem eval_eval₂C {n : ℕ} (t : K) (g : Fin n × Fin n → K[X])
    (p : MvPolynomial (Fin n × Fin n) K) :
    (MvPolynomial.eval₂ C g p).eval t = MvPolynomial.eval (fun ij => (g ij).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, hp]

theorem evP_eval {n d : ℕ} (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (M : Matrix (Fin n) (Fin n) K[X]) (t : K) :
    (evP P M).map (eval t) = evalMat P (M.map (eval t)) := by
  ext r c
  simp only [Matrix.map_apply, evP, evalMat]
  rw [eval_eval₂C]

theorem pm_ext [Infinite K] {a b : ℕ} {F G : Matrix (Fin a) (Fin b) K[X]}
    (h : ∀ t : K, F.map (eval t) = G.map (eval t)) : F = G := by
  ext i j : 1
  apply Polynomial.funext
  intro t
  have := congrFun (congrFun (h t) i) j
  simpa using this

theorem map_eval_mul {a b c : ℕ} (F : Matrix (Fin a) (Fin b) K[X])
    (G : Matrix (Fin b) (Fin c) K[X]) (t : K) :
    (F * G).map (eval t) = F.map (eval t) * G.map (eval t) := by
  ext i j
  simp [Matrix.mul_apply, eval_finset_sum]

theorem map_eval_C {a b : ℕ} (A : Matrix (Fin a) (Fin b) K) (t : K) :
    (A.map C).map (eval t) = A := by
  ext i j; simp

theorem map_eval_sub {a b : ℕ} (F G : Matrix (Fin a) (Fin b) K[X]) (t : K) :
    (F - G).map (eval t) = F.map (eval t) - G.map (eval t) := by
  ext i j; simp

theorem map_eval_zero {a b : ℕ} (t : K) :
    (0 : Matrix (Fin a) (Fin b) K[X]).map (eval t) = 0 := by
  ext i j; simp

theorem evP_mul [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d)
    (M N : Matrix (Fin n) (Fin n) K[X]) :
    evP ρ.poly (M * N) = evP ρ.poly M * evP ρ.poly N := by
  apply pm_ext
  intro t
  rw [map_eval_mul, evP_eval, evP_eval, evP_eval, map_eval_mul, ρ.eval_mul]

theorem lineM_eval {n : ℕ} (A Y : Matrix (Fin n) (Fin n) K) (t : K) :
    (lineM A Y).map (eval t) = A + t • Y := by
  ext i j
  simp only [lineM, Matrix.map_apply, eval_add, eval_C, eval_mul, eval_X, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem sqM_eval {n : ℕ} (W : Matrix (Fin n) (Fin n) K) (t : K) :
    (sqM W).map (eval t) = 1 + t ^ 2 • W := by
  ext i j
  simp only [sqM, Matrix.map_apply, eval_add, eval_C, eval_mul, eval_pow, eval_X,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! Coefficient matrices. -/

theorem cf_mul {a b c : ℕ} (k : ℕ) (F : Matrix (Fin a) (Fin b) K[X])
    (G : Matrix (Fin b) (Fin c) K[X]) :
    cf k (F * G) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, cf x.1 F * cf x.2 G := by
  ext i j
  simp only [cf, Matrix.mul_apply, finsetSum_coeff, coeff_mul, Matrix.sum_apply]
  exact Finset.sum_comm

theorem cf_mul_zero {a b c : ℕ} (F : Matrix (Fin a) (Fin b) K[X])
    (G : Matrix (Fin b) (Fin c) K[X]) : cf 0 (F * G) = cf 0 F * cf 0 G := by
  rw [cf_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem cf_mul_one {a b c : ℕ} (F : Matrix (Fin a) (Fin b) K[X])
    (G : Matrix (Fin b) (Fin c) K[X]) :
    cf 1 (F * G) = cf 0 F * cf 1 G + cf 1 F * cf 0 G := by
  rw [cf_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem cf_mul_two {a b c : ℕ} (F : Matrix (Fin a) (Fin b) K[X])
    (G : Matrix (Fin b) (Fin c) K[X]) :
    cf 2 (F * G) = cf 0 F * cf 2 G + cf 1 F * cf 1 G + cf 2 F * cf 0 G := by
  rw [cf_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem cf_sub {a b : ℕ} (k : ℕ) (F G : Matrix (Fin a) (Fin b) K[X]) :
    cf k (F - G) = cf k F - cf k G := by
  ext i j; simp [cf]

theorem cf_zero_mat {a b : ℕ} (k : ℕ) : cf k (0 : Matrix (Fin a) (Fin b) K[X]) = 0 := by
  ext i j; simp [cf]

theorem cf_mul_C {a b c : ℕ} (k : ℕ) (F : Matrix (Fin a) (Fin b) K[X])
    (A : Matrix (Fin b) (Fin c) K) : cf k (F * A.map C) = cf k F * A := by
  ext i j; simp [cf, Matrix.mul_apply, finsetSum_coeff, coeff_mul_C]

theorem cf_C_mul {a b c : ℕ} (k : ℕ) (A : Matrix (Fin a) (Fin b) K)
    (F : Matrix (Fin b) (Fin c) K[X]) : cf k (A.map C * F) = A * cf k F := by
  ext i j; simp [cf, Matrix.mul_apply, finsetSum_coeff, coeff_C_mul]

theorem cf_zero_eq {a b : ℕ} (F : Matrix (Fin a) (Fin b) K[X]) : cf 0 F = F.map (eval 0) := by
  ext i j; exact coeff_zero_eq_eval_zero _

theorem cf_zero_evP {n d : ℕ} (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (M : Matrix (Fin n) (Fin n) K[X]) : cf 0 (evP P M) = evalMat P (cf 0 M) := by
  rw [cf_zero_eq, cf_zero_eq, evP_eval]

theorem cf_lineM_zero {n : ℕ} (A Y : Matrix (Fin n) (Fin n) K) : cf 0 (lineM A Y) = A := by
  ext i j; simp [cf, lineM, coeff_C, coeff_X]

theorem cf_lineM_one {n : ℕ} (A Y : Matrix (Fin n) (Fin n) K) : cf 1 (lineM A Y) = Y := by
  ext i j; simp [cf, lineM, coeff_C, coeff_X]

theorem cf_lineM_two {n : ℕ} (A Y : Matrix (Fin n) (Fin n) K) : cf 2 (lineM A Y) = 0 := by
  ext i j; simp [cf, lineM, coeff_C, coeff_X]

theorem cf_sqM_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) K) : cf 0 (sqM W) = 1 := by
  ext i j; simp [cf, sqM, coeff_C, coeff_C_mul_X_pow]

theorem cf_sqM_one {n : ℕ} (W : Matrix (Fin n) (Fin n) K) : cf 1 (sqM W) = 0 := by
  ext i j; simp [cf, sqM, coeff_C, coeff_C_mul_X_pow]

theorem cf_sqM_two {n : ℕ} (W : Matrix (Fin n) (Fin n) K) : cf 2 (sqM W) = W := by
  ext i j; simp [cf, sqM, coeff_C, coeff_C_mul_X_pow]

/-! Jet lemma. -/

theorem evP_dvd {n d : ℕ} (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (M N : Matrix (Fin n) (Fin n) K[X]) (m : ℕ) (h : ∀ i j, X ^ m ∣ M i j - N i j)
    (r c : Fin d) : X ^ m ∣ evP P M r c - evP P N r c := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  simp only [evP]
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext ij
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h ij.1 ij.2))

theorem cf_evP_congr {n d : ℕ} (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (M N : Matrix (Fin n) (Fin n) K[X]) (m : ℕ) (h : ∀ k < m, cf k M = cf k N) :
    ∀ k < m, cf k (evP P M) = cf k (evP P N) := by
  have hd : ∀ i j, X ^ m ∣ M i j - N i j := by
    intro i j
    rw [X_pow_dvd_iff]
    intro k hk
    have := congrFun (congrFun (h k hk) i) j
    simp only [cf] at this
    rw [coeff_sub, this, sub_self]
  intro k hk
  ext r c
  have := (X_pow_dvd_iff.mp (evP_dvd P M N m hd r c)) k hk
  rw [coeff_sub, sub_eq_zero] at this
  exact this

end Infra

section Rep

variable {K : Type u} [Field K]

theorem diffRep_eq {n d : ℕ} (ρ : PolyGLRep K n d) (Y : Matrix (Fin n) (Fin n) K) :
    diffRep ρ Y = cf 1 (evP ρ.poly (lineM 1 Y)) := rfl

theorem cf0_Phi {n d : ℕ} (ρ : PolyGLRep K n d) (Y : Matrix (Fin n) (Fin n) K) :
    cf 0 (evP ρ.poly (lineM 1 Y)) = 1 := by
  rw [cf_zero_evP, cf_lineM_zero, ρ.eval_one]

theorem phi_add [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (Y Z : Matrix (Fin n) (Fin n) K) :
    cf 1 (evP ρ.poly (lineM 1 (Y + Z))) =
      cf 1 (evP ρ.poly (lineM 1 Y)) + cf 1 (evP ρ.poly (lineM 1 Z)) := by
  have hc : ∀ k < 2, cf k (lineM 1 (Y + Z)) = cf k (lineM 1 Y * lineM 1 Z) := by
    intro k hk
    interval_cases k
    · simp only [cf_mul_zero, cf_lineM_zero, one_mul]
    · simp only [cf_mul_one, cf_lineM_zero, cf_lineM_one, one_mul, mul_one]
      abel
  rw [cf_evP_congr ρ.poly _ _ 2 hc 1 (by norm_num), evP_mul, cf_mul_one, cf0_Phi, cf0_Phi,
    one_mul, mul_one]
  abel

theorem phi_sub [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (A B : Matrix (Fin n) (Fin n) K) :
    cf 1 (evP ρ.poly (lineM 1 (A - B))) =
      cf 1 (evP ρ.poly (lineM 1 A)) - cf 1 (evP ρ.poly (lineM 1 B)) := by
  have h := phi_add ρ (A - B) B
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem phi_smul [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (c : K)
    (Y : Matrix (Fin n) (Fin n) K) :
    cf 1 (evP ρ.poly (lineM 1 (c • Y))) = c • cf 1 (evP ρ.poly (lineM 1 Y)) := by
  have h : evP ρ.poly (lineM 1 (c • Y)) =
      (evP ρ.poly (lineM 1 Y)).map (fun f => f.comp (C c * X)) := by
    apply pm_ext
    intro t
    have e : ((evP ρ.poly (lineM 1 Y)).map (fun f => f.comp (C c * X))).map (eval t) =
        (evP ρ.poly (lineM 1 Y)).map (eval (c * t)) := by
      ext i j
      simp only [Matrix.map_apply, eval_comp, eval_mul, eval_C, eval_X]
    rw [e, evP_eval, evP_eval, lineM_eval, lineM_eval, smul_smul, mul_comm c t]
  rw [h]
  ext i j
  simp only [cf, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, comp_C_mul_X_coeff, pow_one]
  ring

theorem evP_sqM [Infinite K] {n d : ℕ}
    (P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin n) K))
    (W : Matrix (Fin n) (Fin n) K) :
    evP P (sqM W) = (evP P (lineM 1 W)).map (expand K 2) := by
  apply pm_ext
  intro t
  have e : ((evP P (lineM 1 W)).map (expand K 2)).map (eval t) =
      (evP P (lineM 1 W)).map (eval (t ^ 2)) := by
    ext i j
    simp only [Matrix.map_apply]
    exact expand_eval 2 _ t
  rw [e, evP_eval, evP_eval, lineM_eval, sqM_eval]

theorem cf_expand_one {a b : ℕ} (F : Matrix (Fin a) (Fin b) K[X]) :
    cf 1 (F.map (expand K 2)) = 0 := by
  ext i j
  simp only [cf, Matrix.map_apply, Matrix.zero_apply]
  rw [coeff_expand (by norm_num)]
  norm_num

theorem cf_expand_two {a b : ℕ} (F : Matrix (Fin a) (Fin b) K[X]) :
    cf 2 (F.map (expand K 2)) = cf 1 F := by
  ext i j
  simp only [cf, Matrix.map_apply]
  rw [coeff_expand (by norm_num)]
  norm_num

theorem cf0_S {n d : ℕ} (ρ : PolyGLRep K n d) (W : Matrix (Fin n) (Fin n) K) :
    cf 0 (evP ρ.poly (sqM W)) = 1 := by
  rw [cf_zero_evP, cf_sqM_zero, ρ.eval_one]

theorem cf1_S [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (W : Matrix (Fin n) (Fin n) K) :
    cf 1 (evP ρ.poly (sqM W)) = 0 := by
  rw [evP_sqM, cf_expand_one]

theorem cf2_S [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (W : Matrix (Fin n) (Fin n) K) :
    cf 2 (evP ρ.poly (sqM W)) = cf 1 (evP ρ.poly (lineM 1 W)) := by
  rw [evP_sqM, cf_expand_two]

theorem phi_bracket_aux [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d)
    (Y Z : Matrix (Fin n) (Fin n) K) :
    cf 2 (evP ρ.poly (lineM 1 Z)) + cf 1 (evP ρ.poly (lineM 1 Y)) * cf 1 (evP ρ.poly (lineM 1 Z))
      + cf 2 (evP ρ.poly (lineM 1 Y)) =
      cf 1 (evP ρ.poly (lineM 1 (Y * Z))) + cf 2 (evP ρ.poly (lineM 1 (Y + Z))) := by
  have hc : ∀ k < 3, cf k (lineM 1 Y * lineM 1 Z) = cf k (lineM 1 (Y + Z) * sqM (Y * Z)) := by
    intro k hk
    interval_cases k
    · simp only [cf_mul_zero, cf_lineM_zero, cf_sqM_zero]
    · simp only [cf_mul_one, cf_lineM_zero, cf_lineM_one, cf_sqM_zero, cf_sqM_one, one_mul,
        mul_one, mul_zero, zero_add]
      abel
    · simp only [cf_mul_two, cf_lineM_zero, cf_lineM_one, cf_lineM_two, cf_sqM_zero, cf_sqM_one,
        cf_sqM_two, one_mul, mul_one, mul_zero, zero_mul, zero_add, add_zero]
  have h := cf_evP_congr ρ.poly _ _ 3 hc 2 (by norm_num)
  rw [evP_mul, evP_mul, cf_mul_two, cf_mul_two] at h
  simp only [cf0_Phi, cf0_S, cf1_S, cf2_S, one_mul, mul_one, mul_zero, add_zero] at h
  exact h

theorem diffRep_add [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d)
    (Y Z : Matrix (Fin n) (Fin n) K) : diffRep ρ (Y + Z) = diffRep ρ Y + diffRep ρ Z :=
  phi_add ρ Y Z

theorem diffRep_smul [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (c : K)
    (Y : Matrix (Fin n) (Fin n) K) : diffRep ρ (c • Y) = c • diffRep ρ Y :=
  phi_smul ρ c Y

theorem diffRep_bracket [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d)
    (Y Z : Matrix (Fin n) (Fin n) K) :
    diffRep ρ (matBracket Y Z) = matBracket (diffRep ρ Y) (diffRep ρ Z) := by
  have h1 := phi_bracket_aux ρ Y Z
  have h2 := phi_bracket_aux ρ Z Y
  rw [add_comm Z Y] at h2
  have e1 := eq_sub_of_add_eq h1.symm
  have e2 := eq_sub_of_add_eq h2.symm
  have hs := phi_sub ρ (Y * Z) (Z * Y)
  simp only [matBracket, diffRep_eq]
  rw [hs, e1, e2]
  abel

end Rep

section Hard

variable {K : Type u} [Field K]

theorem coeff_one_comp (f : K[X]) (s c : K) :
    (f.comp (C s + C c * X)).coeff 1 = c * f.derivative.eval s := by
  have h : f.comp (C s + C c * X) = (taylor s f).comp (C c * X) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  rw [h, comp_C_mul_X_coeff, taylor_coeff_one, pow_one, mul_comm]

theorem one_add_smul_mul {n : ℕ} (Y : Matrix (Fin n) (Fin n) K) (lam s t : K)
    (hY : Y * Y = lam • Y) :
    (1 + s • Y) * (1 + t • Y) = 1 + (s + (1 + lam * s) * t) • Y := by
  have e : (s • Y) * (t • Y) = (s * t * lam) • Y := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hY, smul_smul, smul_smul]
  simp only [add_mul, mul_add, e, one_mul, mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem phi_shift [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (Y : Matrix (Fin n) (Fin n) K)
    (lam s : K) (hY : Y * Y = lam • Y) :
    (evP ρ.poly (lineM 1 Y)).map (fun f => f.comp (C s + C (1 + lam * s) * X)) =
      (ρ.act (1 + s • Y)).map C * evP ρ.poly (lineM 1 Y) := by
  apply pm_ext
  intro t
  simp only [PolyGLRep.act]
  have e1 : ((evP ρ.poly (lineM 1 Y)).map (fun f => f.comp (C s + C (1 + lam * s) * X))).map
      (eval t) = (evP ρ.poly (lineM 1 Y)).map (eval (s + (1 + lam * s) * t)) := by
    ext i j
    simp only [Matrix.map_apply, eval_comp, eval_add, eval_mul, eval_C, eval_X]
  rw [e1, map_eval_mul, map_eval_C, evP_eval, evP_eval, lineM_eval, lineM_eval,
    ← ρ.eval_mul, one_add_smul_mul Y lam s t hY]

theorem phi_deriv [Infinite K] {n d : ℕ} (ρ : PolyGLRep K n d) (Y : Matrix (Fin n) (Fin n) K)
    (lam s : K) (hY : Y * Y = lam • Y) :
    (1 + lam * s) • (evP ρ.poly (lineM 1 Y)).map (fun f => f.derivative.eval s) =
      ρ.act (1 + s • Y) * cf 1 (evP ρ.poly (lineM 1 Y)) := by
  have h := congrArg (cf 1) (phi_shift ρ Y lam s hY)
  rw [cf_C_mul] at h
  rw [← h]
  ext i j
  simp only [cf, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, coeff_one_comp]

theorem coeff_X_mul_deriv (g : K[X]) (k : ℕ) (hg : g.coeff k = 0) :
    (X * derivative g).coeff k = 0 := by
  cases k with
  | zero => exact coeff_X_mul_zero _
  | succ j => rw [coeff_X_mul, coeff_derivative, hg, zero_mul]

theorem ode_zero [CharZero K] {a b : ℕ} (Ψ : Matrix (Fin a) (Fin b) K[X])
    (H : Matrix (Fin b) (Fin b) K) (lam : K) (h0 : cf 0 Ψ = 0)
    (h : ∀ s : K, (1 + lam * s) • Ψ.map (fun f => f.derivative.eval s) = Ψ.map (eval s) * H) :
    Ψ = 0 := by
  have hpoly : ∀ r c, (1 + C lam * X) * derivative (Ψ r c) = ∑ k, Ψ r k * C (H k c) := by
    intro r c
    apply Polynomial.funext
    intro s
    have e := congrFun (congrFun (h s) r) c
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, smul_eq_mul] at e
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_X, eval_finset_sum]
    exact e
  have hk : ∀ k : ℕ, ∀ r c, (Ψ r c).coeff k = 0 := by
    intro k
    induction k with
    | zero => intro r c; exact congrFun (congrFun h0 r) c
    | succ k ih =>
      intro r c
      have hX := coeff_X_mul_deriv (Ψ r c) k (ih r c)
      have e := congrArg (fun p => p.coeff k) (hpoly r c)
      simp only [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, hX, mul_zero, add_zero,
        coeff_derivative, finsetSum_coeff, coeff_mul_C, ih, zero_mul,
        Finset.sum_const_zero] at e
      rcases mul_eq_zero.mp e with h1 | h1
      · exact h1
      · exact absurd h1 (Nat.cast_add_one_ne_zero k)
  ext r c : 1
  rw [Matrix.zero_apply]
  ext k
  rw [hk k r c, coeff_zero]

/-- `ρW(1 + tY) T - T ρV(1 + tY)` as a polynomial matrix. -/
noncomputable def psiM {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d₂) (Fin d₁) K[X] :=
  evP ρW.poly (lineM 1 Y) * T.map C - T.map C * evP ρV.poly (lineM 1 Y)

theorem psiM_eval {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) (t : K) :
    (psiM ρV ρW T Y).map (eval t) = ρW.act (1 + t • Y) * T - T * ρV.act (1 + t • Y) := by
  simp only [psiM, PolyGLRep.act]
  rw [map_eval_sub, map_eval_mul, map_eval_mul, map_eval_C, evP_eval, evP_eval, lineM_eval]

theorem cf_psi_zero {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) :
    cf 0 (psiM ρV ρW T Y) = 0 := by
  simp only [psiM, cf_sub, cf_mul_C, cf_C_mul, cf0_Phi, Matrix.one_mul, Matrix.mul_one, sub_self]

theorem cf_psi_one {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) :
    cf 1 (psiM ρV ρW T Y) = diffRep ρW Y * T - T * diffRep ρV Y := by
  simp only [psiM, cf_sub, cf_mul_C, cf_C_mul, diffRep_eq]

theorem mapD_sub {a b : ℕ} (F G : Matrix (Fin a) (Fin b) K[X]) (s : K) :
    (F - G).map (fun f => f.derivative.eval s) =
      F.map (fun f => f.derivative.eval s) - G.map (fun f => f.derivative.eval s) := by
  ext i j; simp

theorem mapD_mulC {a b c : ℕ} (F : Matrix (Fin a) (Fin b) K[X]) (A : Matrix (Fin b) (Fin c) K)
    (s : K) :
    (F * A.map C).map (fun f => f.derivative.eval s) =
      F.map (fun f => f.derivative.eval s) * A := by
  ext i j; simp [Matrix.mul_apply, eval_finset_sum]

theorem mapD_Cmul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) K) (F : Matrix (Fin b) (Fin c) K[X])
    (s : K) :
    (A.map C * F).map (fun f => f.derivative.eval s) =
      A * F.map (fun f => f.derivative.eval s) := by
  ext i j; simp [Matrix.mul_apply, eval_finset_sum]

theorem psi_ode [Infinite K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) (lam : K)
    (hY : Y * Y = lam • Y)
    (hT : cf 1 (evP ρW.poly (lineM 1 Y)) * T = T * cf 1 (evP ρV.poly (lineM 1 Y))) (s : K) :
    (1 + lam * s) • (psiM ρV ρW T Y).map (fun f => f.derivative.eval s) =
      (psiM ρV ρW T Y).map (eval s) * cf 1 (evP ρV.poly (lineM 1 Y)) := by
  rw [psiM_eval]
  simp only [psiM]
  rw [mapD_sub, mapD_mulC, mapD_Cmul, smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
    phi_deriv ρW Y lam s hY, phi_deriv ρV Y lam s hY, Matrix.mul_assoc (ρW.act (1 + s • Y)), hT,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

/-- Equivariance at a single matrix. -/
def EqvAt {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (g : Matrix (Fin n) (Fin n) K) : Prop :=
  ρW.act g * T = T * ρV.act g

theorem equiv_line [CharZero K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) (lam : K)
    (hY : Y * Y = lam • Y) (hT : diffRep ρW Y * T = T * diffRep ρV Y) (s : K) :
    EqvAt ρV ρW T (1 + s • Y) := by
  have h0 : psiM ρV ρW T Y = 0 :=
    ode_zero _ _ lam (cf_psi_zero ρV ρW T Y) (fun s => psi_ode ρV ρW T Y lam hY hT s)
  have h := psiM_eval ρV ρW T Y s
  rw [h0, map_eval_zero] at h
  exact sub_eq_zero.mp h.symm

theorem eqv_one {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) : EqvAt ρV ρW T 1 := by
  unfold EqvAt PolyGLRep.act
  rw [ρV.eval_one, ρW.eval_one, Matrix.one_mul, Matrix.mul_one]

theorem eqv_mul {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) {a b : Matrix (Fin n) (Fin n) K}
    (ha : EqvAt ρV ρW T a) (hb : EqvAt ρV ρW T b) : EqvAt ρV ρW T (a * b) := by
  unfold EqvAt PolyGLRep.act at *
  rw [ρV.eval_mul, ρW.eval_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc (evalMat ρW.poly a) T,
    ha, Matrix.mul_assoc]

theorem matUnit_eq_single {n : ℕ} (i j : Fin n) :
    (matUnit i j : Matrix (Fin n) (Fin n) K) = Matrix.single i j 1 := by
  ext a b
  simp only [matUnit, Matrix.single_apply]
  by_cases h1 : a = i
  · subst h1
    by_cases h2 : b = j
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

theorem transvec_eq {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) K) :
    t.toMatrix = 1 + t.c • matUnit t.i t.j := by
  rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, matUnit_eq_single,
    Matrix.smul_single, smul_eq_mul, mul_one]

theorem matUnit_sq_ne {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (matUnit i j : Matrix (Fin n) (Fin n) K) * matUnit i j = (0 : K) • matUnit i j := by
  rw [zero_smul, matUnit_eq_single]
  simp [Ne.symm h]

theorem matUnit_sq_diag {n : ℕ} (j : Fin n) :
    (matUnit j j : Matrix (Fin n) (Fin n) K) * matUnit j j = (1 : K) • matUnit j j := by
  rw [one_smul, matUnit_eq_single, Matrix.single_mul_single_same, mul_one]

theorem eqv_diag {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K)
    (hdiag : ∀ (j : Fin n) (s : K), EqvAt ρV ρW T (1 + s • matUnit j j)) (D : Fin n → K) :
    EqvAt ρV ρW T (Matrix.diagonal D) := by
  have key : ∀ S : Finset (Fin n),
      EqvAt ρV ρW T (Matrix.diagonal (fun i => if i ∈ S then D i else 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : (Matrix.diagonal (fun i => if i ∈ (∅ : Finset (Fin n)) then D i else 1)) = 1 := by
        simp
      rw [e]; exact eqv_one ρV ρW T
    | insert j S hj ih =>
      have e1 : (1 : Matrix (Fin n) (Fin n) K) + (D j - 1) • matUnit j j =
          Matrix.diagonal (fun i => if i = j then D j else 1) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.one_apply,
          Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          by_cases haj : a = j
          · subst haj; simp
          · simp [haj]
        · by_cases haj : a = j
          · subst haj; simp [hab, Ne.symm hab]
          · simp [hab, haj]
      have e2 : Matrix.diagonal (fun i => if i ∈ insert j S then D i else 1) =
          Matrix.diagonal (fun i => if i ∈ S then D i else 1) *
            Matrix.diagonal (fun i => if i = j then D j else 1) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp [hi, Finset.mem_insert]
      rw [e2, ← e1]
      exact eqv_mul ρV ρW T ih (hdiag j (D j - 1))
  have := key Finset.univ
  simpa using this

theorem eqv_of_units [CharZero K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁)
    (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (h : ∀ i j : Fin n, diffRep ρW (matUnit i j) * T = T * diffRep ρV (matUnit i j))
    (g : Matrix (Fin n) (Fin n) K) : EqvAt ρV ρW T g := by
  have htr : ∀ t : Matrix.TransvectionStruct (Fin n) K, EqvAt ρV ρW T t.toMatrix := by
    intro t
    rw [transvec_eq]
    exact equiv_line ρV ρW T (matUnit t.i t.j) 0 (matUnit_sq_ne t.i t.j t.hij) (h t.i t.j) t.c
  have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin n) K),
      EqvAt ρV ρW T (L.map Matrix.TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => rw [List.map_nil, List.prod_nil]; exact eqv_one ρV ρW T
    | cons t L ih => rw [List.map_cons, List.prod_cons]; exact eqv_mul ρV ρW T (htr t) ih
  have hdiag : ∀ (j : Fin n) (s : K), EqvAt ρV ρW T (1 + s • matUnit j j) := fun j s =>
    equiv_line ρV ρW T (matUnit j j) 1 (matUnit_sq_diag j) (h j j) s
  obtain ⟨L, L', D, hg⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g
  rw [hg]
  exact eqv_mul ρV ρW T (eqv_mul ρV ρW T (hlist L) (eqv_diag ρV ρW T hdiag D)) (hlist L')

theorem gl_to_lie [CharZero K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (hT : IsGLEquivariant ρV ρW T) :
    IsLieEquivariant ρV ρW T := by
  intro Y
  have hPe : ∀ t : K, ((lineM 1 Y).det).eval t = (1 + t • Y).det := by
    intro t
    have h := RingHom.map_det (evalRingHom t) (lineM 1 Y)
    rw [coe_evalRingHom] at h
    rw [h, RingHom.mapMatrix_apply, coe_evalRingHom, lineM_eval]
  have hP0 : (lineM 1 Y).det ≠ 0 := by
    intro h
    have h0 := hPe 0
    rw [h, eval_zero, zero_smul, add_zero, Matrix.det_one] at h0
    exact zero_ne_one h0
  have hzero : psiM ρV ρW T Y = 0 := by
    ext r c : 1
    rw [Matrix.zero_apply]
    have hmul : psiM ρV ρW T Y r c * (lineM 1 Y).det = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro t
      rw [eval_mul]
      by_cases ht : ((lineM 1 Y).det).eval t = 0
      · rw [ht, mul_zero]
      · have hu : IsUnit (1 + t • Y).det := by
          rw [← hPe]; exact isUnit_iff_ne_zero.mpr ht
        have hinv : IsInvertible (1 + t • Y) :=
          ⟨(1 + t • Y)⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩
        have h2 := psiM_eval ρV ρW T Y t
        rw [hT _ hinv, sub_self] at h2
        have h3 := congrFun (congrFun h2 r) c
        rw [Matrix.map_apply, Matrix.zero_apply] at h3
        rw [h3, zero_mul]
    exact (mul_eq_zero.mp hmul).resolve_right hP0
  have h1 := cf_psi_one ρV ρW T Y
  rw [hzero, cf_zero_mat] at h1
  exact sub_eq_zero.mp h1.symm

/-- Intertwining a single Lie algebra element. -/
def IntAt {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y : Matrix (Fin n) (Fin n) K) : Prop :=
  diffRep ρW Y * T = T * diffRep ρV Y

theorem int_bracket [Infinite K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (T : Matrix (Fin d₂) (Fin d₁) K) (Y Z : Matrix (Fin n) (Fin n) K)
    (hY : IntAt ρV ρW T Y) (hZ : IntAt ρV ρW T Z) : IntAt ρV ρW T (matBracket Y Z) := by
  unfold IntAt at *
  rw [diffRep_bracket ρW, diffRep_bracket ρV]
  simp only [matBracket]
  have e1 : diffRep ρW Y * diffRep ρW Z * T = T * (diffRep ρV Y * diffRep ρV Z) := by
    rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc (diffRep ρW Y) T, hY, Matrix.mul_assoc]
  have e2 : diffRep ρW Z * diffRep ρW Y * T = T * (diffRep ρV Z * diffRep ρV Y) := by
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc (diffRep ρW Z) T, hZ, Matrix.mul_assoc]
  rw [Matrix.sub_mul, e1, e2, Matrix.mul_sub]

theorem bracket_units {n : ℕ} (i k j : Fin n) (hij : i ≠ j) :
    matBracket (matUnit i k : Matrix (Fin n) (Fin n) K) (matUnit k j) = matUnit i j := by
  simp only [matBracket, matUnit_eq_single]
  rw [Matrix.single_mul_single_same, mul_one]
  simp [Ne.symm hij]

theorem units_of_chev [CharZero K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁)
    (ρW : PolyGLRep K n d₂) (T : Matrix (Fin d₂) (Fin d₁) K)
    (hC : IsChevalleyEquivariant ρV ρW T) (i j : Fin n) : IntAt ρV ρW T (matUnit i j) := by
  obtain ⟨hD, hR, hL⟩ := hC
  have hR' : ∀ a b : Fin n, b.val = a.val + 1 → IntAt ρV ρW T (matUnit a b) := by
    intro a b hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    change b = a + 1 at hab
    subst hab
    exact hR a hb
  have hL' : ∀ a b : Fin n, b.val = a.val + 1 → IntAt ρV ρW T (matUnit b a) := by
    intro a b hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    change b = a + 1 at hab
    subst hab
    exact hL a hb
  have hup : ∀ m : ℕ, ∀ a b : Fin n, b.val = a.val + m + 1 →
      IntAt ρV ρW T (matUnit a b) ∧ IntAt ρV ρW T (matUnit b a) := by
    intro m
    induction m with
    | zero => intro a b hab; exact ⟨hR' a b (by omega), hL' a b (by omega)⟩
    | succ m ih =>
      intro a b hab
      have hbl := b.isLt
      have hc : a.val + m + 1 < n := by omega
      have h1 := ih a ⟨a.val + m + 1, hc⟩ rfl
      have hcb : b.val = (⟨a.val + m + 1, hc⟩ : Fin n).val + 1 := by
        show b.val = a.val + m + 1 + 1
        omega
      have h2r := hR' ⟨a.val + m + 1, hc⟩ b hcb
      have h2l := hL' ⟨a.val + m + 1, hc⟩ b hcb
      have hab' : a ≠ b := by
        intro e
        rw [e] at hab
        omega
      constructor
      · rw [← bracket_units a ⟨a.val + m + 1, hc⟩ b hab']
        exact int_bracket ρV ρW T _ _ h1.1 h2r
      · rw [← bracket_units b ⟨a.val + m + 1, hc⟩ a (Ne.symm hab')]
        exact int_bracket ρV ρW T _ _ h2l h1.2
  rcases lt_trichotomy i j with hij | hij | hij
  · have := Fin.lt_iff_val_lt_val.mp hij
    exact (hup (j.val - i.val - 1) i j (by omega)).1
  · subst hij
    exact hD i
  · have := Fin.lt_iff_val_lt_val.mp hij
    exact (hup (i.val - j.val - 1) j i (by omega)).2

theorem hw_image [CharZero K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (ν : Fin n → K) (v₀ : Fin d₁ → K) (hv : IsHighestWeightVector ρV ν v₀)
    (T : Matrix (Fin d₂) (Fin d₁) K) (hT : IsGLEquivariant ρV ρW T) :
    IsHighestWeightVector ρW ν (Matrix.mulVec T v₀) := by
  have hL := gl_to_lie ρV ρW T hT
  obtain ⟨hv1, hv2⟩ := hv
  unfold IsHighestWeightVector
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [Matrix.mulVec_mulVec, hL _, ← Matrix.mulVec_mulVec, hv1 k, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, hL _, ← Matrix.mulVec_mulVec, hv2 k hk, Matrix.mulVec_zero]

theorem hw_inj [CharZero K] {n d₁ d₂ : ℕ} (ρV : PolyGLRep K n d₁) (ρW : PolyGLRep K n d₂)
    (v₀ : Fin d₁ → K) (hspan : ∀ v : Fin d₁ → K, InLowerSpan ρV v₀ v)
    (T₁ T₂ : Matrix (Fin d₂) (Fin d₁) K) (h1 : IsGLEquivariant ρV ρW T₁)
    (h2 : IsGLEquivariant ρV ρW T₂) (he : Matrix.mulVec T₁ v₀ = Matrix.mulVec T₂ v₀) :
    T₁ = T₂ := by
  have l1 := gl_to_lie ρV ρW T₁ h1
  have l2 := gl_to_lie ρV ρW T₂ h2
  have hS : ∀ v, InLowerSpan ρV v₀ v → Matrix.mulVec (T₁ - T₂) v = 0 := by
    intro v hv
    induction hv with
    | gen => rw [Matrix.sub_mulVec, he, sub_self]
    | add _ _ ihu ihw => rw [Matrix.mulVec_add, ihu, ihw, add_zero]
    | smul c _ ih => rw [Matrix.mulVec_smul, ih, smul_zero]
    | lower k hk _ ih =>
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, ← l1 _, ← l2 _, ← Matrix.mul_sub,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_zero]
  have h0 : T₁ - T₂ = 0 := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [hS v (hspan v), Matrix.zero_mulVec]
  exact sub_eq_zero.mp h0

end Hard

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_232380.main := by
  intro K _ _ n d₁ d₂ ρV ρW
  refine ⟨Sol.diffRep_add ρV, Sol.diffRep_smul ρV, Sol.diffRep_bracket ρV,
    fun T => ⟨Sol.gl_to_lie ρV ρW T, fun hT g _ => Sol.eqv_of_units ρV ρW T (fun i j => hT _) g⟩,
    fun T => ⟨fun hT => ?_, fun hC g _ => Sol.eqv_of_units ρV ρW T (Sol.units_of_chev ρV ρW T hC) g⟩,
    ?_⟩
  · have hL := Sol.gl_to_lie ρV ρW T hT
    unfold OMA.S_mo_232380.IsChevalleyEquivariant
    exact ⟨fun k => hL _, fun k hk => hL _, fun k hk => hL _⟩
  · intro ν v₀ hv hspan
    exact ⟨fun T hT => Sol.hw_image ρV ρW ν v₀ hv T hT,
      fun T₁ T₂ h1 h2 he => Sol.hw_inj ρV ρW v₀ hspan T₁ T₂ h1 h2 he⟩
