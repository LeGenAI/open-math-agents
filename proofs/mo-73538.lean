import OMAStatements.S_mo_73538

namespace PolynomialHessianProof

open OMA.S_mo_73538
open MvPolynomial

private theorem eval_pderiv_X_sum (y v : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i, v i * eval y (pderiv i (X j))) = v j := by
  calc
    _ = v j * eval y (pderiv j (X j)) := by
      refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_
      intro i _ hij
      simp only [pderiv_X_of_ne hij.symm, map_zero, mul_zero]
    _ = v j := by simp only [pderiv_X_self, map_one, mul_one]

private theorem hasDerivAt_line (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (x + s • v) p)
      (∑ i, v i * eval (x + t • v) (pderiv i p)) t := by
  refine MvPolynomial.induction_on (motive := fun q =>
    HasDerivAt (fun s : ℝ => eval (x + s • v) q)
      (∑ i, v i * eval (x + t • v) (pderiv i q)) t) p ?_ ?_ ?_
  · intro c
    simpa only [eval_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero] using
      hasDerivAt_const t c
  · intro p q hp hq
    simpa only [eval_add, Derivation.map_add, mul_add, Finset.sum_add_distrib] using
      hp.fun_add hq
  · intro p j hp
    have hx : HasDerivAt (fun s : ℝ => (x + s • v) j) (v j) t := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
        ((hasDerivAt_id' t).mul_const (v j)).const_add (x j)
    have hprod :
        (∑ i, v i * eval (x + t • v) (pderiv i (p * X j))) =
          (∑ i, v i * eval (x + t • v) (pderiv i p)) * (x + t • v) j +
            eval (x + t • v) p * v j := by
      rw [← eval_pderiv_X_sum (x + t • v) v j, Finset.sum_mul, Finset.mul_sum]
      simp only [pderiv_mul, eval_add, eval_mul, eval_X, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      all_goals
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    simpa only [eval_mul, eval_X, hprod] using hp.fun_mul hx

private theorem hasDerivAt_line_deriv (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ => eval (x + s • v) p))
      (∑ i, ∑ j, v i * v j * eval (x + t • v) (pderiv i (pderiv j p))) t := by
  let q : MvPolynomial (Fin 3) ℝ := ∑ j, C (v j) * pderiv j p
  have hq : deriv (fun s : ℝ => eval (x + s • v) p) =
      fun s : ℝ => eval (x + s • v) q := by
    funext s
    simp only [(hasDerivAt_line p x v s).deriv, q, eval_sum, eval_mul, eval_C]
  rw [hq]
  simpa only [q, map_sum, pderiv_C_mul, eval_mul, eval_C, Finset.mul_sum, mul_assoc] using
    hasDerivAt_line q x v t

private theorem convexOn_iff_lines (F : (Fin 3 → ℝ) → ℝ) :
    ConvexOn ℝ Set.univ F ↔
      ∀ x v : Fin 3 → ℝ, ConvexOn ℝ Set.univ (fun t : ℝ => F (x + t • v)) := by
  constructor
  · intro h x v
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have hcomb : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
      calc
        _ = (a + b) • x + (a • s + b • t) • v := by rw [hab, one_smul]
        _ = _ := by
          simp only [add_smul, smul_add, smul_smul, smul_eq_mul]
          abel
    simpa only [hcomb] using h.2 (Set.mem_univ (x + s • v)) (Set.mem_univ (x + t • v)) ha hb hab
  · intro h
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h01 := (h x (y - x)).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    have ht : a • (0 : ℝ) + b • (1 : ℝ) = b := by
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    have hend : x + (y - x) = y := by abel
    have hparam : x + b • (y - x) = a • x + b • y := by
      calc
        _ = (a + b) • x + b • (y - x) := by rw [hab, one_smul]
        _ = _ := by
          rw [add_smul, smul_sub]
          abel
    simpa only [ht, zero_smul, add_zero, one_smul, hend, hparam] using h01

theorem main_proof : ∀ f : MvPolynomial (Fin 3) ℝ,
    ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ => MvPolynomial.eval x f) ↔
      ∀ x v : Fin 3 → ℝ,
        0 ≤ ∑ i, ∑ j, v i * v j * MvPolynomial.eval x (pderiv i (pderiv j f)) := by
  intro f
  rw [convexOn_iff_lines]
  constructor
  · intro h x v
    have hd : Differentiable ℝ (fun t : ℝ => eval (x + t • v) f) :=
      fun t => (hasDerivAt_line f x v t).differentiableAt
    have hm := monotoneOn_univ.mp ((h x v).monotoneOn_deriv (fun t _ => hd t))
    have hn := (hasDerivAt_line_deriv f x v 0).nonneg_of_monotone hm
    simpa only [zero_smul, add_zero] using hn
  · intro h x v
    apply convexOn_univ_of_deriv2_nonneg
    · exact fun t => (hasDerivAt_line f x v t).differentiableAt
    · exact fun t => (hasDerivAt_line_deriv f x v t).differentiableAt
    · intro t
      change 0 ≤ deriv (deriv (fun s : ℝ => eval (x + s • v) f)) t
      rw [(hasDerivAt_line_deriv f x v t).deriv]
      exact h (x + t • v) v

end PolynomialHessianProof

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := PolynomialHessianProof.main_proof
