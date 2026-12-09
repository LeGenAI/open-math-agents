import OMAStatements.S_mo_334363

namespace LeadingOrderODEProof

open OMA.S_mo_334363

private theorem base_ne_zero (x : ℝ) : 1 + x ^ 2 ≠ 0 := by
  positivity

private theorem hasDerivAt_base (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
  refine ((hasDerivAt_pow 2 x).const_add 1).congr_deriv ?_
  norm_num

private theorem hasDerivAt_weight (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (4 * x * (1 + x ^ 2)) x := by
  refine ((hasDerivAt_base x).pow 2).congr_deriv ?_
  norm_num <;> ring

private theorem differentiable_iteratedDeriv_of_lt_four {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) {n : ℕ} (hn : n < 4) :
    Differentiable ℝ (iteratedDeriv n f) :=
  hf.differentiable_iteratedDeriv n (Nat.cast_lt.mpr hn)

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {n : ℕ}
    (hf : Differentiable ℝ (iteratedDeriv n f)) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf x).hasDerivAt

private noncomputable def weighted (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ 2 * iteratedDeriv 2 f x

private theorem hasDerivAt_weighted {f : ℝ → ℝ}
    (h₂ : Differentiable ℝ (iteratedDeriv 2 f)) (x : ℝ) :
    HasDerivAt (weighted f)
      (4 * x * (1 + x ^ 2) * iteratedDeriv 2 f x +
        (1 + x ^ 2) ^ 2 * iteratedDeriv 3 f x) x :=
  (hasDerivAt_weight x).mul (hasDerivAt_iteratedDeriv h₂ x)

private theorem hasDerivAt_deriv_weighted {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    HasDerivAt (deriv (weighted f)) (L f x) x := by
  have h₂ : Differentiable ℝ (iteratedDeriv 2 f) :=
    differentiable_iteratedDeriv_of_lt_four hf (by decide)
  have h₃ : Differentiable ℝ (iteratedDeriv 3 f) :=
    differentiable_iteratedDeriv_of_lt_four hf (by decide)
  have hderiv : deriv (weighted f) = fun t =>
      4 * t * (1 + t ^ 2) * iteratedDeriv 2 f t +
        (1 + t ^ 2) ^ 2 * iteratedDeriv 3 f t :=
    funext fun t => (hasDerivAt_weighted h₂ t).deriv
  have hweight' : HasDerivAt (fun t : ℝ => 4 * t * (1 + t ^ 2))
      (4 * (1 + 3 * x ^ 2)) x := by
    refine ((hasDerivAt_const_mul (x := x) 4).mul (hasDerivAt_base x)).congr_deriv ?_
    ring
  rw [hderiv]
  refine ((hweight'.mul (hasDerivAt_iteratedDeriv h₂ x)).add
    ((hasDerivAt_weight x).mul (hasDerivAt_iteratedDeriv h₃ x))).congr_deriv ?_
  unfold L
  ring

private theorem affine_of_second_deriv_zero {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hzero : ∀ x, deriv (deriv g) x = 0) :
    ∀ x, g x = deriv g 0 * x + g 0 := by
  have hsub (x : ℝ) : HasDerivAt (fun t => g t - deriv g 0 * t) 0 x := by
    refine ((hg x).hasDerivAt.sub
      (hasDerivAt_const_mul (x := x) (deriv g 0))).congr_deriv ?_
    rw [is_const_of_deriv_eq_zero hg' hzero x 0, sub_self]
  intro x
  have heq := is_const_of_deriv_eq_zero
    (fun t => (hsub t).differentiableAt) (fun t => (hsub t).deriv) x 0
  change g x - deriv g 0 * x = g 0 - deriv g 0 * 0 at heq
  simp only [mul_zero, sub_zero] at heq
  exact sub_eq_iff_eq_add'.1 heq

private theorem ode_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    (∀ x, L f x = 0) ↔
      ∃ A B : ℝ, ∀ x, iteratedDeriv 2 f x = (A * x + B) / (1 + x ^ 2) ^ 2 := by
  constructor
  · intro h
    have h₂ : Differentiable ℝ (iteratedDeriv 2 f) :=
      differentiable_iteratedDeriv_of_lt_four hf (by decide)
    have haffine := affine_of_second_deriv_zero
      (fun x => (hasDerivAt_weighted h₂ x).differentiableAt)
      (fun x => (hasDerivAt_deriv_weighted hf x).differentiableAt)
      (fun x => (hasDerivAt_deriv_weighted hf x).deriv.trans (h x))
    refine ⟨deriv (weighted f) 0, weighted f 0, fun x => ?_⟩
    apply (eq_div_iff (pow_ne_zero 2 (base_ne_zero x))).2
    calc
      iteratedDeriv 2 f x * (1 + x ^ 2) ^ 2 = weighted f x := mul_comm _ _
      _ = _ := haffine x
  · rintro ⟨A, B, h⟩
    have hg : weighted f = fun x => A * x + B := by
      funext x
      calc
        weighted f x = iteratedDeriv 2 f x * (1 + x ^ 2) ^ 2 := mul_comm _ _
        _ = A * x + B := (eq_div_iff (pow_ne_zero 2 (base_ne_zero x))).1 (h x)
    have hderiv : deriv (weighted f) = fun _ => A := by
      rw [hg]
      exact funext fun x => ((hasDerivAt_const_mul (x := x) A).add_const B).deriv
    intro x
    rw [← (hasDerivAt_deriv_weighted hf x).deriv, hderiv]
    exact (hasDerivAt_const x A).deriv

private noncomputable def candidate (x : ℝ) : ℝ :=
  2 / Real.pi * (Real.arctan x + x / (1 + x ^ 2))

private theorem candidate_contDiff : ContDiff ℝ 4 candidate := by
  have hid : ContDiff ℝ 4 (fun x : ℝ => x) := contDiff_id
  have hconst : ContDiff ℝ 4 (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have hbase : ContDiff ℝ 4 (fun x : ℝ => 1 + x ^ 2) := hconst.add (hid.pow 2)
  have hfactor : ContDiff ℝ 4 (fun _ : ℝ => 2 / Real.pi) := contDiff_const
  exact hfactor.mul (Real.contDiff_arctan.add (hid.div hbase base_ne_zero))

private theorem hasDerivAt_candidate (x : ℝ) :
    HasDerivAt candidate ((4 / Real.pi) / (1 + x ^ 2) ^ 2) x := by
  have hquot := (hasDerivAt_id' x).fun_div (hasDerivAt_base x) (base_ne_zero x)
  refine (((Real.hasDerivAt_arctan x).add hquot).const_mul (2 / Real.pi)).congr_deriv ?_
  change (2 / Real.pi) * (1 / (1 + x ^ 2) +
    (1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) =
    (4 / Real.pi) / (1 + x ^ 2) ^ 2
  field_simp [Real.pi_ne_zero, base_ne_zero x] <;> ring

private theorem iteratedDeriv_two_candidate (x : ℝ) :
    iteratedDeriv 2 candidate x = (-16 / Real.pi) * x / (1 + x ^ 2) ^ 3 := by
  have hfirst : deriv candidate = fun t => (4 / Real.pi) / (1 + t ^ 2) ^ 2 :=
    funext fun t => (hasDerivAt_candidate t).deriv
  rw [show iteratedDeriv 2 candidate = deriv (iteratedDeriv 1 candidate) from
        iteratedDeriv_succ (n := 1), iteratedDeriv_one, hfirst]
  refine (((hasDerivAt_const x (4 / Real.pi)).fun_div (hasDerivAt_weight x)
    (pow_ne_zero 2 (base_ne_zero x))).congr_deriv ?_).deriv
  change (0 * (1 + x ^ 2) ^ 2 - (4 / Real.pi) * (4 * x * (1 + x ^ 2))) /
    ((1 + x ^ 2) ^ 2) ^ 2 = (-16 / Real.pi) * x / (1 + x ^ 2) ^ 3
  field_simp [Real.pi_ne_zero, base_ne_zero x] <;> ring

private theorem coeff_eq_zero_of_affine {c A B : ℝ}
    (h : ∀ x : ℝ, c * x / (1 + x ^ 2) = A * x + B) : c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  linarith only [h0, h1, h2]

private theorem candidate_failure : ¬ (∀ x, L candidate x = 0) := by
  intro h
  obtain ⟨A, B, hAB⟩ := (ode_iff candidate_contDiff).1 h
  have haffine (x : ℝ) : (-16 / Real.pi) * x / (1 + x ^ 2) = A * x + B := by
    have hx := (eq_div_iff (pow_ne_zero 2 (base_ne_zero x))).1 (hAB x)
    rw [iteratedDeriv_two_candidate] at hx
    calc
      _ = ((-16 / Real.pi) * x / (1 + x ^ 2) ^ 3) * (1 + x ^ 2) ^ 2 := by
        field_simp [Real.pi_ne_zero, base_ne_zero x] <;> ring
      _ = _ := hx
  exact (div_ne_zero (by norm_num : (-16 : ℝ) ≠ 0) Real.pi_ne_zero)
    (coeff_eq_zero_of_affine haffine)

theorem main_proof :
    (∀ f : ℝ → ℝ, ContDiff ℝ 4 f →
      ((∀ η, L f η = 0) ↔
        ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2)) ∧
    ¬ (∀ η, L (fun η => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))) η = 0) :=
  ⟨fun _ hf => ode_iff hf, candidate_failure⟩

end LeadingOrderODEProof

theorem OMA.solution : type_of% @OMA.S_mo_334363.main := LeadingOrderODEProof.main_proof
