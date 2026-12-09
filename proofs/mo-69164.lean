import OMAStatements.S_mo_69164

namespace BoundedLaplacianProof

open OMA.S_mo_69164
open Filter Topology
open scoped RealInnerProductSpace

private theorem second_deriv (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem second_deriv_sq {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    iteratedDeriv 2 (fun t => u t ^ 2) x =
      2 * (deriv u x) ^ 2 + 2 * (u x * iteratedDeriv 2 u x) := by
  have hu₁ : Differentiable ℝ u := hu.differentiable (by decide)
  have hu₂ : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hfirst : deriv (fun t => u t ^ 2) = fun t => 2 * (u t * deriv u t) := by
    funext t
    rw [deriv_fun_pow (hu₁ t) 2]
    norm_num [mul_assoc]
  have hprod := (((hu₁ x).hasDerivAt.mul (hu₂ x).hasDerivAt).const_mul (2 : ℝ)).deriv
  rw [second_deriv (fun t => u t ^ 2), second_deriv u, hfirst]
  calc
    _ = 2 * (deriv u x * deriv u x + u x * deriv (deriv u) x) := hprod
    _ = _ := by ring

private theorem second_deriv_nonpos_at_max {v : ℝ → ℝ} (hv : ContinuousAt v 0)
    (hmax : ∀ t, v t ≤ v 0) : iteratedDeriv 2 v 0 ≤ 0 := by
  by_contra h
  have hpos : 0 < iteratedDeriv 2 v 0 := lt_of_not_ge h
  have hpos' : 0 < deriv (deriv v) 0 := by simpa only [second_deriv] using hpos
  have hmax' : IsLocalMax v 0 := Eventually.of_forall hmax
  have hmin : IsLocalMin v 0 := isLocalMin_of_deriv_deriv_pos hpos' hmax'.deriv_eq_zero hv
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), v 0 ≤ v t := hmin
  have heq : v =ᶠ[𝓝 (0 : ℝ)] (fun _ => v 0) :=
    hnear.mono fun t ht => le_antisymm (hmax t) ht
  have hconst : iteratedDeriv 2 (fun _ : ℝ => v 0) 0 = 0 := by
    norm_num [iteratedDeriv_const]
  exact (ne_of_gt hpos) ((heq.iteratedDeriv_eq 2).trans hconst)

private theorem contDiff_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x e : E) :
    ContDiff ℝ 2 (fun t : ℝ => f (x + t • e)) :=
  hf.fun_comp ((contDiff_const (c := x)).add (contDiff_id.smul_const e))

private theorem norm_sq_line_second {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x c e : E) (he : ‖e‖ = 1) :
    iteratedDeriv 2 (fun t : ℝ => ‖(x + t • e) - c‖ ^ 2) 0 = 2 := by
  let b : ℝ := 2 * ⟪x - c, e⟫
  have hpoly : (fun t : ℝ => ‖(x + t • e) - c‖ ^ 2) =
      (fun t : ℝ => ‖x - c‖ ^ 2 + (b * t + t ^ 2)) := by
    funext t
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul,
      he, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp only [b]
    ring
  have hlin : ContDiff ℝ 2 (fun t : ℝ => b * t) := contDiff_const.mul contDiff_id
  have hsq : ContDiff ℝ 2 (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  rw [hpoly, iteratedDeriv_const_add (by decide : 0 < (2 : ℕ)),
    iteratedDeriv_fun_add (n := 2) (x := (0 : ℝ)) hlin.contDiffAt hsq.contDiffAt]
  change iteratedDeriv 2 (fun t => b * id t) (0 : ℝ) +
    iteratedDeriv 2 (fun t : ℝ => t ^ 2) 0 = 2
  rw [iteratedDeriv_const_mul_field b (id : ℝ → ℝ)]
  simp only [iteratedDeriv_id, iteratedDeriv_fun_pow_zero]
  norm_num [Nat.factorial]

private theorem lap_sum_sq_lower {n d : ℕ} {g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hpde : ∀ x, ∑ i, g i x * lap (g i) x = ∑ i, g i x ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    2 * (∑ i, g i x ^ 2) ≤ lap (fun y => ∑ i, g i y ^ 2) x := by
  calc
    2 * (∑ i, g i x ^ 2) = 2 * (∑ i, g i x * lap (g i) x) := by rw [hpde x]
    _ = ∑ j : Fin d, ∑ i : Fin n,
        2 * (g i x * iteratedDeriv 2
          (fun t : ℝ => g i (x + t • EuclideanSpace.single j (1 : ℝ))) 0) := by
      simp only [lap, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ lap (fun y => ∑ i, g i y ^ 2) x := by
      unfold lap
      refine Finset.sum_le_sum fun j _ => ?_
      have hu (i : Fin n) : ContDiff ℝ 2
          (fun t : ℝ => g i (x + t • EuclideanSpace.single j (1 : ℝ))) :=
        contDiff_along (hg i) x _
      rw [iteratedDeriv_fun_sum (n := 2) (x := (0 : ℝ)) (I := Finset.univ)
        (f := fun (i : Fin n) t => g i (x + t • EuclideanSpace.single j (1 : ℝ)) ^ 2)
        (fun i _ => ((hu i).pow 2).contDiffAt)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [second_deriv_sq (hu i) (0 : ℝ)]
      simp only [zero_smul, add_zero]
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem bounded_eq_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℝ}
    (hh : ContDiff ℝ 2 h) (hnonneg : ∀ y, 0 ≤ h y) (hupper : ∀ y, h y ≤ N)
    (hlower : ∀ y, 2 * h y ≤ lap h y) (x₀ : EuclideanSpace ℝ (Fin d)) : h x₀ = 0 := by
  by_contra hne
  have hx₀ : 0 < h x₀ := lt_of_le_of_ne (hnonneg x₀) (Ne.symm hne)
  have hden : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let ε : ℝ := h x₀ / ((d : ℝ) + 1)
  have hε : 0 < ε := div_pos hx₀ hden
  have hscale : ε * ((d : ℝ) + 1) = h x₀ := div_mul_cancel₀ _ hden.ne'
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => h y - ε * ‖y - x₀‖ ^ 2
  have hφ₀ : φ x₀ = h x₀ := by
    simp only [φ, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
  have hnorm : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).fun_comp (contDiff_id.sub (contDiff_const (c := x₀)))
  have hφ : ContDiff ℝ 2 φ := hh.sub (contDiff_const.mul hnorm)
  let r : ℝ := Real.sqrt (N / ε)
  have hr : r ^ 2 = N / ε := Real.sq_sqrt (div_nonneg ((hnonneg x₀).trans (hupper x₀)) hε.le)
  have hfar : ∀ᶠ y in cocompact (EuclideanSpace ℝ (Fin d)), φ y ≤ φ x₀ := by
    filter_upwards [(tendsto_dist_right_cocompact_atTop x₀).eventually_ge_atTop r] with y hy
    change r ≤ dist y x₀ at hy
    rw [dist_eq_norm] at hy
    have hsq : r ^ 2 ≤ ‖y - x₀‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg (N / ε)) hy 2
    rw [hr] at hsq
    have hlarge : N ≤ ‖y - x₀‖ ^ 2 * ε := (div_le_iff₀ hε).mp hsq
    change h y - ε * ‖y - x₀‖ ^ 2 ≤ φ x₀
    rw [hφ₀]
    nlinarith only [hlarge, hupper y, hnonneg x₀]
  obtain ⟨y, hymax⟩ := hφ.continuous.exists_forall_ge' x₀ hfar
  have hcomparison : h x₀ ≤ h y := calc
    h x₀ = φ x₀ := hφ₀.symm
    _ ≤ φ y := hymax x₀
    _ ≤ h y := sub_le_self _ (mul_nonneg hε.le (sq_nonneg _))
  have hline (j : Fin d) :
      iteratedDeriv 2 (fun t : ℝ => h (y + t • EuclideanSpace.single j (1 : ℝ))) 0 ≤
        2 * ε := by
    let e := EuclideanSpace.single j (1 : ℝ)
    have he : ‖e‖ = 1 := by
      change ‖(PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1
      simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one]
    let u : ℝ → ℝ := fun t => h (y + t • e)
    let p : ℝ → ℝ := fun t => ‖(y + t • e) - x₀‖ ^ 2
    have hu : ContDiff ℝ 2 u := contDiff_along hh y e
    have hp : ContDiff ℝ 2 p := contDiff_along hnorm y e
    have hepsp : ContDiff ℝ 2 (fun t => ε * p t) := contDiff_const.mul hp
    have hv : iteratedDeriv 2 (fun t => u t - ε * p t) 0 ≤ 0 := by
      apply second_deriv_nonpos_at_max (hu.sub hepsp).continuous.continuousAt
      intro t
      change φ (y + t • e) ≤ φ (y + (0 : ℝ) • e)
      rw [zero_smul, add_zero]
      exact hymax _
    rw [iteratedDeriv_fun_sub (n := 2) (x := (0 : ℝ)) hu.contDiffAt hepsp.contDiffAt,
      iteratedDeriv_const_mul_field ε p] at hv
    have hp₂ : iteratedDeriv 2 p 0 = 2 := norm_sq_line_second y x₀ e he
    rw [hp₂] at hv
    change iteratedDeriv 2 u 0 ≤ 2 * ε
    linarith only [hv]
  have hlap : lap h y ≤ (d : ℝ) * (2 * ε) := by
    calc
      lap h y ≤ ∑ _j : Fin d, (2 * ε) := by
        unfold lap
        exact Finset.sum_le_sum fun j _ => hline j
      _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  nlinarith only [hlap, hlower y, hcomparison, hscale, hε]

theorem main_proof : ∀ (n d : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, ContDiff ℝ 2 (g i)) →
    (∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x, ∑ i, g i x * lap (g i) x = ∑ i, g i x ^ 2) →
    ∀ i x, g i x = 0 := by
  intro n d g hg hrange hpde i x
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ j, g j y ^ 2
  have hh : ContDiff ℝ 2 h := ContDiff.sum (s := Finset.univ) fun j _ => (hg j).pow 2
  have hnonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ h y :=
    Finset.sum_nonneg fun j _ => sq_nonneg (g j y)
  have hupper (y : EuclideanSpace ℝ (Fin d)) : h y ≤ (n : ℝ) := by
    calc
      h y ≤ ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa only [one_pow] using pow_le_pow_left₀ (hrange j y).1 (hrange j y).2 2
      _ = _ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hx : h x = 0 := bounded_eq_zero hh hnonneg hupper (lap_sum_sq_lower hg hpde) x
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)), g j x ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (g j x))).mp hx
  exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))

end BoundedLaplacianProof

theorem OMA.solution : type_of% @OMA.S_mo_69164.main := BoundedLaplacianProof.main_proof
