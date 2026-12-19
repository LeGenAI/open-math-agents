import OMAStatements.S_mo_347449
import Mathlib

open Set Filter Topology

namespace Sol

theorem barrier {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f f' : ℝ → E)
    (T k θ0 θ1 : ℝ) (h01 : θ0 < θ1) (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s)
    (h0 : ‖f 0‖ ≤ θ0)
    (bound : ∀ θ, θ0 < θ → θ < θ1 → ∀ s ∈ Ico 0 T,
      ‖f s‖ = θ * Real.exp (k * s) → ‖f' s‖ < k * (θ * Real.exp (k * s))) :
    ∀ s ∈ Icc 0 T, ‖f s‖ ≤ θ0 * Real.exp (k * s) := by
  intro s hs
  have key : ∀ θ, θ0 < θ → θ < θ1 → ‖f s‖ ≤ θ * Real.exp (k * s) := by
    intro θ hθ0 hθ1
    have hB : ∀ u : ℝ, HasDerivAt (fun u => θ * Real.exp (k * u))
        (k * (θ * Real.exp (k * u))) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => k * u) k u := by
        simpa using (hasDerivAt_id u).const_mul k
      have h2 := h1.exp.const_mul θ
      refine h2.congr_deriv ?_
      show θ * (Real.exp (k * u) * k) = k * (θ * Real.exp (k * u))
      ring
    have ha : ‖f 0‖ ≤ θ * Real.exp (k * 0) := by
      rw [mul_zero, Real.exp_zero, mul_one]; linarith
    exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
      (B := fun u => θ * Real.exp (k * u)) (B' := fun u => k * (θ * Real.exp (k * u)))
      hf hf' ha (fun u _ => (hB u).continuousAt.continuousWithinAt)
      (fun u _ => (hB u).hasDerivWithinAt) (fun u hu heq => bound θ hθ0 hθ1 u hu heq) hs
  have hE : 0 < Real.exp (k * s) := Real.exp_pos _
  by_contra hcon
  push_neg at hcon
  have hlt : θ0 < ‖f s‖ / Real.exp (k * s) := by
    rw [lt_div_iff₀ hE]; exact hcon
  obtain ⟨θ, hθ0, hθ⟩ := exists_between (lt_min h01 hlt)
  have h1 := key θ hθ0 (lt_of_lt_of_le hθ (min_le_left _ _))
  have h2 : θ < ‖f s‖ / Real.exp (k * s) := lt_of_lt_of_le hθ (min_le_right _ _)
  rw [lt_div_iff₀ hE] at h2
  linarith

theorem traj_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (p : E) (K R : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ y, ‖y - p‖ ≤ R → ‖v y‖ ≤ K * ‖y - p‖)
    (γ : ℝ → E) (hγ : ∀ s, HasDerivAt γ (v (γ s)) s) (T : ℝ)
    (hsmall : ‖γ 0 - p‖ * Real.exp ((K + 1) * T) < R) :
    ∀ s ∈ Icc 0 T, ‖γ s - p‖ ≤ ‖γ 0 - p‖ * Real.exp ((K + 1) * s) := by
  have hET : 0 < Real.exp ((K + 1) * T) := Real.exp_pos _
  have h01 : ‖γ 0 - p‖ < R / Real.exp ((K + 1) * T) := (lt_div_iff₀ hET).2 hsmall
  have hcont : ContinuousOn (fun s => γ s - p) (Icc 0 T) :=
    fun u _ => ((hγ u).sub_const p).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => γ s - p) (v (γ s)) (Ici s) s :=
    fun u _ => ((hγ u).sub_const p).hasDerivWithinAt
  have h0 : ‖(fun s => γ s - p) 0‖ ≤ ‖γ 0 - p‖ := le_rfl
  have hbound : ∀ θ, ‖γ 0 - p‖ < θ → θ < R / Real.exp ((K + 1) * T) → ∀ u ∈ Ico 0 T,
      ‖γ u - p‖ = θ * Real.exp ((K + 1) * u) →
      ‖v (γ u)‖ < (K + 1) * (θ * Real.exp ((K + 1) * u)) := by
    intro θ hθ0 hθ1 u hu heq
    have hθpos : 0 < θ := lt_of_le_of_lt (norm_nonneg _) hθ0
    have hpos : 0 < θ * Real.exp ((K + 1) * u) := mul_pos hθpos (Real.exp_pos _)
    have hexp : Real.exp ((K + 1) * u) ≤ Real.exp ((K + 1) * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2.le (by linarith))
    have hR : ‖γ u - p‖ ≤ R := by
      rw [heq]
      calc θ * Real.exp ((K + 1) * u) ≤ θ * Real.exp ((K + 1) * T) :=
            mul_le_mul_of_nonneg_left hexp hθpos.le
        _ ≤ R / Real.exp ((K + 1) * T) * Real.exp ((K + 1) * T) :=
            mul_le_mul_of_nonneg_right hθ1.le hET.le
        _ = R := div_mul_cancel₀ R hET.ne'
    calc ‖v (γ u)‖ ≤ K * ‖γ u - p‖ := hLip _ hR
      _ = K * (θ * Real.exp ((K + 1) * u)) := by rw [heq]
      _ < (K + 1) * (θ * Real.exp ((K + 1) * u)) := by linarith
  exact barrier (fun s => γ s - p) (fun s => v (γ s)) T (K + 1) ‖γ 0 - p‖
    (R / Real.exp ((K + 1) * T)) h01 hcont hderiv h0 hbound

theorem dev_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) (p : E) (A : E →L[ℝ] E) (ε ρ C : ℝ) (hε : 0 ≤ ε)
    (hr : ∀ y, ‖y - p‖ < ρ → ‖v y - A (y - p)‖ ≤ ε * ‖y - p‖)
    (γ : ℝ → E) (hγ : ∀ s, HasDerivAt γ (v (γ s)) s) (T : ℝ) (hT : 0 ≤ T)
    (hγb : ∀ s ∈ Icc 0 T, ‖γ s - p‖ ≤ C) (hCρ : C < ρ) :
    ‖γ T - p - NormedSpace.exp (T • A) (γ 0 - p)‖ ≤ ε * C * Real.exp ((‖A‖ + 1) * T) := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hγb 0 ⟨le_rfl, hT⟩)
  have hexpd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) (γ 0 - p))
      (A (NormedSpace.exp (s • A) (γ 0 - p))) s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const' A s).clm_apply
      (hasDerivAt_const (x := s) (c := γ 0 - p))
    simp only [map_zero, add_zero] at h1
    exact h1
  have hcont : ContinuousOn (fun s => γ s - p - NormedSpace.exp (s • A) (γ 0 - p)) (Icc 0 T) :=
    fun u _ => (((hγ u).sub_const p).fun_sub (hexpd u)).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt
      (fun s => γ s - p - NormedSpace.exp (s • A) (γ 0 - p))
      (v (γ s) - A (NormedSpace.exp (s • A) (γ 0 - p))) (Ici s) s :=
    fun u _ => (((hγ u).sub_const p).fun_sub (hexpd u)).hasDerivWithinAt
  have hz : γ 0 - p - NormedSpace.exp ((0 : ℝ) • A) (γ 0 - p) = 0 := by simp
  have h0 : ‖γ 0 - p - NormedSpace.exp ((0 : ℝ) • A) (γ 0 - p)‖ ≤ ε * C := by
    rw [hz, norm_zero]; exact mul_nonneg hε hC0
  have hbound : ∀ θ, ε * C < θ → θ < ε * C + 1 → ∀ u ∈ Ico 0 T,
      ‖γ u - p - NormedSpace.exp (u • A) (γ 0 - p)‖ = θ * Real.exp ((‖A‖ + 1) * u) →
      ‖v (γ u) - A (NormedSpace.exp (u • A) (γ 0 - p))‖
        < (‖A‖ + 1) * (θ * Real.exp ((‖A‖ + 1) * u)) := by
    intro θ hθ0 hθ1 u hu heq
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.le⟩
    have hγu : ‖γ u - p‖ ≤ C := hγb u huT
    have hθpos : 0 < θ := lt_of_le_of_lt (mul_nonneg hε hC0) hθ0
    have hone : 1 ≤ Real.exp ((‖A‖ + 1) * u) :=
      Real.one_le_exp (mul_nonneg (by positivity) hu.1)
    have hX : θ ≤ θ * Real.exp ((‖A‖ + 1) * u) := le_mul_of_one_le_right hθpos.le hone
    have hdecomp : v (γ u) - A (NormedSpace.exp (u • A) (γ 0 - p))
        = (v (γ u) - A (γ u - p)) + A (γ u - p - NormedSpace.exp (u • A) (γ 0 - p)) := by
      rw [map_sub A (γ u - p) (NormedSpace.exp (u • A) (γ 0 - p))]; abel
    rw [hdecomp]
    have h1 : ‖v (γ u) - A (γ u - p)‖ ≤ ε * C :=
      le_trans (hr _ (lt_of_le_of_lt hγu hCρ)) (mul_le_mul_of_nonneg_left hγu hε)
    have h2 : ‖A (γ u - p - NormedSpace.exp (u • A) (γ 0 - p))‖
        ≤ ‖A‖ * (θ * Real.exp ((‖A‖ + 1) * u)) := by
      rw [← heq]; exact A.le_opNorm _
    calc ‖(v (γ u) - A (γ u - p)) + A (γ u - p - NormedSpace.exp (u • A) (γ 0 - p))‖
        ≤ ‖v (γ u) - A (γ u - p)‖ + ‖A (γ u - p - NormedSpace.exp (u • A) (γ 0 - p))‖ :=
          norm_add_le _ _
      _ < (‖A‖ + 1) * (θ * Real.exp ((‖A‖ + 1) * u)) := by linarith
  exact barrier (fun s => γ s - p - NormedSpace.exp (s • A) (γ 0 - p))
    (fun s => v (γ s) - A (NormedSpace.exp (s • A) (γ 0 - p))) T (‖A‖ + 1) (ε * C)
    (ε * C + 1) (by linarith) hcont hderiv h0 hbound T ⟨hT, le_rfl⟩

theorem forward {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → E) (hv : ContDiff ℝ 1 v) (p : E) (hvp : v p = 0) (φ : ℝ → E → E)
    (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x t, HasDerivAt (fun s => φ s x) (v (φ t x)) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasFDerivAt (φ t) (NormedSpace.exp (t • fderiv ℝ v p)) p := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hA : HasFDerivAt v (fderiv ℝ v p) p := ((hv.differentiable one_ne_zero) p).hasFDerivAt
  obtain ⟨K, U, hU, hKU⟩ := (hv.contDiffAt : ContDiffAt ℝ 1 v p).exists_lipschitzOnWith
  obtain ⟨R0, hR0, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hLip : ∀ y, ‖y - p‖ ≤ R0 / 2 → ‖v y‖ ≤ (K : ℝ) * ‖y - p‖ := by
    intro y hy
    have hyU : y ∈ U := hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hpU : p ∈ U := hball (Metric.mem_ball_self hR0)
    have h := hKU.dist_le_mul y hyU p hpU
    rw [dist_eq_norm, dist_eq_norm, hvp, sub_zero] at h
    exact h
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hR : 0 < R0 / 2 := by linarith
  have hfix : φ t p = p := by
    have hb := traj_bound v p (K : ℝ) (R0 / 2) hK0 hLip (fun s => φ s p) (fun s => hφ p s) t
      (by simp only [h0, sub_self, norm_zero, zero_mul]; exact hR) t ⟨ht, le_rfl⟩
    simp only [h0, sub_self, norm_zero, zero_mul] at hb
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hb)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hE1 : 0 < Real.exp (((K : ℝ) + 1) * t) := Real.exp_pos _
  have hE2 : 0 < Real.exp ((‖fderiv ℝ v p‖ + 1) * t) := Real.exp_pos _
  have hε : 0 < η / (Real.exp (((K : ℝ) + 1) * t) * Real.exp ((‖fderiv ℝ v p‖ + 1) * t)) :=
    div_pos hη (mul_pos hE1 hE2)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 (hA.isLittleO.def hε)
  have hr : ∀ y, ‖y - p‖ < ρ → ‖v y - fderiv ℝ v p (y - p)‖ ≤
      η / (Real.exp (((K : ℝ) + 1) * t) * Real.exp ((‖fderiv ℝ v p‖ + 1) * t)) * ‖y - p‖ := by
    intro y hy
    have h := hρ' (show dist y p < ρ by rwa [dist_eq_norm])
    simp only [hvp, sub_zero] at h
    exact h
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (R0 / 2 / Real.exp (((K : ℝ) + 1) * t)) (ρ / Real.exp (((K : ℝ) + 1) * t)),
    lt_min (div_pos hR hE1) (div_pos hρ hE1), ?_⟩
  intro x hx
  rw [dist_eq_norm] at hx
  have hx1 : ‖x - p‖ * Real.exp (((K : ℝ) + 1) * t) < R0 / 2 :=
    (lt_div_iff₀ hE1).1 (lt_of_lt_of_le hx (min_le_left _ _))
  have hx2 : ‖x - p‖ * Real.exp (((K : ℝ) + 1) * t) < ρ :=
    (lt_div_iff₀ hE1).1 (lt_of_lt_of_le hx (min_le_right _ _))
  have htraj := traj_bound v p (K : ℝ) (R0 / 2) hK0 hLip (fun s => φ s x) (fun s => hφ x s) t
    (by simp only [h0]; exact hx1)
  have hγb : ∀ s ∈ Icc 0 t, ‖φ s x - p‖ ≤ ‖x - p‖ * Real.exp (((K : ℝ) + 1) * t) := by
    intro s hs
    have h1 := htraj s hs
    simp only [h0] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by linarith))
  have hdev := dev_bound v p (fderiv ℝ v p)
    (η / (Real.exp (((K : ℝ) + 1) * t) * Real.exp ((‖fderiv ℝ v p‖ + 1) * t))) ρ
    (‖x - p‖ * Real.exp (((K : ℝ) + 1) * t)) hε.le hr (fun s => φ s x) (fun s => hφ x s) t ht
    hγb hx2
  simp only [h0] at hdev
  rw [hfix]
  refine le_trans hdev (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (mul_pos hE1 hE2).ne']
  ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_347449.main := by
  intro E _ _ _ v hv p hvp φ h0 hφ t
  rcases le_or_gt 0 t with ht | ht
  · exact Sol.forward v hv p hvp φ h0 hφ t ht
  · have hv' : ContDiff ℝ 1 (fun y => -v y) := hv.neg
    have hvp' : (fun y => -v y) p = 0 := by simp [hvp]
    have h0' : ∀ x, (fun s x => φ (-s) x) 0 x = x := by intro x; simp [h0]
    have hφ' : ∀ x t, HasDerivAt (fun s => φ (-s) x) (-v (φ (-t) x)) t := by
      intro x t
      have h2 := (hφ x (-t)).scomp t (hasDerivAt_neg t)
      have h3 : ((-1 : ℝ) • v (φ (-t) x)) = -v (φ (-t) x) := by simp
      rw [h3] at h2
      exact h2
    have h := Sol.forward (fun y => -v y) hv' p hvp' (fun s x => φ (-s) x) h0' hφ' (-t)
      (by linarith)
    have e1 : fderiv ℝ (fun y => -v y) p = -fderiv ℝ v p := fderiv_fun_neg
    rw [e1, neg_smul_neg, neg_neg] at h
    exact h
