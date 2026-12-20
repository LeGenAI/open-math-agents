import OMAStatements.S_mo_163495
import Mathlib

namespace Sol

open Filter
open scoped Topology

/-- Linear lower bound for the radial barrier near the boundary. -/
theorem barrier_lower (α t : ℝ) (hα : 0 ≤ α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    α * Real.exp (-α) * t ≤ Real.exp (-α * (1 - t) ^ 2) - Real.exp (-α) := by
  have h1 : Real.exp (-α * (1 - t) ^ 2) = Real.exp (-α) * Real.exp (α * (2 * t - t ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : α * (2 * t - t ^ 2) + 1 ≤ Real.exp (α * (2 * t - t ^ 2)) := Real.add_one_le_exp _
  have h3 : α * t ≤ α * (2 * t - t ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hα
  have h4 : α * t ≤ Real.exp (α * (2 * t - t ^ 2)) - 1 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-α)).le
  rw [h1]
  have e : Real.exp (-α) * Real.exp (α * (2 * t - t ^ 2)) - Real.exp (-α)
      = Real.exp (-α) * (Real.exp (α * (2 * t - t ^ 2)) - 1) := by ring
  rw [e]
  calc α * Real.exp (-α) * t = Real.exp (-α) * (α * t) := by ring
    _ ≤ _ := h5

/-- Hopf boundary point lemma for the unit ball, from the radial test inequality. -/
theorem hopf (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (u c : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ)
    (ha : ‖a‖ = 1) (hua : u a = 0)
    (hu : ContinuousOn u {x | ‖x‖ ≤ 1}) (hc : ContinuousOn c {x | ‖x‖ ≤ 1})
    (hu0 : ∀ x, ‖x‖ ≤ 1 → 0 ≤ u x) (hupos : ∀ x, ‖x‖ < 1 → 0 < u x)
    (htest : ∀ x, ‖x‖ < 1 → ∀ f g h : ℝ → ℝ,
      (∀ s, HasDerivAt f (g s) s) → (∀ s, HasDerivAt g (h s) s) →
      Continuous h →
      (∀ y, ‖y‖ ≤ 1 → f (‖y‖^2) ≤ u y) → f (‖x‖^2) = u x →
      4 * ‖x‖^2 * h (‖x‖^2) + 2 * (n : ℝ) * g (‖x‖^2) ≤ -c x * u x)
    (hd : Tendsto (fun t : ℝ => (u ((1-t) • a) - u a) / t) (𝓝[>] 0) (𝓝 d)) :
    0 < d := by
  have hBc : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1} := by
    have e : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext x; simp
    rw [e]; exact isCompact_closedBall 0 1
  have hKc : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1/2} := by
    have e : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1/2} = Metric.closedBall 0 (1/2) := by
      ext x; simp
    rw [e]; exact isCompact_closedBall 0 (1/2)
  have hKB : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ 1/2} ⊆ {x | ‖x‖ ≤ 1} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    linarith
  obtain ⟨x0, hx0K, hx0min⟩ := hKc.exists_isMinOn
    ⟨0, show ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ 1/2 by rw [norm_zero]; norm_num⟩ (hu.mono hKB)
  have hx0K' : ‖x0‖ ≤ 1/2 := hx0K
  have hε0 : 0 < u x0 := hupos x0 (by linarith)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = u x0 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact hε0
  have hεmin : ∀ y, ‖y‖ ≤ 1/2 → ε ≤ u y := fun y hy => by
    rw [hεdef]; exact isMinOn_iff.mp hx0min y hy
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hc
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖x‖ ≤ 1 → -c x ≤ K := by
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    have h1 := hC x hx
    rw [Real.norm_eq_abs] at h1
    have h2 := neg_le_abs (c x)
    have h3 := le_max_left C 0
    linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * (n : ℝ) + K + 1 := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hα1 : 1 ≤ α := by rw [hα]; linarith
  have hα0 : 0 ≤ α := by linarith
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) =>
      u y - ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α))) {x | ‖x‖ ≤ 1} :=
    hu.sub (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
      ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α))).continuousOn
  obtain ⟨x, hxB, hxmin⟩ := hBc.exists_isMinOn
    ⟨0, show ‖(0 : EuclideanSpace ℝ (Fin n))‖ ≤ 1 by rw [norm_zero]; norm_num⟩ hcont
  have hxB' : ‖x‖ ≤ 1 := hxB
  have hmin : ∀ y, ‖y‖ ≤ 1 → u x - ε * (Real.exp (-α * ‖x‖^2) - Real.exp (-α))
      ≤ u y - ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α)) :=
    fun y hy => isMinOn_iff.mp hxmin y hy
  have key : 0 ≤ u x - ε * (Real.exp (-α * ‖x‖^2) - Real.exp (-α)) := by
    by_contra hneg
    push_neg at hneg
    have he : 0 < Real.exp (-α) := Real.exp_pos _
    rcases le_or_gt ‖x‖ (1/2) with hsmall | hbig
    · have h1 : ε ≤ u x := hεmin x hsmall
      have h2 : Real.exp (-α * ‖x‖^2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      have h4 := mul_le_mul_of_nonneg_left h2 hε.le
      have h5 := mul_pos hε he
      nlinarith
    · rcases eq_or_lt_of_le hxB' with heq | hlt
      · have h1 : Real.exp (-α * ‖x‖^2) - Real.exp (-α) = 0 := by
          rw [heq, one_pow, mul_one, sub_self]
        rw [h1, mul_zero, sub_zero] at hneg
        linarith [hu0 x hxB']
      · obtain ⟨m, hm⟩ : ∃ m, m = u x - ε * (Real.exp (-α * ‖x‖^2) - Real.exp (-α)) :=
          ⟨_, rfl⟩
        rw [← hm] at hneg
        have hfg : ∀ s : ℝ, HasDerivAt
            (fun s : ℝ => ε * (Real.exp (-α * s) - Real.exp (-α)) + m)
            (-(ε * α) * Real.exp (-α * s)) s := by
          intro s
          have h0 : HasDerivAt (fun s : ℝ => -α * s) (-α * 1) s :=
            (hasDerivAt_id' s).const_mul (-α)
          have h1 := ((h0.exp.sub_const (Real.exp (-α))).const_mul ε).add_const m
          exact h1.congr_deriv (by ring)
        have hgh : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(ε * α) * Real.exp (-α * s))
            (ε * α ^ 2 * Real.exp (-α * s)) s := by
          intro s
          have h0 : HasDerivAt (fun s : ℝ => -α * s) (-α * 1) s :=
            (hasDerivAt_id' s).const_mul (-α)
          have h1 := h0.exp.const_mul (-(ε * α))
          exact h1.congr_deriv (by ring)
        have hh : Continuous (fun s : ℝ => ε * α ^ 2 * Real.exp (-α * s)) := by fun_prop
        have hfu : ∀ y, ‖y‖ ≤ 1 →
            (fun s : ℝ => ε * (Real.exp (-α * s) - Real.exp (-α)) + m) (‖y‖^2) ≤ u y := by
          intro y hy
          have := hmin y hy
          show ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α)) + m ≤ u y
          rw [hm]; linarith
        have hfx : (fun s : ℝ => ε * (Real.exp (-α * s) - Real.exp (-α)) + m) (‖x‖^2) = u x := by
          show ε * (Real.exp (-α * ‖x‖^2) - Real.exp (-α)) + m = u x
          rw [hm]; ring
        have T : 4 * ‖x‖^2 * (ε * α ^ 2 * Real.exp (-α * ‖x‖^2))
            + 2 * (n : ℝ) * (-(ε * α) * Real.exp (-α * ‖x‖^2)) ≤ -c x * u x :=
          htest x hlt (fun s : ℝ => ε * (Real.exp (-α * s) - Real.exp (-α)) + m)
            (fun s : ℝ => -(ε * α) * Real.exp (-α * s))
            (fun s : ℝ => ε * α ^ 2 * Real.exp (-α * s)) hfg hgh hh hfu hfx
        have hs4 : 1 < 4 * ‖x‖^2 := by nlinarith
        have hE : 0 < Real.exp (-α * ‖x‖^2) := Real.exp_pos _
        have hP : 0 < ε * Real.exp (-α * ‖x‖^2) := mul_pos hε hE
        have hcx : -c x * u x ≤ K * u x :=
          mul_le_mul_of_nonneg_right (hK x hxB') (hu0 x hxB')
        have hux : u x ≤ ε * Real.exp (-α * ‖x‖^2) := by
          have h5 := mul_pos hε he
          have h6 : u x = ε * Real.exp (-α * ‖x‖^2) - ε * Real.exp (-α) + m := by
            rw [hm]; ring
          linarith
        have hKux : K * u x ≤ K * (ε * Real.exp (-α * ‖x‖^2)) :=
          mul_le_mul_of_nonneg_left hux hK0
        have hA1 : 1 * α ^ 2 ≤ 4 * ‖x‖^2 * α ^ 2 :=
          mul_le_mul_of_nonneg_right hs4.le (sq_nonneg α)
        have hA2 : α ^ 2 - 2 * (n : ℝ) * α = α * (K + 1) := by rw [hα]; ring
        have hA3 : K + 1 ≤ α * (K + 1) := le_mul_of_one_le_left (by linarith) hα1
        have hA : K + 1 ≤ 4 * ‖x‖^2 * α ^ 2 - 2 * (n : ℝ) * α := by linarith
        have hB := mul_le_mul_of_nonneg_left hA hP.le
        have eT : 4 * ‖x‖^2 * (ε * α ^ 2 * Real.exp (-α * ‖x‖^2))
            + 2 * (n : ℝ) * (-(ε * α) * Real.exp (-α * ‖x‖^2))
            = ε * Real.exp (-α * ‖x‖^2) * (4 * ‖x‖^2 * α ^ 2 - 2 * (n : ℝ) * α) := by ring
        have eK : ε * Real.exp (-α * ‖x‖^2) * (K + 1)
            = K * (ε * Real.exp (-α * ‖x‖^2)) + ε * Real.exp (-α * ‖x‖^2) := by ring
        linarith
  have hlow : ∀ y, ‖y‖ ≤ 1 → ε * (Real.exp (-α * ‖y‖^2) - Real.exp (-α)) ≤ u y := by
    intro y hy
    have := hmin y hy
    linarith
  have hκ : 0 < ε * (α * Real.exp (-α)) :=
    mul_pos hε (mul_pos (by linarith) (Real.exp_pos _))
  refine lt_of_lt_of_le hκ (ge_of_tendsto hd ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  show ε * (α * Real.exp (-α)) ≤ (u ((1 - t) • a) - u a) / t
  have hnorm : ‖(1 - t) • a‖ = 1 - t := by
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 - t by linarith)]
  have h1 := hlow ((1 - t) • a) (by rw [hnorm]; linarith)
  rw [hnorm] at h1
  have h2 := barrier_lower α t hα0 ht0.le ht1.le
  have h3 := mul_le_mul_of_nonneg_left h2 hε.le
  rw [hua, sub_zero, le_div_iff₀ ht0]
  have e : ε * (α * Real.exp (-α)) * t = ε * (α * Real.exp (-α) * t) := by ring
  rw [e]
  linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_163495.main := by
  intro n a u c d ha hua hu hc hu0 hupos htest hd
  exact Sol.hopf n a u c d ha hua hu hc hu0 hupos htest hd
