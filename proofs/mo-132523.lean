import OMAStatements.S_mo_132523
import Mathlib

namespace Sol
open MeasureTheory

/-- One-dimensional Poincare inequality on the unit interval with constant 4. -/
theorem poincare1 (f g : ℝ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    ∫ x in (0:ℝ)..1, (f x)^2 ≤ 4 * ∫ x in (0:ℝ)..1, (g x)^2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hD : ∀ x, HasDerivAt (fun t => 2 * (t * (f t * f t)))
      (2 * (f x * f x) + 2 * x * (g x * f x + f x * g x)) x := by
    intro x
    have h1 := ((hasDerivAt_id' x).fun_mul ((hd x).fun_mul (hd x))).const_mul (2:ℝ)
    exact h1.congr_deriv (by ring)
  have hPc : Continuous (fun x => 2 * (f x * f x) + 2 * x * (g x * f x + f x * g x)) := by
    fun_prop
  have hg4 : Continuous (fun x => 4 * (g x)^2) := by fun_prop
  have hFTC : ∫ x in (0:ℝ)..1, (2 * (f x * f x) + 2 * x * (g x * f x + f x * g x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
      (hPc.intervalIntegrable 0 1)]
    simp [hf0, hf1]
  have hmono : ∫ x in (0:ℝ)..1, (f x)^2 ≤
      ∫ x in (0:ℝ)..1, ((2 * (f x * f x) + 2 * x * (g x * f x + f x * g x)) + 4 * (g x)^2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact (hfc.pow 2).intervalIntegrable 0 1
    · exact (hPc.add hg4).intervalIntegrable 0 1
    · intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (f x + 2 * x * g x),
        mul_nonneg (sq_nonneg (g x)) (sub_nonneg.2 hx2)]
  have hadd : ∫ x in (0:ℝ)..1,
        ((2 * (f x * f x) + 2 * x * (g x * f x + f x * g x)) + 4 * (g x)^2) =
      (∫ x in (0:ℝ)..1, (2 * (f x * f x) + 2 * x * (g x * f x + f x * g x))) +
        ∫ x in (0:ℝ)..1, 4 * (g x)^2 :=
    intervalIntegral.integral_add (hPc.intervalIntegrable 0 1) (hg4.intervalIntegrable 0 1)
  have hcm : ∫ x in (0:ℝ)..1, 4 * (g x)^2 = 4 * ∫ x in (0:ℝ)..1, (g x)^2 :=
    intervalIntegral.integral_const_mul 4 _
  linarith

theorem mass_le (u v w : ℝ → ℝ → ℝ) (hb : ∀ y, u 0 y = 0 ∧ u 1 y = 0)
    (hd : ∀ x y, HasDerivAt (fun t => u t y) (v x y) x)
    (hc : ∀ y, Continuous (fun x => v x y) ∧ Continuous (fun x => w x y)) (y : ℝ) :
    OMA.S_mo_132523.mass u y ≤ 4 * OMA.S_mo_132523.energy v w y := by
  have h1 : ∫ x in (0:ℝ)..1, (u x y)^2 ≤ 4 * ∫ x in (0:ℝ)..1, (v x y)^2 :=
    poincare1 (fun t => u t y) (fun x => v x y) (hb y).1 (hb y).2 (fun x => hd x y) (hc y).1
  have h2 : ∫ x in (0:ℝ)..1, (v x y)^2 ≤ ∫ x in (0:ℝ)..1, ((v x y)^2 + (w x y)^2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact ((hc y).1.pow 2).intervalIntegrable 0 1
    · exact (((hc y).1.pow 2).add ((hc y).2.pow 2)).intervalIntegrable 0 1
    · intro x _
      nlinarith [sq_nonneg (w x y)]
  show ∫ x in (0:ℝ)..1, (u x y)^2 ≤ 4 * ∫ x in (0:ℝ)..1, ((v x y)^2 + (w x y)^2)
  linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_132523.main := by
  intro T _ u v w hb hdx hdy hc hint
  have key : ∀ i, (1:ℝ) / 4 ≤
      (∫ y in (0:ℝ)..1, OMA.S_mo_132523.energy (v i) (w i) y) /
        (∫ y in (0:ℝ)..1, OMA.S_mo_132523.mass (u i) y) := by
    intro i
    obtain ⟨hm, he, hpos⟩ := hint i
    have hle : ∫ y in (0:ℝ)..1, OMA.S_mo_132523.mass (u i) y ≤
        ∫ y in (0:ℝ)..1, 4 * OMA.S_mo_132523.energy (v i) (w i) y := by
      refine intervalIntegral.integral_mono_on zero_le_one hm (he.const_mul 4) ?_
      intro y _
      exact Sol.mass_le (u i) (v i) (w i) (hb i) (hdx i) (hc i) y
    have hcm : ∫ y in (0:ℝ)..1, 4 * OMA.S_mo_132523.energy (v i) (w i) y =
        4 * ∫ y in (0:ℝ)..1, OMA.S_mo_132523.energy (v i) (w i) y :=
      intervalIntegral.integral_const_mul 4 _
    rw [le_div_iff₀ hpos]
    linarith
  have h14 : (0:ℝ) < 1 / 4 := by norm_num
  refine lt_of_lt_of_le h14 (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨i, rfl⟩
  exact key i
