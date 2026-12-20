import OMAStatements.S_mo_385734
import Mathlib

namespace Sol

open OMA.S_mo_385734

theorem mul_comm' (x y : R) : mul x y = mul y x := by
  refine Prod.ext ?_ ?_
  · show x.1 * y.1 + 2 * x.2 * y.2 = y.1 * x.1 + 2 * y.2 * x.2
    ring
  · show x.1 * y.2 + x.2 * y.1 = y.1 * x.2 + y.2 * x.1
    ring

theorem phi_mul (x y : R) :
    (mul x y).1 - 3 * (mul x y).2 = (x.1 - 3 * x.2) * (y.1 - 3 * y.2) - 7 * (x.2 * y.2) := by
  show (x.1 * y.1 + 2 * x.2 * y.2) - 3 * (x.1 * y.2 + x.2 * y.1) = _
  ring

theorem integral_bar : integralAt (bar (3, 1)) :=
  ⟨num (bar (3, 1)), den (bar (3, 1)), mul_comm' _ _, by decide⟩

theorem num1 : (num (3, 1)).1 = 532224 := by decide
theorem num2 : (num (3, 1)).2 = 375040 := by decide
theorem den1 : (den (3, 1)).1 = 114 := by decide
theorem den2 : (den (3, 1)).2 = 80 := by decide

theorem not_integral : ¬ integralAt (3, 1) := by
  rintro ⟨a, b, h, hb⟩
  have e : (mul (num (3, 1)) b).1 - 3 * (mul (num (3, 1)) b).2
      = (mul (den (3, 1)) a).1 - 3 * (mul (den (3, 1)) a).2 := by rw [h]
  rw [phi_mul, phi_mul, num1, num2, den1, den2] at e
  have h4 : 4 * (b.1 - 3 * b.2) =
      7 * (84700 * (b.1 - 3 * b.2) + 375040 * b.2 - 18 * (a.1 - 3 * a.2) - 80 * a.2) := by
    omega
  omega

theorem valid_t : valid (3, 1) := by
  unfold valid
  decide

theorem valid_bt : valid (bar (3, 1)) := by
  unfold valid bar
  decide

def bl : List (Option R) := [none, some (0, 0), some (1, 0), some (3, 1), some (bar (3, 1))]

theorem bl_nodup : bl.Nodup := by decide

theorem bl_length : bl.length = 5 := rfl

theorem bl_mem (x : Option R) : x ∈ bl ↔ x ∈ branch (3, 1) ∨ x ∈ branch (bar (3, 1)) := by
  unfold bl branch
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem ex_x : ∃ x, x ∈ branch (3, 1) ∧ x ∉ branch (bar (3, 1)) :=
  ⟨some (3, 1), by unfold branch; decide, by unfold branch bar; decide⟩

theorem ex_y : ∃ y, y ∈ branch (bar (3, 1)) ∧ y ∉ branch (3, 1) :=
  ⟨some (bar (3, 1)), by unfold branch; decide, by unfold branch bar; decide⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_385734.main := by
  intro Curve overQ genus maps leg isog weak compact X₁ h1 h2 h3 h4 h5 h6
  obtain ⟨X, hXQ, hXmaps, hXg⟩ :=
    h1 (3, 1) Sol.valid_t Sol.valid_bt Sol.ex_x Sol.ex_y Sol.bl Sol.bl_nodup Sol.bl_mem
  rw [Sol.bl_length] at hXg
  have hg : genus X = 2 := by omega
  refine ⟨X, hXQ, hg, ?_⟩
  intro G hG hw
  obtain ⟨n, hn, hP⟩ := hG
  have hc : maps (compact G) X := h3 G X ⟨n, hn, hP⟩ (by omega) hw
  have hx : maps (X₁ (n ^ 2)) (compact G) := by
    refine h4 G n (n ^ 2) ⟨n, hn, hP⟩ hn (pow_pos hn 2) ?_
    intro A hA
    obtain ⟨a, b, c, d, rfl⟩ := hA
    refine ⟨(1 + n * (n * a), n * b, n * c, 1 + n * (n * d)), hP _ ⟨n * a, b, c, n * d, rfl⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show n * (1 + n ^ 2 * a) = n * (1 + n * (n * a))
      ring
    · show n * b = n * b
      rfl
    · show n ^ 2 * c = n * (n * c)
      ring
    · show 1 + n ^ 2 * d = 1 + n * (n * d)
      ring
  have hxX : maps (X₁ (n ^ 2)) X := h2 _ _ _ hx hc
  have hxt : maps (X₁ (n ^ 2)) (leg (3, 1)) := h2 _ _ _ hxX hXmaps
  have hiso := h5 (n ^ 2) (3, 1) (pow_pos hn 2) Sol.valid_t hxt
  have hiff := h6 (3, 1) _ Sol.valid_t Sol.valid_bt hiso
  exact Sol.not_integral (hiff.mpr Sol.integral_bar)
