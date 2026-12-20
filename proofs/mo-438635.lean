import OMAStatements.S_mo_438635
import Mathlib

namespace Sol

theorem part1 (x y z : Int) (h : x*x + y*y + z*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx := mul_self_nonneg x
  have hy := mul_self_nonneg y
  have hz := mul_self_nonneg z
  refine ⟨mul_self_eq_zero.mp ?_, mul_self_eq_zero.mp ?_, mul_self_eq_zero.mp ?_⟩ <;> linarith

theorem part2 {K : Type} [Lean.Grind.Field K] (i x y z : K) (hi : i*i = -1)
    (h : x*x+y*y+z*z = 0) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    (x ≠ 0 ∨ y ≠ 0) ∧ (x+i*y)*(-x+i*y) = z*z := by
  refine ⟨?_, by grind⟩
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exfalso
      subst hx
      subst hy
      have hz : z * z = 0 := by grind
      have hz0 : z = 0 := by
        rcases Lean.Grind.Field.of_mul_eq_zero hz with h1 | h1 <;> exact h1
      rcases hne with h1 | h1 | h1
      · exact h1 rfl
      · exact h1 rfl
      · exact h1 hz0
    · exact Or.inr hy
  · exact Or.inl hx

theorem part3 {K : Type} [Lean.Grind.Field K] (u v w : K) (h : u*v = w*w)
    (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    (u ≠ 0 ∧ (u*u,w*w,u*w) = (u*u,u*v,u*w)) ∨
      (v ≠ 0 ∧ (w*w,v*v,w*v) = (v*u,v*v,v*w)) := by
  by_cases hu : u = 0
  · right
    have hw : w * w = 0 := by
      rw [← h, hu, Lean.Grind.Semiring.zero_mul]
    have hw0 : w = 0 := by
      rcases Lean.Grind.Field.of_mul_eq_zero hw with h1 | h1 <;> exact h1
    have hv : v ≠ 0 := by
      rcases hne with h1 | h1 | h1
      · exact absurd hu h1
      · exact h1
      · exact absurd hw0 h1
    refine ⟨hv, ?_⟩
    rw [Lean.Grind.CommSemiring.mul_comm v u, h, Lean.Grind.CommSemiring.mul_comm v w]
  · left
    exact ⟨hu, by rw [h]⟩

theorem two_pow_gt (n : ℕ) : (n : ℤ) < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
    push_cast
    rw [pow_succ]
    linarith

theorem bdd_zero {G : Type} (mul : G → G → G) (f : G → Int)
    (hmul : ∀ g h, f (mul g h) = f g + f h)
    (hi lo : Int) (hb : ∀ g, lo ≤ f g ∧ f g ≤ hi) (g : G) : f g = 0 := by
  have hit : ∀ n : ℕ, ∃ t, f t = 2 ^ n * f g := by
    intro n
    induction n with
    | zero => exact ⟨g, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨mul t t, by rw [hmul, ht, pow_succ]; ring⟩
  rcases lt_trichotomy (f g) 0 with hlt | heq | hgt
  · exfalso
    have hk : f g ≤ -1 := by omega
    obtain ⟨t, ht⟩ := hit (-lo).toNat
    have h1 := (hb t).1
    rw [ht] at h1
    have h2 := two_pow_gt (-lo).toNat
    have h3 := Int.self_le_toNat (-lo)
    have hpos : (0 : ℤ) < 2 ^ (-lo).toNat := by positivity
    have h4 := mul_le_mul_of_nonneg_left hk hpos.le
    linarith
  · exact heq
  · exfalso
    have hk : 1 ≤ f g := by omega
    obtain ⟨t, ht⟩ := hit hi.toNat
    have h1 := (hb t).2
    rw [ht] at h1
    have h2 := two_pow_gt hi.toNat
    have h3 := Int.self_le_toNat hi
    have hpos : (0 : ℤ) < 2 ^ hi.toNat := by positivity
    have h4 := mul_le_mul_of_nonneg_left hk hpos.le
    linarith

theorem part4 {G Bk BX BY : Type} (mul : G → G → G)
    (d : BX → G → Int) (cx : Bk → BX) (cy : Bk → BY) (pull : BY → BX)
    (hmul : ∀ b g h, d b (mul g h) = d b g + d b h)
    (hbd : ∀ b, ∃ hi lo, ∀ g, lo ≤ d b g ∧ d b g ≤ hi)
    (hex : ∀ b, (∀ g, d b g = 0) → ∃ a, cx a = b)
    (hpc : ∀ a, pull (cy a) = cx a) :
    ∀ b, ∃ y, pull y = b := by
  intro b
  obtain ⟨hi, lo, hb⟩ := hbd b
  have key : ∀ g, d b g = 0 := fun g => bdd_zero mul (d b) (hmul b) hi lo hb g
  obtain ⟨a, ha⟩ := hex b key
  exact ⟨cy a, by rw [hpc, ha]⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_438635.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
