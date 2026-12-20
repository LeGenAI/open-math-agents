import OMAStatements.S_mo_128668
import Mathlib

namespace Sol

theorem sat_iff (a b d x y : Int) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    OMA.S_mo_128668.sat (d*a) (d*b) x y ↔ 0 ≤ a*x+b*y := by
  constructor
  · rintro ⟨k, hk, j, h1, h2⟩
    have key : a*(k*x+(d*b)*j) + b*(k*y-(d*a)*j) = k*(a*x+b*y) := by ring
    have hs : 0 ≤ a*(k*x+(d*b)*j) + b*(k*y-(d*a)*j) :=
      add_nonneg (mul_nonneg ha.le h1) (mul_nonneg hb.le h2)
    rw [key] at hs
    by_contra hc
    push_neg at hc
    have hneg := mul_neg_of_pos_of_neg hk hc
    linarith
  · intro hxy
    refine ⟨d*a*b, mul_pos (mul_pos hd ha) hb, b*y, ?_, ?_⟩
    · have e1 : d*a*b*x+(d*b)*(b*y) = (d*b)*(a*x+b*y) := by ring
      rw [e1]
      exact mul_nonneg (mul_pos hd hb).le hxy
    · have e2 : d*a*b*y-(d*a)*(b*y) = 0 := by ring
      rw [e2]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_128668.main := by
  intro a b d p q ha hb hd h
  refine ⟨fun x y => Sol.sat_iff a b d x y ha hb hd, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨by linear_combination x*h, by linear_combination y*h⟩
  · intro u v
    exact ⟨by linear_combination u*h, by linear_combination v*h⟩
  · exact ⟨by ring, by linear_combination d*h⟩
