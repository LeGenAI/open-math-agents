import OMAStatements.S_mo_295615
import Mathlib.Tactic

namespace Sol

theorem cube_eq_one {k : Type} [Field k] [CharP k 3] (x : k) : x^3 = 1 ↔ x = 1 := by
  constructor
  · intro h
    have h3 : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
    have hc : (x - 1)^3 = 0 := by linear_combination h + (x - x^2) * h3
    have hx : x - 1 = 0 := (pow_eq_zero_iff (by norm_num)).mp hc
    exact sub_eq_zero.mp hx
  · intro h
    rw [h, one_pow]

theorem last (a b generic special : Nat) : a+1=2 → b=1 →
      generic=3^2 → special=3 → generic ≠ special ∧ b ≠ 3^a := by
  intro ha hb hg hs
  obtain rfl : a = 1 := by omega
  subst hb
  subst hg
  subst hs
  decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_295615.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, Sol.last⟩
  intro k _ _ x
  exact Sol.cube_eq_one x
