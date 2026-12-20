import OMAStatements.S_mo_223752
import Mathlib

namespace Sol

open OMA.S_mo_223752

/-- The tame exponent equals `(ps - qr)(bc - ad)`. -/
theorem tame_eq (a b c d p q r s : Int) (h : p * s - q * r = 1) :
    tameExp a b c d p q r s = b * c - a * d := by
  unfold tameExp
  linear_combination (b * c - a * d) * h

theorem part1 : Part1TameSymbolAndBlowup := by
  refine ⟨tame_eq, ?_, ?_, ?_, ?_⟩
  · intro m c d h
    apply h
    have e : tameExp 0 0 c d 1 1 0 1 = 0 := by
      unfold tameExp
      ring
    rw [e]
    exact dvd_zero _
  · intro m a b h
    apply h
    have e : tameExp a b 0 0 1 1 0 1 = 0 := by
      unfold tameExp
      ring
    rw [e]
    exact dvd_zero _
  · intro m p q r s hm hps hdvd
    rw [tame_eq 1 0 0 1 p q r s hps] at hdvd
    have e : (0 : Int) * 0 - 1 * 1 = -1 := by norm_num
    rw [e] at hdvd
    have h1 : Int.ofNat m ∣ 1 := dvd_neg.mp hdvd
    have h2 : Int.ofNat m = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg m) h1
    have h3 : m = 1 := Int.ofNat.inj h2
    omega
  · intro m a b c d p q r s hps hdvd h
    apply h
    rw [tame_eq a b c d p q r s hps]
    have e : b * c - a * d = -(a * d - b * c) := by ring
    rw [e]
    exact dvd_neg.mpr hdvd

theorem p2a (h : RatFun5) (hd : h.deg = 0) :
    (cremonaPullbackFun h).deg = 0 ∧ cremonaPullbackFun (cremonaPullbackFun h) = h := by
  obtain ⟨x, y, z, l, c⟩ := h
  have hd' : x + y + z + l + 2 * c = 0 := hd
  constructor
  · show (y + z + c) + (x + z + c) + (x + y + c) + c + 2 * l = 0
    omega
  · show RatFun5.mk ((x + z + c) + (x + y + c) + l) ((y + z + c) + (x + y + c) + l)
        ((y + z + c) + (x + z + c) + l) l c = RatFun5.mk x y z l c
    congr 1 <;> omega

theorem part2 : Part2CremonaRamificationChange := by
  refine ⟨p2a, ⟨by decide, by decide, by decide, by decide⟩, ?_, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_, ?_, ⟨rfl, by decide⟩⟩
  · intro D
    cases D <;> decide
  · intro D
    cases D <;> decide
  · intro D
    cases D <;> decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_223752.main :=
  ⟨Sol.part1, Sol.part2⟩
