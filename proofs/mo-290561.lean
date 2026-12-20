import OMAStatements.S_mo_290561
import Mathlib.Tactic.LinearCombination

namespace Sol

open OMA.S_mo_290561

theorem chow_ext {R : Type} {a b : ChowClass R} (h0 : a.d0 = b.d0) (h1 : a.d1 = b.d1)
    (h2 : a.d2 = b.d2) (h3 : a.d3 = b.d3) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  dsimp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

theorem bundle_ext {R : Type} {a b : BundleChern R} (h0 : a.rk = b.rk) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  dsimp only at h0 h1 h2 h3
  subst h0 h1 h2 h3
  rfl

end Sol

open OMA.S_mo_290561 in
theorem OMA.solution : type_of% @OMA.S_mo_290561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C E F
    refine Sol.chow_ext ?_ ?_ ?_ ?_ <;> dsimp only [chernChar, whitneySum, chowAdd] <;> ring
  · intro R _ C E
    refine Sol.bundle_ext rfl rfl ?_ ?_
    · dsimp only [chernChar, chernFromChar]
      linear_combination E.c2 * C.two_mul_inv2
    · dsimp only [chernChar, chernFromChar]
      linear_combination E.c3 * C.two_mul_inv2 +
        C.inv2 * (E.c1 ^ 3 - 2 * E.c1 * E.c2 + 2 * E.c3) * C.three_mul_inv3
  · intro R _ C a
    refine Sol.chow_ext rfl rfl ?_ ?_
    · dsimp only [chernChar, chernFromChar]
      linear_combination (a.d2 - a.d1 ^ 2 * C.inv2) * C.two_mul_inv2
    · dsimp only [chernChar, chernFromChar]
      linear_combination (a.d3 + 2 * a.d3 * C.inv2 - 6 * a.d3 * C.inv2 * C.inv3 -
          a.d1 ^ 3 * C.inv2 * C.inv3) * C.two_mul_inv2 +
        C.inv2 ^ 2 * (a.d1 ^ 3 * C.inv3 + 4 * a.d3) * C.three_mul_inv3
  · intro R _ C d₁ d₂
    refine Sol.chow_ext ?_ ?_ ?_ ?_
    · dsimp only [chernChar, lineBundle, chowMul]
      ring
    · dsimp only [chernChar, lineBundle, chowMul]
      ring
    · dsimp only [chernChar, lineBundle, chowMul]
      linear_combination d₁ * d₂ * C.two_mul_inv2
    · dsimp only [chernChar, lineBundle, chowMul]
      linear_combination d₁ * d₂ * C.inv2 * (d₁ + d₂) * C.three_mul_inv3
  · intro R _ C E
    refine ⟨fun hr => ⟨hr, rfl⟩, fun hr h1 => ⟨hr, h1, ?_⟩, fun hr h1 h2 => ⟨hr, h1, ?_, ?_⟩⟩
    · show C.inv2 * (E.c1 * E.c1 - 2 * E.c2) = -E.c2
      rw [h1]
      linear_combination (-E.c2) * C.two_mul_inv2
    · show C.inv2 * (E.c1 * E.c1 - 2 * E.c2) = 0
      rw [h1, h2]
      ring
    · show 2 * (C.inv2 * C.inv3 * (E.c1 * E.c1 * E.c1 - 3 * E.c1 * E.c2 + 3 * E.c3)) = E.c3
      rw [h1, h2]
      linear_combination E.c3 * C.two_mul_inv2 + 2 * E.c3 * C.inv2 * C.three_mul_inv3
