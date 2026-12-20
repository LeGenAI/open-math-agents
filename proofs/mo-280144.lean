import OMAStatements.S_mo_280144
import Mathlib

namespace Sol

theorem pow_aux {C : Type} [CommRing C] (A B t : C) (hA : A ^ 2 = 0) :
    ∀ k : ℕ, (t * A + B) ^ (k + 1) = B ^ (k + 1) + ((k : C) + 1) * t * A * B ^ k
  | 0 => by
    push_cast
    ring
  | k + 1 => by
    rw [pow_succ, pow_aux A B t hA k]
    push_cast
    linear_combination ((k : C) + 1) * t ^ 2 * B ^ k * hA

theorem key_C {C : Type} [CommRing C] (A B : C) (hA : A ^ 2 = 0) (N : ℕ) (hN : 1 ≤ N)
    (hB : B ^ N = 0) : (2 * A + B) ^ N = 2 * (A + B) ^ N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h1 := pow_aux A B 1 hA k
  have h2 := pow_aux A B 2 hA k
  rw [one_mul] at h1
  rw [h1, h2, hB]
  ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_280144.main := by
  intro n m hn hm C R V _ _ _ target source f ι q c degree A B a b hA hB hT hdeg hsrc hfA hfB
    hc hq hpar
  have hm0 : m ≠ 0 := by omega
  have hm2 : 2 ≤ m := by omega
  have hq' : ∀ x, source ((ι x) ^ (3 * n)) = c * q x ^ m := by
    intro x
    rw [← hm]
    exact hq x
  have hval : ∀ (X : C) (v : V), f X = ι v → degree * target (X ^ (3 * n)) = c * q v ^ m := by
    intro X v hX
    rw [← hsrc, map_pow, hX, hq']
  have hzero : ∀ (X : C) (v : V), f X = ι v → X ^ (3 * n) = 0 → q v = 0 := by
    intro X v hX hX0
    have h := hval X v hX
    rw [hX0, map_zero, mul_zero] at h
    have h' : q v ^ m = 0 := by
      rcases mul_eq_zero.mp h.symm with h0 | h0
      · exact absurd h0 hc
      · exact h0
    exact (pow_eq_zero_iff hm0).mp h'
  have hqb : q b = 0 := hzero B b hfB hB
  have hA3 : A ^ (3 * n) = 0 := pow_eq_zero_of_le (by omega) hA
  have hqa : q a = 0 := hzero A a hfA hA3
  have hfAB : f (A + B) = ι (a + b) := by
    rw [map_add, hfA, hfB, map_add]
  have hf2AB : f (2 * A + B) = ι (a + a + b) := by
    rw [map_add, map_mul, map_ofNat, hfA, hfB, map_add, map_add, two_mul]
  have hAB := hval (A + B) (a + b) hfAB
  have h2AB := hval (2 * A + B) (a + a + b) hf2AB
  have hpar' : q (a + a + b) = 2 * q (a + b) := by
    have h := hpar (a + b) a
    rw [show a + b + a = a + a + b by abel, show a + b - a = b by abel, hqa, hqb] at h
    linear_combination h
  rw [Sol.key_C A B hA (3 * n) (by omega) hB, two_mul, map_add, hpar', mul_pow] at h2AB
  have h3 : ((2 : ℚ) ^ m - 2) * (degree * target ((A + B) ^ (3 * n))) = 0 := by
    linear_combination (2 : ℚ) ^ m * hAB - h2AB
  have hP : degree * target ((A + B) ^ (3 * n)) ≠ 0 := mul_ne_zero hdeg hT
  have h4 : (2 : ℚ) ^ m = 2 := by
    rcases mul_eq_zero.mp h3 with h0 | h0
    · linear_combination h0
    · exact absurd h0 hP
  have h5 : (2 : ℚ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm2
  rw [h4] at h5
  norm_num at h5
