import OMAStatements.S_mo_63707
import Mathlib

namespace Sol

open OMA.S_mo_63707

theorem key (d g : Nat) (P H : Nat → Prop) (f h : Nat → Nat)
    (hg : 2 * g = (d + 3) * (d + 2)) (hP : P (d + 4))
    (hPj : ∀ j, P j → 2 * g ≤ (j - 1) * (j - 2))
    (hH : ∀ j, H j → ∃ k, k ≤ j ∧ g + 1 ≤ k)
    (hf : ∀ m, 2 ≤ m → f m + g = m * (2 * g - 2) + 1)
    (hh : ∀ m, 2 ≤ m → h m + g = m * (2 * g - 2) + 1) :
    minimum P (d + 4) ∧
    (∀ j, H j → 2 * (d + 4) + d * (d + 3) ≤ 2 * j) ∧
    (∀ m, 2 ≤ m → f m = h m ∧ f (m + 1) = f m + (2 * g - 2)) := by
  refine ⟨⟨hP, fun j hj => ?_⟩, fun j hj => ?_, fun m hm => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 := hPj j hj
    have ha : j - 1 ≤ d + 2 := by omega
    have hb : j - 2 ≤ d + 1 := by omega
    have hc : (j - 1) * (j - 2) ≤ (d + 2) * (d + 1) := Nat.mul_le_mul ha hb
    have hd : (d + 2) * (d + 1) < (d + 3) * (d + 2) := by nlinarith
    have hlt2 := lt_of_le_of_lt (h1.trans hc) hd
    rw [← hg] at hlt2
    exact lt_irrefl _ hlt2
  · obtain ⟨k, hk1, hk2⟩ := hH j hj
    nlinarith
  · have e1 := hf m hm
    have e2 := hh m hm
    have e3 := hf (m + 1) (by omega)
    rw [Nat.add_mul, one_mul] at e3
    exact ⟨by omega, by omega⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_63707.main :=
  fun d g P H f h hg hP hPj hH hf hh => Sol.key d g P H f h hg hP hPj hH hf hh
