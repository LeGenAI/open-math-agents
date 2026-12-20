import OMAStatements.S_mo_164682
import Mathlib

namespace Sol

open OMA.S_mo_164682

/-- In a solution with `a` and `c` not both even, `a` and `c` are both odd. -/
theorem odd_of_eq (p α : Nat) (a b c : Int) (hac : ¬ (2 ∣ a ∧ 2 ∣ c))
    (heq : a ^ (p + 1) + 2 ^ (α + 1) * b ^ (p + 1) + c ^ (p + 1) = 0) :
    ¬ Even a ∧ ¬ Even c := by
  have hE : Even (a ^ (p + 1) + 2 ^ (α + 1) * b ^ (p + 1) + c ^ (p + 1)) := by
    rw [heq]; exact Even.zero
  have h2 : Even ((2 : Int) ^ (α + 1) * b ^ (p + 1)) :=
    Int.even_mul.2 (Or.inl (Int.even_pow.2 ⟨even_two, Nat.succ_ne_zero α⟩))
  have ha : Even (a ^ (p + 1)) ↔ Even a := Int.even_pow' (Nat.succ_ne_zero p)
  have hc : Even (c ^ (p + 1)) ↔ Even c := Int.even_pow' (Nat.succ_ne_zero p)
  rw [Int.even_add, Int.even_add, ha, hc] at hE
  have hac' : ¬ (Even a ∧ Even c) := fun h => hac ⟨h.1.two_dvd, h.2.two_dvd⟩
  constructor
  · intro h
    exact hac' ⟨h, hE.1 (iff_of_true h h2)⟩
  · intro h
    exact hac' ⟨(hE.2 h).2 h2, h⟩

/-- `4 ∣ 2^(α+1) b^(p+1)` unless `α = 0` and `b` is odd. -/
theorem four_dvd_iff (α p : Nat) (b : Int) :
    (4 : Int) ∣ 2 ^ (α + 1) * b ^ (p + 1) ↔ (¬ α = 0 ∨ Even b) := by
  cases α with
  | zero =>
    have h4 : (4 : Int) = 2 * 2 := by norm_num
    rw [h4, zero_add, pow_one, mul_dvd_mul_iff_left two_ne_zero]
    refine (even_iff_two_dvd.symm.trans (Int.even_pow' (Nat.succ_ne_zero p))).trans ?_
    simp
  | succ k =>
    have h : (2 : Int) ^ (k + 1 + 1) * b ^ (p + 1) = 4 * (2 ^ k * b ^ (p + 1)) := by ring
    rw [h]
    exact iff_of_true (dvd_mul_right 4 _) (Or.inl (Nat.succ_ne_zero k))

/-- The genus of `X_0(2^u)` vanishes for `u ≤ 4`. -/
theorem genus_eq_zero : ∀ u : Nat, u < 5 → genusX0Pow2 u = 0 := by
  decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_164682.main := by
  intro p α t a b c hac heq ht hdiv
  obtain ⟨ha, hc⟩ := Sol.odd_of_eq p α a b c hac heq
  have hP : (α = 0 ∧ ¬ 2 ∣ a * b * c) ↔ ¬ (¬ α = 0 ∨ Even b) := by
    have e : 2 ∣ a * b * c ↔ ((Even a ∨ Even b) ∨ Even c) :=
      even_iff_two_dvd.symm.trans (Int.even_mul.trans (or_congr Int.even_mul Iff.rfl))
    rw [e]
    tauto
  have key : t ≤ 3 ↔ (¬ α = 0 ∨ Even b) := hdiv.trans (Sol.four_dvd_iff α p b)
  have ht5 : t = 5 ↔ (α = 0 ∧ ¬ 2 ∣ a * b * c) := by
    rw [hP, ← key]
    constructor <;> intro h <;> omega
  refine ⟨ht5, Iff.trans ?_ ht5⟩
  constructor
  · rintro ⟨u, hu, hg⟩
    by_contra hne
    have hu5 : u < 5 := by omega
    rw [Sol.genus_eq_zero u hu5] at hg
    exact absurd hg (by decide)
  · intro h5
    exact ⟨5, by omega, by decide⟩
