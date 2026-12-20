import OMAStatements.S_mo_513186
import Mathlib

namespace Sol

open OMA.S_mo_513186

theorem part1 (n : Nat) : emptyAfterInvertingTwo (test n) := by
  refine ⟨n + 1, ?_⟩
  show 2 ^ (n + 1) * 1 % 2 ^ (n + 1) = 2 ^ (n + 1) * 0 % 2 ^ (n + 1)
  rw [mul_one, mul_zero, Nat.mod_self, Nat.zero_mod]

theorem part2 (Center Chart : Type) (inside : Chart → Center → Prop)
    (eq : Chart → Nat → Nat → Prop)
    (hcover : ∀ p, ∃ i, inside i p)
    (hempty : ∀ i, emptyAfterInvertingTwo (eq i))
    (hsub : ∀ p q : Center, p = q) :
    ¬ (∀ n, emptyAfterInvertingTwo (test n) →
         ∃ p, ∀ i, inside i p → ∀ a b, eq i a b → test n a b) := by
  intro H
  obtain ⟨p, -⟩ := H 0 (part1 0)
  obtain ⟨i, hi⟩ := hcover p
  obtain ⟨k, hk⟩ := hempty i
  obtain ⟨p', hp'⟩ := H k (part1 k)
  have e : p = p' := hsub p p'
  subst e
  have h := hp' i hi _ _ hk
  have h2 : 2 ^ k * 1 % 2 ^ (k + 1) = 2 ^ k * 0 % 2 ^ (k + 1) := h
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_add_one k)
  rw [mul_one, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at h2
  exact pow_ne_zero k (by norm_num) h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_513186.main :=
  ⟨Sol.part1, fun Center Chart inside eq hcover hempty hsub =>
    Sol.part2 Center Chart inside eq hcover hempty hsub⟩
