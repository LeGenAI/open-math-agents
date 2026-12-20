import OMAStatements.S_mo_59088
import Mathlib.FieldTheory.Finite.Basic

namespace Sol
open OMA.S_mo_59088 Polynomial

theorem frob {K : Type} [Field K] [ExpChar K 5] (x y : K) (h : onCurve x y) :
    onCurve (x ^ 5) (y ^ 5) := by
  unfold onCurve at h ⊢
  calc (y ^ 5) ^ 2 = (y ^ 2) ^ 5 := by ring
    _ = (x ^ 5 - x) ^ 5 := by rw [h]
    _ = (x ^ 5) ^ 5 - x ^ 5 := sub_pow_expChar (x ^ 5) x

theorem pow_five_succ {K : Type} [Field K] (x : K) (n : ℕ) :
    x ^ (5 ^ (n + 1)) = (x ^ (5 ^ n)) ^ 5 := by
  rw [pow_succ (5 : ℕ) n]
  exact pow_mul x (5 ^ n) 5

theorem iter {K J : Type} [Field K] [ExpChar K 5] (aj : K → K → J) (F : J → J)
    (hF : ∀ x y, onCurve x y → F (aj x y) = aj (x ^ 5) (y ^ 5)) (n : ℕ) :
    ∀ x y : K, onCurve x y →
      onCurve (x ^ (5 ^ n)) (y ^ (5 ^ n)) ∧ F^[n] (aj x y) = aj (x ^ (5 ^ n)) (y ^ (5 ^ n)) := by
  induction n with
  | zero =>
    intro x y h
    refine ⟨by simpa using h, by simp⟩
  | succ n ih =>
    intro x y h
    obtain ⟨h1, h2⟩ := ih x y h
    refine ⟨?_, ?_⟩
    · rw [pow_five_succ x n, pow_five_succ y n]
      exact frob _ _ h1
    · rw [Function.iterate_succ_apply', h2, hF _ _ h1, pow_five_succ x n, pow_five_succ y n]

theorem exists_moved {K : Type} [Field K] [Infinite K] (n : ℕ) (hn : 0 < n) :
    ∃ x : K, x ^ (5 ^ n) ≠ x := by
  classical
  have hp : (X ^ 5 ^ n - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero K (Nat.pos_iff_ne_zero.mp hn) (by norm_num)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (X ^ 5 ^ n - X : K[X]).roots.toFinset
  refine ⟨x, fun h => hx ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  simp [h]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  intro K _ _ _ _
  refine ⟨fun x y h => Sol.frob x y h, ?_⟩
  intro J _ aj F hne hinj hF
  have h00 : OMA.S_mo_59088.onCurve (0 : K) 0 := by
    unfold OMA.S_mo_59088.onCurve
    norm_num
  refine ⟨⟨aj 0 0, ?_⟩, ?_, ?_⟩
  · rw [hF 0 0 h00]
    have h0 : (0 : K) ^ 5 = 0 := by norm_num
    rw [h0]
    exact hne 0 0 h00
  · intro x y h
    exact ⟨x ^ 5, y ^ 5, Sol.frob x y h, hF x y h⟩
  · intro n hn
    obtain ⟨x, hx⟩ := Sol.exists_moved (K := K) n hn
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 5 - x) (by norm_num : 0 < 2)
    have hc : OMA.S_mo_59088.onCurve x y := hy
    refine ⟨x, y, hc, fun heq => hx ?_⟩
    obtain ⟨h1, h2⟩ := Sol.iter aj F hF n x y hc
    rw [h2] at heq
    exact hinj _ _ _ _ h1 hc heq
