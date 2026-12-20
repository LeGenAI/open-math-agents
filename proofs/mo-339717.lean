import OMAStatements.S_mo_339717
import Mathlib

namespace Sol

open OMA.S_mo_339717

theorem height_zero (q : ℕ → ℚ) : height q 0 = 0 := by
  simp [height]

theorem height_succ (q : ℕ → ℚ) (k : ℕ) : height q (k + 1) = height q k + q k := by
  simp only [height, Finset.sum_range_succ]

/-- A sequence that is nonnegative at both ends, and whose increments do not
increase at every interior point where it is negative, is nonnegative. -/
theorem concave_nonneg (f : ℕ → ℚ) (n : ℕ) (h0 : 0 ≤ f 0) (hn : 0 ≤ f n)
    (hc : ∀ j, j + 1 < n →
      0 ≤ f (j + 1) ∨ f (j + 1 + 1) - f (j + 1) ≤ f (j + 1) - f j) :
    ∀ k, k ≤ n → 0 ≤ f k := by
  have R : ∀ m k, k + m = n → f k < 0 → (k < n → f (k + 1) - f k ≤ 0) → False := by
    intro m
    induction m with
    | zero =>
      intro k hk hf _
      have hkn : k = n := by omega
      rw [hkn] at hf
      linarith
    | succ m ih =>
      intro k hk hf hd
      have hkn : k < n := by omega
      have hd' := hd hkn
      have hf1 : f (k + 1) < 0 := by linarith
      refine ih (k + 1) (by omega) hf1 ?_
      intro hk1
      rcases hc k hk1 with h | h
      · linarith
      · linarith
  have L : ∀ k, f k < 0 → 0 < f (k + 1) - f k → k < n → False := by
    intro k
    induction k with
    | zero =>
      intro hf _ _
      linarith
    | succ k ih =>
      intro hf hd hk
      rcases hc k hk with h | h
      · linarith
      · exact ih (by linarith) (by linarith) (by omega)
  intro k hk
  by_contra hneg
  have hneg' : f k < 0 := not_le.mp hneg
  rcases lt_or_eq_of_le hk with hlt | heq
  · by_cases hd : f (k + 1) - f k ≤ 0
    · exact R (n - k) k (by omega) hneg' (fun _ => hd)
    · exact L k hneg' (not_le.mp hd) hlt
  · rw [heq] at hneg'
    linarith

end Sol

open OMA.S_mo_339717

theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hclosed n D p q hne
  obtain ⟨x, hxp, hxq⟩ := hne
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hxq⟩
  obtain ⟨hpD, hpanti, hpbound, -⟩ := hxp
  obtain ⟨hqD, hqanti, -, -⟩ := hy
  have hPQ : height p n = height q n := hpD.trans hqD.symm
  have hv : ∀ j, j + 1 < n → q (j + 1) < q j → height q (j + 1) ≤ height p (j + 1) := by
    intro j hj hlt
    have hsub : stratum forget n D q ⊆ Set.range (forget (j + 1) (height q (j + 1))) := by
      intro z hz
      obtain ⟨-, -, -, h4⟩ := hz
      exact h4 j hj hlt
    have hx : x ∈ Set.range (forget (j + 1) (height q (j + 1))) :=
      closure_minimal hsub (hclosed (j + 1) (height q (j + 1))).isClosed_range hxq
    exact hpbound (j + 1) hj.le (height q (j + 1)) hx
  have hc : ∀ j, j + 1 < n →
      0 ≤ height p (j + 1) - height q (j + 1) ∨
      height p (j + 1 + 1) - height q (j + 1 + 1) - (height p (j + 1) - height q (j + 1)) ≤
        height p (j + 1) - height q (j + 1) - (height p j - height q j) := by
    intro j hj
    by_cases hlt : q (j + 1) < q j
    · left
      linarith [hv j hj hlt]
    · right
      have hq : q (j + 1) = q j := le_antisymm (hqanti j hj) (not_lt.mp hlt)
      have hp : p (j + 1) ≤ p j := hpanti j hj
      rw [Sol.height_succ p (j + 1), Sol.height_succ q (j + 1), Sol.height_succ p j,
        Sol.height_succ q j]
      linarith
  have h0 : 0 ≤ height p 0 - height q 0 :=
    le_of_eq (by rw [Sol.height_zero, Sol.height_zero, sub_self])
  have hn : 0 ≤ height p n - height q n :=
    le_of_eq (by rw [hPQ, sub_self])
  have key := Sol.concave_nonneg (fun k => height p k - height q k) n h0 hn hc
  refine ⟨hPQ, fun k hk => ⟨?_, ?_⟩⟩
  · have h1 : 0 ≤ height p k - height q k := key k hk
    linarith
  · have h1 : 0 ≤ height p k - height q k := key k hk
    linarith
