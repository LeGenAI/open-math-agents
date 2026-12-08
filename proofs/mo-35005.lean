import OMAStatements.S_mo_35005

namespace ClenshawSumProof

/-- Clenshaw's backward step: the tail sum from `m` equals `y m * F m + β m * y (m + 1) * F (m - 1)`. -/
theorem tail (n : ℕ) (x : ℝ) (α β c : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (y : ℕ → ℝ)
    (hF : ∀ k : ℕ, 1 ≤ k → F (k + 1) x = α k * F k x + β k * F (k - 1) x)
    (h2 : y (n + 2) = 0) (h1 : y (n + 1) = 0)
    (hy : ∀ k : ℕ, 1 ≤ k → k ≤ n → y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k) :
    ∀ t m : ℕ, m + t = n + 1 → 1 ≤ m →
      ∑ k ∈ Finset.Ico m (n + 1), c k * F k x = y m * F m x + β m * y (m + 1) * F (m - 1) x := by
  intro t
  induction t with
  | zero =>
    intro m hm _
    have hm' : m = n + 1 := by omega
    subst hm'
    simp [h1, h2]
  | succ t ih =>
    intro m hm hm1
    have hlt : m < n + 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (m + 1) (by omega) (by omega)]
    have hFm := hF m hm1
    have hym := hy m hm1 (by omega)
    simp only [Nat.add_sub_cancel] at *
    rw [hFm, hym]
    ring

theorem main_proof : ∀ (n : ℕ) (x : ℝ) (α β c : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (y : ℕ → ℝ),
    (∀ k : ℕ, 1 ≤ k → F (k + 1) x = α k * F k x + β k * F (k - 1) x) →
    y (n + 2) = 0 → y (n + 1) = 0 →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k) →
    ∑ k ∈ Finset.range (n + 1), c k * F k x = y 1 * F 1 x + (β 1 * y 2 + c 0) * F 0 x := by
  intro n x α β c F y hF h2 h1 hy
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    tail n x α β c F y hF h2 h1 hy n 1 (by omega) le_rfl]
  simp only [Nat.sub_self]
  ring

end ClenshawSumProof

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := ClenshawSumProof.main_proof
