import OMAStatements.S_mo_63306

namespace ExtractorMarginalProof

theorem main_proof : ∀ {W Y S R : Type*} [Fintype W] [Fintype Y] [Fintype S] [Fintype R]
    [Nonempty S] [Nonempty R] (p : W → Y → ℝ) (hp : ∀ w y, 0 ≤ p w y)
    (hn : ∑ w, ∑ y, p w y = 1) (k ε : ℝ) (y₀ : Y)
    (hm : (∀ w, ∑ y, p w y ≤ (2 : ℝ) ^ (-k)) ∧
      ∃ w, ∑ y, p w y = (2 : ℝ) ^ (-k))
    (hy : 0 < ∑ w, p w y₀)
    (hc : (∀ w, p w y₀ / (∑ v, p v y₀) ≤ (2 : ℝ) ^ (-k/3)) ∧
      ∃ w, p w y₀ / (∑ v, p v y₀) = (2 : ℝ) ^ (-k/3))
    (ext : W → S → R)
    (strong : ∀ q : W → ℝ, (∀ w, 0 ≤ q w) → (∑ w, q w) = 1 →
      (∀ w, q w ≤ (2 : ℝ) ^ (-k)) → ∀ t : S → R → Bool,
      |(∑ s, ∑ w, if t s (ext w s) then q w else 0) / Fintype.card S -
       (∑ s, ∑ r, if t s r then (1:ℝ) else 0) / (Fintype.card S * Fintype.card R : ℝ)| ≤ ε)
    (t : S → R → Bool),
      |(∑ s, ∑ y, ∑ w, if t s (ext w s) then p w y else 0) / Fintype.card S -
       (∑ s, ∑ r, if t s r then (1:ℝ) else 0) / (Fintype.card S * Fintype.card R : ℝ)| ≤ ε := by
  intro W Y S R _ _ _ _ _ _ p hp hn k ε y₀ hm _ _ ext strong t
  have key := strong (fun w => ∑ y, p w y) (fun w => Finset.sum_nonneg fun y _ => hp w y) hn
    hm.1 t
  have hA : (∑ s, ∑ y, ∑ w, if t s (ext w s) then p w y else 0) =
      ∑ s, ∑ w, if t s (ext w s) then (∑ y, p w y) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : t s (ext w s) <;> simp [hc]
  rw [hA]
  exact key

end ExtractorMarginalProof

theorem OMA.solution : type_of% @OMA.S_mo_63306.main := ExtractorMarginalProof.main_proof
