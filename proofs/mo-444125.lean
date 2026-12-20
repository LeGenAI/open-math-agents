import OMAStatements.S_mo_444125
import Mathlib

namespace Sol

theorem part1 {M K : Type} [MetricSpace M] [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (P : M → M) (π : K → M) (γ : K → ℝ → M) (ℓ : ℝ)
    (hP : LipschitzWith 1 P) (hπ : Continuous π)
    (hγc : ∀ t : ℝ, Continuous (fun k : K => γ k t))
    (hγ : ∀ k : K, LipschitzWith 1 (γ k)) :
    LipschitzWith 1
      (fun r : ℝ => sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r)))))) := by
  have hbdd : ∀ r : ℝ, BddAbove (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r))))) := by
    intro r
    have hc : Continuous (fun k : K => dist (π k) (P (γ k (ℓ + r)))) :=
      hπ.dist (hP.continuous.comp (hγc (ℓ + r)))
    exact (isCompact_range hc).bddAbove
  have hpt : ∀ (k : K) (r s : ℝ),
      dist (π k) (P (γ k (ℓ + r))) ≤ dist (π k) (P (γ k (ℓ + s))) + dist r s := by
    intro k r s
    have h1 := dist_triangle (π k) (P (γ k (ℓ + s))) (P (γ k (ℓ + r)))
    have h2 := hP.dist_le_mul (γ k (ℓ + s)) (γ k (ℓ + r))
    have h3 := (hγ k).dist_le_mul (ℓ + s) (ℓ + r)
    rw [NNReal.coe_one, one_mul] at h2 h3
    rw [dist_add_left, dist_comm s r] at h3
    linarith
  refine LipschitzWith.of_le_add ?_
  intro r s
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  have h4 : dist (π k) (P (γ k (ℓ + s))) ≤
      sSup (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + s))))) :=
    le_csSup (hbdd s) ⟨k, rfl⟩
  have h5 := hpt k r s
  linarith

theorem part2 (Q : ℝ → Prop) (hQ0 : Q 0) (hS : IsClosed {t : ℝ | 0 ≤ t ∧ Q t})
    (hext : ∀ l : ℝ, 0 ≤ l → (∀ t : ℝ, 0 ≤ t → t ≤ l → Q t) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ l + ε → Q t) :
    ∀ t : ℝ, 0 ≤ t → Q t := by
  intro t₀ ht₀
  by_contra hnot
  set A : Set ℝ := {l : ℝ | 0 ≤ l ∧ ∀ t : ℝ, 0 ≤ t → t ≤ l → Q t} with hAdef
  have hA0 : (0 : ℝ) ∈ A := by
    refine ⟨le_rfl, fun t h1 h2 => ?_⟩
    have : t = 0 := le_antisymm h2 h1
    rw [this]
    exact hQ0
  have hAbdd : BddAbove A := by
    refine ⟨t₀, fun l hl => ?_⟩
    by_contra hlt
    exact hnot (hl.2 t₀ ht₀ (le_of_lt (not_le.mp hlt)))
  have hL0 : 0 ≤ sSup A := le_csSup hAbdd hA0
  have hbelow : Set.Ico 0 (sSup A) ⊆ {t : ℝ | 0 ≤ t ∧ Q t} := by
    rintro t ⟨h0, hlt⟩
    obtain ⟨l, hl, htl⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ hlt
    exact ⟨h0, hl.2 t h0 (le_of_lt htl)⟩
  have hall : ∀ t : ℝ, 0 ≤ t → t ≤ sSup A → Q t := by
    intro t h0 h1
    rcases hL0.eq_or_lt with heq | hpos
    · have : t = 0 := le_antisymm (heq ▸ h1) h0
      rw [this]
      exact hQ0
    · have hsub : Set.Icc 0 (sSup A) ⊆ {t : ℝ | 0 ≤ t ∧ Q t} := by
        rw [← closure_Ico (ne_of_lt hpos)]
        exact closure_minimal hbelow hS
      exact (hsub ⟨h0, h1⟩).2
  obtain ⟨ε, hε, hεQ⟩ := hext (sSup A) hL0 hall
  have hmem : sSup A + ε ∈ A := ⟨by linarith, hεQ⟩
  have := le_csSup hAbdd hmem
  linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_444125.main :=
  ⟨Sol.part1, Sol.part2⟩
