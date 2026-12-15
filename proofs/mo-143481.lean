import OMAStatements.S_mo_143481

namespace InductiveRealsProof

open OMA.S_mo_143481

private theorem zero_mem_of_isHereditary {S : Set ℝ} (hS : IsHereditary S) : (0 : ℝ) ∈ S :=
  (show (0 : ℝ) ∈ S ∧ ∀ x ∈ S, x + 1 ∈ S from hS).1

private theorem add_one_mem_of_isHereditary {S : Set ℝ} (hS : IsHereditary S) {x : ℝ}
    (hx : x ∈ S) : x + 1 ∈ S :=
  (show (0 : ℝ) ∈ S ∧ ∀ x ∈ S, x + 1 ∈ S from hS).2 x hx

/-- `InductiveReals` is itself a hereditary subset of `ℝ`. -/
theorem isHereditary_inductiveReals : IsHereditary InductiveReals := by
  refine ⟨?_, ?_⟩
  · intro S hS
    exact zero_mem_of_isHereditary hS
  · intro x hx S hS
    have hx' : ∀ T : Set ℝ, IsHereditary T → x ∈ T := hx
    exact add_one_mem_of_isHereditary hS (hx' S hS)

/-- `InductiveReals` is contained in every hereditary subset of `ℝ`. -/
theorem inductiveReals_subset (S : Set ℝ) (hS : IsHereditary S) : InductiveReals ⊆ S := by
  intro r hr
  have hr' : ∀ T : Set ℝ, IsHereditary T → r ∈ T := hr
  exact hr' S hS

/-- The set of natural numbers embedded in `ℝ` is hereditary. -/
theorem isHereditary_natCast : IsHereditary {r : ℝ | ∃ n : ℕ, (n : ℝ) = r} := by
  refine ⟨?_, ?_⟩
  · exact ⟨0, Nat.cast_zero⟩
  · intro x hx
    have hx' : ∃ n : ℕ, (n : ℝ) = x := hx
    cases hx' with
    | intro n hn =>
      refine ⟨n + 1, ?_⟩
      rw [← hn]
      exact Nat.cast_add_one n

/-- Every natural number cast to `ℝ` belongs to every hereditary subset of `ℝ`. -/
theorem natCast_mem_of_isHereditary {S : Set ℝ} (hS : IsHereditary S) :
    ∀ n : ℕ, (n : ℝ) ∈ S
  | 0 =>
    Eq.mpr (congrArg (fun x : ℝ => x ∈ S) (Nat.cast_zero (R := ℝ)))
      (zero_mem_of_isHereditary hS)
  | n + 1 =>
    Eq.mpr (congrArg (fun x : ℝ => x ∈ S) (Nat.cast_add_one (R := ℝ) n))
      (add_one_mem_of_isHereditary hS (natCast_mem_of_isHereditary hS n))

/-- A real number belongs to `InductiveReals` if and only if it is a natural number `(n : ℝ)`. -/
theorem mem_inductiveReals_iff (r : ℝ) : r ∈ InductiveReals ↔ ∃ n : ℕ, (n : ℝ) = r := by
  refine ⟨?_, ?_⟩
  · intro hr
    have hr' : ∀ S : Set ℝ, IsHereditary S → r ∈ S := hr
    exact hr' {x : ℝ | ∃ n : ℕ, (n : ℝ) = x} isHereditary_natCast
  · intro hr
    cases hr with
    | intro n hn =>
      intro S hS
      rw [← hn]
      exact natCast_mem_of_isHereditary hS n

theorem main_proof :
    IsHereditary InductiveReals ∧
    (∀ S : Set ℝ, IsHereditary S → InductiveReals ⊆ S) ∧
    (∀ r : ℝ, r ∈ InductiveReals ↔ ∃ n : ℕ, (n : ℝ) = r) :=
  ⟨isHereditary_inductiveReals, inductiveReals_subset, mem_inductiveReals_iff⟩

end InductiveRealsProof

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := InductiveRealsProof.main_proof
