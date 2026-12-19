import OMAStatements.S_mo_428174

namespace Sol

/-- Regroup a sum over pairs `(i, j)` of `c (i, j) • (a i j • v i)` by the first index. -/
theorem regroup {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n d : ℕ}
    (a : Fin n → Fin d → K) (v : Fin n → V) (c : Fin n × Fin d → ℤ) :
    ∑ p, c p • (a p.1 p.2 • v p.1) = ∑ i, (∑ j, c (i, j) • a i j) • v i := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (smul_assoc (c (i, j)) (a i j) (v i)).symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_428174.main := by
  intro K _ _ m n I v hv a ha
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h1 := (Fintype.linearIndependent_iff.mp hv) (fun i => ∑ j, c (i, j) • a i j)
      ((Sol.regroup a v c).symm.trans hc) p.1
    exact (Fintype.linearIndependent_iff.mp (ha p.1).1) (fun j => c (p.1, j)) h1 p.2
  · ext w
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun ℤ, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨fun i => ∑ j, c (i, j) • a i j, fun i => ?_, Sol.regroup a v c⟩
      have h : (∑ j, c (i, j) • a i j) ∈ Submodule.span ℤ (Set.range (a i)) :=
        (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨fun j => c (i, j), rfl⟩
      rw [← SetLike.mem_coe, (ha i).2, SetLike.mem_coe, FractionalIdeal.mem_coe] at h
      exact h
    · rintro ⟨x, hx, rfl⟩
      have hc : ∀ i, ∃ c : Fin (Module.finrank ℚ K) → ℤ, ∑ j, c j • a i j = x i := by
        intro i
        have hxi : x i ∈ Submodule.span ℤ (Set.range (a i)) := by
          rw [← SetLike.mem_coe, (ha i).2, SetLike.mem_coe, FractionalIdeal.mem_coe]
          exact hx i
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxi
      choose c hc using hc
      refine ⟨fun p => c p.1 p.2, (Sol.regroup a v (fun p => c p.1 p.2)).trans ?_⟩
      refine Finset.sum_congr rfl fun i _ => ?_
      show (∑ j, c i j • a i j) • v i = x i • v i
      rw [hc i]
