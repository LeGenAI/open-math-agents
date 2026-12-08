import OMAStatements.S_mo_192274

namespace LandauPartitionProof

open Equiv

/-- Dropping the parts equal to `1` does not change the lcm of a multiset of positive integers. -/
theorem lcm_filter_two (m : Multiset ℕ) (hm : ∀ a ∈ m, 0 < a) :
    (m.filter (fun a => 2 ≤ a)).lcm = m.lcm := by
  apply Nat.dvd_antisymm
  · exact Multiset.lcm_mono (Multiset.filter_subset _ _)
  · refine Multiset.lcm_dvd.mpr fun b hb => ?_
    by_cases h2 : 2 ≤ b
    · exact Multiset.dvd_lcm (Multiset.mem_filter.mpr ⟨hb, h2⟩)
    · have : b = 1 := by have := hm b hb; omega
      rw [this]
      exact one_dvd _

/-- The orders of permutations of `Fin n` are exactly the lcms of the partitions of `n`. -/
theorem orders_eq (n : ℕ) :
    {k : ℕ | ∃ σ : Perm (Fin n), orderOf σ = k} = {k : ℕ | ∃ p : n.Partition, p.parts.lcm = k} := by
  classical
  ext k
  constructor
  · rintro ⟨σ, rfl⟩
    have hsupp : σ.support.card ≤ n := by
      simpa using σ.support.card_le_univ
    let p : n.Partition :=
      { parts := σ.cycleType + Multiset.replicate (n - σ.support.card) 1
        parts_pos := fun {a} ha => by
          rcases Multiset.mem_add.mp ha with ha | ha
          · exact zero_lt_one.trans (Perm.one_lt_of_mem_cycleType ha)
          · rw [Multiset.eq_of_mem_replicate ha]; exact zero_lt_one
        parts_sum := by
          rw [Multiset.sum_add, Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul, mul_one]
          omega }
    refine ⟨p, ?_⟩
    rw [← lcm_filter_two p.parts (fun a ha => p.parts_pos ha), ← Perm.lcm_cycleType]
    congr 1
    change (σ.cycleType + Multiset.replicate (n - σ.support.card) 1).filter (fun a => 2 ≤ a) = _
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 fun _ h => Perm.two_le_of_mem_cycleType h,
      Multiset.filter_eq_nil.2 fun a h => ?_, add_zero]
    rw [Multiset.eq_of_mem_replicate h]
    decide
  · rintro ⟨p, rfl⟩
    set m := p.parts.filter (fun a => 2 ≤ a) with hm
    have hsum : m.sum ≤ Fintype.card (Fin n) := by
      have h := Multiset.filter_add_not (fun a => 2 ≤ a) p.parts
      have h2 : p.parts.sum = n := p.parts_sum
      rw [Fintype.card_fin, ← h2, ← h, Multiset.sum_add, hm]
      omega
    obtain ⟨σ, hσ⟩ := (Perm.exists_with_cycleType_iff (α := Fin n)).mpr
      ⟨hsum, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    refine ⟨σ, ?_⟩
    rw [← Perm.lcm_cycleType, hσ, hm, lcm_filter_two p.parts (fun a ha => p.parts_pos ha)]

theorem main_proof : ∀ n g : ℕ,
    IsGreatest {k : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = k} g ↔
      IsGreatest {k : ℕ | ∃ p : n.Partition, p.parts.lcm = k} g := by
  intro n g
  rw [orders_eq]

end LandauPartitionProof

theorem OMA.solution : type_of% @OMA.S_mo_192274.main := LandauPartitionProof.main_proof
