import OMAStatements.S_mo_468519

namespace MatroidReconstructProof

open OMA.S_mo_468519
open Set

lemma coindep_singleton {α : Type} {M : Matroid α} {e : α}
    (hnl : M.IsNonloop e) (hnc : ¬ M.IsColoop e) : M.Coindep {e} := by
  have hmem : e ∈ M.dual.E := by
    rw [Matroid.dual_ground]
    exact hnl.mem_ground
  have hnl_dual : M.dual.IsNonloop e :=
    ⟨fun h => hnc (Matroid.dual_isLoop_iff_isColoop.mp h), hmem⟩
  exact Matroid.coindep_def.mpr hnl_dual.indep

lemma isBase_iff_delete_of_notMem {α : Type} {M : Matroid α} {e : α} {B : Set α}
    (hco : M.Coindep {e}) (heB : e ∉ B) :
    M.IsBase B ↔ (M.delete {e}).IsBase B := by
  rw [Matroid.Coindep.delete_isBase_iff hco, disjoint_singleton_right, and_iff_left heB]

lemma isBase_iff_contract_of_mem {α : Type} {M : Matroid α} {e : α} {B : Set α}
    (hnl : M.IsNonloop e) (heB : e ∈ B) :
    M.IsBase B ↔ (M.contract {e}).IsBase (B \ {e}) := by
  rw [Matroid.Indep.contract_isBase_iff hnl.indep,
    sdiff_union_of_subset (singleton_subset_iff.mpr heB),
    and_iff_left disjoint_sdiff_left]

lemma isBase_iff_delete_or_contract {α : Type} {M : Matroid α} {e : α}
    (hnl : M.IsNonloop e) (hnc : ¬ M.IsColoop e) (B : Set α) :
    M.IsBase B ↔
      (e ∉ B ∧ (M.delete {e}).IsBase B) ∨ (e ∈ B ∧ (M.contract {e}).IsBase (B \ {e})) := by
  by_cases heB : e ∈ B
  · constructor
    · intro hB
      exact Or.inr ⟨heB, (isBase_iff_contract_of_mem hnl heB).mp hB⟩
    · rintro (⟨hnot, -⟩ | ⟨-, hB⟩)
      · exact (hnot heB).elim
      · exact (isBase_iff_contract_of_mem hnl heB).mpr hB
  · constructor
    · intro hB
      exact Or.inl ⟨heB, (isBase_iff_delete_of_notMem (coindep_singleton hnl hnc) heB).mp hB⟩
    · rintro (⟨-, hB⟩ | ⟨hmem, -⟩)
      · exact (isBase_iff_delete_of_notMem (coindep_singleton hnl hnc) heB).mpr hB
      · exact (heB hmem).elim

lemma isCircuit_iff_delete_of_notMem {α : Type} {M : Matroid α} {e : α} {C : Set α}
    (heC : e ∉ C) :
    M.IsCircuit C ↔ (M.delete {e}).IsCircuit C := by
  rw [Matroid.delete_isCircuit_iff, disjoint_singleton_right, and_iff_left heC]

lemma isCircuit_iff_contract_and_delete_of_mem {α : Type} {M : Matroid α} {e : α} {C : Set α}
    (hnl : M.IsNonloop e) (heC : e ∈ C) :
    M.IsCircuit C ↔ (M.contract {e}).IsCircuit (C \ {e}) ∧ (M.delete {e}).Indep (C \ {e}) := by
  constructor
  · intro hC
    have hne : {e} ≠ C := fun h => by
      rw [← h] at hC
      exact hnl.not_isLoop (Matroid.singleton_isCircuit.mp hC)
    have hss : {e} ⊂ C := (singleton_subset_iff.mpr heC).ssubset_of_ne hne
    exact ⟨hC.contract_isCircuit hss,
      Matroid.delete_indep_iff.mpr ⟨hC.sdiff_singleton_indep heC, disjoint_sdiff_left⟩⟩
  · rintro ⟨hcon, hdel⟩
    obtain ⟨C', hC', hsub₁, hsub₂⟩ := hcon.exists_subset_isCircuit_of_contract
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr heC)] at hsub₂
    have heC' : e ∈ C' := by
      by_contra hnot
      have hC'sub : C' ⊆ C \ {e} := by
        intro x hx
        refine (Set.mem_diff x).mpr ⟨hsub₂ hx, fun hxe => ?_⟩
        rw [mem_singleton_iff] at hxe
        rw [hxe] at hx
        exact hnot hx
      exact hC'.not_indep (hdel.of_delete.subset hC'sub)
    have hCsub : C ⊆ C' := by
      rw [← sdiff_union_of_subset (singleton_subset_iff.mpr heC)]
      exact union_subset hsub₁ (singleton_subset_iff.mpr heC')
    have hCeq : C' = C := subset_antisymm hsub₂ hCsub
    rw [← hCeq]
    exact hC'

lemma isCircuit_iff_delete_or_contract {α : Type} {M : Matroid α} {e : α}
    (hnl : M.IsNonloop e) (C : Set α) :
    M.IsCircuit C ↔
      (e ∉ C ∧ (M.delete {e}).IsCircuit C) ∨
        (e ∈ C ∧ (M.contract {e}).IsCircuit (C \ {e}) ∧ (M.delete {e}).Indep (C \ {e})) := by
  by_cases heC : e ∈ C
  · constructor
    · intro hC
      exact Or.inr ⟨heC, (isCircuit_iff_contract_and_delete_of_mem hnl heC).mp hC⟩
    · rintro (⟨hnot, -⟩ | ⟨-, hcon, hdel⟩)
      · exact (hnot heC).elim
      · exact (isCircuit_iff_contract_and_delete_of_mem hnl heC).mpr ⟨hcon, hdel⟩
  · constructor
    · intro hC
      exact Or.inl ⟨heC, (isCircuit_iff_delete_of_notMem heC).mp hC⟩
    · rintro (⟨-, hC⟩ | ⟨hmem, -⟩)
      · exact (isCircuit_iff_delete_of_notMem heC).mpr hC
      · exact (heC hmem).elim

theorem main_proof : ∀ (α : Type) (M : Matroid α) (e : α), M.IsNonloop e → ¬ M.IsColoop e →
    (∀ B : Set α, M.IsBase B ↔
      (e ∉ B ∧ (M.delete {e}).IsBase B) ∨ (e ∈ B ∧ (M.contract {e}).IsBase (B \ {e}))) ∧
    (∀ C : Set α, M.IsCircuit C ↔
      (e ∉ C ∧ (M.delete {e}).IsCircuit C) ∨
        (e ∈ C ∧ (M.contract {e}).IsCircuit (C \ {e}) ∧ (M.delete {e}).Indep (C \ {e}))) :=
  fun _ _ _ hnl hnc =>
    ⟨isBase_iff_delete_or_contract hnl hnc, isCircuit_iff_delete_or_contract hnl⟩

end MatroidReconstructProof

theorem OMA.solution : type_of% @OMA.S_mo_468519.main := MatroidReconstructProof.main_proof
