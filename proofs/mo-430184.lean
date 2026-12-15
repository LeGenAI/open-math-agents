import OMAStatements.S_mo_430184

namespace StabilizationProof

open OMA.S_mo_430184

theorem continuousScale (X : Type) [TopologicalSpace X] :
    Continuous (fun p : unitInterval × (X × ℝ) => (p.2.1, p.1.val * p.2.2)) := by
  have ht : Continuous (fun p : unitInterval × (X × ℝ) => p.1) := continuous_fst
  have hx : Continuous (fun p : unitInterval × (X × ℝ) => p.2) := continuous_snd
  exact hx.fst.prodMk (ht.subtype_val.mul hx.snd)

noncomputable def stabilize (X : Type) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv X (X × ℝ) where
  toFun := ⟨fun x => (x, (0 : ℝ)), Continuous.prodMk_left (0 : ℝ)⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id X)
  right_inv := by
    refine ⟨{
      toFun := fun p => (p.2.1, p.1.val * p.2.2)
      continuous_toFun := continuousScale X
      map_zero_left := ?_
      map_one_left := ?_
    }⟩
    · intro p
      change (p.1, (0 : ℝ) * p.2) = (p.1, (0 : ℝ))
      rw [zero_mul]
    · rintro ⟨x, r⟩
      change (x, (1 : ℝ) * r) = (x, r)
      rw [one_mul]

theorem main_proof :
    ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N],
      Nonempty (M × ℝ ≃ₜ N × ℝ) → Nonempty (ContinuousMap.HomotopyEquiv M N) := by
  intro M N _ _ h
  obtain ⟨e⟩ := h
  exact ⟨((stabilize M).trans e.toHomotopyEquiv).trans (stabilize N).symm⟩

end StabilizationProof

theorem OMA.solution : type_of% @OMA.S_mo_430184.main := StabilizationProof.main_proof
