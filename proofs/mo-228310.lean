import OMAStatements.S_mo_228310
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Sol

/-- Applying the projector `P i` to a finite combination of the vectors `v j` keeps only the
`i`-th term. -/
theorem proj_combo {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
    (P : I → V →ₗ[F] V) (v : I → V)
    (hoff : ∀ i j, i ≠ j → P i (v j) = 0) (hdiag : ∀ i, P i (v i) = v i)
    (s : Finset I) (g : I → F) (i : I) (hi : i ∈ s) :
    P i (∑ j ∈ s, g j • v j) = g i • v i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [map_smul, hdiag]
  · intro j _ hji
    rw [map_smul, hoff i j (Ne.symm hji), smul_zero]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  intro F V I _ _ _ _ _ P hcard hP hidem horth
  have hx : ∀ i, ∃ x, P i x ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    exact hP i (LinearMap.ext fun y => by rw [h y, LinearMap.zero_apply])
  choose x hx using hx
  obtain ⟨v, hdiag, hoff, hv0⟩ : ∃ v : I → V, (∀ i, P i (v i) = v i) ∧
      (∀ i j, i ≠ j → P i (v j) = 0) ∧ (∀ i, v i ≠ 0) :=
    ⟨fun i => P i (x i), fun i => hidem i (x i), fun i j hij => horth i j hij (x j), hx⟩
  have hli : LinearIndependent F v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have h1 := congrArg (P i) hsum
    rw [Sol.proj_combo P v hoff hdiag s g i hi, map_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right (hv0 i)
  obtain ⟨B, hBv⟩ : ∃ B : Module.Basis I F V, ⇑B = v :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' v hli hcard,
      coe_basisOfLinearIndependentOfCardEqFinrank' v hli hcard⟩
  refine ⟨B, ?_⟩
  intro T hT i
  rw [hBv]
  refine ⟨B.repr (T (v i)) i, ?_⟩
  have hsum : ∑ j, B.repr (T (v i)) j • v j = T (v i) := by
    have h2 := B.sum_repr (T (v i))
    rwa [hBv] at h2
  calc T (v i) = T (P i (v i)) := by rw [hdiag]
    _ = P i (T (v i)) := (hT i (v i)).symm
    _ = P i (∑ j, B.repr (T (v i)) j • v j) := by rw [hsum]
    _ = B.repr (T (v i)) i • v i :=
      Sol.proj_combo P v hoff hdiag _ _ i (Finset.mem_univ i)
