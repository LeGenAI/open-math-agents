import OMAStatements.S_mo_270431

open TopologicalSpace
open scoped Distributions

namespace Sol
open OMA.S_mo_270431

theorem green_iff {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ : Kern Ω) (hδ : Diagonal δ) (G : Kern Ω) :
    Green P G ↔ P • G = δ := by
  constructor
  · intro h
    refine DFunLike.ext _ _ fun f => DFunLike.ext _ _ fun g => ?_
    rw [h f g, hδ f g]
  · intro h f g
    rw [h, hδ f g]

theorem pair_decomp {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (u : Kern Ω) (Q : D) :
    ((u, Q) : Kern Ω × D) = (u, 0) + Q • ((0 : Kern Ω), (1 : D)) := by
  refine Prod.ext ?_ ?_
  · simp
  · simp

theorem retract_unique {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ G : Kern Ω) (r s : ((Kern Ω × D) ⧸ Rel P δ) →ₗ[D] Kern Ω)
    (hr : Retracts P δ G r) (hs : Retracts P δ G s) : r = s := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  rintro ⟨u, Q⟩
  simp only [LinearMap.comp_apply]
  rw [pair_decomp u Q]
  simp only [map_add, map_smul, hr.1, hs.1, hr.2, hs.2]

theorem part_a {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ G : Kern Ω) :
    P • G = δ ↔ ∃! r, Retracts P δ G r := by
  constructor
  · intro h
    let φ : (Kern Ω × D) →ₗ[D] Kern Ω :=
      LinearMap.coprod LinearMap.id (LinearMap.toSpanSingleton D (Kern Ω) G)
    have hφ : ∀ x : Kern Ω × D, φ x = x.1 + x.2 • G := fun x => rfl
    have hle : Rel P δ ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rw [Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker, hφ]
      show δ + (-P) • G = 0
      rw [neg_smul, h, add_neg_cancel]
    have hret : Retracts P δ G ((Rel P δ).liftQ φ hle) := by
      constructor
      · intro u
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφ]
        show u + (0 : D) • G = u
        rw [zero_smul, add_zero]
      · rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφ]
        show (0 : Kern Ω) + (1 : D) • G = G
        rw [one_smul, zero_add]
    exact ⟨(Rel P δ).liftQ φ hle, hret, fun s hs => retract_unique P δ G s _ hs hret⟩
  · rintro ⟨r, ⟨h1, h2⟩, -⟩
    have hz : (Rel P δ).mkQ (δ, -P) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self _
    have key : r ((Rel P δ).mkQ (δ, -P)) = 0 := by
      rw [hz, map_zero]
    rw [pair_decomp δ (-P), map_add, map_smul, map_add, map_smul, h1, h2] at key
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at key
    exact key.symm

theorem cyclic_unique {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (f g : (D ⧸ Cyclic P) →ₗ[D] Kern Ω)
    (h : f ((Cyclic P).mkQ 1) = g ((Cyclic P).mkQ 1)) : f = g := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext_ring
  exact h

theorem part_b {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (G H : Kern Ω) :
    P • (H - G) = 0 ↔ ∃! f : (D ⧸ Cyclic P) →ₗ[D] Kern Ω, H = G + f ((Cyclic P).mkQ 1) := by
  constructor
  · intro h
    let g : D →ₗ[D] Kern Ω := LinearMap.toSpanSingleton D (Kern Ω) (H - G)
    have hg : ∀ Q : D, g Q = Q • (H - G) := fun Q => rfl
    have hle : Cyclic P ≤ LinearMap.ker g := by
      refine Submodule.span_le.mpr ?_
      rw [Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker, hg, h]
    have hval : (Cyclic P).liftQ g hle ((Cyclic P).mkQ 1) = H - G := by
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hg, one_smul]
    refine ⟨(Cyclic P).liftQ g hle, ?_, fun f hf => ?_⟩
    · show H = G + (Cyclic P).liftQ g hle ((Cyclic P).mkQ 1)
      rw [hval, add_sub_cancel]
    · apply cyclic_unique
      rw [hval, hf, add_sub_cancel_left]
  · rintro ⟨f, hf, -⟩
    have hd : H - G = f ((Cyclic P).mkQ 1) := by
      rw [hf, add_sub_cancel_left]
    have hz : (Cyclic P).mkQ P = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self _
    rw [hd, ← map_smul f P ((Cyclic P).mkQ 1), ← map_smul (Cyclic P).mkQ P (1 : D), smul_eq_mul,
      mul_one, hz, map_zero]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  intro D _ Ω _ P δ hδ
  refine ⟨fun G => (Sol.green_iff P δ hδ G).trans (Sol.part_a P δ G), fun G hG H => ?_⟩
  rw [Sol.green_iff P δ hδ H, ← Sol.part_b P G H]
  rw [Sol.green_iff P δ hδ G] at hG
  rw [smul_sub, hG, sub_eq_zero]
