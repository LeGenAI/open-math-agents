import OMAStatements.S_mo_137738

namespace ColonStabilizationProof

open OMA.S_mo_137738

private theorem mul_colon_le {R : Type*} [CommRing R] (I J : Ideal R) :
    I * J.colon (I : Set R) ≤ J := by
  refine Ideal.mul_le.mpr ?_
  intro a ha b hb
  rw [mul_comm a b]
  exact Submodule.mem_colon.mp hb a ha

private noncomputable def colonFiltration {R : Type*} [CommRing R] (I : Ideal R) :
    I.Filtration R where
  N n := (I ^ n).colon (I : Set R)
  mono n := by
    apply Submodule.colon_mono (Ideal.pow_le_pow_right (Nat.le_succ n))
    intro x hx
    exact hx
  smul_le n := by
    change I * (I ^ n).colon (I : Set R) ≤ (I ^ (n + 1)).colon (I : Set R)
    refine Ideal.mul_le.mpr ?_
    intro a ha b hb
    apply Submodule.mem_colon.mpr
    intro c hc
    change (a * b) * c ∈ I ^ (n + 1)
    rw [mul_assoc, pow_succ']
    exact Ideal.mul_mem_mul ha (Submodule.mem_colon.mp hb c hc)

private theorem colon_stabilizes {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ N : ℕ, ∀ n ≥ N, (I ^ (n + 1)).colon (I : Set R) = I ^ n := by
  obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let f : R →ₗ[R] R := LinearMap.mulRight R a
  have hf : Function.Injective f := by
    change Function.Injective (fun b : R => b * a)
    exact mul_left_injective₀ ha₀
  let F := colonFiltration I
  let G : I.Filtration R :=
    { N := fun n => (F.N n).map f
      mono := fun n => Submodule.map_mono (F.mono n)
      smul_le := fun n => by
        rw [← Submodule.map_smul'']
        exact Submodule.map_mono (F.smul_le n) }
  have hG : G ≤ I.stableFiltration (⊤ : Submodule R R) := by
    change ∀ n : ℕ, (F.N n).map f ≤ I ^ n • (⊤ : Submodule R R)
    intro n
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hx
    change b ∈ (I ^ n).colon (I : Set R) at hb
    change b * a ∈ I ^ n
    exact Submodule.mem_colon.mp hb a ha
  have hStable : G.Stable :=
    Ideal.Filtration.Stable.of_le (I.stableFiltration_stable (⊤ : Submodule R R)) hG
  obtain ⟨N, hN⟩ := hStable
  refine ⟨N, fun n hn => le_antisymm ?_ ?_⟩
  · have hstep := hN n hn
    change I • (F.N n).map f = (F.N (n + 1)).map f at hstep
    rw [← Submodule.map_smul''] at hstep
    have hcolon : I • F.N n = F.N (n + 1) :=
      Submodule.map_injective_of_injective hf hstep
    change F.N (n + 1) ≤ I ^ n
    rw [← hcolon]
    exact mul_colon_le I (I ^ n)
  · intro b hb
    apply Submodule.mem_colon.mpr
    intro c hc
    change b * c ∈ I ^ (n + 1)
    rw [pow_succ]
    exact Ideal.mul_mem_mul hb hc

theorem main_proof : ∀ (K : Type) [Field K] (r : ℕ) (I : Ideal (MvPolynomial (Fin r) K)),
    IsMonomialIdeal I → I ≠ ⊥ →
    ∃ N : ℕ, ∀ n ≥ N,
      (I ^ (n + 1)).colon (I : Set (MvPolynomial (Fin r) K)) = I ^ n := by
  intro K _ r I _ hI
  exact colon_stabilizes I hI

end ColonStabilizationProof

theorem OMA.solution : type_of% @OMA.S_mo_137738.main := ColonStabilizationProof.main_proof
