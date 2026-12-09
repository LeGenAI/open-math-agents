import OMAStatements.S_mo_375377

namespace SmoothTrivialDualProof

open OMA.S_mo_375377

private noncomputable def coordinate (n : ℕ) : Module.Dual ℂ (ℕ →₀ ℂ) :=
  Finsupp.lapply n

private theorem coordinate_apply (n : ℕ) (w : ℕ →₀ ℂ) : coordinate n w = w n :=
  Finsupp.lapply_apply (R := ℂ) n w

private theorem coordinate_span_eventually_zero {f : Module.Dual ℂ (ℕ →₀ ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range coordinate)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → f (Finsupp.single m (1 : ℂ)) = 0 := by
  refine Submodule.span_induction (R := ℂ) (s := Set.range coordinate)
    (p := fun g _ => ∃ N : ℕ, ∀ m : ℕ, N ≤ m → g (Finsupp.single m (1 : ℂ)) = 0)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨n, rfl⟩
    refine ⟨n + 1, ?_⟩
    intro m hm
    rw [coordinate_apply]
    exact Finsupp.single_eq_of_ne (show n ≠ m by omega)
  · exact ⟨0, fun m _ => LinearMap.zero_apply (Finsupp.single m (1 : ℂ))⟩
  · intro g h _ _ hg hh
    obtain ⟨Ng, hNg⟩ := hg
    obtain ⟨Nh, hNh⟩ := hh
    refine ⟨max Ng Nh, ?_⟩
    intro m hm
    rw [LinearMap.add_apply, hNg m (le_trans (le_max_left Ng Nh) hm),
      hNh m (le_trans (le_max_right Ng Nh) hm), add_zero]
  · intro a g _ hg
    obtain ⟨N, hN⟩ := hg
    refine ⟨N, ?_⟩
    intro m hm
    rw [LinearMap.smul_apply, hN m hm, smul_zero]

private theorem exists_separating_functional :
    ∃ (s : Module.Dual ℂ (ℕ →₀ ℂ)) (L : Module.Dual ℂ (Module.Dual ℂ (ℕ →₀ ℂ))),
      L s ≠ 0 ∧ ∀ n : ℕ, L (coordinate n) = 0 := by
  let s : Module.Dual ℂ (ℕ →₀ ℂ) := Finsupp.linearCombination ℂ (fun _ : ℕ => (1 : ℂ))
  have hs : s ∉ Submodule.span ℂ (Set.range coordinate) := by
    intro h
    obtain ⟨N, hN⟩ := coordinate_span_eventually_zero h
    have hone : s (Finsupp.single N (1 : ℂ)) = 1 := by
      simp only [s, Finsupp.linearCombination_single, one_smul]
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (hone.symm.trans (hN N le_rfl))
  obtain ⟨L, hLs, hLmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
  refine ⟨s, L, hLs, ?_⟩
  intro n
  have hc : coordinate n ∈ Submodule.span ℂ (Set.range coordinate) :=
    Submodule.subset_span (Set.mem_range_self n)
  have hm : L (coordinate n) ∈ (Submodule.span ℂ (Set.range coordinate)).map L :=
    Submodule.mem_map_of_mem hc
  rw [hLmap] at hm
  exact (Submodule.mem_bot ℂ).mp hm

section TopologicalGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem smooth_eq_top_of_fixed {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (hρ : ∀ (g : G) (w : W), ρ g w = w) :
    smoothVectors ρ = ⊤ := by
  refine Submodule.eq_top_iff'.mpr ?_
  intro w
  change ∃ K : OpenSubgroup G, ∀ k ∈ K, ρ k w = w
  exact ⟨⊤, fun g _ => hρ g w⟩

private theorem dual_trivial_fixes {W : Type} [AddCommGroup W] [Module ℂ W]
    (k : G) (f : Module.Dual ℂ W) :
    Representation.dual (Representation.trivial ℂ G W) k f = f := by
  refine LinearMap.ext fun w => ?_
  simp only [Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, Representation.trivial_apply]

private theorem trivial_not_admissible [CompactSpace G] :
    ¬ IsAdmissible (Representation.trivial ℂ G (ℕ →₀ ℂ)) := by
  intro ha
  unfold IsAdmissible at ha
  have hcompact : IsCompact ((⊤ : OpenSubgroup G) : Set G) := by
    rw [OpenSubgroup.coe_top]
    exact isCompact_univ
  have hfixed : fixedBy (⊤ : OpenSubgroup G).toSubgroup
      (Representation.trivial ℂ G (ℕ →₀ ℂ)) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr ?_
    intro w
    unfold fixedBy
    refine (Submodule.mem_iInf _).mpr ?_
    intro k
    apply LinearMap.mem_ker.mpr
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Representation.trivial_apply, sub_self]
  have hfin := ha.2 (⊤ : OpenSubgroup G) hcompact
  rw [hfixed] at hfin
  letI : Module.Finite ℂ (⊤ : Submodule ℂ (ℕ →₀ ℂ)) := hfin
  have hfinW : Module.Finite ℂ (ℕ →₀ ℂ) := Module.Finite.equiv Submodule.topEquiv
  exact Module.not_finite_of_infinite_basis
    (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ)) hfinW

private theorem exists_smooth_non_evaluation :
    ∃ Φ : Module.Dual ℂ (contragredient (Representation.trivial ℂ G (ℕ →₀ ℂ))),
      IsSmoothDual (Representation.trivial ℂ G (ℕ →₀ ℂ)) Φ ∧
      ∀ v : ℕ →₀ ℂ, Φ ≠ evalContra (Representation.trivial ℂ G (ℕ →₀ ℂ)) v := by
  let π := Representation.trivial ℂ G (ℕ →₀ ℂ)
  change ∃ Φ : Module.Dual ℂ (contragredient π),
    IsSmoothDual π Φ ∧ ∀ v : ℕ →₀ ℂ, Φ ≠ evalContra π v
  have hcontra : contragredient π = ⊤ :=
    smooth_eq_top_of_fixed (Representation.dual π) (fun k f => dual_trivial_fixes k f)
  have hall (f : Module.Dual ℂ (ℕ →₀ ℂ)) : f ∈ contragredient π :=
    Submodule.eq_top_iff'.mp hcontra f
  obtain ⟨s, L, hLs, hLc⟩ := exists_separating_functional
  let Φ : Module.Dual ℂ (contragredient π) := L.comp (contragredient π).subtype
  refine ⟨Φ, ?_, ?_⟩
  · unfold IsSmoothDual
    refine ⟨⊤, ?_⟩
    intro k _ f hf
    have heq : (⟨Representation.dual π k f.1, hf⟩ : contragredient π) = f :=
      Subtype.ext (dual_trivial_fixes k f.1)
    exact congrArg (fun u : contragredient π => Φ u) heq
  · intro v hv
    have hvzero : v = 0 := by
      apply Finsupp.ext
      intro n
      let f : contragredient π := ⟨coordinate n, hall (coordinate n)⟩
      have heq := congrArg (fun F : Module.Dual ℂ (contragredient π) => F f) hv
      change L (coordinate n) = coordinate n v at heq
      rw [hLc n, coordinate_apply] at heq
      change v n = 0
      exact heq.symm
    let f : contragredient π := ⟨s, hall s⟩
    have heq := congrArg (fun F : Module.Dual ℂ (contragredient π) => F f) hv
    change L s = s v at heq
    rw [hvzero, s.map_zero] at heq
    exact hLs heq

end TopologicalGroup

theorem main_proof : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G],
    smoothVectors (Representation.trivial ℂ G (ℕ →₀ ℂ)) = ⊤ ∧
    ¬ IsAdmissible (Representation.trivial ℂ G (ℕ →₀ ℂ)) ∧
    ∃ Φ : Module.Dual ℂ (contragredient (Representation.trivial ℂ G (ℕ →₀ ℂ))),
      IsSmoothDual (Representation.trivial ℂ G (ℕ →₀ ℂ)) Φ ∧
      ∀ v : ℕ →₀ ℂ, Φ ≠ evalContra (Representation.trivial ℂ G (ℕ →₀ ℂ)) v := by
  intro G _ _ _ _
  refine ⟨?_, trivial_not_admissible (G := G), exists_smooth_non_evaluation (G := G)⟩
  exact smooth_eq_top_of_fixed _ (Representation.trivial_apply ℂ)

end SmoothTrivialDualProof

theorem OMA.solution : type_of% @OMA.S_mo_375377.main := SmoothTrivialDualProof.main_proof
