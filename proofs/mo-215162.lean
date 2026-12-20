import OMAStatements.S_mo_215162

namespace Sol

open OMA.S_mo_215162

theorem part1 {X T : Type} [TopologicalSpace X] (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (hc : ∀ i, IsCompact (D.supp (s i))) (hF : Full D s) :
    IsCompact (Set.univ : Set X) := by
  have hK : IsCompact (⋃ i, D.supp (s i)) := isCompact_iUnion hc
  have hsub : ∀ E, D.supp E ⊆ ⋃ i, D.supp (s i) := by
    refine hF (fun E => D.supp E ⊆ ⋃ i, D.supp (s i)) ?_ ?_ ?_ ?_
    · intro i
      exact Set.subset_iUnion (fun i => D.supp (s i)) i
    · intro E i hE
      exact (D.shiftSupp E i).trans hE
    · intro E F hr hF'
      exact (D.retractSupp E F hr).trans hF'
    · intro A B C ht hA hC
      exact (D.triangleSupp A B C ht).trans (Set.union_subset hA hC)
  have huniv : (⋃ i, D.supp (s i)) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    intro x _
    obtain ⟨E, hE⟩ := D.point x
    exact hsub E hE
  rw [← huniv]
  exact hK

theorem fiber_trivial {V W : ExtSpace} (f : Module.End ℂ V) (hf : Function.Bijective f)
    (hfs : FiberSequence V W f) : Subsingleton W := by
  obtain ⟨g, h, h1, h2, h3⟩ := hfs
  have key : ∀ w : W, w = 0 := by
    intro w
    have hhw : f (h w) = 0 := (h3 (h w)).2 ⟨w, rfl⟩
    have hhw0 : h w = 0 := hf.1 (hhw.trans (map_zero f).symm)
    obtain ⟨v, rfl⟩ := (h2 w).1 hhw0
    obtain ⟨v', rfl⟩ := hf.2 v
    exact (h1 (f v')).2 ⟨v', rfl⟩
  refine ⟨fun w w' => ?_⟩
  rw [key w, key w']

theorem part2 {X T : Type} [TopologicalSpace X] (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (H : ExtData D)
    (hdiag : ∀ i, Nonempty (H.H (s i) (s i) ≃ₗ[ℂ] ℂ))
    (hsub : ∀ i j, i < j → Subsingleton (H.H (s j) (s i)))
    (hF : Full D s) : ∀ i, IsCompact (D.supp (s i)) := by
  intro i
  refine WellFoundedLT.induction (motive := fun i => IsCompact (D.supp (s i))) i ?_
  intro i ih
  have hfin : ∀ E, FiniteDimensional ℂ (H.H E (s i)) := by
    refine hF (fun E => FiniteDimensional ℂ (H.H E (s i))) ?_ ?_ ?_ ?_
    · intro j
      rcases lt_trichotomy j i with hji | hji | hij
      · exact H.proper (s j) (s i) (ih j hji)
      · rw [hji]
        obtain ⟨e⟩ := hdiag i
        exact LinearEquiv.finiteDimensional e.symm
      · haveI := hsub i j hij
        exact Module.Finite.of_injective (0 : H.H (s j) (s i) →ₗ[ℂ] ℂ)
          (fun x y _ => Subsingleton.elim x y)
    · intro E k hE
      haveI : FiniteDimensional ℂ (H.H E (s i)) := hE
      obtain ⟨e⟩ := H.shift E (s i) k
      exact LinearEquiv.finiteDimensional e.symm
    · intro E F hr hF'
      haveI : FiniteDimensional ℂ (H.H F (s i)) := hF'
      obtain ⟨f, hf⟩ := H.retract E F (s i) hr
      exact Module.Finite.of_injective f hf
    · intro A B C ht hA hC
      haveI : FiniteDimensional ℂ (H.H A (s i)) := hA
      haveI : FiniteDimensional ℂ (H.H C (s i)) := hC
      obtain ⟨f, g, hfg⟩ := H.triangle A B C (s i) ht
      refine ⟨(⊤ : Submodule ℂ (H.H B (s i))).fg_of_fg_map_of_fg_inf_ker g ?_ ?_⟩
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq, LinearMap.exact_iff.1 hfg, LinearMap.range_eq_map]
        exact (Module.Finite.fg_top (R := ℂ) (M := H.H C (s i))).map f
  by_contra hnc
  obtain ⟨C, Z, p, hCsub, hp, hcurve⟩ := H.curve (s i) hnc
  obtain ⟨u, hu⟩ := hcurve (s i)
  haveI : FiniteDimensional ℂ (H.H C (s i)) := hfin C
  have hev : ∀ a : ℂ, u.HasEigenvalue a := by
    intro a
    refine Module.End.hasEigenvalue_iff.2 ?_
    rw [Module.End.eigenspace_def]
    intro hker
    have hinj : Function.Injective (u - a • (1 : Module.End ℂ (H.H C (s i)))) :=
      LinearMap.ker_eq_bot.1 hker
    have hbij : Function.Bijective (u - a • (1 : Module.End ℂ (H.H C (s i)))) :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    haveI : Nontrivial (H.H (Z a) (s i)) :=
      H.overlap (Z a) (s i) (p a) (hp a).2.2 (hp a).2.1 (hCsub (hp a).1)
    have hsing := fiber_trivial (u - a • 1) hbij (hu a)
    exact not_subsingleton _ hsing
  have hfinset := Module.End.finite_hasEigenvalue u
  have huniv : {μ | u.HasEigenvalue μ} = Set.univ := Set.eq_univ_of_forall hev
  rw [huniv] at hfinset
  exact Set.infinite_univ hfinset

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_215162.main := by
  intro X T _ D n s
  refine ⟨fun hc hF => Sol.part1 D s hc hF, fun H hdiag hsub hF => ?_⟩
  have hc := Sol.part2 D s H hdiag hsub hF
  exact ⟨hc, Sol.part1 D s hc hF⟩
