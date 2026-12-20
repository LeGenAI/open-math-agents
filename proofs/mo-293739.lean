import OMAStatements.S_mo_293739

open Topology

namespace Sol

/-- A continuous map from a compact simply connected space onto `(ℂ ⧸ Λ) × D` cannot have an
open first component: lift that component to `ℂ` and look at a point where the real part of
the lift is maximal. -/
theorem no_surj (Λ : AddSubgroup ℂ) (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D]
    [Nonempty D] [CompactSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hΛ : IsDiscrete (Λ : Set ℂ)) (f : C(Y, (ℂ ⧸ Λ) × D))
    (hopen : IsOpenMap (Prod.fst ∘ f)) (hsurj : Function.Surjective f) : False := by
  have cov : IsCoveringMap (QuotientAddGroup.mk (s := Λ) : ℂ → ℂ ⧸ Λ) :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm Λ hΛ).isCoveringMap
  let g : C(Y, ℂ ⧸ Λ) := ⟨Prod.fst ∘ f, continuous_fst.comp f.continuous⟩
  obtain ⟨d⟩ := ‹Nonempty D›
  obtain ⟨y₀, -⟩ := hsurj ((0 : ℂ ⧸ Λ), d)
  obtain ⟨z₀, hz₀⟩ := QuotientAddGroup.mk_surjective (g y₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts g y₀ z₀ hz₀
  have hFg : ∀ y, (QuotientAddGroup.mk (s := Λ) (F y) : ℂ ⧸ Λ) = (f y).1 := fun y =>
    congrFun hF y
  have hcont : Continuous fun y => (F y).re := Complex.continuous_re.comp F.continuous
  obtain ⟨y₁, -, hmax⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Y)).exists_isMaxOn ⟨y₀, Set.mem_univ _⟩
      hcont.continuousOn
  obtain ⟨e, hz₁e, he⟩ := cov.isLocalHomeomorph (F y₁)
  have hU : IsOpen (F ⁻¹' e.source) := e.open_source.preimage F.continuous
  have hy₁U : y₁ ∈ F ⁻¹' e.source := hz₁e
  have hW : IsOpen (e.source ∩ (QuotientAddGroup.mk (s := Λ)) ⁻¹'
      ((Prod.fst ∘ f) '' (F ⁻¹' e.source))) :=
    e.open_source.inter ((hopen _ hU).preimage cov.continuous)
  have hz₁W : F y₁ ∈ e.source ∩ (QuotientAddGroup.mk (s := Λ)) ⁻¹'
      ((Prod.fst ∘ f) '' (F ⁻¹' e.source)) := ⟨hz₁e, y₁, hy₁U, (hFg y₁).symm⟩
  have hsub : ∀ w ∈ e.source ∩ (QuotientAddGroup.mk (s := Λ)) ⁻¹'
      ((Prod.fst ∘ f) '' (F ⁻¹' e.source)), ∃ u, F u = w := by
    rintro w ⟨hwe, u, hu, hwu⟩
    refine ⟨u, ?_⟩
    have h1 : (QuotientAddGroup.mk (s := Λ) (F u) : ℂ ⧸ Λ) = QuotientAddGroup.mk (s := Λ) w := by
      rw [hFg u]
      exact hwu
    rw [he] at h1
    exact e.injOn hu hwe h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (F y₁) hz₁W
  have hw : F y₁ + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (F y₁) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨u, hu⟩ := hsub _ (hball hw)
  have hle : (F u).re ≤ (F y₁).re := isMaxOn_iff.mp hmax u (Set.mem_univ u)
  rw [hu, Complex.add_re, Complex.ofReal_re] at hle
  linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_293739.main := by
  intro Λ Y D _ _ _ _ _ _ hΛ f hop hsurj
  exact Sol.no_surj Λ Y D hΛ f (hop hsurj) hsurj
