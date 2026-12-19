import OMAStatements.S_mo_441676

namespace Sol

open OMA.S_mo_441676

/-- In an irreducible space, a nonempty open set `U` on which `P` holds forces `P`
everywhere, provided `P` is closed. -/
theorem closed_of_open_dense {α : Type} (T : TopSpace α) (U P : α → Prop)
    (hirr : IsIrreducible T) (hU : T.IsOpen U) (hne : ∃ x, U x)
    (hP : IsClosed T P) (hUP : ∀ x, U x → P x) : ∀ x, P x := by
  intro x
  apply Classical.byContradiction
  intro hx
  obtain ⟨z, hzU, hzP⟩ := hirr U (fun y => ¬ P y) hU hP hne ⟨x, hx⟩
  exact hzP (hUP z hzU)

theorem part1 (D : HyperplaneSectionData) (T : TopSpace (OmegaX D)) :
    IsIrreducible T →
      T.IsOpen (OmegaOverU D) →
      (∃ w, OmegaOverU D w) →
      IsClosed T (ProjectedS D) →
      (∀ w, ProjectedS D w) ∧
      (∀ H L, D.GammaPhi H L → (∀ L', D.GammaPhi H L' → L' = L) →
        ∀ p, D.InH p H → D.InL p L) := by
  intro hirr hU hne hS
  have hall : ∀ w, ProjectedS D w := by
    refine closed_of_open_dense T (OmegaOverU D) (ProjectedS D) hirr hU hne hS ?_
    intro w hw
    exact ⟨D.phi w.val.2, D.phi_in_gamma w.val.2 hw,
      D.phi_contains w.val.1 w.val.2 hw w.property⟩
  refine ⟨hall, ?_⟩
  intro H L hG huniq p hp
  obtain ⟨L', hL', hpL'⟩ := hall ⟨(p, H), hp⟩
  have e : L' = L := huniq L' hL'
  rw [← e]
  exact hpL'

theorem part1Y (D : HyperplaneSectionData) (TY : TopSpace (FiberProdY D)) :
    IsIrreducible TY →
      TY.IsOpen (FiberOverU D) →
      (∃ y, FiberOverU D y) →
      IsClosed TY (IncidenceZ D) →
      ∀ H L, D.GammaPhi H L → ∀ p, D.InH p H → D.InL p L := by
  intro hirr hU hne hZ
  have hall : ∀ y, IncidenceZ D y := by
    refine closed_of_open_dense TY (FiberOverU D) (IncidenceZ D) hirr hU hne hZ ?_
    intro y hy
    obtain ⟨hyU, hyL⟩ := hy
    show D.InL y.val.1 y.val.2.2
    rw [hyL]
    exact D.phi_contains y.val.1 y.val.2.1 hyU y.property.1
  intro H L hG p hp
  exact hall ⟨(p, H, L), hp, hG⟩

theorem part2a : ∀ w : OmegaX lineP2Data, ProjectedS lineP2Data w := by
  intro w
  obtain ⟨⟨p, H⟩, hw⟩ := w
  cases H with
  | none => exact ⟨p, True.intro, rfl⟩
  | some x => exact ⟨p, hw, rfl⟩

theorem part2b : ∃ L : Fin 3, lineP2Data.GammaPhi none L ∧
    ∃ p : Fin 3, lineP2Data.InH p none ∧ ¬ lineP2Data.InL p L := by
  refine ⟨0, True.intro, 1, True.intro, ?_⟩
  intro h
  have h' : (1 : Fin 3) = 0 := h
  exact absurd h' (by decide)

theorem part3 {H_sp : Type} (T : TopSpace H_sp) (h : H_sp → Nat) :
    IsIrreducible T →
      UpperSemiCont T h →
      ((∀ U, T.IsOpen U → (∃ H, U H) → (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H) ∧
       (∀ H₀, h H₀ = 0 →
         T.IsOpen (fun H => h H = 0) ∧ (∃ H, h H = 0) ∧
         ∀ U, T.IsOpen U → (∃ H, U H) → ¬ (∀ H, U H → 1 ≤ h H))) := by
  intro hirr husc
  have ha : ∀ U, T.IsOpen U → (∃ H, U H) → (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H :=
    fun U hU hne hUh => closed_of_open_dense T U (fun x => 1 ≤ h x) hirr hU hne (husc 1) hUh
  refine ⟨ha, ?_⟩
  intro H₀ hH₀
  refine ⟨?_, ⟨H₀, hH₀⟩, ?_⟩
  · have e : (fun H => h H = 0) = (fun x => ¬ 1 ≤ h x) :=
      funext fun x => propext ⟨fun hx => by omega, fun hx => by omega⟩
    rw [e]
    exact husc 1
  · intro U hU hne hUh
    have := ha U hU hne hUh H₀
    omega

theorem part4 {K V : Type} {R : ScalarRing K} (VS : LinSpace R V) (X₀ : V → Prop)
    (beta : LinearFunctional VS) :
    (∀ v, InLinSpan VS X₀ v) →
      (∀ x, X₀ x → beta.toFun x = R.zero) →
      ∀ v, beta.toFun v = R.zero := by
  intro hspan hX v
  have hv := hspan v
  induction hv with
  | zero => exact beta.map_zero
  | cons a x y hx _ ih =>
    rw [beta.map_add, beta.map_smul, hX x hx, ih, R.mul_zero, R.zero_add]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_441676.main := by
  refine ⟨fun D T => Sol.part1 D T, fun D TY => Sol.part1Y D TY,
    ⟨Sol.part2a, Sol.part2b⟩, fun {H_sp} T h => Sol.part3 T h, ?_⟩
  intro K V R VS X₀ beta
  exact Sol.part4 VS X₀ beta
