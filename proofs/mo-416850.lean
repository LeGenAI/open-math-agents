import OMAStatements.S_mo_416850

namespace Sol

/-- `Option ℝ` in which every `some r` is isolated and the neighbourhoods of `none`
are the co-countable sets containing `none`. -/
def T : TopologicalSpace (Option ℝ) where
  IsOpen s := (none : Option ℝ) ∈ s → ((Option.some : ℝ → Option ℝ) ⁻¹' s)ᶜ.Countable
  isOpen_univ := by
    intro _
    simp
  isOpen_inter s t hs ht := by
    intro h
    have h1 : ((Option.some : ℝ → Option ℝ) ⁻¹' s)ᶜ.Countable := hs h.1
    have h2 : ((Option.some : ℝ → Option ℝ) ⁻¹' t)ᶜ.Countable := ht h.2
    show ((Option.some : ℝ → Option ℝ) ⁻¹' (s ∩ t))ᶜ.Countable
    rw [Set.preimage_inter, Set.compl_inter]
    exact h1.union h2
  isOpen_sUnion S hS := by
    intro h
    obtain ⟨t, ht, hnt⟩ := Set.mem_sUnion.1 h
    have hc : ((Option.some : ℝ → Option ℝ) ⁻¹' t)ᶜ.Countable := hS t ht hnt
    show ((Option.some : ℝ → Option ℝ) ⁻¹' (⋃₀ S))ᶜ.Countable
    refine hc.mono ?_
    intro x hx hx'
    exact hx (Set.mem_sUnion.2 ⟨t, ht, hx'⟩)

theorem isOpen_T {s : Set (Option ℝ)} :
    @IsOpen (Option ℝ) T s ↔ ((none : Option ℝ) ∈ s →
      ((Option.some : ℝ → Option ℝ) ⁻¹' s)ᶜ.Countable) := Iff.rfl

theorem isOpen_of_none_notMem {s : Set (Option ℝ)} (h : (none : Option ℝ) ∉ s) :
    @IsOpen (Option ℝ) T s :=
  isOpen_T.2 fun h' => absurd h' h

theorem isOpen_compl_some (b : ℝ) : @IsOpen (Option ℝ) T ({some b}ᶜ : Set (Option ℝ)) := by
  rw [isOpen_T]
  intro _
  refine (Set.countable_singleton b).mono ?_
  intro x hx
  simpa using hx

theorem t2 : @T2Space (Option ℝ) T := by
  letI : TopologicalSpace (Option ℝ) := T
  refine ⟨fun x y hxy => ?_⟩
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some b =>
      exact ⟨{some b}ᶜ, {some b}, isOpen_compl_some b,
        isOpen_of_none_notMem (by simp), by simp, rfl, disjoint_compl_left⟩
  | some a =>
    cases y with
    | none =>
      exact ⟨{some a}, {some a}ᶜ, isOpen_of_none_notMem (by simp),
        isOpen_compl_some a, rfl, by simp, disjoint_compl_right⟩
    | some b =>
      exact ⟨{some a}, {some b}, isOpen_of_none_notMem (by simp),
        isOpen_of_none_notMem (by simp), rfl, rfl, Set.disjoint_singleton.2 hxy⟩

theorem not_tight : ¬ @OMA.S_mo_416850.CountablyTight (Option ℝ) T := by
  letI : TopologicalSpace (Option ℝ) := T
  intro h
  have hmem : (none : Option ℝ) ∈ @closure (Option ℝ) T (Set.range (Option.some : ℝ → Option ℝ)) := by
    rw [mem_closure_iff]
    intro o ho hno
    have hc : ((Option.some : ℝ → Option ℝ) ⁻¹' o)ᶜ.Countable := isOpen_T.1 ho hno
    obtain ⟨r, hr⟩ : ((Option.some : ℝ → Option ℝ) ⁻¹' o).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro he
      rw [he, Set.compl_empty] at hc
      exact Set.not_countable_univ hc
    exact ⟨some r, hr, r, rfl⟩
  obtain ⟨B, hBA, hBc, hB⟩ := h _ _ hmem
  have hopen : @IsOpen (Option ℝ) T Bᶜ := by
    rw [isOpen_T]
    intro _
    rw [Set.preimage_compl, compl_compl]
    exact hBc.preimage (Option.some_injective ℝ)
  have hnB : (none : Option ℝ) ∈ Bᶜ := by
    refine Set.mem_compl fun hn => ?_
    obtain ⟨r, hr⟩ := hBA hn
    simp at hr
  obtain ⟨z, hz1, hz2⟩ := (mem_closure_iff.1 hB) Bᶜ hopen hnB
  exact hz1 hz2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  by_cases hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · refine ⟨Empty, inferInstance, ⟨fun x => x.elim⟩, fun _ => ?_, fun h => absurd hCH h⟩
    intro A x
    exact x.elim
  · exact ⟨Option ℝ, Sol.T, Sol.t2, fun h => absurd h hCH, fun _ => Sol.not_tight⟩
