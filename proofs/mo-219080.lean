import OMAStatements.S_mo_219080

namespace Sol

theorem bool_three (u v w : Bool) : u = v ∨ u = w ∨ v = w := by
  cases u <;> cases v <;> cases w <;> decide

theorem joined_of_comp {E : Type} [TopologicalSpace E] {F O : Set E} {a b x y : E}
    (haF : a ∈ F) (hab : JoinedIn F a b) (hx : x ∈ pathComponentIn F a)
    (hy : y ∈ pathComponentIn F b) (hsub : pathComponentIn F a ⊆ O) :
    JoinedIn O x y := by
  have hb : b ∈ pathComponentIn F a := hab
  rw [pathComponentIn_congr hb] at hy
  exact ((isPathConnected_pathComponentIn haF).joinedIn x hx y hy).mono hsub

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_219080.main := by
  intro E _ _ M p ball H ext pair hM hp hbasis hdisc htrans hnat hpath U hU hpU
  obtain ⟨V, hbV, hVo, hpV, hVU⟩ := hbasis U hU hpU
  obtain ⟨D, hDo, hpD, hDV, ⟨e⟩⟩ := hdisc V hVo hpV
  obtain ⟨W, hbW, hWo, hpW, hWD⟩ := hbasis D hDo hpD
  have hWV : W ⊆ V := Set.Subset.trans hWD hDV
  have hWU : W ⊆ U := Set.Subset.trans hWV hVU
  have hWMV : W \ M ⊆ V \ M := Set.diff_subset_diff_left hWV
  have hVMU : V \ M ⊆ U \ M := Set.diff_subset_diff_left hVU
  have hfac : ∀ a b, a ∈ W \ M → b ∈ W \ M →
      pair V a b = ext hDV (e.symm (e (ext hWD (pair W a b)))) := by
    intro a b ha hb
    rw [Equiv.symm_apply_apply, ← htrans hWD hDV]
    exact (hnat hbW hbV (Set.Subset.trans hWD hDV) a b ha hb).symm
  have hjoin : ∀ a b c, a ∈ W \ M → b ∈ W \ M → c ∈ W \ M →
      e (ext hWD (pair W a b)) = e (ext hWD (pair W a c)) → JoinedIn (U \ M) b c := by
    intro a b c ha hb hc h
    have h2 : pair V a b = pair V a c := by
      rw [hfac a b ha hb, hfac a c ha hc, h]
    exact ((hpath V hbV a b c (hWMV ha) (hWMV hb) (hWMV hc)).mp h2).mono hVMU
  have hcompsub : ∀ a ∈ W \ M, pathComponentIn (U \ M) a ⊆
      (W ∪ ⋃ a' ∈ W \ M, pathComponentIn (U \ M) a') \ M := by
    intro a ha z hz
    exact ⟨Set.mem_union_right _ (Set.mem_biUnion ha hz), (pathComponentIn_subset hz).2⟩
  have hrep : ∀ x ∈ (W ∪ ⋃ a' ∈ W \ M, pathComponentIn (U \ M) a') \ M,
      ∃ a ∈ W \ M, x ∈ pathComponentIn (U \ M) a := by
    rintro x ⟨hx | hx, hxM⟩
    · exact ⟨x, ⟨hx, hxM⟩, mem_pathComponentIn_self ⟨hWU hx, hxM⟩⟩
    · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨a, ha, hxa⟩
  refine ⟨W ∪ ⋃ a' ∈ W \ M, pathComponentIn (U \ M) a', ?_, Set.mem_union_left _ hpW, ?_, ?_⟩
  · exact hWo.union (isOpen_biUnion fun a _ => (hU.sdiff hM).pathComponentIn a)
  · exact Set.union_subset hWU
      (Set.iUnion₂_subset fun a _ => Set.Subset.trans pathComponentIn_subset Set.diff_subset)
  · intro x hx y hy z hz
    obtain ⟨a, ha, hxa⟩ := hrep x hx
    obtain ⟨b, hb, hyb⟩ := hrep y hy
    obtain ⟨c, hc, hzc⟩ := hrep z hz
    have haF : a ∈ U \ M := ⟨hWU ha.1, ha.2⟩
    have hbF : b ∈ U \ M := ⟨hWU hb.1, hb.2⟩
    rcases Sol.bool_three (e (ext hWD (pair W a a))) (e (ext hWD (pair W a b)))
        (e (ext hWD (pair W a c))) with h | h | h
    · exact Or.inl (Sol.joined_of_comp haF (hjoin a a b ha ha hb h) hxa hyb (hcompsub a ha))
    · exact Or.inr (Or.inl
        (Sol.joined_of_comp haF (hjoin a a c ha ha hc h) hxa hzc (hcompsub a ha)))
    · exact Or.inr (Or.inr
        (Sol.joined_of_comp hbF (hjoin a b c ha hb hc h) hyb hzc (hcompsub b hb)))
