import OMAStatements.S_mo_483541

namespace Sol
open OMA.S_mo_483541

theorem onLine_one (k : Type) [Field k] (i : Fin 1) (p : NeronPolygon k 1) : onLine i p := by
  rcases p with j | q
  · exact Or.inl (Subsingleton.elim _ _)
  · exact Subsingleton.elim _ _

theorem line_zOpen (k : Type) [Field k] (c : Fin 2) :
    zOpen ({p | ∃ t : kˣ, p = Sum.inr (c, t)} : Set (NeronPolygon k 2)) := by
  intro i hi
  obtain ⟨p, hp, hl⟩ := hi
  obtain ⟨t, rfl⟩ := hp
  have hic : i = c := hl
  subst hic
  exact Set.finite_empty.subset (fun s hs => (hs ⟨s, rfl⟩).elim)

theorem no_surj (k : Type) [Field k] [Infinite kˣ] :
    ¬ ∃ f : NeronPolygon k 1 → NeronPolygon k 2,
      Function.Surjective f ∧ ∀ U, zOpen U → zOpen (f ⁻¹' U) := by
  rintro ⟨f, hs, hc⟩
  have key : ∀ c : Fin 2, {t : kˣ | Sum.inr ((0 : Fin 1), t) ∉
      f ⁻¹' ({p | ∃ t : kˣ, p = Sum.inr (c, t)} : Set (NeronPolygon k 2))}.Finite := by
    intro c
    obtain ⟨p0, hp0⟩ := hs (Sum.inr (c, 1))
    refine hc _ (line_zOpen k c) 0 ⟨p0, ?_, onLine_one k 0 p0⟩
    exact ⟨1, hp0⟩
  obtain ⟨t, ht⟩ := ((key 0).union (key 1)).infinite_compl.nonempty
  have h0 : Sum.inr ((0 : Fin 1), t) ∈
      f ⁻¹' ({p | ∃ t : kˣ, p = Sum.inr ((0 : Fin 2), t)} : Set (NeronPolygon k 2)) := by
    by_contra hn
    exact ht (Or.inl hn)
  have h1 : Sum.inr ((0 : Fin 1), t) ∈
      f ⁻¹' ({p | ∃ t : kˣ, p = Sum.inr ((1 : Fin 2), t)} : Set (NeronPolygon k 2)) := by
    by_contra hn
    exact ht (Or.inr hn)
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have hab := (Prod.mk.inj (Sum.inr_injective (ha.symm.trans hb))).1
  exact absurd hab (by decide)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_483541.main := by
  intro k _ _ _
  refine ⟨⟨0, Sum.inl 0⟩, ⟨1, Sum.inr (0, 1)⟩, rfl, ?_⟩
  exact Sol.no_surj k
