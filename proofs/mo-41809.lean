import OMAStatements.S_mo_41809

namespace BoundaryFiberProof

open OMA.S_mo_41809
open Set

lemma full_of_open_closed {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    {U : Set S} (ho : IsOpen U) (hc : IsClosed U) (hne : U.Nonempty) :
    U = univ := by
  obtain ⟨a, ha⟩ := hne
  have hcover : (univ : Set S) ⊆ U ∪ Uᶜ := by
    intro y _
    exact Classical.em (y ∈ U)
  apply Set.eq_univ_of_forall
  intro b
  by_contra hb
  obtain ⟨z, _, hz, hzc⟩ :=
    isPreconnected_univ U Uᶜ ho hc.isOpen_compl hcover
      ⟨a, mem_univ a, ha⟩ ⟨b, mem_univ b, hb⟩
  exact hzc hz

lemma boundary_image {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    [ConnectedSpace S] {f : X → S} (hf : IsProperMap f) {Z : Set X}
    (hZ : IsClosed Z) (ho : IsOpenMap (Z.domRestrict f)) :
    Z = ∅ ∨ f '' Z = univ := by
  rcases Set.eq_empty_or_nonempty Z with he | hne
  · exact Or.inl he
  · have hopen : IsOpen (f '' Z) := by
      rw [← Set.range_domRestrict f Z]
      exact ho.isOpen_range
    exact Or.inr (full_of_open_closed hopen (hf.isClosedMap Z hZ) (hne.image f))

lemma fiber_avoids_boundary {X S : Type} [TopologicalSpace X] [T2Space X]
    {f : X → S} {Z : Set X} {s : S}
    (hk : IsCompact (Zᶜ ∩ f ⁻¹' {s}))
    (hd : f ⁻¹' {s} ⊆ closure (Zᶜ ∩ f ⁻¹' {s})) :
    s ∉ f '' Z := by
  rw [hk.isClosed.closure_eq] at hd
  rintro ⟨x, hx, hxs⟩
  have hxf : x ∈ f ⁻¹' {s} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxs)
  exact (hd hxf).1 hx

theorem main_proof :
    ∀ (X S : Type) [TopologicalSpace X] [TopologicalSpace S] [ConnectedSpace S]
      (fbar : X → S) (_ : IsProperMap fbar)
      (Z : Set X) (_ : IsClosed Z) (_ : IsOpenMap (Z.domRestrict fbar)),
      (Z = ∅ ∨ fbar '' Z = univ) ∧
      (∀ [T2Space X], ¬ IsProperMap (Zᶜ.domRestrict fbar) →
        ∀ s₀ : S, IsCompact (Zᶜ ∩ fbar ⁻¹' {s₀}) →
          fbar ⁻¹' {s₀} ⊆ closure (Zᶜ ∩ fbar ⁻¹' {s₀}) → False) := by
  intro X S tX tS hS fbar hf Z hZ ho
  have h := boundary_image hf hZ ho
  refine ⟨h, ?_⟩
  intro hT hnp s₀ hk hd
  rcases h with he | hu
  · have hc : IsClosed (Zᶜ) := by
      rw [he]
      exact isOpen_empty.isClosed_compl
    exact hnp (hf.restrict hc)
  · apply fiber_avoids_boundary hk hd
    rw [hu]
    exact mem_univ s₀

end BoundaryFiberProof

theorem OMA.solution : type_of% @OMA.S_mo_41809.main := BoundaryFiberProof.main_proof
