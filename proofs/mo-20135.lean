import OMAStatements.S_mo_20135

namespace GirthInducedProof

open SimpleGraph

theorem main_proof : ∀ (V : Type) (G : SimpleGraph V) (g : ℕ),
    (g : ℕ∞) ≤ G.egirth ↔
      ∀ s : Finset V, s.card < g → (G.induce (s : Set V)).IsAcyclic := by
  intro V G g
  classical
  constructor
  · intro hg s hs v c hc
    rw [le_egirth] at hg
    have hmap : (c.map (Embedding.induce (G := G) (s : Set V)).toHom).IsCycle :=
      (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) (s : Set V)).injective).mpr hc
    have h1 := hg _ _ hmap
    rw [Walk.length_map] at h1
    have h2 : c.length ≤ s.card := by
      have hn := hc.support_nodup.length_le_card
      have : c.support.tail.length = c.length := by
        rw [List.length_tail, Walk.length_support]; simp
      rw [this] at hn
      simpa using hn
    have h3 : (g : ℕ∞) ≤ (s.card : ℕ∞) := h1.trans (by exact_mod_cast h2)
    have h4 : g ≤ s.card := by exact_mod_cast h3
    omega
  · intro h
    rw [le_egirth]
    intro a w hw
    by_contra hlt
    have hlt' : w.length < g := by exact_mod_cast not_le.mp hlt
    set s := w.support.tail.toFinset with hs
    have hcard : s.card < g := by
      calc s.card ≤ w.support.tail.length := List.toFinset_card_le _
        _ = w.length := by rw [List.length_tail, Walk.length_support]; simp
        _ < g := hlt'
    have hsub : ∀ x ∈ w.support, x ∈ (s : Set V) := by
      intro x hx
      rw [← Walk.cons_tail_support] at hx
      simp only [Finset.mem_coe, hs, List.mem_toFinset]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Walk.end_mem_tail_support hw.not_nil
      · exact hx
    have hc : (w.induce (s : Set V) hsub).IsCycle := by
      apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G) (s : Set V)).toHom)
      rw [Walk.map_induce]
      exact hw
    exact h s hcard _ hc

end GirthInducedProof

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := GirthInducedProof.main_proof
