import OMAStatements.S_mo_223262_c2

namespace OMA.S_mo_223262_c2

open Cardinal Topology

-- Passing to the image of the indexing set discards repetitions.
lemma bound_basis_indices {κ : Cardinal.{0}} {Y : Type} [TopologicalSpace Y]
    (h : CharacterAtLeast κ Y) {y : Y} {A : Type} {p : A → Prop} {s : A → Set Y}
    (hs : (𝓝 y).HasBasis p s) : κ ≤ #{a // p a} := by
  have hi : κ ≤ #(s '' {a | p a}) := h y _ hs.to_image_id
  exact hi.trans (Cardinal.mk_image_le (f := s) (s := {a | p a}))

lemma character_of_homeomorph {κ : Cardinal.{0}} {Y Z : Type}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (h : CharacterAtLeast κ Z) : CharacterAtLeast κ Y := by
  intro y B hB
  have hm := hB.map (e : Y → Z)
  rw [e.map_nhds_eq] at hm
  exact bound_basis_indices h hm

lemma finite_cover_bound {I A : Type} (s : A → Set I)
    (hf : ∀ a, (s a).Finite) (hc : ∀ i, ∃ a, i ∈ s a) :
    #I ≤ #A * ℵ₀ := by
  have hu : (⋃ a, s a) = Set.univ := Set.iUnion_eq_univ_iff.mpr hc
  calc
    #I = #(Set.univ : Set I) := Cardinal.mk_univ.symm
    _ = #(⋃ a, s a) := by rw [hu]
    _ ≤ Cardinal.sum (fun a => #(s a)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : A => (ℵ₀ : Cardinal.{0})) :=
      Cardinal.sum_le_sum _ _ fun a => Cardinal.le_aleph0_iff_set_countable.mpr (hf a).countable
    _ = #A * ℵ₀ := Cardinal.sum_const' A ℵ₀

lemma infinite_of_mk_aleph {I : Type} {α : Ordinal.{0}} (hI : #I = ℵ_ α) :
    Infinite I := by
  apply Cardinal.aleph0_le_mk_iff.mp
  rw [hI]
  exact Cardinal.aleph0_le_aleph α

section Products

variable {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]

-- Outside a finite support, every single-coordinate change stays in U.
lemma finite_excluded_coords [DecidableEq I] (x : ∀ i, X i)
    {U : Set (∀ i, X i)} (hU : U ∈ 𝓝 x) :
    {i : I | ∃ z : X i, Function.update x i z ∉ U}.Finite := by
  rw [nhds_pi] at hU
  obtain ⟨F, hF, t, ht, hsub⟩ := Filter.mem_pi.mp hU
  apply hF.subset
  rintro i ⟨z, hz⟩
  by_contra hi
  apply hz
  refine hsub (Set.mem_pi.mpr ?_)
  intro j hj
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  rw [Function.update_of_ne hji]
  exact mem_of_mem_nhds (ht j)

lemma basis_excludes_change [DecidableEq I] [∀ i, T1Space (X i)] [∀ i, Nontrivial (X i)]
    (x : ∀ i, X i) (B : Set (Set (∀ i, X i)))
    (hB : (𝓝 x).HasBasis (fun U => U ∈ B) id) (i : I) :
    ∃ U : B, ∃ z : X i, Function.update x i z ∉ U.val := by
  obtain ⟨z, hz⟩ := exists_ne (x i)
  have hne : Function.update x i z ≠ x := Function.update_ne_self_iff.mpr hz
  obtain ⟨U, hU, hsub⟩ := hB.mem_iff.mp (compl_singleton_mem_nhds hne.symm)
  refine ⟨⟨U, hU⟩, z, ?_⟩
  intro hu
  exact (hsub hu) (Set.mem_singleton _)

lemma product_basis_cover_bound [∀ i, T1Space (X i)] [∀ i, Nontrivial (X i)]
    (x : ∀ i, X i) (B : Set (Set (∀ i, X i)))
    (hB : (𝓝 x).HasBasis (fun U => U ∈ B) id) : #I ≤ #B * ℵ₀ := by
  classical
  let s : B → Set I := fun U => {i | ∃ z : X i, Function.update x i z ∉ U.val}
  apply finite_cover_bound s
  · intro U
    exact finite_excluded_coords x (U := U.val) (hB.mem_of_mem U.property)
  · exact basis_excludes_change x B hB

lemma large_product_character [∀ i, T1Space (X i)] [∀ i, Nontrivial (X i)]
    {β : Ordinal.{0}} (hβ : 0 < β) (hI : #I = ℵ_ β) :
    CharacterAtLeast (ℵ_ β) (∀ i, X i) := by
  intro x B hB
  have hc := product_basis_cover_bound x B hB
  rw [hI] at hc
  apply le_of_not_gt
  intro hlt
  exact (Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_aleph β) hlt
    (Cardinal.aleph0_lt_aleph.mpr hβ)).not_ge hc

-- An upper bound on the finitely many levels works even for the empty support.
lemma common_level_basis (x : ∀ i, X i) (s : ∀ i, ℕ → Set (X i))
    (hs : ∀ i, (𝓝 (x i)).HasAntitoneBasis (s i)) :
    (𝓝 x).HasBasis (fun p : Set I × ℕ => p.1.Finite ∧ True)
      (fun p => p.1.pi (fun i => s i p.2)) := by
  rw [nhds_pi]
  refine Filter.hasBasis_pi_same_index (α := X) (f := fun i => 𝓝 (x i))
    (p := fun _ : ℕ => True) (s := s) (fun i => (hs i).toHasBasis) ?_
  intro F k hF _
  obtain ⟨n, hn⟩ := (hF.image k).bddAbove
  refine ⟨n, trivial, ?_⟩
  intro i hi
  exact (hs i).antitone (hn (Set.mem_image_of_mem k hi))

lemma finset_level_basis [∀ i, FirstCountableTopology (X i)] (x : ∀ i, X i) :
    ∃ b : Finset I × ℕ → Set (∀ i, X i), (𝓝 x).HasBasis (fun _ => True) b := by
  choose s hs using fun i : I => Filter.exists_antitone_basis (𝓝 (x i))
  refine ⟨fun p => Set.pi (p.1 : Set I) (fun i => s i p.2), ?_⟩
  refine (common_level_basis x s hs).to_hasBasis ?_ ?_
  · rintro ⟨F, n⟩ ⟨hF, _⟩
    change F.Finite at hF
    refine ⟨(hF.toFinset, n), trivial, ?_⟩
    intro y hy i hi
    exact hy i (hF.mem_toFinset.mpr hi)
  · rintro ⟨F, n⟩ _
    exact ⟨((F : Set I), n), ⟨F.finite_toSet, trivial⟩, Set.Subset.rfl⟩

lemma product_character_bound [Infinite I] [∀ i, FirstCountableTopology (X i)]
    (x : ∀ i, X i) {κ : Cardinal.{0}} (h : CharacterAtLeast κ (∀ i, X i)) :
    κ ≤ #I := by
  obtain ⟨b, hb⟩ := finset_level_basis x
  calc
    κ ≤ #{_p : Finset I × ℕ // True} := bound_basis_indices h hb
    _ ≤ #(Finset I × ℕ) := Cardinal.mk_subtype_le _
    _ = #(Finset I) * #ℕ := (Cardinal.mul_def (Finset I) ℕ).symm
    _ = #I := by rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_nat, Cardinal.mk_mul_aleph0_eq]

lemma small_product_character [∀ i, FirstCountableTopology (X i)] [∀ i, Nontrivial (X i)]
    {α β : Ordinal.{0}} (hab : α < β) (hI : #I = ℵ_ α) :
    ¬ CharacterAtLeast (ℵ_ β) (∀ i, X i) := by
  letI : Infinite I := infinite_of_mk_aleph hI
  let x : ∀ i, X i := fun i => Classical.choice (inferInstance : Nonempty (X i))
  intro h
  have hle := product_character_bound x h
  rw [hI] at hle
  exact (Cardinal.aleph_lt_aleph.mpr hab).not_ge hle

end Products

lemma cube_properties (I : Type) [Infinite I] :
    CompactSpace (I → Bool) ∧ T2Space (I → Bool) ∧ Nontrivial (I → Bool) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

lemma continuous_transpose (I J : Type) :
    Continuous (fun (f : I → J → Bool) (j : J) (i : I) => f i j) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  exact continuous_apply_apply (ρ := fun (_ : I) (_ : J) => Bool) i j

lemma cube_products_homeomorphic (I J : Type) :
    Nonempty ((I → J → Bool) ≃ₜ (J → I → Bool)) :=
  ⟨{ toEquiv := Equiv.piComm (fun (_ : I) (_ : J) => Bool)
     continuous_toFun := continuous_transpose I J
     continuous_invFun := continuous_transpose J I }⟩

theorem main_proof : ∀ α β : Ordinal.{0}, 0 < α → α < β →
    (∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z], Nonempty (Y ≃ₜ Z) →
      (CharacterAtLeast (ℵ_ β) Y ↔ CharacterAtLeast (ℵ_ β) Z)) ∧
    (∀ (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
      [∀ i, FirstCountableTopology (X i)] [∀ i, Nontrivial (X i)],
      (#I = ℵ_ β → CharacterAtLeast (ℵ_ β) (∀ i, X i)) ∧
      (#I = ℵ_ α → ¬ CharacterAtLeast (ℵ_ β) (∀ i, X i))) ∧
    (∃ (I J : Type) (X : I → Type) (Y : J → Type)
      (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ j, TopologicalSpace (Y j)),
      #I = ℵ_ β ∧ #J = ℵ_ α ∧
      (∀ i, CompactSpace (X i) ∧ T2Space (X i) ∧ Nontrivial (X i)) ∧
      (∀ j, CompactSpace (Y j) ∧ T2Space (Y j) ∧ Nontrivial (Y j)) ∧
      Nonempty ((∀ i, X i) ≃ₜ (∀ j, Y j))) := by
  intro α β ha hab
  refine ⟨?_, ?_, ?_⟩
  · intro Y Z tY tZ he
    obtain ⟨e⟩ := he
    exact ⟨character_of_homeomorph e.symm, character_of_homeomorph e⟩
  · intro I X t hT hF hN
    exact ⟨large_product_character (X := X) (lt_trans ha hab),
      small_product_character (X := X) hab⟩
  · let I : Type := (ℵ_ β).out
    let J : Type := (ℵ_ α).out
    have hI : #I = ℵ_ β := Cardinal.mk_out (ℵ_ β)
    have hJ : #J = ℵ_ α := Cardinal.mk_out (ℵ_ α)
    letI : Infinite I := infinite_of_mk_aleph hI
    letI : Infinite J := infinite_of_mk_aleph hJ
    exact ⟨I, J, (fun _ : I => J → Bool), (fun _ : J => I → Bool),
      (fun _ : I => (inferInstance : TopologicalSpace (J → Bool))),
      (fun _ : J => (inferInstance : TopologicalSpace (I → Bool))),
      hI, hJ, (fun _ => cube_properties J), (fun _ => cube_properties I),
      cube_products_homeomorphic I J⟩

end OMA.S_mo_223262_c2

theorem OMA.solution : type_of% @OMA.S_mo_223262_c2.main := OMA.S_mo_223262_c2.main_proof
