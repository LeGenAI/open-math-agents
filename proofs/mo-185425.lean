import OMAStatements.S_mo_185425

namespace LandmarkRouterProof

/-- The landmark minimising the sum of the two given walk lengths. -/
noncomputable def best {V : Type} {G : SimpleGraph V} {T : Finset V}
    (hne : (Finset.univ : Finset T).Nonempty) {x y : V}
    (X : (a : T) → G.Walk x a.val) (Y : (a : T) → G.Walk y a.val) : T :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun a => (X a).length + (Y a).length) hne)

theorem best_le {V : Type} {G : SimpleGraph V} {T : Finset V}
    (hne : (Finset.univ : Finset T).Nonempty) {x y : V}
    (X : (a : T) → G.Walk x a.val) (Y : (a : T) → G.Walk y a.val) (a : T) :
    (X (best hne X Y)).length + (Y (best hne X Y)).length ≤ (X a).length + (Y a).length :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun a => (X a).length + (Y a).length) hne)).2 a
    (Finset.mem_univ a)

theorem main_proof : ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
    (T : Finset V), T.Nonempty →
    ∃ route : (x y : V) → ((a : T) → G.Walk x a.val) →
      ((a : T) → G.Walk y a.val) → G.Walk x y,
    ∀ (x y : V) (X : (a : T) → G.Walk x a.val) (Y : (a : T) → G.Walk y a.val),
      (∀ a, (X a).length = G.dist x a.val) →
      (∀ a, (Y a).length = G.dist y a.val) →
      ∀ a : T, (route x y X Y).length ≤ G.dist x a.val + G.dist y a.val := by
  intro V _ G T hT
  have hne : (Finset.univ : Finset T).Nonempty := by
    obtain ⟨t, ht⟩ := hT
    exact ⟨⟨t, ht⟩, Finset.mem_univ _⟩
  refine ⟨fun x y X Y => (X (best hne X Y)).append (Y (best hne X Y)).reverse, ?_⟩
  intro x y X Y hX hY a
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, ← hX a, ← hY a]
  exact best_le hne X Y a

end LandmarkRouterProof

theorem OMA.solution : type_of% @OMA.S_mo_185425.main := LandmarkRouterProof.main_proof
