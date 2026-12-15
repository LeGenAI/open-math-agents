import OMAStatements.S_mo_348436

namespace CantorProductProof

open OMA.S_mo_348436
open CategoryTheory CategoryTheory.Limits
open Filter Topology

def spike (n i : ℕ) : Bool := if n = i then true else false

theorem spike_tendsto :
    Tendsto spike cofinite (𝓝 (fun _ : ℕ => false)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rw [nhds_discrete Bool, tendsto_pure]
  refine (eventually_cofinite_ne i).mono ?_
  intro n hn
  change (if n = i then true else false) = false
  exact if_neg hn

theorem cantor_not_discrete : ¬ DiscreteTopology (ℕ → Bool) := by
  intro h
  have ht := spike_tendsto
  rw [nhds_discrete (ℕ → Bool), tendsto_pure] at ht
  obtain ⟨n, hn⟩ := ht.exists
  have he := congrFun hn n
  change (if n = n then true else false) = false at he
  rw [if_pos rfl] at he
  cases he

abbrev boolDiagram : Discrete ℕ ⥤ Type 0 :=
  Discrete.functor (fun _ : ℕ => Bool)

abbrev boolCone : Cone boolDiagram where
  pt := ℕ → Bool
  π := Discrete.natTrans fun j => TypeCat.ofHom (fun x : ℕ → Bool => x j.as)

def boolConeIsLimit : IsLimit boolCone where
  lift s := TypeCat.ofHom (fun (x : s.pt) (n : ℕ) => s.π.app (Discrete.mk n) x)
  fac s j := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro x
    funext n
    exact types_congr_hom (hm (Discrete.mk n)) x

-- The same projections are continuous for the product topology on the vertex.
noncomputable def cantorProjection (n : ℕ) :
    TopCat.of (ℕ → Bool) ⟶ TopCat.discrete.obj Bool :=
  TopCat.ofHom (X := ℕ → Bool) (Y := Bool)
    ⟨fun x => x n, continuous_apply (A := fun _ : ℕ => Bool) n⟩

noncomputable abbrev cantorCone : Cone (boolDiagram ⋙ TopCat.discrete.{0}) where
  pt := TopCat.of (ℕ → Bool)
  π := Discrete.natTrans fun j => cantorProjection j.as

theorem discrete_of_lift
    (g : TopCat.of (ℕ → Bool) ⟶ TopCat.discrete.obj (ℕ → Bool))
    (hg : ∀ (x : ℕ → Bool) (n : ℕ), (g x : ℕ → Bool) n = x n) :
    DiscreteTopology (ℕ → Bool) := by
  let f : (ℕ → Bool) → (ℕ → Bool) := fun x => g x
  have hc : @Continuous (ℕ → Bool) (ℕ → Bool) inferInstance ⊥ f :=
    g.hom.continuous
  have hf : f = id := funext fun x => funext (hg x)
  rw [hf] at hc
  exact ⟨bot_unique (continuous_id_iff_le.mp hc)⟩

theorem discrete_of_preservation
    (h : PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete.{0}) :
    DiscreteTopology (ℕ → Bool) := by
  letI : PreservesLimit boolDiagram TopCat.discrete.{0} := h.preservesLimit
  let t := isLimitOfPreserves TopCat.discrete boolConeIsLimit
  let g : TopCat.of (ℕ → Bool) ⟶ TopCat.discrete.obj (ℕ → Bool) := t.lift cantorCone
  refine discrete_of_lift g ?_
  intro x n
  exact ConcreteCategory.congr_hom (t.fac cantorCone (Discrete.mk n)) x

theorem main_proof :
    ¬ DiscreteTopology (ℕ → Bool) ∧
    ¬ PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete.{0} := by
  exact ⟨cantor_not_discrete, fun h => cantor_not_discrete (discrete_of_preservation h)⟩

end CantorProductProof

theorem OMA.solution : type_of% @OMA.S_mo_348436.main := CantorProductProof.main_proof
