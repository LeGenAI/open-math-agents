import OMAStatements.S_mo_95911

namespace Sol

open OMA.S_mo_95911

theorem milnor_ext {G : Type} [Group G] :
    ∀ x y : MilnorBG G, x.weight = y.weight → x.ratio = y.ratio → x = y
  | ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, rfl, rfl => rfl


section Alg

variable {I : Type} [Preorder I] {H : I → Type} [∀ i, Group (H i)]

theorem mem_groupLimit (bond : BondingMaps H) (g : ∀ i, H i) :
    g ∈ groupLimit bond ↔ ∀ i j (h : i ≤ j), bond i j h (g j) = g i :=
  Iff.rfl

theorem space_compat (bond : BondingMaps H) (y : SpaceLimit bond) (i j : I) (h : i ≤ j) :
    (y.val j).map (bond i j h) = y.val i :=
  y.2 i j h

theorem fwd_mem (bond : BondingMaps H) (x : MilnorBG (groupLimit bond)) (i j : I)
    (h : i ≤ j) :
    (x.map (limitProj bond j)).map (bond i j h) = x.map (limitProj bond i) := by
  apply milnor_ext
  · rfl
  · funext a b
    exact (mem_groupLimit bond _).mp (x.ratio a b).2 i j h

/-- The comparison map, coordinatewise. -/
def fwd (bond : BondingMaps H) (x : MilnorBG (groupLimit bond)) : SpaceLimit bond :=
  ⟨fun i => x.map (limitProj bond i), fun i j h => fwd_mem bond x i j h⟩

/-- All stages of a compatible family carry the same weights. -/
theorem weight_eq (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (bond : BondingMaps H)
    (y : SpaceLimit bond) (i j : I) : (y.val i).weight = (y.val j).weight := by
  obtain ⟨k, hik, hjk⟩ := directed i j
  have h1 : (y.val k).weight = (y.val i).weight :=
    congrArg MilnorBG.weight (space_compat bond y i k hik)
  have h2 : (y.val k).weight = (y.val j).weight :=
    congrArg MilnorBG.weight (space_compat bond y j k hjk)
  exact h1.symm.trans h2

/-- The ratio of a compatible family, as an element of the limit group. -/
def bwdRatio (bond : BondingMaps H) (y : SpaceLimit bond) (a b : ℕ) : groupLimit bond :=
  ⟨fun i => (y.val i).ratio a b, (mem_groupLimit bond _).mpr fun i j h =>
    congrArg (fun z => MilnorBG.ratio z a b) (space_compat bond y i j h)⟩

/-- The inverse map; the weights are read off at a fixed stage `i0`. -/
def bwd (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (i0 : I) (bond : BondingMaps H)
    (y : SpaceLimit bond) : MilnorBG (groupLimit bond) where
  weight := (y.val i0).weight
  nonneg := (y.val i0).nonneg
  finite_support := (y.val i0).finite_support
  total := (y.val i0).total
  ratio := bwdRatio bond y
  inactive a b hab := by
    apply Subtype.ext
    funext i
    have hw := weight_eq directed bond y i i0
    exact (y.val i).inactive a b (by rw [hw]; exact hab)
  cocycle a b c ha hb hc := by
    apply Subtype.ext
    funext i
    have hw := weight_eq directed bond y i i0
    exact (y.val i).cocycle a b c (by rw [hw]; exact ha) (by rw [hw]; exact hb)
      (by rw [hw]; exact hc)

theorem bwd_fwd (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (i0 : I) (bond : BondingMaps H)
    (x : MilnorBG (groupLimit bond)) : bwd directed i0 bond (fwd bond x) = x := by
  apply milnor_ext
  · rfl
  · funext a b
    apply Subtype.ext
    funext i
    rfl

theorem fwd_bwd (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (i0 : I) (bond : BondingMaps H)
    (y : SpaceLimit bond) : fwd bond (bwd directed i0 bond y) = y := by
  apply Subtype.ext
  funext i
  apply milnor_ext
  · exact weight_eq directed bond y i0 i
  · rfl

end Alg


theorem isOpen_weightSet {G : Type} [Group G] [TopologicalSpace G] (a : ℕ) (U : Set ℝ)
    (hU : IsOpen U) : IsOpen (MilnorBG.weightSet (G := G) a U) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Or.inl ⟨a, U, hU, rfl⟩

theorem isOpen_ratioSet {G : Type} [Group G] [TopologicalSpace G] (a b : ℕ) (U : Set G)
    (hU : IsOpen U) : IsOpen (MilnorBG.ratioSet a b U) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Or.inr ⟨a, b, U, hU, rfl⟩

theorem continuous_milnor {X : Type} [TopologicalSpace X] {G : Type} [Group G]
    [TopologicalSpace G] (f : X → MilnorBG G)
    (hw : ∀ a U, IsOpen U → IsOpen (f ⁻¹' MilnorBG.weightSet a U))
    (hr : ∀ a b U, IsOpen U → IsOpen (f ⁻¹' MilnorBG.ratioSet a b U)) : Continuous f := by
  apply continuous_generateFrom_iff.mpr
  rintro s (⟨a, U, hU, rfl⟩ | ⟨a, b, U, hU, rfl⟩)
  · exact hw a U hU
  · exact hr a b U hU

theorem map_continuous {G K : Type} [Group G] [Group K] [TopologicalSpace G]
    [TopologicalSpace K] (f : G →* K) (hf : Continuous f) : Continuous (MilnorBG.map f) := by
  apply continuous_milnor
  · intro a U hU
    exact isOpen_weightSet a U hU
  · intro a b U hU
    exact isOpen_ratioSet a b (f ⁻¹' U) (hU.preimage hf)

section Top

variable {I : Type} [Preorder I] {H : I → Type} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)]

theorem limitProj_continuous (bond : BondingMaps H) (i : I) :
    Continuous (limitProj bond i) := by
  show Continuous (fun x : groupLimit bond => (x : ∀ i, H i) i)
  exact (continuous_apply i).comp continuous_subtype_val

theorem proj_continuous (bond : BondingMaps H) (k : I) :
    Continuous (fun y : SpaceLimit bond => y.val k) := by
  have h1 : Continuous (fun y : SpaceLimit bond => y.val) := continuous_subtype_val
  exact (continuous_apply k).comp h1

theorem fwd_continuous (bond : BondingMaps H) : Continuous (fwd bond) := by
  apply continuous_induced_rng.mpr
  show Continuous (fun x : MilnorBG (groupLimit bond) => fun i => x.map (limitProj bond i))
  exact continuous_pi fun i => map_continuous (limitProj bond i) (limitProj_continuous bond i)

/-- An open set of the limit group contains a cylinder over one stage around each point. -/
theorem open_cylinder [Nonempty I] (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k)
    (bond : BondingMaps H) (U : Set (groupLimit bond)) (hU : IsOpen U) (g : groupLimit bond)
    (hg : g ∈ U) : ∃ k, ∀ h : groupLimit bond, h.val k = g.val k → h ∈ U := by
  haveI : IsDirectedOrder I := ⟨directed⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨F, u, hu, hFV⟩ := isOpen_pi_iff.mp hV g.val hg
  obtain ⟨k, hk⟩ := Finset.exists_le F
  refine ⟨k, fun h hhk => ?_⟩
  show h.val ∈ V
  apply hFV
  intro i hi
  have e1 := (mem_groupLimit bond _).mp h.2 i k (hk i hi)
  have e2 := (mem_groupLimit bond _).mp g.2 i k (hk i hi)
  rw [hhk, e2] at e1
  show h.val i ∈ u i
  rw [← e1]
  exact (hu i hi).2

theorem bwd_continuous [Nonempty I] [∀ i, DiscreteTopology (H i)]
    (directed : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (i0 : I) (bond : BondingMaps H) :
    Continuous (bwd directed i0 bond) := by
  apply continuous_milnor
  · intro a U hU
    exact (isOpen_weightSet a U hU).preimage (proj_continuous bond i0)
  · intro a b U hU
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨⟨ha, hb⟩, hU'⟩ := hy
    obtain ⟨k, hk⟩ := open_cylinder directed bond U hU (bwdRatio bond y a b) hU'
    refine ⟨(fun z : SpaceLimit bond => z.val k) ⁻¹'
      MilnorBG.ratioSet a b {(y.val k).ratio a b}, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨⟨hza, hzb⟩, hzr⟩ := hz
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show 0 < (z.val i0).weight a
        rw [weight_eq directed bond z i0 k]
        exact hza
      · show 0 < (z.val i0).weight b
        rw [weight_eq directed bond z i0 k]
        exact hzb
      · apply hk
        exact hzr
    · exact (isOpen_ratioSet (G := H k) a b {(y.val k).ratio a b}
        (isOpen_discrete _)).preimage (proj_continuous bond k)
    · refine ⟨⟨?_, ?_⟩, Set.mem_singleton _⟩
      · show 0 < (y.val k).weight a
        rw [← weight_eq directed bond y i0 k]
        exact ha
      · show 0 < (y.val k).weight b
        rw [← weight_eq directed bond y i0 k]
        exact hb

end Top

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I _ _ H _ _ _ _ directed bond _ _
  obtain ⟨i0⟩ := ‹Nonempty I›
  exact ⟨{ toFun := Sol.fwd bond
           invFun := Sol.bwd directed i0 bond
           left_inv := Sol.bwd_fwd directed i0 bond
           right_inv := Sol.fwd_bwd directed i0 bond
           continuous_toFun := Sol.fwd_continuous bond
           continuous_invFun := Sol.bwd_continuous directed i0 bond }, fun x i => rfl⟩
