import OMAStatements.S_mo_99685_c2

namespace OMA.S_mo_99685_c2

open scoped BoundedContinuousFunction
open Set Filter Topology

namespace SupportExample

abbrev Cube := ℝ → Bool

def marks (s : Cube) : Set ℝ := {r | s r = true}

def baseSet : Set (Cube × ℝ) :=
  {p | (marks p.1).Countable ∧ p.2 ∈ marks p.1}

def full : Cube := fun _ => true

def largerSet : Set (Cube × ℝ) := {p | p ∈ baseSet ∨ p.1 = full}

abbrev X := ↥baseSet
abbrev Y := ↥largerSet

theorem base_subset : baseSet ⊆ largerSet := fun _ h => Or.inl h

def inc : X → Y := Set.inclusion base_subset

def line (t : ℝ) : Y := ⟨(full, t), Or.inr rfl⟩

theorem continuous_line : Continuous line := by
  have h : Continuous (fun t : ℝ => (full, t)) := continuous_const.prodMk continuous_id
  exact h.subtype_mk (p := fun q => q ∈ largerSet) (fun _ => Or.inr rfl)

theorem alternatives (y : Y) : (∃ x, inc x = y) ∨ (∃ t, line t = y) := by
  obtain ⟨⟨s, t⟩, h⟩ := y
  change (s, t) ∈ baseSet ∨ s = full at h
  rcases h with hs | rfl
  · exact Or.inl ⟨⟨(s, t), hs⟩, rfl⟩
  · exact Or.inr ⟨t, rfl⟩

noncomputable def bits (S : Set ℝ) : Cube := by
  classical
  exact fun r => if r ∈ S then true else false

theorem marks_bits (S : Set ℝ) : marks (bits S) = S := by
  classical
  apply Set.ext
  intro r
  change (if r ∈ S then true else false) = true ↔ r ∈ S
  by_cases h : r ∈ S
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun e => False.elim (Bool.false_eq_true_eq_False e), fun e => False.elim (h e)⟩

noncomputable def point (S : Set ℝ) (hS : S.Countable) (t : ℝ) (ht : t ∈ S) : X :=
  ⟨(bits S, t), by
    change (marks (bits S)).Countable ∧ t ∈ marks (bits S)
    rw [marks_bits]
    exact ⟨hS, ht⟩⟩

theorem marks_countable (x : X) : (marks x.val.1).Countable := x.property.1

theorem height_marked (x : X) : x.val.2 ∈ marks x.val.1 := x.property.2

-- The same finite-coordinate neighborhoods work in both subspaces.
def cylinder {A : Set (Cube × ℝ)} (x : A) (F : Set ℝ) : Set A :=
  {y | ∀ r ∈ F, y.val.1 r = x.val.1 r}

theorem cylinder_clopen {A : Set (Cube × ℝ)} (x : A) {F : Set ℝ} (hF : F.Finite) :
    IsClopen (cylinder x F) := by
  let U : ℝ → Set Bool := fun r => {x.val.1 r}
  have hD : IsClopen (Set.pi (α := fun _ : ℝ => Bool) F U) :=
    ⟨isClosed_set_pi (fun r _ => isClosed_discrete (U r)),
      isOpen_set_pi hF (fun r _ => isOpen_discrete (U r))⟩
  have hc : Continuous (fun y : A => y.val.1) := continuous_fst.comp continuous_subtype_val
  exact hD.preimage hc

theorem finite_neighborhood {A : Set (Cube × ℝ)} (x : A) {U : Set A} (hU : U ∈ 𝓝 x) :
    ∃ F : Set ℝ, F.Finite ∧ ∃ V ∈ 𝓝 x.val.2,
      ∀ y : A, y ∈ cylinder x F → y.val.2 ∈ V → y ∈ U := by
  rw [(IsInducing.subtypeVal (t := A)).nhds_eq_comap x] at hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
  change W ∈ 𝓝 (x.val.1, x.val.2) at hW
  obtain ⟨D, hD, V, hV, hDV⟩ := mem_nhds_prod_iff.mp hW
  rw [nhds_pi (A := fun _ : ℝ => Bool)] at hD
  obtain ⟨F, hF, B, hB, hBD⟩ := Filter.mem_pi.mp hD
  refine ⟨F, hF, V, hV, ?_⟩
  intro y hy hv
  have hyD : y.val.1 ∈ D := by
    refine hBD (Set.mem_pi.mpr ?_)
    intro r hr
    rw [hy r hr]
    exact mem_of_mem_nhds (hB r)
  have hyW : y.val ∈ W := hDV ⟨hyD, hv⟩
  apply hWU
  exact hyW

-- Fixing an absent mark prevents the corresponding height throughout the cylinder.
theorem avoid_height {x y : X} {F : Set ℝ} {a : ℝ} (ha : a ∉ marks x.val.1)
    (haF : a ∈ F) (hy : y ∈ cylinder x F) : y.val.2 ≠ a := by
  intro e
  have hm : a ∈ marks y.val.1 := e ▸ height_marked y
  exact ha ((hy a haF).symm.trans hm)

theorem clopen_strip (x : X) {F : Set ℝ} (hF : F.Finite) {a b : ℝ}
    (ha : a ∉ marks x.val.1) (hb : b ∉ marks x.val.1) (haF : a ∈ F) (hbF : b ∈ F) :
    IsClopen (cylinder x F ∩ (fun y : X => y.val.2) ⁻¹' Ioo a b) := by
  have hc := cylinder_clopen x hF
  have ht : Continuous (fun y : X => y.val.2) := continuous_snd.comp continuous_subtype_val
  refine ⟨?_, hc.isOpen.inter (isOpen_Ioo.preimage ht)⟩
  have he : cylinder x F ∩ (fun y : X => y.val.2) ⁻¹' Ioo a b =
      cylinder x F ∩ (fun y : X => y.val.2) ⁻¹' Icc a b := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, Ioo_subset_Icc_self h⟩
    · rintro ⟨hy, h⟩
      change y.val.2 ∈ Icc a b at h
      exact ⟨hy, lt_of_le_of_ne h.1 (avoid_height ha haF hy).symm,
        lt_of_le_of_ne h.2 (avoid_height hb hbF hy)⟩
  rw [he]
  exact hc.isClosed.inter (isClosed_Icc.preimage ht)

theorem zero_X : ZeroDim X := by
  unfold ZeroDim
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro U h
    exact IsClopen.isOpen h
  intro x U hx hU
  obtain ⟨F, hF, V, hV, hsub⟩ := finite_neighborhood x (hU.mem_nhds hx)
  obtain ⟨l, u, hxu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hd : Dense (marks x.val.1)ᶜ := Set.Countable.dense_compl ℝ (marks_countable x)
  obtain ⟨a, ha, hla⟩ := hd.exists_between hxu.1
  obtain ⟨b, hb, hbu⟩ := hd.exists_between hxu.2
  let G := insert a (insert b F)
  have hG : G.Finite := (hF.insert b).insert a
  have haG : a ∈ G := Set.mem_insert _ _
  have hbG : b ∈ G := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine ⟨cylinder x G ∩ (fun y : X => y.val.2) ⁻¹' Ioo a b,
    clopen_strip x hG ha hb haG hbG, ⟨fun _ _ => rfl, hla.2, hbu.1⟩, ?_⟩
  rintro y ⟨hy, ht⟩
  apply hsub y
  · exact fun r hr => hy r (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hr))
  · exact hlu (Ioo_subset_Ioo (le_of_lt hla.1) (le_of_lt hbu.2) ht)

theorem not_zero_Y : ¬ ZeroDim Y := by
  intro h
  unfold ZeroDim at h
  have hne : line 0 ≠ line 1 := by
    intro he
    have e : (0 : ℝ) = 1 := congrArg (fun y : Y => y.val.2) he
    exact zero_ne_one e
  have hu : ({line 1}ᶜ : Set Y) ∈ 𝓝 (line 0) :=
    isOpen_compl_singleton.mem_nhds (Set.notMem_singleton_iff.mpr hne)
  obtain ⟨D, hD, h0, hsub⟩ := h.mem_nhds_iff.mp hu
  have hd : IsClopen D := hD
  have he : line ⁻¹' D = univ := (hd.preimage continuous_line).eq_univ ⟨0, h0⟩
  have h1 : (1 : ℝ) ∈ line ⁻¹' D := by
    rw [he]
    exact Set.mem_univ _
  have h1D : line 1 ∈ D := h1
  exact hsub h1D (Set.mem_singleton _)

theorem inc_dense : DenseRange inc := by
  intro y
  apply mem_closure_iff_nhds.mpr
  intro U hU
  rcases alternatives y with ⟨x, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨inc x, mem_of_mem_nhds hU, x, rfl⟩
  obtain ⟨F, hF, V, hV, hsub⟩ := finite_neighborhood (line t) hU
  let x := point (insert t F) (hF.insert t).countable t (Set.mem_insert _ _)
  refine ⟨inc x, hsub (inc x) ?_ (mem_of_mem_nhds hV), x, rfl⟩
  intro r hr
  change r ∈ marks (bits (insert t F))
  rw [marks_bits]
  exact Set.mem_insert_of_mem _ hr

theorem inc_inducing : IsDenseInducing inc :=
  ⟨(IsEmbedding.inclusion base_subset).isInducing, inc_dense⟩

-- Every finite subset of the union occurs in some stage, even for the empty subset.
theorem finite_stage (u : ℕ → Set ℝ) (hu : Monotone u) {F : Set ℝ}
    (hF : F.Finite) (h : F ⊆ ⋃ n, u n) : ∃ n, F ⊆ u n := by
  have hd : Directed (· ⊆ ·) u := hu.directed_le
  rw [← hF.coe_toFinset] at h ⊢
  exact hd.exists_mem_subset_of_finset_subset_biUnion h

-- Close a countable set under a countable contribution for each finite subset.
theorem countable_hull (t : ℝ) (B : ∀ F : Set ℝ, F.Finite → Set ℝ)
    (hB : ∀ F hF, (B F hF).Countable) :
    ∃ S : Set ℝ, S.Countable ∧ t ∈ S ∧
      ∀ (F : Set ℝ) (hF : F.Finite), F ⊆ S → B F hF ⊆ S := by
  let step (s : Set ℝ) := s ∪
    ⋃ F : {F : Set ℝ // F.Finite ∧ F ⊆ s}, B F.val F.property.1
  have hstep (s : Set ℝ) (hs : s.Countable) : (step s).Countable := by
    letI : Countable {F : Set ℝ // F.Finite ∧ F ⊆ s} :=
      (Set.countable_ofPred_finite_subset hs).to_subtype
    change (s ∪ ⋃ F : {F : Set ℝ // F.Finite ∧ F ⊆ s}, B F.val F.property.1).Countable
    refine hs.union (Set.countable_iUnion ?_)
    intro F
    exact hB F.val F.property.1
  let u : ℕ → Set ℝ := Nat.rec (motive := fun _ => Set ℝ) {t} (fun _ s => step s)
  have hu : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    change u n ⊆ step (u n)
    exact Set.subset_union_left
  have hc (n : ℕ) : (u n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton t
    | succ n ih => exact hstep (u n) ih
  refine ⟨⋃ n, u n, Set.countable_iUnion hc, Set.mem_iUnion.mpr ⟨0, Set.mem_singleton t⟩, ?_⟩
  intro F hF hFS
  obtain ⟨n, hn⟩ := finite_stage u hu hF hFS
  intro r hr
  refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
  change r ∈ step (u n)
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨F, hF, hn⟩, hr⟩)

noncomputable def window (t : ℝ) (n : ℕ) := Metric.ball t (1 / ((n : ℝ) + 1))

theorem window_mem (t : ℝ) (n : ℕ) : window t n ∈ 𝓝 t :=
  (Metric.nhds_basis_ball_inv_nat_succ (x := t)).mem_of_mem (i := n) trivial

theorem window_inside {t : ℝ} {V : Set ℝ} (hV : V ∈ 𝓝 t) : ∃ n, window t n ⊆ V := by
  obtain ⟨n, _, hn⟩ := Metric.nhds_basis_ball_inv_nat_succ.mem_iff.mp hV
  exact ⟨n, hn⟩

noncomputable def patch (t : ℝ) (F : Set ℝ) (n : ℕ) : Set X :=
  {x | F ⊆ marks x.val.1 ∧ x.val.2 ∈ window t n}

theorem patch_mem (t : ℝ) {F : Set ℝ} (hF : F.Finite) (n : ℕ) :
    patch t F n ∈ comap inc (𝓝 (line t)) := by
  have hc : cylinder (line t) F ∈ 𝓝 (line t) :=
    (cylinder_clopen (line t) hF).isOpen.mem_nhds (fun _ _ => rfl)
  have ht : Continuous (fun y : Y => y.val.2) := continuous_snd.comp continuous_subtype_val
  have hw : (fun y : Y => y.val.2) ⁻¹' window t n ∈ 𝓝 (line t) :=
    tendsto_def.mp (ht.tendsto (line t)) _ (window_mem t n)
  refine Filter.mem_comap.mpr ⟨_, Filter.inter_mem hc hw, ?_⟩
  intro x hx
  exact ⟨fun r hr => hx.1 r hr, hx.2⟩

-- Within S, it suffices to turn on the requested coordinates that belong to S.
theorem agree_on {S G : Set ℝ} {s : Cube} (h₁ : G ∩ S ⊆ marks s) (h₂ : marks s ⊆ S) :
    ∀ r ∈ G, s r = bits S r := by
  intro r hr
  have he : bits S r = true ↔ r ∈ S := by
    change r ∈ marks (bits S) ↔ r ∈ S
    rw [marks_bits]
  by_cases h : r ∈ S
  · have hs : s r = true := h₁ ⟨hr, h⟩
    exact hs.trans (he.mpr h).symm
  · have hs : s r ≠ true := fun e => h (h₂ e)
    have hb : bits S r ≠ true := fun e => h (he.mp e)
    exact (Bool.eq_false_of_not_eq_true hs).trans (Bool.eq_false_of_not_eq_true hb).symm

theorem patch_inside {S : Set ℝ} (hS : S.Countable) {t : ℝ} (ht : t ∈ S)
    {U : Set X} (hU : U ∈ 𝓝 (point S hS t ht)) :
    ∃ F : Set ℝ, F.Finite ∧ F ⊆ S ∧ ∃ n : ℕ,
      ∀ x ∈ patch t F n, marks x.val.1 ⊆ S → x ∈ U := by
  obtain ⟨G, hG, V, hV, hsub⟩ := finite_neighborhood (point S hS t ht) hU
  change V ∈ 𝓝 t at hV
  obtain ⟨n, hn⟩ := window_inside hV
  refine ⟨G ∩ S, hG.inter_of_left S, Set.inter_subset_right, n, ?_⟩
  intro x hx hxs
  exact hsub x (agree_on hx.1 hxs) (hn hx.2)

-- If a relation has witnesses in every patch near the line, the same holds
-- in every neighborhood of one point of the smaller space.
theorem reflect_pairs (t : ℝ) (R : X → X → Prop)
    (h : ∀ F : Set ℝ, F.Finite → ∀ n : ℕ, ∃ x y : X,
      x ∈ patch t F n ∧ y ∈ patch t F n ∧ R x y) :
    ∃ p : X, ∀ U ∈ 𝓝 p, ∃ x ∈ U, ∃ y ∈ U, R x y := by
  choose a b ha hb hab using h
  let B (F : Set ℝ) (hF : F.Finite) :=
    ⋃ n : ℕ, (marks (a F hF n).val.1 ∪ marks (b F hF n).val.1)
  have hB (F : Set ℝ) (hF : F.Finite) : (B F hF).Countable :=
    Set.countable_iUnion fun n =>
      (marks_countable (a F hF n)).union (marks_countable (b F hF n))
  obtain ⟨S, hS, ht, hclosed⟩ := countable_hull t B hB
  refine ⟨point S hS t ht, ?_⟩
  intro U hU
  obtain ⟨F, hF, hFS, n, hsub⟩ := patch_inside hS ht hU
  have hs : marks (a F hF n).val.1 ∪ marks (b F hF n).val.1 ⊆ S := by
    intro r hr
    apply hclosed F hF hFS
    exact Set.mem_iUnion.mpr ⟨n, hr⟩
  obtain ⟨has, hbs⟩ := Set.union_subset_iff.mp hs
  exact ⟨a F hF n, hsub _ (ha F hF n) has, b F hF n, hsub _ (hb F hF n) hbs, hab F hF n⟩

theorem far_in_patch {f : X → ℝ} {t ε : ℝ}
    (h : ¬ ∃ D ∈ Filter.map f (comap inc (𝓝 (line t))),
      ∀ u ∈ D, ∀ v ∈ D, dist u v < ε)
    (F : Set ℝ) (hF : F.Finite) (n : ℕ) :
    ∃ x y : X, x ∈ patch t F n ∧ y ∈ patch t F n ∧ ¬ dist (f x) (f y) < ε := by
  by_contra hw
  apply h
  refine ⟨f '' patch t F n, Filter.image_mem_map (patch_mem t hF n), ?_⟩
  rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩
  by_contra hn
  exact hw ⟨x, y, hx, hy, hn⟩

theorem cauchy_line {f : X → ℝ} (hf : Continuous f) (t : ℝ) :
    Cauchy (Filter.map f (comap inc (𝓝 (line t)))) := by
  apply Metric.cauchy_iff.mpr
  refine ⟨(Filter.map_neBot_iff f).mpr (inc_inducing.comap_nhds_neBot (line t)), ?_⟩
  intro ε hε
  by_contra h
  obtain ⟨p, hp⟩ := reflect_pairs t (fun x y => ¬ dist (f x) (f y) < ε) (far_in_patch h)
  obtain ⟨D, hD, hd⟩ := (Metric.cauchy_iff.mp (hf.tendsto p).cauchy_map).2 ε hε
  obtain ⟨x, hx, y, hy, hfar⟩ := hp (f ⁻¹' D) (Filter.mem_map.mp hD)
  exact hfar (hd (f x) hx (f y) hy)

theorem cauchy_everywhere {f : X → ℝ} (hf : Continuous f) (y : Y) :
    Cauchy (Filter.map f (comap inc (𝓝 y))) := by
  rcases alternatives y with ⟨x, rfl⟩ | ⟨t, rfl⟩
  · rw [← inc_inducing.nhds_eq_comap x]
    exact (hf.tendsto x).cauchy_map
  · exact cauchy_line hf t

theorem extend_real (f : X → ℝ) (hf : Continuous f) :
    ∃ g : Y → ℝ, Continuous g ∧ ∀ x : X, g (inc x) = f x :=
  ⟨inc_inducing.extend f, inc_inducing.continuous_extend_of_cauchy (cauchy_everywhere hf),
    inc_inducing.extend_eq hf⟩

theorem unique_on_base {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : X, f (inc x) = g (inc x)) : ∀ y : Y, f y = g y := by
  have he : f = g := inc_dense.equalizer hf hg (funext h)
  exact fun y => congrFun he y

-- Apply density in the product to keep the original bound on all pairwise distances.
theorem bounded_extension (f : X →ᵇ ℝ) {g : Y → ℝ} (hg : Continuous g)
    (he : ∀ x : X, g (inc x) = f x) :
    ∃ C, ∀ y z : Y, dist (g y) (g z) ≤ C := by
  obtain ⟨C, hC⟩ := f.bounded
  have hd : Continuous (fun p : Y × Y => dist (g p.1) (g p.2)) :=
    (hg.comp continuous_fst).dist (hg.comp continuous_snd)
  refine ⟨C, isClosed_property2 (p := fun y z => dist (g y) (g z) ≤ C) inc_dense ?_ ?_⟩
  · exact isClosed_le hd continuous_const
  · intro x y
    rw [he x, he y]
    exact hC x y

noncomputable def restrictC : C(Y, ℝ) →+* C(X, ℝ) where
  toFun f := f.comp ⟨inc, inc_inducing.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => rfl
  map_one' := ContinuousMap.ext fun _ => rfl
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousMap.ext fun _ => rfl

theorem bijective_C : Function.Bijective restrictC := by
  constructor
  · intro f g h
    refine ContinuousMap.ext (unique_on_base f.continuous g.continuous ?_)
    intro x
    change restrictC f x = restrictC g x
    exact DFunLike.congr_fun h x
  · intro f
    obtain ⟨g, hg, he⟩ := extend_real f f.continuous
    refine ⟨⟨g, hg⟩, ?_⟩
    apply ContinuousMap.ext
    exact he

noncomputable def restrictB : (Y →ᵇ ℝ) →+* (X →ᵇ ℝ) where
  toFun f := f.compContinuous ⟨inc, inc_inducing.continuous⟩
  map_zero' := BoundedContinuousFunction.ext fun _ => rfl
  map_one' := BoundedContinuousFunction.ext fun _ => rfl
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  map_mul' _ _ := BoundedContinuousFunction.ext fun _ => rfl

theorem bijective_B : Function.Bijective restrictB := by
  constructor
  · intro f g h
    refine BoundedContinuousFunction.ext (unique_on_base f.continuous g.continuous ?_)
    intro x
    change restrictB f x = restrictB g x
    exact DFunLike.congr_fun h x
  · intro f
    obtain ⟨g, hg, he⟩ := extend_real f f.continuous
    refine ⟨⟨⟨g, hg⟩, bounded_extension f hg he⟩, ?_⟩
    apply BoundedContinuousFunction.ext
    exact he

end SupportExample

open SupportExample

theorem main_proof :
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y],
        ZeroDim X → Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) → ZeroDim Y) ∧
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T35Space X] [T35Space Y],
        ZeroDim X → Nonempty ((X →ᵇ ℝ) ≃+* (Y →ᵇ ℝ)) → ZeroDim Y) := by
  constructor
  · intro h
    exact not_zero_Y (h X Y zero_X ⟨(RingEquiv.ofBijective restrictC bijective_C).symm⟩)
  · intro h
    exact not_zero_Y (h X Y zero_X ⟨(RingEquiv.ofBijective restrictB bijective_B).symm⟩)

end OMA.S_mo_99685_c2

theorem OMA.solution : type_of% @OMA.S_mo_99685_c2.main := OMA.S_mo_99685_c2.main_proof
