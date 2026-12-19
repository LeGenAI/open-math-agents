import OMAStatements.S_mse_380216

open Topology Filter

namespace Sol

open OMA.S_mse_380216

/-- A stage: a continuous family of fibrewise self maps, equivariant in the pair
(point of the bundle, point of the fibre), equal to the identity at time zero. -/
structure Stage (G P E : Type) [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] where
  toFun : ℝ → P → E → E
  cont : Continuous (fun q : ℝ × P × E => toFun q.1 q.2.1 q.2.2)
  zero : ∀ (p : P) (x : E), toFun 0 p x = x
  equiv : ∀ (s : ℝ) (g : G) (p : P) (x : E), toFun s (g • p) (g • x) = g • toFun s p x

section Op

variable {G P E : Type} [Group G] [MulAction G P] [MulAction G E]
  [TopologicalSpace P] [TopologicalSpace E]

theorem Stage.cont1 (S : Stage G P E) (s : ℝ) :
    Continuous (fun q : P × E => S.toFun s q.1 q.2) :=
  S.cont.comp (continuous_const.prodMk continuous_id : Continuous fun q : P × E => (s, q))

variable [LocallyCompactSpace P]

/-- Postcomposition with an equivariant family of fibre maps. -/
noncomputable def op (F : P → E → E) (hF : Continuous (fun q : P × E => F q.1 q.2))
    (hG : ∀ (g : G) (p : P) (x : E), F (g • p) (g • x) = g • F p x) :
    C(EquivariantMaps G P E, EquivariantMaps G P E) where
  toFun f := ⟨⟨fun p => F p (f.1 p),
      hF.comp (continuous_id.prodMk f.1.continuous : Continuous fun p : P => (p, f.1 p))⟩,
    fun g p => by
      show F (g • p) (f.1 (g • p)) = g • F p (f.1 p)
      rw [f.2 g p, hG]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hF.comp (by fun_prop :
      Continuous fun z : EquivariantMaps G P E × P => (z.2, z.1.1 z.2))

/-- The homotopy from the identity to the time one map of a stage. -/
noncomputable def stageHomotopy (S : Stage G P E) :
    ContinuousMap.Homotopy (ContinuousMap.id (EquivariantMaps G P E))
      (op (S.toFun 1) (S.cont1 1) (S.equiv 1)) where
  toFun q := ⟨⟨fun p => S.toFun (q.1 : ℝ) p (q.2.1 p),
      S.cont.comp (continuous_const.prodMk (continuous_id.prodMk q.2.1.continuous) :
        Continuous fun p : P => ((q.1 : ℝ), p, q.2.1 p))⟩,
    fun g p => by
      show S.toFun (q.1 : ℝ) (g • p) (q.2.1 (g • p)) = g • S.toFun (q.1 : ℝ) p (q.2.1 p)
      rw [q.2.2 g p, S.equiv]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact S.cont.comp (by fun_prop :
      Continuous fun z : (unitInterval × EquivariantMaps G P E) × P =>
        ((z.1.1 : ℝ), z.2, z.1.2.1 z.2))
  map_zero_left f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    exact S.zero p (f.1 p)
  map_one_left f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    rfl

theorem compose (l : List (Stage G P E)) :
    ∃ (F : P → E → E) (hF : Continuous (fun q : P × E => F q.1 q.2))
      (hG : ∀ (g : G) (p : P) (x : E), F (g • p) (g • x) = g • F p x),
      (∀ p : P, (∃ S ∈ l, ∀ x y : E, S.toFun 1 p x = S.toFun 1 p y) →
        ∀ x y : E, F p x = F p y) ∧
      ContinuousMap.Homotopic (ContinuousMap.id (EquivariantMaps G P E)) (op F hF hG) := by
  induction l with
  | nil =>
    refine ⟨fun _ x => x, continuous_snd, fun _ _ _ => rfl, ?_, ?_⟩
    · rintro p ⟨S, hS, -⟩
      simp at hS
    · have h : op (G := G) (fun (_ : P) (x : E) => x) continuous_snd (fun _ _ _ => rfl) =
          ContinuousMap.id _ :=
        ContinuousMap.ext fun f => Subtype.ext (ContinuousMap.ext fun p => rfl)
      exact (congrArg (ContinuousMap.Homotopic (ContinuousMap.id _)) h).mpr
        (ContinuousMap.Homotopic.refl _)
  | cons S l ih =>
    obtain ⟨F, hF, hG, hc, hh⟩ := ih
    have hF' : Continuous (fun q : P × E => S.toFun 1 q.1 (F q.1 q.2)) :=
      S.cont.comp (continuous_const.prodMk (continuous_fst.prodMk hF) :
        Continuous fun q : P × E => ((1 : ℝ), q.1, F q.1 q.2))
    have hG' : ∀ (g : G) (p : P) (x : E),
        S.toFun 1 (g • p) (F (g • p) (g • x)) = g • S.toFun 1 p (F p x) := by
      intro g p x
      rw [hG, S.equiv]
    refine ⟨fun p x => S.toFun 1 p (F p x), hF', hG', ?_, ?_⟩
    · rintro p ⟨T, hT, hT1⟩ x y
      show S.toFun 1 p (F p x) = S.toFun 1 p (F p y)
      rcases List.mem_cons.1 hT with rfl | hT'
      · exact hT1 _ _
      · rw [hc p ⟨T, hT', hT1⟩ x y]
    · have e : op (fun p x => S.toFun 1 p (F p x)) hF' hG' =
          (op (S.toFun 1) (S.cont1 1) (S.equiv 1)).comp (op F hF hG) :=
        ContinuousMap.ext fun f => Subtype.ext (ContinuousMap.ext fun p => rfl)
      have h1 := ContinuousMap.Homotopic.comp
        (Nonempty.intro (stageHomotopy S) : ContinuousMap.Homotopic _ _) hh
      rw [ContinuousMap.id_comp] at h1
      exact (congrArg (ContinuousMap.Homotopic (ContinuousMap.id _)) e).mpr h1

theorem contractible_of_stages (x0 : E) (l : List (Stage G P E))
    (hl : ∀ p : P, ∃ S ∈ l, ∀ x y : E, S.toFun 1 p x = S.toFun 1 p y) :
    ContractibleSpace (EquivariantMaps G P E) := by
  obtain ⟨F, hF, hG, hc, hh⟩ := compose l
  have hcF : ∀ (p : P) (x y : E), F p x = F p y := fun p => hc p (hl p)
  let c : EquivariantMaps G P E :=
    ⟨⟨fun p => F p x0,
      hF.comp (continuous_id.prodMk continuous_const : Continuous fun p : P => (p, x0))⟩,
      fun g p => by
        show F (g • p) x0 = g • F p x0
        rw [hcF (g • p) x0 (g • x0), hG]⟩
  have e : op F hF hG = ContinuousMap.const _ c :=
    ContinuousMap.ext fun f => Subtype.ext (ContinuousMap.ext fun p => hcF p (f.1 p) x0)
  rw [e] at hh
  exact (contractible_iff_id_nullhomotopic _).2 ⟨c, hh⟩

end Op

section Chart

variable {G B P E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

open Classical in
/-- The stage attached to one chart and one bump function. -/
noncomputable def chartFun (π : P → B) (e : Bundle.Trivialization G π) (φ : B → ℝ)
    (K : ℝ → E → E) (s : ℝ) (p : P) (x : E) : E :=
  if π p ∈ e.baseSet then (e p).2 • K (s * φ (π p)) ((e p).2⁻¹ • x) else x

theorem chartFun_of_mem (π : P → B) (e : Bundle.Trivialization G π) (φ : B → ℝ)
    (K : ℝ → E → E) {s : ℝ} {p : P} {x : E} (h : π p ∈ e.baseSet) :
    chartFun π e φ K s p x = (e p).2 • K (s * φ (π p)) ((e p).2⁻¹ • x) := by
  rw [chartFun, if_pos h]

theorem chartFun_of_not_mem (π : P → B) (e : Bundle.Trivialization G π) (φ : B → ℝ)
    (K : ℝ → E → E) {s : ℝ} {p : P} {x : E} (h : π p ∉ e.baseSet) :
    chartFun π e φ K s p x = x := by
  rw [chartFun, if_neg h]

theorem chartFun_continuous (π : P → B) (hπ : Continuous π) (e : Bundle.Trivialization G π)
    (φ : C(B, ℝ)) (hφ : tsupport φ ⊆ e.baseSet) (K : ℝ → E → E)
    (hK : Continuous (fun q : ℝ × E => K q.1 q.2)) (hK0 : ∀ x, K 0 x = x) :
    Continuous (fun q : ℝ × P × E => chartFun π e φ K q.1 q.2.1 q.2.2) := by
  have hproj : Continuous (fun q : ℝ × P × E => π q.2.1) :=
    hπ.comp (continuous_fst.comp continuous_snd)
  rw [continuous_iff_continuousAt]
  rintro ⟨s, p, x⟩
  by_cases hp : π p ∈ tsupport φ
  · have hb : π p ∈ e.baseSet := hφ hp
    have hsrc : p ∈ e.source := e.mem_source.2 hb
    have hγ : ContinuousAt (fun q : ℝ × P × E => (e q.2.1).2) (s, p, x) :=
      ContinuousAt.comp_of_eq (g := fun a : P => (e a).2)
        (e.toOpenPartialHomeomorph.continuousAt hsrc).snd
        (continuous_fst.comp continuous_snd).continuousAt rfl
    have harg : ContinuousAt
        (fun q : ℝ × P × E => (q.1 * φ (π q.2.1), (e q.2.1).2⁻¹ • q.2.2)) (s, p, x) :=
      ContinuousAt.prodMk
        (continuous_fst.continuousAt.fun_mul (φ.continuous.comp hproj).continuousAt)
        (hγ.fun_inv.fun_smul (continuous_snd.comp continuous_snd).continuousAt)
    have hK' : ContinuousAt
        (fun q : ℝ × P × E => K (q.1 * φ (π q.2.1)) ((e q.2.1).2⁻¹ • q.2.2)) (s, p, x) :=
      ContinuousAt.comp_of_eq (g := fun r : ℝ × E => K r.1 r.2) hK.continuousAt harg rfl
    have hform : ContinuousAt (fun q : ℝ × P × E =>
        (e q.2.1).2 • K (q.1 * φ (π q.2.1)) ((e q.2.1).2⁻¹ • q.2.2)) (s, p, x) :=
      hγ.fun_smul hK'
    have hopen : IsOpen {q : ℝ × P × E | π q.2.1 ∈ e.baseSet} :=
      e.open_baseSet.preimage hproj
    have hev : (fun q : ℝ × P × E =>
        (e q.2.1).2 • K (q.1 * φ (π q.2.1)) ((e q.2.1).2⁻¹ • q.2.2)) =ᶠ[𝓝 (s, p, x)]
        (fun q : ℝ × P × E => chartFun π e φ K q.1 q.2.1 q.2.2) := by
      filter_upwards [hopen.mem_nhds (show (s, p, x) ∈ {q : ℝ × P × E | π q.2.1 ∈ e.baseSet}
        from hb)] with q hq
      exact (chartFun_of_mem π e φ K hq).symm
    exact hform.congr hev
  · have hopen : IsOpen {q : ℝ × P × E | π q.2.1 ∉ tsupport φ} :=
      (isClosed_tsupport φ).isOpen_compl.preimage hproj
    have hev : (fun q : ℝ × P × E => q.2.2) =ᶠ[𝓝 (s, p, x)]
        (fun q : ℝ × P × E => chartFun π e φ K q.1 q.2.1 q.2.2) := by
      filter_upwards [hopen.mem_nhds (show (s, p, x) ∈ {q : ℝ × P × E | π q.2.1 ∉ tsupport φ}
        from hp)] with q hq
      have hq' : π q.2.1 ∉ tsupport φ := hq
      by_cases hb : π q.2.1 ∈ e.baseSet
      · rw [chartFun_of_mem π e φ K hb, image_eq_zero_of_notMem_tsupport hq', mul_zero, hK0,
          smul_inv_smul]
      · exact (chartFun_of_not_mem π e φ K hb).symm
    exact (continuous_snd.comp continuous_snd).continuousAt.congr hev

theorem chartFun_equiv (π : P → B) (hinv : ∀ (g : G) (p : P), π (g • p) = π p)
    (e : Bundle.Trivialization G π)
    (he : ∀ (g : G) (p : P), p ∈ e.source → (e (g • p)).2 = g * (e p).2)
    (φ : B → ℝ) (K : ℝ → E → E) (s : ℝ) (g : G) (p : P) (x : E) :
    chartFun π e φ K s (g • p) (g • x) = g • chartFun π e φ K s p x := by
  by_cases hb : π p ∈ e.baseSet
  · have hb' : π (g • p) ∈ e.baseSet := by rw [hinv]; exact hb
    rw [chartFun_of_mem π e φ K hb', chartFun_of_mem π e φ K hb,
      he g p (e.mem_source.2 hb), hinv]
    simp only [mul_inv_rev, mul_smul, inv_smul_smul]
  · have hb' : π (g • p) ∉ e.baseSet := by rw [hinv]; exact hb
    rw [chartFun_of_not_mem π e φ K hb', chartFun_of_not_mem π e φ K hb]

theorem chartFun_one (π : P → B) (e : Bundle.Trivialization G π) (φ : C(B, ℝ))
    (hφ : tsupport φ ⊆ e.baseSet) (K : ℝ → E → E) (x0 : E) (hK1 : ∀ x, K 1 x = x0)
    (p : P) (hp : φ (π p) = 1) (x y : E) :
    chartFun π e φ K 1 p x = chartFun π e φ K 1 p y := by
  have hs : π p ∈ Function.support φ := by
    rw [Function.mem_support, hp]
    exact one_ne_zero
  have hb : π p ∈ e.baseSet := hφ (subset_tsupport _ hs)
  rw [chartFun_of_mem π e φ K hb, chartFun_of_mem π e φ K hb, hp, mul_one, hK1, hK1]

/-- The stage attached to one chart and one bump function. -/
noncomputable def chartStage (π : P → B) (hπ : Continuous π)
    (hinv : ∀ (g : G) (p : P), π (g • p) = π p) (e : Bundle.Trivialization G π)
    (he : ∀ (g : G) (p : P), p ∈ e.source → (e (g • p)).2 = g * (e p).2)
    (φ : C(B, ℝ)) (hφ : tsupport φ ⊆ e.baseSet) (K : ℝ → E → E)
    (hK : Continuous (fun q : ℝ × E => K q.1 q.2)) (hK0 : ∀ x, K 0 x = x) :
    Stage G P E where
  toFun := chartFun π e φ K
  cont := chartFun_continuous π hπ e φ hφ K hK hK0
  zero p x := by
    by_cases hb : π p ∈ e.baseSet
    · rw [chartFun_of_mem π e φ K hb, zero_mul, hK0, smul_inv_smul]
    · exact chartFun_of_not_mem π e φ K hb
  equiv := chartFun_equiv π hinv e he φ K

end Chart

theorem main_proof {G B P E : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace P] [LocallyCompactSpace P] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [ContractibleSpace E]
    (π : P → B) (hπ : IsPrincipal (G := G) π) :
    ContractibleSpace (EquivariantMaps G P E) := by
  obtain ⟨x0, ⟨H⟩⟩ := id_nullhomotopic E
  let K : ℝ → E → E := fun t x => H (Set.projIcc (0 : ℝ) 1 zero_le_one t, x)
  have hK : Continuous (fun q : ℝ × E => K q.1 q.2) :=
    H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hK0 : ∀ x, K 0 x = x := by
    intro x
    show H (Set.projIcc (0 : ℝ) 1 zero_le_one 0, x) = x
    rw [Set.projIcc_left]
    exact H.apply_zero x
  have hK1 : ∀ x, K 1 x = x0 := by
    intro x
    show H (Set.projIcc (0 : ℝ) 1 zero_le_one 1, x) = x0
    rw [Set.projIcc_right]
    exact H.apply_one x
  choose e he using hπ.charts
  obtain ⟨f, hf⟩ := BumpCovering.exists_isSubordinate (X := B) (s := Set.univ) isClosed_univ
    (fun b => (e b).baseSet) (fun b => (e b).open_baseSet)
    (fun b _ => Set.mem_iUnion.2 ⟨b, (he b).1⟩)
  have hfin := f.locallyFinite.finite_nonempty_of_compact
  let st : B → Stage G P E := fun i =>
    chartStage π hπ.continuous_proj hπ.invariant (e i) (he i).2 (f i) (hf i) K hK hK0
  apply contractible_of_stages x0 (hfin.toFinset.toList.map st)
  intro p
  let i : B := f.ind (π p) (Set.mem_univ _)
  have hi : f i (π p) = 1 := f.ind_apply _ _
  refine ⟨st i, ?_, ?_⟩
  · apply List.mem_map.2
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    show (Function.support (f i)).Nonempty
    refine ⟨π p, ?_⟩
    rw [Function.mem_support, hi]
    exact one_ne_zero
  · exact chartFun_one π (e i) (f i) (hf i) K x0 hK1 p hi

end Sol

theorem OMA.solution : type_of% @OMA.S_mse_380216.main := @Sol.main_proof
