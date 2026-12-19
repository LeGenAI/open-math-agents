import OMAStatements.S_mo_224547

open scoped Manifold ContDiff Topology

namespace Sol

open OMA.S_mo_224547

/-! The projection from `ℂ` -/

/-- The projection `ℂ → ℂ / (ℤ + ℤ i)`, written with real and imaginary parts. -/
noncomputable def piC (z : ℂ) : Torus := ((z.re : AddCircle (1 : ℝ)), (z.im : AddCircle (1 : ℝ)))

theorem piC_add (a b : ℂ) : piC (a + b) = piC a + piC b := rfl

theorem piC_sub (a b : ℂ) : piC (a - b) = piC a - piC b := rfl

theorem doubling_apply (x : Torus) : doubling x = 2 • x := rfl

theorem doubling_continuous : Continuous doubling := continuous_nsmul 2

theorem piC_eq_zero {z : ℂ} (h : piC z = 0) :
    (∃ m : ℤ, (m : ℝ) = z.re) ∧ ∃ n : ℤ, (n : ℝ) = z.im := by
  have h1 : (z.re : AddCircle (1 : ℝ)) = 0 := congrArg Prod.fst h
  have h2 : (z.im : AddCircle (1 : ℝ)) = 0 := congrArg Prod.snd h
  rw [AddCircle.coe_eq_zero_iff] at h1 h2
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
  · rw [← hm, zsmul_eq_mul, mul_one]
  · rw [← hn, zsmul_eq_mul, mul_one]

theorem piC_surjective : Function.Surjective piC := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨⟨a, b⟩, rfl⟩

theorem piC_isLocalHomeomorph : IsLocalHomeomorph piC := by
  have hc := AddCircle.isLocalHomeomorph_coe (1 : ℝ)
  have h1 : IsLocalHomeomorph
      (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ))) := by
    intro x
    obtain ⟨e1, hx1, he1⟩ := hc x.1
    obtain ⟨e2, hx2, he2⟩ := hc x.2
    refine ⟨e1.prod e2, ⟨hx1, hx2⟩, ?_⟩
    funext p
    exact Prod.ext (congrFun he1 p.1) (congrFun he2 p.2)
  have heq : piC = Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ)) ∘
      Complex.equivRealProdCLM.toHomeomorph := by
    funext z
    simp [piC]
  rw [heq]
  exact h1.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

/-! The charts -/

/-- The charts are the local inverses of `piC`. -/
noncomputable def torusCharts : ChartedSpace ℂ Torus where
  atlas := Set.range piC_isLocalHomeomorph.localInverseAt
  chartAt q := piC_isLocalHomeomorph.localInverseAt (Function.surjInv piC_surjective q)
  mem_chart_source q := by
    have h := piC_isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := Function.surjInv piC_surjective q)
    rwa [Function.surjInv_eq piC_surjective q] at h
  chart_mem_atlas _ := ⟨_, rfl⟩

theorem atlas_symm {e : OpenPartialHomeomorph Torus ℂ}
    (he : e ∈ @atlas ℂ _ Torus _ torusCharts) : ⇑e.symm = piC := by
  obtain ⟨z, rfl⟩ := he
  exact piC_isLocalHomeomorph.localInverseAt_symm z

theorem atlas_apply {e : OpenPartialHomeomorph Torus ℂ}
    (he : e ∈ @atlas ℂ _ Torus _ torusCharts) {y : Torus} (hy : y ∈ e.source) :
    piC (e y) = y := by
  rw [← atlas_symm he]
  exact e.left_inv hy

/-! Maps whose difference with `k * ζ` is a lattice point are affine -/

theorem int_valued_not_lt {s : Set ℂ} (hs : IsPreconnected s) {f : ℂ → ℝ}
    (hf : ContinuousOn f s) (hint : ∀ z ∈ s, ∃ n : ℤ, (n : ℝ) = f z) {a b : ℂ}
    (ha : a ∈ s) (hb : b ∈ s) : ¬ f a < f b := by
  intro hlt
  obtain ⟨m, hm⟩ := hint a ha
  obtain ⟨n, hn⟩ := hint b hb
  have hmn : m < n := by
    have h : (m : ℝ) < n := by rw [hm, hn]; exact hlt
    exact_mod_cast h
  have hmn' : (m : ℝ) + 1 ≤ n := by
    have h : m + 1 ≤ n := by omega
    exact_mod_cast h
  have hmem : (m : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f b) := by
    constructor <;> linarith
  obtain ⟨c, hc, hfc⟩ := hs.intermediate_value ha hb hf hmem
  obtain ⟨k, hk⟩ := hint c hc
  have h2 : (2 : ℝ) * k = 2 * m + 1 := by rw [hk, hfc]; ring
  have h3 : 2 * k = 2 * m + 1 := by exact_mod_cast h2
  omega

theorem int_valued_const {s : Set ℂ} (hs : IsPreconnected s) {f : ℂ → ℝ}
    (hf : ContinuousOn f s) (hint : ∀ z ∈ s, ∃ n : ℤ, (n : ℝ) = f z) {a b : ℂ}
    (ha : a ∈ s) (hb : b ∈ s) : f a = f b :=
  le_antisymm (not_lt.mp (int_valued_not_lt hs hf hint hb ha))
    (not_lt.mp (int_valued_not_lt hs hf hint ha hb))

theorem eventually_affine {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : ContinuousOn F U)
    (k : ℂ) (h : ∀ ζ ∈ U, piC (F ζ) = piC (k * ζ)) {ζ0 : ℂ} (h0 : ζ0 ∈ U) :
    F =ᶠ[𝓝 ζ0] fun ζ => k * ζ + (F ζ0 - k * ζ0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ζ0 h0
  have hpre : IsPreconnected (Metric.ball ζ0 ε) := (convex_ball ζ0 ε).isPreconnected
  have hD : ContinuousOn (fun ζ => F ζ - k * ζ) (Metric.ball ζ0 ε) :=
    (hF.mono hball).sub (continuous_const.mul continuous_id).continuousOn
  have hlat : ∀ ζ ∈ Metric.ball ζ0 ε, piC (F ζ - k * ζ) = 0 := by
    intro ζ hζ
    rw [piC_sub, h ζ (hball hζ), sub_self]
  have h00 : ζ0 ∈ Metric.ball ζ0 ε := Metric.mem_ball_self hε
  have hre : ∀ ζ ∈ Metric.ball ζ0 ε, (F ζ - k * ζ).re = (F ζ0 - k * ζ0).re := fun ζ hζ =>
    int_valued_const (f := fun z => (F z - k * z).re) hpre
      (Complex.continuous_re.comp_continuousOn hD)
      (fun z hz => (piC_eq_zero (hlat z hz)).1) hζ h00
  have him : ∀ ζ ∈ Metric.ball ζ0 ε, (F ζ - k * ζ).im = (F ζ0 - k * ζ0).im := fun ζ hζ =>
    int_valued_const (f := fun z => (F z - k * z).im) hpre
      (Complex.continuous_im.comp_continuousOn hD)
      (fun z hz => (piC_eq_zero (hlat z hz)).2) hζ h00
  filter_upwards [Metric.ball_mem_nhds ζ0 hε] with ζ hζ
  have hD' : F ζ - k * ζ = F ζ0 - k * ζ0 := Complex.ext (hre ζ hζ) (him ζ hζ)
  show F ζ = k * ζ + (F ζ0 - k * ζ0)
  linear_combination hD'

theorem contDiffOn_of_lattice {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : ContinuousOn F U) (k : ℂ) (h : ∀ ζ ∈ U, piC (F ζ) = piC (k * ζ)) :
    ContDiffOn ℂ ω F U := by
  refine DifferentiableOn.contDiffOn (fun ζ0 h0 => ?_) hU
  have hd : DifferentiableAt ℂ (fun ζ => k * ζ + (F ζ0 - k * ζ0)) ζ0 := by fun_prop
  exact (hd.congr_of_eventuallyEq (eventually_affine hU hF k h h0)).differentiableWithinAt

/-! The complex structure and the doubling map -/

theorem torus_isManifold : letI := torusCharts; IsManifold 𝓘(ℂ) ω Torus := by
  letI := torusCharts
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω Torus (fun e e' he he' => ?_)
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
  refine contDiffOn_of_lattice (e.symm.trans e').open_source (e.symm.trans e').continuousOn 1
    (fun ζ hζ => ?_)
  have h2 : e.symm ζ ∈ e'.source := by
    rw [OpenPartialHomeomorph.trans_source] at hζ
    exact hζ.2
  rw [one_mul, OpenPartialHomeomorph.coe_trans, Function.comp_apply, atlas_apply he' h2]
  exact congrFun (atlas_symm he) ζ

theorem doubling_contMDiff : letI := torusCharts; ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling := by
  letI := torusCharts
  haveI : IsManifold 𝓘(ℂ) ω Torus := torus_isManifold
  rw [contMDiff_iff]
  refine ⟨doubling_continuous, fun x y => ?_⟩
  simp only [extChartAt_coe, extChartAt_coe_symm, extChartAt_source, extChartAt_target,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
  have hx := chart_mem_atlas ℂ x
  have hy := chart_mem_atlas ℂ y
  refine contDiffOn_of_lattice ?_ ?_ 2 ?_
  · exact (chartAt ℂ x).isOpen_inter_preimage_symm
      ((chartAt ℂ y).open_source.preimage doubling_continuous)
  · exact (chartAt ℂ y).continuousOn.comp
      (doubling_continuous.comp_continuousOn
        ((chartAt ℂ x).continuousOn_symm.mono Set.inter_subset_left))
      (fun ζ hζ => hζ.2)
  · intro ζ hζ
    have hmem : doubling ((chartAt ℂ x).symm ζ) ∈ (chartAt ℂ y).source := hζ.2
    rw [Function.comp_apply, Function.comp_apply, atlas_apply hy hmem,
      congrFun (atlas_symm hx) ζ, two_mul, piC_add, doubling_apply, two_nsmul]

/-! The covering -/

theorem doubling_surjective : Function.Surjective doubling := by
  intro x
  obtain ⟨z, rfl⟩ := piC_surjective x
  refine ⟨piC (z / 2), ?_⟩
  rw [doubling_apply, two_nsmul, ← piC_add, add_halves]

theorem ker_finite : (doubling.ker : Set Torus).Finite := by
  have hS := AddCircle.finite_torsion (1 : ℝ) (n := 2) (by norm_num)
  refine (hS.prod hS).subset ?_
  rintro ⟨a, b⟩ h
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, doubling_apply, Prod.smul_mk,
    Prod.mk_eq_zero] at h
  exact h

theorem torus_compact : CompactSpace Torus := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  infer_instance

theorem doubling_covering : IsAddQuotientCoveringMap doubling doubling.ker := by
  haveI := torus_compact
  exact (Topology.IsQuotientMap.of_surjective_continuous doubling_surjective
    doubling_continuous).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    ker_finite.isDiscrete

theorem no_section :
    ¬ ∃ t : Torus → Torus, Continuous t ∧ Function.RightInverse t doubling := by
  rintro ⟨t, ht, hinv⟩
  have hq : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).continuous
  let ψ : ℝ → Torus := fun r => t ((r : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) -
    (((r / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))
  have hψc : Continuous ψ :=
    (ht.comp (hq.prodMk continuous_const)).sub
      ((hq.comp (continuous_id.div_const 2)).prodMk continuous_const)
  have hψT : ∀ r, ψ r ∈ (doubling.ker : Set Torus) := by
    intro r
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    have h1 : doubling (t ((r : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) =
        ((r : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) := hinv _
    have h2 : doubling (((r / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) =
        ((r : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) := by
      rw [doubling_apply, two_nsmul, Prod.mk_add_mk, ← AddCircle.coe_add, add_halves, add_zero]
    show doubling (t ((r : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) -
      (((r / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) = 0
    rw [map_sub, h1, h2, sub_self]
  have key := isPreconnected_univ.constant_of_mapsTo ker_finite.isDiscrete hψc.continuousOn
    (fun r _ => hψT r) (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have e0 : ψ 0 = t 0 := by
    show t (((0 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) -
      ((((0 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) = t 0
    rw [zero_div, AddCircle.coe_zero (1 : ℝ), Prod.mk_zero_zero, sub_zero]
  have e1 : ψ 1 = t 0 - ((((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) := by
    show t (((1 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) -
      ((((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) = _
    rw [AddCircle.coe_period (1 : ℝ), Prod.mk_zero_zero]
  rw [e0, e1, eq_comm, sub_eq_self] at key
  have h3 : (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := congrArg Prod.fst key
  rw [AddCircle.coe_eq_zero_iff] at h3
  obtain ⟨n, hn⟩ := h3
  rw [zsmul_eq_mul, mul_one] at hn
  have h4 : (2 : ℝ) * n = 1 := by rw [hn]; norm_num
  have h5 : 2 * n = 1 := by exact_mod_cast h4
  omega

/-! The zero Lie algebra -/

theorem zero_semisimple :
    letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
    LieAlgebra.IsSemisimple ℂ ZeroLieSpace := by
  letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  have hsub : ∀ I J : LieIdeal ℂ ZeroLieSpace, I = J := by
    intro I J
    ext x
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => zero_mem J, fun _ => zero_mem I⟩
  refine ⟨hsub _ _, fun I hI => ?_, fun I hI => ?_⟩
  · exact absurd (hsub I ⊥) (show IsAtom I from hI).1
  · exact absurd (hsub I ⊥) hI.1

theorem zero_regular :
    letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
    ∀ x : ZeroLieSpace, LieAlgebra.IsRegular ℂ x := by
  letI : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  intro x
  refine (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mpr ?_
  have h1 : LieAlgebra.rank ℂ ZeroLieSpace = 0 :=
    Nat.eq_zero_of_le_zero ((LieAlgebra.rank_le_finrank ℂ ZeroLieSpace).trans
      Module.finrank_zero_of_subsingleton.le)
  exact Module.finrank_zero_of_subsingleton.trans h1.symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_224547.main := by
  refine ⟨Sol.torusCharts, Sol.torus_isManifold, Sol.torus_compact, Sol.doubling_contMDiff,
    Sol.doubling_covering, Sol.ker_finite.to_subtype, Sol.zero_semisimple,
    ⟨fun _ => 0, by letI := Sol.torusCharts; exact contMDiff_const,
      fun _ => Sol.zero_regular _⟩, Sol.no_section⟩
