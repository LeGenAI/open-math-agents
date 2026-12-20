import OMAStatements.S_mo_474407

namespace Sol
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

section A
variable {X : Type} [MeasurableSpace X] {ρ : Measure X}

theorem sq_int (u : Lp ℝ 2 ρ) : Integrable (fun x => (u x) ^ 2) ρ :=
  (Lp.memLp u).integrable_sq

theorem sq_eq (u : Lp ℝ 2 ρ) : ∫ x, (u x) ^ 2 ∂ρ = ‖u‖ ^ 2 := by
  have h1 : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have h2 : inner ℝ u u = ∫ a, inner ℝ (u a) (u a) ∂ρ := MeasureTheory.L2.inner_def u u
  rw [← h1, h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (u x) ^ 2 = inner ℝ (u x) (u x)
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem ae_tendsto_fast (w : ℕ → Lp ℝ 2 ρ) (f : Lp ℝ 2 ρ)
    (hw : ∀ n, ‖w n - f‖ ≤ (1/2 : ℝ) ^ n) :
    ∀ᵐ x ∂ρ, Tendsto (fun n => w n x) atTop (𝓝 (f x)) := by
  have hmeas : ∀ n, Measurable (fun x => ENNReal.ofReal ((w n x - f x) ^ 2)) := fun n =>
    ENNReal.measurable_ofReal.comp
      (((Lp.stronglyMeasurable (w n)).measurable.sub
        (Lp.stronglyMeasurable f).measurable).pow_const 2)
  have hle : ∀ n, ∫⁻ x, ENNReal.ofReal ((w n x - f x) ^ 2) ∂ρ ≤
      ENNReal.ofReal ((1/2 : ℝ) ^ n) := by
    intro n
    have hae : (fun x => ((w n - f) x) ^ 2) =ᵐ[ρ] (fun x => (w n x - f x) ^ 2) := by
      filter_upwards [Lp.coeFn_sub (w n) f] with x hx
      simp only [hx, Pi.sub_apply]
    have hi : Integrable (fun x => (w n x - f x) ^ 2) ρ := (sq_int (w n - f)).congr hae
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _),
      ← integral_congr_ae hae, sq_eq]
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ ‖w n - f‖ := norm_nonneg _
    have ha0 : (0 : ℝ) ≤ (1/2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have ha1 : (1/2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖w n - f‖ ^ 2 ≤ ((1/2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ h0 (hw n) 2
      _ = (1/2 : ℝ) ^ n * (1/2 : ℝ) ^ n := sq _
      _ ≤ (1/2 : ℝ) ^ n := mul_le_of_le_one_left ha0 ha1
  have hg : ∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ) ^ n) ≠ ⊤ := by
    have h7 := ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℕ => (1/2 : ℝ) ^ n)
      (fun n => pow_nonneg (by norm_num) n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [← h7]
    exact ENNReal.ofReal_ne_top
  have hsum : ∫⁻ x, ∑' n, ENNReal.ofReal ((w n x - f x) ^ 2) ∂ρ ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hmeas n).aemeasurable)]
    exact ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum hle)
  have hae := ae_lt_top (Measurable.ennreal_tsum hmeas) hsum
  filter_upwards [hae] with x hx
  have h0 : Tendsto (fun n => ENNReal.ofReal ((w n x - f x) ^ 2)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h5 : Tendsto (fun n => (ENNReal.ofReal ((w n x - f x) ^ 2)).toReal) atTop
      (𝓝 (ENNReal.toReal 0)) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  rw [ENNReal.toReal_zero] at h5
  have h2 : Tendsto (fun n => (w n x - f x) ^ 2) atTop (𝓝 0) := by
    refine h5.congr (fun n => ?_)
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  have h6 : Tendsto (fun n => Real.sqrt ((w n x - f x) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h6
  have h3 : Tendsto (fun n => |w n x - f x|) atTop (𝓝 0) := by
    refine h6.congr (fun n => ?_)
    exact Real.sqrt_sq_eq_abs _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h3.congr (fun n => ?_)
  exact (Real.norm_eq_abs _).symm

theorem slln {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] (P : Measure Ω)
    (ν : Measure A) (Z : ℕ → Ω → A) (hZ : ∀ i, MeasurePreserving (Z i) P ν)
    (hind : iIndepFun Z P) (h : A → ℝ) (hh : Measurable h) (hint : Integrable h ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, h (Z i ω)) / n) atTop
      (𝓝 (∫ a, h a ∂ν)) := by
  have hid : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i =>
    ⟨(hZ i).measurable.aemeasurable, (hZ 0).measurable.aemeasurable,
      (hZ i).map_eq.trans (hZ 0).map_eq.symm⟩
  have key := strong_law_ae_real (fun i ω => h (Z i ω))
    ((hZ 0).integrable_comp_of_integrable hint)
    (by
      intro i j hij
      exact (hind.indepFun hij).comp hh hh)
    (fun i => (hid i).comp hh)
  have e : ∫ ω, h (Z 0 ω) ∂P = ∫ a, h a ∂ν := by
    rw [← (hZ 0).map_eq, integral_map (hZ 0).measurable.aemeasurable hh.aestronglyMeasurable]
  rw [← e]
  exact key

end A

section B
variable {X : Type} [MeasurableSpace X]

def u (ρ : Measure X) [TopologicalSpace.SeparableSpace (Lp ℝ 2 ρ)] : ℕ → Lp ℝ 2 ρ :=
  TopologicalSpace.denseSeq (Lp ℝ 2 ρ)

variable {ρ : Measure X} [TopologicalSpace.SeparableSpace (Lp ℝ 2 ρ)]

theorem exists_near (n : ℕ) (f : Lp ℝ 2 ρ) : ∃ k, dist f (u ρ k) < (1/2 : ℝ) ^ n :=
  Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 ρ)) f ((1/2 : ℝ) ^ n)
    (pow_pos (by norm_num) n)

def idx (n : ℕ) (f : Lp ℝ 2 ρ) : ℕ := Nat.find (exists_near n f)

def E (p : Lp ℝ 2 ρ × X) : ℝ := limsup (fun n => (u ρ (idx n p.1)) p.2) atTop

theorem E_ae (f : Lp ℝ 2 ρ) : ∀ᵐ x ∂ρ, E (f, x) = f x := by
  have hw : ∀ n, ‖u ρ (idx n f) - f‖ ≤ (1/2 : ℝ) ^ n := by
    intro n
    rw [← dist_eq_norm, dist_comm]
    exact (Nat.find_spec (exists_near n f)).le
  filter_upwards [ae_tendsto_fast (fun n => u ρ (idx n f)) f hw] with x hx
  exact hx.limsup_eq

theorem part2 (f g : Lp ℝ 2 ρ) :
    Integrable (fun x => (E (f, x) - E (g, x)) ^ 2) ρ ∧
      (∫ x, (E (f, x) - E (g, x)) ^ 2 ∂ρ) = ‖f - g‖ ^ 2 := by
  have hae : (fun x => ((f - g) x) ^ 2) =ᵐ[ρ] (fun x => (E (f, x) - E (g, x)) ^ 2) := by
    filter_upwards [Lp.coeFn_sub f g, E_ae f, E_ae g] with x h1 h2 h3
    simp only [h1, h2, h3, Pi.sub_apply]
  exact ⟨(sq_int (f - g)).congr hae, by rw [← integral_congr_ae hae, sq_eq]⟩

theorem En_meas [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)] (n : ℕ) :
    Measurable (fun p : Lp ℝ 2 ρ × X => (u ρ (idx n p.1)) p.2) :=
  Measurable.find (f := fun k (p : Lp ℝ 2 ρ × X) => (u ρ k) p.2)
    (p := fun k (p : Lp ℝ 2 ρ × X) => dist p.1 (u ρ k) < (1/2 : ℝ) ^ n)
    (fun k => (Lp.stronglyMeasurable (u ρ k)).measurable.comp measurable_snd)
    (fun k => measurable_fst (measurableSet_ball (x := u ρ k) (ε := (1/2 : ℝ) ^ n)))
    (fun p => exists_near n p.1)

theorem E_meas [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)] :
    Measurable (E : Lp ℝ 2 ρ × X → ℝ) :=
  Measurable.limsup (f := fun n (p : Lp ℝ 2 ρ × X) => (u ρ (idx n p.1)) p.2)
    (fun n => En_meas n)

theorem part3 [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)] [IsProbabilityMeasure ρ]
    {D : Type} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (F G : D → Lp ℝ 2 ρ) (hF : Measurable F) (hG : Measurable G)
    (hint : Integrable (fun d => ‖F d - G d‖ ^ 2) μ) :
    Integrable (fun z : D × X => (E (F z.1, z.2) - E (G z.1, z.2)) ^ 2) (μ.prod ρ) ∧
      ∫ z, (E (F z.1, z.2) - E (G z.1, z.2)) ^ 2 ∂(μ.prod ρ) = ∫ d, ‖F d - G d‖ ^ 2 ∂μ := by
  have hEm : Measurable (E : Lp ℝ 2 ρ × X → ℝ) := E_meas
  have hLm : Measurable (fun z : D × X => (E (F z.1, z.2) - E (G z.1, z.2)) ^ 2) :=
    ((hEm.comp ((hF.comp measurable_fst).prodMk measurable_snd)).sub
      (hEm.comp ((hG.comp measurable_fst).prodMk measurable_snd))).pow_const 2
  have hsec : ∀ d, ∫ x, (E (F d, x) - E (G d, x)) ^ 2 ∂ρ = ‖F d - G d‖ ^ 2 :=
    fun d => (part2 (F d) (G d)).2
  have hLi : Integrable (fun z : D × X => (E (F z.1, z.2) - E (G z.1, z.2)) ^ 2)
      (μ.prod ρ) := by
    rw [integrable_prod_iff hLm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun d => (part2 (F d) (G d)).1, ?_⟩
    refine hint.congr (ae_of_all _ fun d => ?_)
    show ‖F d - G d‖ ^ 2 = ∫ y, ‖(E (F d, y) - E (G d, y)) ^ 2‖ ∂ρ
    rw [← hsec d]
    exact integral_congr_ae (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  refine ⟨hLi, ?_⟩
  rw [integral_prod _ hLi]
  exact integral_congr_ae (ae_of_all _ fun d => hsec d)

theorem part4 [MeasurableSpace (Lp ℝ 2 ρ)] [BorelSpace (Lp ℝ 2 ρ)]
    {D : Type} [MeasurableSpace D] (μ : Measure D)
    (F G : D → Lp ℝ 2 ρ) (hF : Measurable F) (hG : Measurable G)
    (hint : Integrable (fun d => ‖F d - G d‖ ^ 2) μ)
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) (Q : Measure Ξ)
    (Z : ℕ → Ω → D) (S : ℕ → Ξ → X)
    (hZ : ∀ i, MeasurePreserving (Z i) P μ) (hZi : iIndepFun Z P)
    (hS : ∀ i, MeasurePreserving (S i) Q ρ) (hSi : iIndepFun S Q) :
    ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Q,
      Tendsto (fun n => OMA.S_mo_474407.average n fun i => ‖F (Z i ω) - G (Z i ω)‖ ^ 2) atTop
        (𝓝 (∫ d, ‖F d - G d‖ ^ 2 ∂μ)) ∧
      ∀ n, Tendsto (fun m => OMA.S_mo_474407.average n fun i =>
          OMA.S_mo_474407.average m fun j => (E (F (Z i ω), S j ξ) - E (G (Z i ω), S j ξ)) ^ 2)
        atTop (𝓝 (OMA.S_mo_474407.average n fun i => ‖F (Z i ω) - G (Z i ω)‖ ^ 2)) := by
  have hEm : Measurable (E : Lp ℝ 2 ρ × X → ℝ) := E_meas
  have hB := slln P μ Z hZ hZi (fun d => ‖F d - G d‖ ^ 2) ((hF.sub hG).norm.pow_const 2) hint
  filter_upwards [hB] with ω hω
  have hC : ∀ i, ∀ᵐ ξ ∂Q, Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m,
      (E (F (Z i ω), S j ξ) - E (G (Z i ω), S j ξ)) ^ 2) / m) atTop
      (𝓝 (‖F (Z i ω) - G (Z i ω)‖ ^ 2)) := by
    intro i
    rw [← (part2 (F (Z i ω)) (G (Z i ω))).2]
    exact slln Q ρ S hS hSi (fun x => (E (F (Z i ω), x) - E (G (Z i ω), x)) ^ 2)
      (((hEm.comp (measurable_prodMk_left (x := F (Z i ω)))).sub
        (hEm.comp (measurable_prodMk_left (x := G (Z i ω))))).pow_const 2)
      (part2 (F (Z i ω)) (G (Z i ω))).1
  filter_upwards [ae_all_iff.2 hC] with ξ hξ
  refine ⟨hω, fun n => ?_⟩
  exact (tendsto_finsetSum (Finset.range n) (fun i _ => hξ i)).div_const (n : ℝ)

end B

end
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_474407.main := by
  intro X _ ρ _ _ _ _
  refine ⟨Sol.E, Sol.E_meas, Sol.E_ae, fun f g => Sol.part2 f g, ?_⟩
  intro D _ μ _ f g hf hg hint
  obtain ⟨h1, h2⟩ := Sol.part3 μ f g hf hg hint
  refine ⟨h1, h2, ?_⟩
  intro Ω Ξ _ _ P Q _ _ Z S hZ hS
  obtain ⟨hZ1, hZ2⟩ := hZ
  obtain ⟨hS1, hS2⟩ := hS
  exact Sol.part4 μ f g hf hg hint P Q Z S hZ1 hZ2 hS1 hS2
