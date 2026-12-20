import OMAStatements.S_mo_134240
import Mathlib

/-!
Renormalized solutions with locally integrable gain and loss terms are weak solutions.

Take the renormalizers `s / (1 + c s)` with `c = 1 / (n + 1)` and let `n → ∞` in the
renormalized identity by dominated convergence.
-/

namespace Sol

open MeasureTheory Filter Topology OMA.S_mo_134240
open scoped ContDiff

/-! ## The renormalizers -/

noncomputable def bet (c s : ℝ) : ℝ := s / (1 + c * s)

lemma den_pos {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : 0 < 1 + c * s := by
  have := mul_nonneg hc.le hs
  linarith

lemma bet_hd {c s : ℝ} (h : 0 < 1 + c * s) :
    HasDerivAt (bet c) (1 / (1 + c * s) ^ 2) s := by
  have h1 := (hasDerivAt_id' s).fun_div (((hasDerivAt_id' s).const_mul c).const_add 1) h.ne'
  refine h1.congr_deriv ?_
  ring

lemma bet_deriv {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    deriv (bet c) s = 1 / (1 + c * s) ^ 2 :=
  (bet_hd (den_pos hc hs)).deriv

lemma bet_nonneg {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : 0 ≤ bet c s :=
  div_nonneg hs (den_pos hc hs).le

lemma bet_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : bet c s ≤ s := by
  have := mul_nonneg hc.le hs
  exact div_le_self hs (by linarith)

lemma dbet_nonneg {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : 0 ≤ deriv (bet c) s := by
  rw [bet_deriv hc hs]
  exact div_nonneg zero_le_one (sq_nonneg _)

lemma dbet_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : deriv (bet c) s ≤ 1 := by
  rw [bet_deriv hc hs, div_le_one₀ (pow_pos (den_pos hc hs) 2)]
  have := mul_nonneg hc.le hs
  exact one_le_pow₀ (by linarith)

lemma mbet (c : ℝ) : Measurable (bet c) := by
  show Measurable (fun s : ℝ => s / (1 + c * s))
  fun_prop

lemma bet_ren {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : IsRenormalizer (bet c) := by
  refine ⟨by simp [bet], fun s hs => (bet_hd (den_pos hc hs)).differentiableAt, ?_, ⟨1 / c, ?_⟩⟩
  · have hcont : ContinuousOn ((fun _ : ℝ => (1:ℝ)) / (fun s : ℝ => (1 + c * s) ^ 2))
        (Set.Ici 0) :=
      ContinuousOn.div continuousOn_const (by fun_prop)
        (fun s hs => (pow_pos (den_pos hc hs) 2).ne')
    refine hcont.congr (fun s hs => ?_)
    rw [bet_deriv hc hs]
    rfl
  · intro s hs
    rw [bet_deriv hc hs, abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg _)),
      div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (pow_pos (den_pos hc hs) 2) hc]
    have h1 := mul_nonneg hc.le hs
    nlinarith [mul_nonneg h1 (den_pos hc hs).le]

lemma bet_lim {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => bet (c n) s) atTop (𝓝 s) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).div
    ((hc.mul_const s).const_add 1) (by simp)
  simp only [zero_mul, add_zero, div_one] at h
  exact h

lemma dbet_lim {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (hpos : ∀ n, 0 < c n) {s : ℝ}
    (hs : 0 ≤ s) : Tendsto (fun n => deriv (bet (c n)) s) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).div
    (((hc.mul_const s).const_add 1).pow 2) (by simp)
  simp only [zero_mul, add_zero, one_pow, div_one] at h
  exact h.congr (fun n => (bet_deriv (hpos n) hs).symm)

/-! ## The sequence `c n = 1 / (n + 1)` -/

noncomputable def cs (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma cs_pos (n : ℕ) : 0 < cs n := by
  unfold cs
  positivity

lemma cs_le (n : ℕ) : cs n ≤ 1 := by
  unfold cs
  rw [div_le_one₀ (by positivity)]
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

lemma cs_lim : Tendsto cs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## Integrability against test functions -/

lemma int_half {N : ℕ} {g φ ψ : Phase N → ℝ}
    (hg : LocallyIntegrableOn g (Set.Ici (0:ℝ) ×ˢ Set.univ)) (hφ : Continuous φ)
    (hψ : HasCompactSupport ψ) (h0 : ∀ z, z ∉ tsupport ψ → φ z = 0) :
    IntegrableOn (fun z => g z * φ z) (Set.Ioi (0:ℝ) ×ˢ Set.univ) := by
  have hK : IsCompact (tsupport ψ ∩ (Set.Ici (0:ℝ) ×ˢ Set.univ)) :=
    IsCompact.inter_right hψ (isClosed_Ici.prod isClosed_univ)
  have hgK := hg.integrableOn_compact_subset Set.inter_subset_right hK
  refine (hgK.mul_continuousOn hφ.continuousOn hK).of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod MeasurableSet.univ) (fun z hz => ?_)
  have hz' : z ∉ tsupport ψ := fun h => hz.2 ⟨h, Set.mem_Ici.2 (Set.mem_Ioi.1 hz.1.1).le, trivial⟩
  show g z * φ z = 0
  rw [h0 z hz', mul_zero]

lemma int_init {N : ℕ} {f₀ : Vec N × Vec N → ℝ} {ψ : Phase N → ℝ}
    (hf₀ : LocallyIntegrable f₀) (hψ : IsTest ψ) :
    Integrable (fun y => f₀ y * ψ (0, y)) := by
  have hK : IsCompact (Prod.snd '' tsupport ψ) := IsCompact.image hψ.2 continuous_snd
  have hφ : Continuous (fun y : Vec N × Vec N => ψ (0, y)) :=
    hψ.1.continuous.comp (continuous_const.prodMk continuous_id)
  refine integrableOn_univ.mp
    (((hf₀.integrableOn_isCompact hK).mul_continuousOn hφ.continuousOn hK).of_forall_sdiff_eq_zero
      MeasurableSet.univ (fun y hy => ?_))
  have hy' : ((0:ℝ), y) ∉ tsupport ψ := fun h => hy.2 ⟨((0:ℝ), y), h, rfl⟩
  show f₀ y * ψ (0, y) = 0
  rw [image_eq_zero_of_notMem_tsupport hy', mul_zero]

/-! ## Passing to the limit -/

theorem weak_of_ren (N : ℕ) (B : Vec N → Vec N → ℝ) (f : Phase N → ℝ)
    (f₀ : Vec N × Vec N → ℝ)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z) (hf₀ : Measurable f₀) (hf₀0 : ∀ y, 0 ≤ f₀ y)
    (hfl : LocallyIntegrableOn f (Set.Ici (0:ℝ) ×ˢ Set.univ)) (hf₀l : LocallyIntegrable f₀)
    (hgain : LocallyIntegrableOn (gain B f) (Set.Ici (0:ℝ) ×ˢ Set.univ))
    (hloss : LocallyIntegrableOn (loss B f) (Set.Ici (0:ℝ) ×ˢ Set.univ))
    (hren : IsRenormalizedSolution B f f₀) : IsWeakSolution B f f₀ := by
  intro ψ hψ
  have hT : Continuous (transport ψ) := by
    show Continuous (fun z : Phase N => fderiv ℝ ψ z ((1:ℝ), z.2.2, (0 : Vec N)))
    exact (hψ.1.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  have hT0 : ∀ z, z ∉ tsupport ψ → transport ψ z = 0 := by
    intro z hz
    show fderiv ℝ ψ z _ = 0
    rw [fderiv_of_notMem_tsupport ℝ hz]
    simp
  have hψc : Continuous ψ := hψ.1.continuous
  have hψ0 : ∀ z, z ∉ tsupport ψ → ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hQ : LocallyIntegrableOn (Q B f) (Set.Ici (0:ℝ) ×ˢ Set.univ) := hgain.sub hloss
  have hI1 := int_half hfl hT hψ.2 hT0
  have hI2 := int_half hQ hψc hψ.2 hψ0
  have hI0 := int_init hf₀l hψ
  have hQm : AEStronglyMeasurable (Q B f) (volume.restrict (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :=
    hQ.aestronglyMeasurable.mono_set (Set.prod_mono Set.Ioi_subset_Ici_self subset_rfl)
  have hlim1 : Tendsto (fun n : ℕ => ∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ,
      bet (cs n) (f z) * transport ψ z + deriv (bet (cs n)) (f z) * Q B f z * ψ z) atTop
      (𝓝 (∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ, f z * transport ψ z + Q B f z * ψ z)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z => ‖f z * transport ψ z‖ + ‖Q B f z * ψ z‖) (fun n => ?_) (hI1.norm.add hI2.norm)
      (fun n => Eventually.of_forall (fun z => ?_)) (Eventually.of_forall (fun z => ?_))
    · exact (((mbet (cs n)).comp hf).aestronglyMeasurable.fun_mul
        hT.aestronglyMeasurable).fun_add
        ((((measurable_deriv _).comp hf).aestronglyMeasurable.fun_mul hQm).fun_mul
          hψc.aestronglyMeasurable)
    · have e1 : ‖bet (cs n) (f z) * transport ψ z‖ ≤ ‖f z * transport ψ z‖ := by
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (bet_nonneg (cs_pos n) (hf0 z)),
          abs_of_nonneg (hf0 z)]
        exact bet_le (cs_pos n) (hf0 z)
      have e2 : ‖deriv (bet (cs n)) (f z) * Q B f z * ψ z‖ ≤ ‖Q B f z * ψ z‖ := by
        rw [mul_assoc, norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (dbet_nonneg (cs_pos n) (hf0 z))]
        exact dbet_le (cs_pos n) (hf0 z)
      exact (norm_add_le _ _).trans (add_le_add e1 e2)
    · have l1 := bet_lim cs_lim (f z)
      have l2 := dbet_lim cs_lim cs_pos (hf0 z)
      have h := (l1.mul_const (transport ψ z)).add ((l2.mul_const (Q B f z)).mul_const (ψ z))
      rw [one_mul] at h
      exact h
  have hlim2 : Tendsto (fun n : ℕ => ∫ y, bet (cs n) (f₀ y) * ψ (0, y)) atTop
      (𝓝 (∫ y, f₀ y * ψ (0, y))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y => ‖f₀ y * ψ (0, y)‖) (fun n => ?_) hI0.norm
      (fun n => Eventually.of_forall (fun y => ?_)) (Eventually.of_forall (fun y => ?_))
    · exact ((mbet (cs n)).comp hf₀).aestronglyMeasurable.fun_mul
        (hψc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (bet_nonneg (cs_pos n) (hf₀0 y)),
        abs_of_nonneg (hf₀0 y)]
      exact bet_le (cs_pos n) (hf₀0 y)
    · exact (bet_lim cs_lim (f₀ y)).mul_const (ψ (0, y))
  have h3 := hlim1.add hlim2
  have h4 : Tendsto (fun _ : ℕ => (0:ℝ)) atTop
      (𝓝 ((∫ z in Set.Ioi (0:ℝ) ×ˢ Set.univ, f z * transport ψ z + Q B f z * ψ z)
        + ∫ y, f₀ y * ψ (0, y))) :=
    h3.congr (fun n => hren (bet (cs n)) (bet_ren (cs_pos n) (cs_le n)) ψ hψ)
  exact tendsto_nhds_unique h4 tendsto_const_nhds

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_134240.main := by
  intro N B f f₀ _hB hf hf0 hf₀ hf₀0 hfl hf₀l _hae hgain hloss hren
  exact Sol.weak_of_ren N B f f₀ hf hf0 hf₀ hf₀0 hfl hf₀l hgain hloss hren
