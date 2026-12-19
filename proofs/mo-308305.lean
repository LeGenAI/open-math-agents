import OMAStatements.S_mo_308305

namespace Sol

open MeasureTheory Set Filter Topology OMA.S_mo_308305


theorem ac_congr {F G : ℝ → ℝ} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (h : ∀ x ∈ uIcc a b, F x = G x) : AbsolutelyContinuousOnInterval G a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hF ε hε
  refine ⟨δ, hδ, fun E hEm hEs => ?_⟩
  calc ∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2)
      = ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [h _ (hEm.1 i hi).1, h _ (hEm.1 i hi).2]
    _ < ε := hE E hEm hEs

theorem ac_inv {F : ℝ → ℝ} {a b c : ℝ} (hF : AbsolutelyContinuousOnInterval F a b) (hc : 0 < c)
    (hcF : ∀ x ∈ uIcc a b, c ≤ F x) :
    AbsolutelyContinuousOnInterval (fun x => (F x)⁻¹) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hF (ε * (c * c)) (by positivity)
  refine ⟨δ, hδ, fun E hEm hEs => ?_⟩
  have key : ∀ i ∈ Finset.range E.1, dist (F (E.2 i).1)⁻¹ (F (E.2 i).2)⁻¹ ≤
      dist (F (E.2 i).1) (F (E.2 i).2) / (c * c) := by
    intro i hi
    have h1 := hcF _ (hEm.1 i hi).1
    have h2 := hcF _ (hEm.1 i hi).2
    have hu : 0 < F (E.2 i).1 := hc.trans_le h1
    have hv : 0 < F (E.2 i).2 := hc.trans_le h2
    rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hu.ne' hv.ne', abs_div,
      abs_of_pos (mul_pos hu hv), abs_sub_comm]
    gcongr
  calc ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1)⁻¹ (F (E.2 i).2)⁻¹
      ≤ ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) / (c * c) :=
        Finset.sum_le_sum key
    _ = (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) / (c * c) := by
        rw [Finset.sum_div]
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        exact hE E hEm hEs

/-- FTC for an absolutely continuous function with a.e. derivative `φ` on `(0,1)`. -/
theorem ac_ftc {F φ : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F 0 1)
    (hφ : ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → HasDerivAt F (φ t) t) :
    ∀ x ∈ Icc (0:ℝ) 1, F x = F 0 + ∫ t in (0:ℝ)..x, φ t := by
  intro x hx
  have hx' : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact hx
  have hsub : uIcc (0:ℝ) x ⊆ uIcc 0 1 := uIcc_subset_uIcc left_mem_uIcc hx'
  have h1 := (hF.mono hsub).integral_deriv_eq_sub
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  have h2 : ∫ t in (0:ℝ)..x, deriv F t = ∫ t in (0:ℝ)..x, φ t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hφ, hne] with t ht ht1 htx
    rw [uIoc_of_le hx.1] at htx
    exact (ht ⟨htx.1, lt_of_le_of_ne (htx.2.trans hx.2) ht1⟩).deriv
  linarith

theorem ii_of {f : ℝ → ℝ} (h : IntegrableOn f (Icc (0:ℝ) 1)) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : IntervalIntegrable f volume 0 x := by
  apply MeasureTheory.IntegrableOn.intervalIntegrable
  rw [uIcc_of_le hx.1]
  exact h.mono_set (Icc_subset_Icc le_rfl hx.2)

theorem prim_ac {f' : ℝ → ℝ} (c : ℝ) (h : IntegrableOn f' (Icc (0:ℝ) 1)) :
    AbsolutelyContinuousOnInterval (fun x => c + ∫ t in (0:ℝ)..x, f' t) 0 1 := by
  have hii : IntervalIntegrable f' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h
  have h1 := hii.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  exact h0.fun_add h1

theorem prim_deriv {f' : ℝ → ℝ} (c : ℝ) (h : IntegrableOn f' (Icc (0:ℝ) 1)) :
    ∀ᵐ t, t ∈ Icc (0:ℝ) 1 → HasDerivAt (fun x => c + ∫ s in (0:ℝ)..x, f' s) (f' t) t := by
  have hii : IntervalIntegrable f' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h
  filter_upwards [hii.ae_hasDerivAt_integral] with t ht htI
  have htI' : t ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact htI
  exact (hasDerivAt_const_add_iff c).2 (ht htI' 0 left_mem_uIcc)

theorem prim_ac' {f f' : ℝ → ℝ} (hi : IntegrableOn f' (Icc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  refine ac_congr (prim_ac (f 0) hi) ?_
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact (hf x hx).symm

theorem prim_deriv' {f f' : ℝ → ℝ} (hi : IntegrableOn f' (Icc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) :
    ∀ᵐ t, t ∈ Ioo (0:ℝ) 1 → HasDerivAt f (f' t) t := by
  filter_upwards [prim_deriv (f 0) hi] with t ht htI
  apply (ht (Ioo_subset_Icc_self htI)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with y hy
  exact hf y (Ioo_subset_Icc_self hy)

theorem prim_cont {f f' : ℝ → ℝ} (hi : IntegrableOn f' (Icc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) :
    ContinuousOn f (Icc (0:ℝ) 1) := by
  have := (prim_ac' hi hf).continuousOn
  rwa [uIcc_of_le zero_le_one] at this

theorem prim_mul {f g f' g' : ℝ → ℝ} (hf' : IntegrableOn f' (Icc (0:ℝ) 1))
    (hg' : IntegrableOn g' (Icc (0:ℝ) 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = g 0 + ∫ t in (0:ℝ)..x, g' t) :
    ∀ x ∈ Icc (0:ℝ) 1, f x * g x = f 0 * g 0 + ∫ t in (0:ℝ)..x, (g t * f' t + f t * g' t) := by
  have hac : AbsolutelyContinuousOnInterval (fun x => f x * g x) 0 1 :=
    (prim_ac' hf' hf).fun_mul (prim_ac' hg' hg)
  refine ac_ftc hac ?_
  filter_upwards [prim_deriv' hf' hf, prim_deriv' hg' hg] with t h1 h2 ht
  have h3 := (h1 ht).mul (h2 ht)
  rw [show g t * f' t + f t * g' t = f' t * g t + f t * g' t by ring]
  exact h3

theorem pos_lower_bound {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (0:ℝ) 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < G x) : ∃ c > 0, ∀ x ∈ Icc (0:ℝ) 1, c ≤ G x := by
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hG
  exact ⟨G x0, hpos x0 hx0, fun x hx => isMinOn_iff.1 hmin x hx⟩

theorem prim_inv {g g' : ℝ → ℝ} (hg' : IntegrableOn g' (Icc (0:ℝ) 1))
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = g 0 + ∫ t in (0:ℝ)..x, g' t)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x) :
    ∀ x ∈ Icc (0:ℝ) 1,
      (g x)⁻¹ = (g 0)⁻¹ + ∫ t in (0:ℝ)..x, (g t)⁻¹ * (g t)⁻¹ * (-1 * g' t) := by
  have hac := prim_ac' hg' hg
  obtain ⟨c, hc, hcg⟩ := pos_lower_bound (prim_cont hg' hg) hpos
  have hac' : AbsolutelyContinuousOnInterval (fun x => (g x)⁻¹) 0 1 :=
    ac_inv hac hc (by rw [uIcc_of_le zero_le_one]; exact hcg)
  refine ac_ftc hac' ?_
  filter_upwards [prim_deriv' hg' hg] with t h1 ht
  have hne : g t ≠ 0 := (hpos t (Ioo_subset_Icc_self ht)).ne'
  have h3 := (h1 ht).inv hne
  rw [show (g t)⁻¹ * (g t)⁻¹ * (-1 * g' t) = -(g' t) / g t ^ 2 by ring]
  exact h3


theorem cont_memLp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    MemLp f 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

theorem cont_mul_memLp {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc (0:ℝ) 1))
    (hb : MemLp b 2 (volume.restrict (Icc (0:ℝ) 1))) :
    MemLp (fun x => a x * b x) 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  refine hb.of_le_mul (c := C)
    ((ha.aestronglyMeasurable measurableSet_Icc).mul hb.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
  show ‖a x * b x‖ ≤ C * ‖b x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)


theorem sob_zero {f : ℝ → ℝ} :
    IsSobolev 0 f ↔ MemLp f 2 (volume.restrict (Icc (0:ℝ) 1)) := Iff.rfl

theorem sob_succ {k : ℕ} {f : ℝ → ℝ} :
    IsSobolev (k + 1) f ↔ ∃ f' : ℝ → ℝ, IsSobolev k f' ∧
      ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t := Iff.rfl

theorem sob_memLp (k : ℕ) :
    ∀ f : ℝ → ℝ, IsSobolev k f → MemLp f 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  induction k with
  | zero => intro f h; exact sob_zero.1 h
  | succ k ih =>
    intro f h
    obtain ⟨f', hf', hf⟩ := sob_succ.1 h
    exact cont_memLp (prim_cont ((ih f' hf').integrable one_le_two) hf)

theorem sob_integrableOn {k : ℕ} {f : ℝ → ℝ} (h : IsSobolev k f) :
    IntegrableOn f (Icc (0:ℝ) 1) :=
  (sob_memLp k f h).integrable one_le_two

theorem sob_down (k : ℕ) : ∀ f : ℝ → ℝ, IsSobolev (k + 1) f → IsSobolev k f := by
  induction k with
  | zero => intro f h; exact sob_zero.2 (sob_memLp 1 f h)
  | succ k ih =>
    intro f h
    obtain ⟨f', hf', hf⟩ := sob_succ.1 h
    exact sob_succ.2 ⟨f', ih f' hf', hf⟩

theorem sob_add (k : ℕ) : ∀ f g : ℝ → ℝ, IsSobolev k f → IsSobolev k g →
    IsSobolev k (fun x => f x + g x) := by
  induction k with
  | zero => intro f g hf hg; exact sob_zero.2 ((sob_zero.1 hf).add (sob_zero.1 hg))
  | succ k ih =>
    intro f g hf hg
    obtain ⟨f', hf', hfe⟩ := sob_succ.1 hf
    obtain ⟨g', hg', hge⟩ := sob_succ.1 hg
    refine sob_succ.2 ⟨fun x => f' x + g' x, ih f' g' hf' hg', fun x hx => ?_⟩
    show f x + g x = (f 0 + g 0) + ∫ t in (0:ℝ)..x, (f' t + g' t)
    rw [intervalIntegral.integral_add (ii_of (sob_integrableOn hf') hx)
      (ii_of (sob_integrableOn hg') hx), hfe x hx, hge x hx]
    ring

theorem sob_const_mul (c : ℝ) (k : ℕ) : ∀ f : ℝ → ℝ, IsSobolev k f →
    IsSobolev k (fun x => c * f x) := by
  induction k with
  | zero => intro f hf; exact sob_zero.2 ((sob_zero.1 hf).const_mul c)
  | succ k ih =>
    intro f hf
    obtain ⟨f', hf', hfe⟩ := sob_succ.1 hf
    refine sob_succ.2 ⟨fun x => c * f' x, ih f' hf', fun x hx => ?_⟩
    show c * f x = c * f 0 + ∫ t in (0:ℝ)..x, c * f' t
    rw [intervalIntegral.integral_const_mul, hfe x hx]
    ring

theorem alg_of_mixed (k : ℕ)
    (hM : ∀ a b : ℝ → ℝ, IsSobolev (k + 1) a → IsSobolev k b → IsSobolev k (fun x => a x * b x)) :
    ∀ a b : ℝ → ℝ, IsSobolev (k + 1) a → IsSobolev (k + 1) b →
      IsSobolev (k + 1) (fun x => a x * b x) := by
  intro a b ha hb
  obtain ⟨a', ha', hae⟩ := sob_succ.1 ha
  obtain ⟨b', hb', hbe⟩ := sob_succ.1 hb
  refine sob_succ.2 ⟨fun t => b t * a' t + a t * b' t,
    sob_add k _ _ (hM b a' hb ha') (hM a b' ha hb'), ?_⟩
  exact prim_mul (sob_integrableOn ha') (sob_integrableOn hb') hae hbe

theorem sob_mixed (k : ℕ) : ∀ a b : ℝ → ℝ, IsSobolev (k + 1) a → IsSobolev k b →
    IsSobolev k (fun x => a x * b x) := by
  induction k with
  | zero =>
    intro a b ha hb
    obtain ⟨a', ha', hae⟩ := sob_succ.1 ha
    exact sob_zero.2 (cont_mul_memLp (prim_cont (sob_integrableOn ha') hae) (sob_zero.1 hb))
  | succ k ih =>
    intro a b ha hb
    exact alg_of_mixed k ih a b (sob_down (k + 1) a ha) hb

theorem sob_alg (k : ℕ) : ∀ a b : ℝ → ℝ, IsSobolev (k + 1) a → IsSobolev (k + 1) b →
    IsSobolev (k + 1) (fun x => a x * b x) :=
  alg_of_mixed k (sob_mixed k)

theorem sob_inv (k : ℕ) : ∀ g : ℝ → ℝ, IsSobolev (k + 1) g → (∀ x ∈ Icc (0:ℝ) 1, 0 < g x) →
    IsSobolev (k + 1) (fun x => (g x)⁻¹) := by
  induction k with
  | zero =>
    intro g hg hpos
    obtain ⟨g', hg', hge⟩ := sob_succ.1 hg
    have hi := sob_integrableOn hg'
    refine sob_succ.2 ⟨fun t => (g t)⁻¹ * (g t)⁻¹ * (-1 * g' t), ?_, prim_inv hi hge hpos⟩
    have hc : ContinuousOn (fun t => (g t)⁻¹ * (g t)⁻¹) (Icc (0:ℝ) 1) := by
      have h1 := (prim_cont hi hge).inv₀ (fun x hx => (hpos x hx).ne')
      exact h1.mul h1
    exact sob_zero.2 (cont_mul_memLp hc (sob_zero.1 (sob_const_mul (-1) 0 g' hg')))
  | succ k ih =>
    intro g hg hpos
    obtain ⟨g', hg', hge⟩ := sob_succ.1 hg
    have hi := sob_integrableOn hg'
    refine sob_succ.2 ⟨fun t => (g t)⁻¹ * (g t)⁻¹ * (-1 * g' t), ?_, prim_inv hi hge hpos⟩
    have hu : IsSobolev (k + 1) (fun x => (g x)⁻¹) := ih g (sob_down (k + 1) g hg) hpos
    have huu := sob_alg k _ _ hu hu
    exact sob_alg k _ _ huu (sob_const_mul (-1) (k + 1) g' hg')

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_308305.main := by
  intro k g hg hpos
  exact Sol.sob_inv k g hg hpos
