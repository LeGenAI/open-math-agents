import OMAStatements.S_mo_279723

namespace Sol

open scoped ContDiff
open Filter Topology Set Asymptotics

theorem eq_of_lt_zero {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ t < 0, φ t = ψ t) : ∀ t ≤ 0, φ t = ψ t := by
  intro t ht
  have hc : IsClosed {s : ℝ | φ s = ψ s} := isClosed_eq hφ hψ
  have hsub : Iio (0:ℝ) ⊆ {s : ℝ | φ s = ψ s} := fun s hs => h s hs
  have h2 := hc.closure_subset_iff.mpr hsub
  rw [closure_Iio] at h2
  exact h2 ht

theorem deriv_flat {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (h0 : ∀ t ≤ 0, r t = 0) :
    ∀ t ≤ 0, deriv r t = 0 := by
  have hcont : Continuous (deriv r) := (contDiff_infty_iff_deriv.1 hr).2.continuous
  refine eq_of_lt_zero hcont continuous_const ?_
  intro t ht
  have hev : r =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact h0 s (le_of_lt hs)
  rw [hev.deriv_eq]
  simp

/-- the function `x ↦ r (x.1 * x.2) • P x` on the half plane `0 < x.1`, extended by zero -/
noncomputable def glue {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ → ℝ) (P : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  if 0 < x.1 then r (x.1 * x.2) • P x else 0

noncomputable def lin (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

noncomputable def P2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ℝ × ℝ → F) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] F :=
  (lin x).smulRight (P x)

theorem contDiff_lin : ContDiff ℝ ∞ lin := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
      x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  exact h

theorem contDiff_P2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ℝ × ℝ → F} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (P2 P) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (lin x).smulRight (P x)) :=
    contDiff_lin.smulRight hP
  exact h

theorem hasFDerivAt_mul (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ => y.1 * y.2) (lin x) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  exact h1.mul h2

theorem hasFDerivAt_glue {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ → ℝ} {P : ℝ × ℝ → F} (hr : ContDiff ℝ ∞ r) (h0 : ∀ t ≤ 0, r t = 0)
    (hP : ContDiff ℝ ∞ P) (x : ℝ × ℝ) :
    HasFDerivAt (glue r P) (glue r (fderiv ℝ P) x + glue (deriv r) (P2 P) x) x := by
  have hrd : Differentiable ℝ r := (contDiff_infty_iff_deriv.1 hr).1
  have hPd : Differentiable ℝ P := (contDiff_infty_iff_fderiv.1 hP).1
  rcases lt_trichotomy x.1 0 with hx | hx | hx
  · -- negative half plane: the function vanishes nearby
    have hev : glue r P =ᶠ[𝓝 x] fun _ => (0 : F) := by
      have hopen : {y : ℝ × ℝ | y.1 < 0} ∈ 𝓝 x :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hx
      filter_upwards [hopen] with y hy
      have hy' : ¬ (0 < y.1) := not_lt.mpr (le_of_lt hy)
      simp [glue, hy']
    have hval : glue r (fderiv ℝ P) x + glue (deriv r) (P2 P) x = 0 := by
      have hx' : ¬ (0 < x.1) := not_lt.mpr (le_of_lt hx)
      simp [glue, hx']
    rw [hval]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : F) x).congr_of_eventuallyEq hev
  · -- the axis x.1 = 0
    have hval : glue r (fderiv ℝ P) x + glue (deriv r) (P2 P) x = 0 := by
      simp [glue, hx]
    rw [hval]
    have hgx : glue r P x = 0 := by simp [glue, hx]
    have hr0 : HasDerivAt r 0 0 := by
      have h := (hrd 0).hasDerivAt
      rwa [deriv_flat hr h0 0 le_rfl] at h
    have hro := hr0.isLittleO
    obtain ⟨M, hM, hPev⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x, ‖P y‖ ≤ M := by
      refine ⟨‖P x‖ + 1, by positivity, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 ‖P x‖, z ≤ ‖P x‖ + 1 := eventually_le_nhds (by linarith)
      exact (hP.continuous.norm.tendsto x).eventually h1
    obtain ⟨B, hB, hBev⟩ : ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, |y.2| ≤ B := by
      refine ⟨|x.2| + 1, by positivity, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 |x.2|, z ≤ |x.2| + 1 := eventually_le_nhds (by linarith)
      exact ((continuous_snd.abs).tendsto x).eventually h1
    have hm : Tendsto (fun y : ℝ × ℝ => y.1 * y.2) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ × ℝ => y.1 * y.2) := continuous_fst.mul continuous_snd
      have h := hc.tendsto x
      rw [hx, zero_mul] at h
      exact h
    refine HasFDerivAt.of_isLittleO ?_
    rw [isLittleO_iff]
    intro c hc
    have hcMB : 0 < c / (M * B) := div_pos hc (mul_pos hM hB)
    have hrev : ∀ᶠ y in 𝓝 x, |r (y.1 * y.2)| ≤ c / (M * B) * |y.1 * y.2| := by
      filter_upwards [hm.eventually (hro.def hcMB)] with y hy
      simpa [h0 0 le_rfl] using hy
    filter_upwards [hPev, hBev, hrev] with y hPy hBy hry
    simp only [hgx, ContinuousLinearMap.zero_apply, sub_zero]
    have hg : ‖glue r P y‖ ≤ |r (y.1 * y.2)| * ‖P y‖ := by
      unfold glue
      split_ifs
      · rw [norm_smul, Real.norm_eq_abs]
      · rw [norm_zero]; positivity
    have h1 : |y.1| ≤ ‖y - x‖ := by
      have h := norm_fst_le (y - x)
      rw [Prod.fst_sub, hx, sub_zero, Real.norm_eq_abs] at h
      exact h
    have habs : |y.1 * y.2| ≤ ‖y - x‖ * B := by
      rw [abs_mul]
      exact mul_le_mul h1 hBy (abs_nonneg _) (norm_nonneg _)
    calc ‖glue r P y‖ ≤ |r (y.1 * y.2)| * ‖P y‖ := hg
      _ ≤ (c / (M * B) * |y.1 * y.2|) * M :=
          mul_le_mul hry hPy (norm_nonneg _) (mul_nonneg hcMB.le (abs_nonneg _))
      _ ≤ (c / (M * B) * (‖y - x‖ * B)) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hcMB.le) hM.le
      _ = c * ‖y - x‖ * (M * B) / (M * B) := by ring
      _ = c * ‖y - x‖ := mul_div_cancel_right₀ _ (mul_pos hM hB).ne'
  · -- positive half plane: the function is `r (x.1 * x.2) • P x` nearby
    have hev : glue r P =ᶠ[𝓝 x] fun y => r (y.1 * y.2) • P y := by
      have hopen : {y : ℝ × ℝ | 0 < y.1} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hx
      filter_upwards [hopen] with y hy
      simp [glue, hy]
    have hc : HasFDerivAt (fun y : ℝ × ℝ => r (y.1 * y.2)) (deriv r (x.1 * x.2) • lin x) x :=
      (hrd (x.1 * x.2)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_mul x)
    have hf : HasFDerivAt P (fderiv ℝ P x) x := (hPd x).hasFDerivAt
    have hs : HasFDerivAt (fun y => r (y.1 * y.2) • P y)
        (r (x.1 * x.2) • fderiv ℝ P x + (deriv r (x.1 * x.2) • lin x).smulRight (P x)) x :=
      hc.smul hf
    have hval : glue r (fderiv ℝ P) x + glue (deriv r) (P2 P) x
        = r (x.1 * x.2) • fderiv ℝ P x + (deriv r (x.1 * x.2) • lin x).smulRight (P x) := by
      simp only [glue, if_pos hx, P2]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp [smul_smul]
    rw [hval]
    exact hs.congr_of_eventuallyEq hev

theorem glue_contDiff_nat (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ → ℝ) (P : ℝ × ℝ → F), ContDiff ℝ ∞ r → (∀ t ≤ 0, r t = 0) → ContDiff ℝ ∞ P →
    ContDiff ℝ n (glue r P) := by
  induction n with
  | zero =>
    intro F _ _ r P hr h0 hP
    have hd : Differentiable ℝ (glue r P) := fun x =>
      (hasFDerivAt_glue hr h0 hP x).differentiableAt
    exact contDiff_zero.2 hd.continuous
  | succ k ih =>
    intro F _ _ r P hr h0 hP
    have hd : Differentiable ℝ (glue r P) := fun x =>
      (hasFDerivAt_glue hr h0 hP x).differentiableAt
    have hfd : fderiv ℝ (glue r P) =
        fun x => glue r (fderiv ℝ P) x + glue (deriv r) (P2 P) x :=
      funext fun x => (hasFDerivAt_glue hr h0 hP x).fderiv
    have hP' : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.1 hP).2
    have hr' : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.1 hr).2
    have h0' : ∀ t ≤ 0, deriv r t = 0 := deriv_flat hr h0
    have hP2 : ContDiff ℝ ∞ (P2 P) := contDiff_P2 hP
    have h1 := ih (ℝ × ℝ →L[ℝ] F) r (fderiv ℝ P) hr h0 hP'
    have h2 := ih (ℝ × ℝ →L[ℝ] F) (deriv r) (P2 P) hr' h0' hP2
    rw [Nat.cast_add_one, contDiff_succ_iff_fderiv]
    refine ⟨hd, by simp, ?_⟩
    rw [hfd]
    exact h1.add h2

theorem glue_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ → ℝ}
    {P : ℝ × ℝ → F} (hr : ContDiff ℝ ∞ r) (h0 : ∀ t ≤ 0, r t = 0) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (glue r P) :=
  contDiff_infty.2 fun n => glue_contDiff_nat n F r P hr h0 hP

open OMA.S_mo_279723 in
theorem joinSheets_smooth (p : (ℝ → ℝ) × (ℝ → ℝ)) (h1 : ContDiff ℝ ∞ p.1)
    (h2 : ContDiff ℝ ∞ p.2) (h12 : ∀ s ≤ 0, p.1 s = p.2 s) :
    ContDiff ℝ ∞ (joinSheets p) := by
  have hj : joinSheets p = fun x => p.2 (x.1 * x.2) +
      glue (fun t => p.1 t - p.2 t) (fun _ => (1:ℝ)) x := by
    funext x
    unfold joinSheets glue
    split_ifs <;> simp
  rw [hj]
  have hr : ContDiff ℝ ∞ (fun t => p.1 t - p.2 t) := h1.sub h2
  have h0 : ∀ t ≤ 0, (fun t => p.1 t - p.2 t) t = 0 := fun t ht => by simp [h12 t ht]
  exact (h2.comp (contDiff_fst.mul contDiff_snd)).add (glue_smooth hr h0 contDiff_const)

open OMA.S_mo_279723 in
theorem part1 (f : ℝ × ℝ → ℝ) (hf : invariant f) :
    compatible (branches f) ∧ joinSheets (branches f) = f := by
  obtain ⟨hs, hsc, hsw⟩ := hf
  have hc1 : ContDiff ℝ ∞ (fun s : ℝ => f (1, s)) :=
    hs.comp (contDiff_const.prodMk contDiff_id)
  have hc2 : ContDiff ℝ ∞ (fun s : ℝ => f (-1, -s)) :=
    hs.comp (contDiff_const.prodMk contDiff_neg)
  have key : ∀ u v : ℝ, u < 0 → f (u, v) = f (-1, -(u * v)) := by
    intro u v hu
    have hu' : u ≠ 0 := ne_of_lt hu
    have h := hsc (-u) (neg_pos.mpr hu) (-1) (-(u * v))
    have e1 : (-u) * (-1) = u := by ring
    have e2 : -(u * v) / (-u) = v := by
      rw [neg_div_neg_eq]
      exact mul_div_cancel_left₀ v hu'
    rw [e1, e2] at h
    exact h
  have keypos : ∀ u v : ℝ, 0 < u → f (u, v) = f (1, u * v) := by
    intro u v hu
    have h := hsc u hu 1 (u * v)
    have e1 : u * 1 = u := mul_one u
    have e2 : u * v / u = v := mul_div_cancel_left₀ v hu.ne'
    rw [e1, e2] at h
    exact h
  have compat : ∀ s ≤ 0, f (1, s) = f (-1, -s) := by
    refine eq_of_lt_zero hc1.continuous hc2.continuous ?_
    intro s hs
    show f (1, s) = f (-1, -s)
    rw [hsw s 1, key s 1 hs, mul_one]
  refine ⟨⟨hc1, hc2, compat⟩, ?_⟩
  funext x
  obtain ⟨u, v⟩ := x
  simp only [joinSheets, branches]
  rcases lt_trichotomy u 0 with hu | hu | hu
  · rw [if_neg (not_lt.mpr hu.le), key u v hu]
  · subst hu
    rw [if_neg (lt_irrefl 0)]
    have hcu : Continuous (fun u : ℝ => f (u, v)) :=
      hs.continuous.comp (continuous_id.prodMk continuous_const)
    have hcw : Continuous (fun u : ℝ => f (-1, -(u * v))) :=
      hc2.continuous.comp (continuous_id.mul continuous_const)
    have h := eq_of_lt_zero hcu hcw (fun u hu => key u v hu) 0 le_rfl
    exact h.symm
  · rw [if_pos hu, keypos u v hu]

open OMA.S_mo_279723 in
theorem part2 (p : (ℝ → ℝ) × (ℝ → ℝ)) (hp : compatible p) :
    invariant (joinSheets p) ∧ branches (joinSheets p) = p := by
  obtain ⟨h1, h2, h12⟩ := hp
  refine ⟨⟨joinSheets_smooth p h1 h2 h12, ?_, ?_⟩, ?_⟩
  · intro a ha u v
    simp only [joinSheets]
    have e : a * u * (v / a) = u * v := by
      rw [show a * u * (v / a) = u * v * (a * a⁻¹) by ring, mul_inv_cancel₀ ha.ne', mul_one]
    rw [e]
    by_cases hu : 0 < u
    · rw [if_pos (mul_pos ha hu), if_pos hu]
    · have hau : ¬ (0 < a * u) := fun h => hu ((mul_pos_iff_of_pos_left ha).1 h)
      rw [if_neg hau, if_neg hu]
  · intro u v
    simp only [joinSheets]
    rw [mul_comm v u]
    by_cases hu : 0 < u
    · by_cases hv : 0 < v
      · rw [if_pos hv, if_pos hu]
      · have hle : u * v ≤ 0 := by
          have hv' : v ≤ 0 := not_lt.mp hv
          nlinarith
        rw [if_neg hv, if_pos hu]
        exact (h12 _ hle).symm
    · by_cases hv : 0 < v
      · have hle : u * v ≤ 0 := by
          have hu' : u ≤ 0 := not_lt.mp hu
          nlinarith
        rw [if_pos hv, if_neg hu]
        exact h12 _ hle
      · rw [if_neg hv, if_neg hu]
  · apply Prod.ext
    · funext s
      simp [branches, joinSheets]
    · funext s
      have hneg : ¬ ((0:ℝ) < -1) := by norm_num
      simp [branches, joinSheets, hneg]

open OMA.S_mo_279723 in
theorem part3 (f : ℝ × ℝ → ℝ) (hf : invariant f) :
    ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      ∀ x : V, f x ^ 2 - a (x.1 * x.2) * f x + b (x.1 * x.2) = 0 := by
  obtain ⟨⟨h1, h2, _⟩, hj⟩ := part1 f hf
  refine ⟨fun t => (branches f).1 t + (branches f).2 t,
    fun t => (branches f).1 t * (branches f).2 t, h1.add h2, h1.mul h2, ?_⟩
  intro x
  have hx : f x = joinSheets (branches f) x := by rw [hj]
  rw [hx]
  simp only [joinSheets]
  split_ifs <;> ring

theorem part4 : ¬ ∃ (n : ℕ) (g : Fin n → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (g i) ∧ ∀ t ≤ 0, g i t = 0) ∧
    ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ t ≤ 0, h t = 0) →
      ∃ a : Fin n → ℝ → ℝ, (∀ i, Continuous (a i)) ∧
        ∀ t, h t = ∑ i, a i t * g i t := by
  rintro ⟨n, g, hg, hgen⟩
  have hcoef : ∀ i, ∃ a : Fin n → ℝ → ℝ, (∀ j, Continuous (a j)) ∧
      ∀ t, deriv (g i) t = ∑ j, a j t * g j t := fun i =>
    hgen (deriv (g i)) (contDiff_infty_iff_deriv.1 (hg i).1).2 (deriv_flat (hg i).1 (hg i).2)
  choose A hAc hA using hcoef
  have hcont : Continuous (fun t => ∑ i, ∑ j, ‖A i j t‖) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (hAc i j).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hGc : Continuous (fun t i => g i t) := continuous_pi fun i => (hg i).1.continuous
  have hGd : ∀ t, HasDerivAt (fun t i => g i t) (fun i => deriv (g i) t) t := by
    intro t
    apply hasDerivAt_pi.2
    intro i
    exact ((contDiff_infty_iff_deriv.1 (hg i).1).1 t).hasDerivAt
  have hG0 : (fun t i => g i t) 0 = 0 := funext fun i => (hg i).2 0 le_rfl
  have hbound : ∀ x ∈ Ico (0:ℝ) 1,
      ‖(fun t i => deriv (g i) t) x‖ ≤ K * ‖(fun t i => g i t) x‖ := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self hx
    have hKx : ∑ i, ∑ j, ‖A i j x‖ ≤ K := (Real.le_norm_self _).trans (hK x hx')
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx')
    show ‖fun i => deriv (g i) x‖ ≤ K * ‖fun i => g i x‖
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))).2 fun i => ?_
    show ‖deriv (g i) x‖ ≤ K * ‖fun i => g i x‖
    rw [hA i x]
    calc ‖∑ j, A i j x * g j x‖ ≤ ∑ j, ‖A i j x * g j x‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖A i j x‖ * ‖fun i => g i x‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => g i x) j) (norm_nonneg _)
      _ = (∑ j, ‖A i j x‖) * ‖fun i => g i x‖ := by rw [Finset.sum_mul]
      _ ≤ (∑ i, ∑ j, ‖A i j x‖) * ‖fun i => g i x‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun i => ∑ j, ‖A i j x‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ K * ‖fun i => g i x‖ := mul_le_mul_of_nonneg_right hKx (norm_nonneg _)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t i => g i t) (f' := fun t i => deriv (g i) t) (K := K) (a := 0) (b := 1)
    hGc.continuousOn (fun t _ => (hGd t).hasDerivWithinAt) hG0 hbound
  have hg1 : ∀ i, g i 1 = 0 := fun i => congr_fun (hz 1 ⟨zero_le_one, le_rfl⟩) i
  obtain ⟨a, _, ha⟩ := hgen expNegInvGlue expNegInvGlue.contDiff
    (fun t ht => expNegInvGlue.zero_of_nonpos ht)
  have h1 := ha 1
  simp only [hg1, mul_zero, Finset.sum_const_zero] at h1
  exact (expNegInvGlue.pos_of_pos one_pos).ne' h1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_279723.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
