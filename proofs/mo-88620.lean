import OMAStatements.S_mo_88620
import Mathlib

open OMA.S_mo_88620

namespace Sol

open NormedSpace

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_contDiff {f : ℝ → E} {k : ℕ} (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (deriv f) := by
  have h := hf
  rw [contDiff_succ_iff_deriv] at h
  exact h.2.2

theorem taylor1 (g : ℝ → E) (hg : ContDiff ℝ 1 g) (a : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g (a + s) - g a‖ ≤ M * s := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := a + 1)).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivWithinAt (fun u => g (a + u)) (deriv g (a + u)) (Set.Icc 0 s) u := by
    intro u _
    exact (HasDerivAt.comp_const_add a u
      (hg.differentiable one_ne_zero (a + u)).hasDerivAt).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (0 : ℝ) s, ‖deriv g (a + u)‖ ≤ max M 0 := by
    intro u hu
    exact (hM (a + u) ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩).trans (le_max_left _ _)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hd hb s ⟨hs.1, le_rfl⟩
  simpa using key

theorem taylor2 (f : ℝ → E) (hf : ContDiff ℝ 2 f) (a : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ‖f (a + h) - f a - h • deriv f a‖ ≤ M * h ^ 2 := by
  have hd : ContDiff ℝ 1 (deriv f) := deriv_contDiff (k := 1) hf
  obtain ⟨M, hM0, hM⟩ := taylor1 (deriv f) hd a
  refine ⟨M, hM0, fun h hh => ?_⟩
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun u => f (a + u) - f a - u • deriv f a)
        (deriv f (a + u) - deriv f a) (Set.Icc 0 h) u := by
    intro u _
    have h1 := HasDerivAt.comp_const_add a u
      (hf.differentiable (by norm_num) (a + u)).hasDerivAt
    have h2 := (hasDerivAt_id' u).smul_const (deriv f a)
    exact (((h1.sub_const (f a)).sub h2).congr_deriv (by simp)).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (0 : ℝ) h, ‖deriv f (a + u) - deriv f a‖ ≤ M * h := by
    intro u hu
    have := hM u ⟨hu.1, by linarith [hu.2, hh.2]⟩
    calc ‖deriv f (a + u) - deriv f a‖ ≤ M * u := this
      _ ≤ M * h := mul_le_mul_of_nonneg_left hu.2.le hM0
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hb h ⟨hh.1, le_rfl⟩
  simp only [add_zero, sub_self, zero_smul, sub_zero] at key
  calc _ ≤ M * h * h := key
    _ = M * h ^ 2 := by ring

theorem hasDerivAt_half_sq (u : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u :=
  ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)

theorem taylor3 (f : ℝ → E) (hf : ContDiff ℝ 3 f) (a : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1,
      ‖f (a + h) - f a - h • deriv f a - (h ^ 2 / 2) • deriv (deriv f) a‖ ≤ M * h ^ 3 := by
  have hd : ContDiff ℝ 2 (deriv f) := deriv_contDiff (k := 2) hf
  obtain ⟨M, hM0, hM⟩ := taylor2 (deriv f) hd a
  refine ⟨M, hM0, fun h hh => ?_⟩
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun u => f (a + u) - f a - u • deriv f a - (u ^ 2 / 2) • deriv (deriv f) a)
        (deriv f (a + u) - deriv f a - u • deriv (deriv f) a) (Set.Icc 0 h) u := by
    intro u _
    have h1 := HasDerivAt.comp_const_add a u
      (hf.differentiable (by norm_num) (a + u)).hasDerivAt
    have h2 := (hasDerivAt_id' u).smul_const (deriv f a)
    have h3 := (hasDerivAt_half_sq u).smul_const (deriv (deriv f) a)
    exact ((((h1.sub_const (f a)).sub h2).sub h3).congr_deriv (by simp)).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (0 : ℝ) h,
      ‖deriv f (a + u) - deriv f a - u • deriv (deriv f) a‖ ≤ M * h ^ 2 := by
    intro u hu
    have := hM u ⟨hu.1, by linarith [hu.2, hh.2]⟩
    calc _ ≤ M * u ^ 2 := this
      _ ≤ M * h ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hM0
        exact pow_le_pow_left₀ hu.1 hu.2.le 2
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hb h ⟨hh.1, le_rfl⟩
  simp only [add_zero, sub_self, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at key
  calc _ ≤ M * h ^ 2 * h := key
    _ = M * h ^ 3 := by ring

end Taylor

section ExpBounds

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_cont : Continuous (exp : 𝔸 → 𝔸) :=
  continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

theorem exp1 (M : 𝔸) (B : ℝ) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖exp (s • M)‖ ≤ B)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖exp (s • M) - 1‖ ≤ B * ‖M‖ * s := by
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivWithinAt (fun u : ℝ => exp (u • M)) (exp (u • M) * M) (Set.Icc 0 s) u :=
    fun u _ => (hasDerivAt_exp_smul_const M u).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (0 : ℝ) s, ‖exp (u • M) * M‖ ≤ B * ‖M‖ := by
    intro u hu
    calc ‖exp (u • M) * M‖ ≤ ‖exp (u • M)‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ B * ‖M‖ := mul_le_mul_of_nonneg_right
          (hB u ⟨hu.1, by linarith [hu.2, hs.2]⟩) (norm_nonneg _)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hb s ⟨hs.1, le_rfl⟩
  simpa using key

theorem exp2 (M : 𝔸) (B : ℝ) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖exp (s • M)‖ ≤ B)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖exp (s • M) - 1 - s • M‖ ≤ B * ‖M‖ ^ 2 * s ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivWithinAt (fun u : ℝ => exp (u • M) - 1 - u • M) (exp (u • M) * M - M)
        (Set.Icc 0 s) u := by
    intro u _
    have h1 := hasDerivAt_exp_smul_const M u
    have h2 := (hasDerivAt_id' u).smul_const M
    exact (((h1.sub_const 1).sub h2).congr_deriv (by simp)).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (0 : ℝ) s, ‖exp (u • M) * M - M‖ ≤ B * ‖M‖ ^ 2 * s := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, hs.2]⟩
    have e : exp (u • M) * M - M = (exp (u • M) - 1) * M := by rw [sub_mul, one_mul]
    rw [e]
    calc ‖(exp (u • M) - 1) * M‖ ≤ ‖exp (u • M) - 1‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ (B * ‖M‖ * u) * ‖M‖ := mul_le_mul_of_nonneg_right (exp1 M B hB u hu') (norm_nonneg _)
      _ ≤ (B * ‖M‖ * s) * ‖M‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hu.2.le (mul_nonneg hB0 (norm_nonneg _))
      _ = B * ‖M‖ ^ 2 * s := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hb s ⟨hs.1, le_rfl⟩
  simp only [zero_smul, exp_zero, sub_self, sub_zero] at key
  calc _ ≤ B * ‖M‖ ^ 2 * s * s := key
    _ = B * ‖M‖ ^ 2 * s ^ 2 := by ring

theorem exp3 (M : 𝔸) (B : ℝ) (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖exp (s • M)‖ ≤ B)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖exp (s • M) - 1 - s • M - (s ^ 2 / 2) • (M * M)‖ ≤ B * ‖M‖ ^ 3 * s ^ 3 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivWithinAt (fun u : ℝ => exp (u • M) - 1 - u • M - (u ^ 2 / 2) • (M * M))
        (exp (u • M) * M - M - u • (M * M)) (Set.Icc 0 s) u := by
    intro u _
    have h1 := hasDerivAt_exp_smul_const M u
    have h2 := (hasDerivAt_id' u).smul_const M
    have h3 := (hasDerivAt_half_sq u).smul_const (M * M)
    exact ((((h1.sub_const 1).sub h2).sub h3).congr_deriv (by simp)).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (0 : ℝ) s,
      ‖exp (u • M) * M - M - u • (M * M)‖ ≤ B * ‖M‖ ^ 3 * s ^ 2 := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, hs.2]⟩
    have e : exp (u • M) * M - M - u • (M * M) = (exp (u • M) - 1 - u • M) * M := by
      rw [sub_mul, sub_mul, one_mul, smul_mul_assoc]
    rw [e]
    calc ‖(exp (u • M) - 1 - u • M) * M‖ ≤ ‖exp (u • M) - 1 - u • M‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ (B * ‖M‖ ^ 2 * u ^ 2) * ‖M‖ :=
          mul_le_mul_of_nonneg_right (exp2 M B hB u hu') (norm_nonneg _)
      _ ≤ (B * ‖M‖ ^ 2 * s ^ 2) * ‖M‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB0 (by positivity))
          exact pow_le_pow_left₀ hu.1 hu.2.le 2
      _ = B * ‖M‖ ^ 3 * s ^ 2 := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hb s ⟨hs.1, le_rfl⟩
  simp only [zero_smul, exp_zero, sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at key
  calc _ ≤ B * ‖M‖ ^ 3 * s ^ 2 * s := key
    _ = B * ‖M‖ ^ 3 * s ^ 3 := by ring

theorem exp_bound (κ : ℝ → 𝔸) (hκ : Continuous κ) :
    ∃ B, ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖exp (s • κ h)‖ ≤ B := by
  have hc : Continuous (fun p : ℝ × ℝ => exp (p.2 • κ p.1)) :=
    exp_cont.comp (continuous_snd.smul (hκ.comp continuous_fst))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨B, fun h hh s hs => hB (h, s) ⟨hh, hs⟩⟩

end ExpBounds

section Main

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem boot (A : ℝ → 𝔸 → 𝔸) (Y : ℝ → 𝔸)
    (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (hY : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) : ContDiff ℝ 3 Y := by
  have hFm : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2 * p.2) := hA.mul contDiff_snd
  have hdY : deriv Y = fun t => A t (Y t) * Y t := funext fun t => (hY t).deriv
  have hdiff : Differentiable ℝ Y := fun t => (hY t).differentiableAt
  have hG : ∀ k : WithTop ℕ∞, k ≤ 2 → ContDiff ℝ k Y → ContDiff ℝ k (deriv Y) := by
    intro k hk hYk
    rw [hdY]
    exact (hFm.of_le hk).comp (contDiff_id.prodMk hYk)
  have h0 : ContDiff ℝ 0 Y := contDiff_zero.2 hdiff.continuous
  have h1 : ContDiff ℝ 1 Y := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, hG 0 (by norm_num) h0⟩
  have h2 : ContDiff ℝ 2 Y := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, hG 1 (by norm_num) h1⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hG 2 le_rfl h2⟩

theorem expC (A0 : 𝔸) : ContDiff ℝ 2 (fun h : ℝ => exp ((h / 2) • A0)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (exp_analytic (𝕂 := ℝ) _).contDiffAt.comp x
    ((contDiff_id.div_const 2).smul contDiff_const).contDiffAt

theorem K_cont (A : ℝ → 𝔸 → 𝔸) (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (t0 : ℝ) (A0 Y0 : 𝔸) :
    ContDiff ℝ 2 (fun h : ℝ => A (t0 + h / 2) (exp ((h / 2) • A0) * Y0)) := by
  have hc : ContDiff ℝ 2 (fun h : ℝ => (t0 + h / 2, exp ((h / 2) • A0) * Y0)) :=
    (contDiff_const.add (contDiff_id.div_const 2)).prodMk ((expC A0).mul contDiff_const)
  exact hA.comp hc

theorem K_exp (A : ℝ → 𝔸 → 𝔸) (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (t0 : ℝ) (Y0 : 𝔸) :
    ∃ CK, 0 ≤ CK ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1,
      ‖A (t0 + h / 2) (exp ((h / 2) • A t0 Y0) * Y0) - A t0 Y0 -
        h • ((1 / 2 : ℝ) • fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y0)
          ((1 : ℝ), A t0 Y0 * Y0))‖ ≤ CK * h ^ 2 := by
  obtain ⟨CK, hCK, hb⟩ := taylor2 _ (K_cont A hA t0 (A t0 Y0) Y0) 0
  have hFd : HasFDerivAt (fun p : ℝ × 𝔸 => A p.1 p.2)
      (fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y0)) (t0, Y0) :=
    (hA.differentiable (by norm_num) _).hasFDerivAt
  have hc0 : ((t0 + (0 : ℝ) / 2, exp (((0 : ℝ) / 2) • A t0 Y0) * Y0) : ℝ × 𝔸) = (t0, Y0) := by
    simp
  have hFd' : HasFDerivAt (fun p : ℝ × 𝔸 => A p.1 p.2)
      (fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y0))
      (t0 + (0 : ℝ) / 2, exp (((0 : ℝ) / 2) • A t0 Y0) * Y0) := by
    rw [hc0]
    exact hFd
  have h1 : HasDerivAt (fun h : ℝ => t0 + h / 2) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_add t0
  have h2 : HasDerivAt (fun h : ℝ => exp ((h / 2) • A t0 Y0) * Y0)
      ((1 / 2 : ℝ) • (A t0 Y0 * Y0)) 0 := by
    have e1 := HasDerivAt.scomp (0 : ℝ) (hasDerivAt_exp_smul_const (A t0 Y0) ((0 : ℝ) / 2))
      ((hasDerivAt_id' (0 : ℝ)).div_const 2)
    have e2 := e1.mul_const Y0
    exact e2.congr_deriv (by simp [smul_mul_assoc])
  have hK0 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hFd' (h1.prodMk h2)
  have hK : HasDerivAt (fun h : ℝ => A (t0 + h / 2) (exp ((h / 2) • A t0 Y0) * Y0))
      (fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y0)
        ((1 / 2 : ℝ), (1 / 2 : ℝ) • (A t0 Y0 * Y0))) 0 := hK0
  have hd : deriv (fun h : ℝ => A (t0 + h / 2) (exp ((h / 2) • A t0 Y0) * Y0)) 0 =
      (1 / 2 : ℝ) • fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y0) ((1 : ℝ), A t0 Y0 * Y0) := by
    rw [hK.deriv, ← map_smul]
    congr 1
    simp
  refine ⟨CK, hCK, fun h hh => ?_⟩
  have := hb h hh
  rw [hd] at this
  simpa using this

theorem Y_exp (A : ℝ → 𝔸 → 𝔸) (Y : ℝ → 𝔸) (t0 : ℝ)
    (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (hY : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) :
    ∃ CY, 0 ≤ CY ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1,
      ‖Y (t0 + h) - Y t0 - h • (A t0 (Y t0) * Y t0)‖ ≤ CY * h ^ 2 ∧
      ‖Y (t0 + h) - Y t0 - h • (A t0 (Y t0) * Y t0) - (h ^ 2 / 2) •
        (fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y t0) ((1 : ℝ), A t0 (Y t0) * Y t0) * Y t0 +
          A t0 (Y t0) * (A t0 (Y t0) * Y t0))‖ ≤ CY * h ^ 3 := by
  have hY3 := boot A Y hA hY
  have hdY : deriv Y = fun t => A t (Y t) * Y t := funext fun t => (hY t).deriv
  have hFd : HasFDerivAt (fun p : ℝ × 𝔸 => A p.1 p.2)
      (fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y t0)) (t0, Y t0) :=
    (hA.differentiable (by norm_num) _).hasFDerivAt
  have hγ : HasDerivAt (fun t => (t, Y t)) ((1 : ℝ), A t0 (Y t0) * Y t0) t0 :=
    (hasDerivAt_id' t0).prodMk (hY t0)
  have hFγ := HasFDerivAt.comp_hasDerivAt t0 hFd hγ
  have hG := hFγ.mul (hY t0)
  have hd1 : deriv Y t0 = A t0 (Y t0) * Y t0 := (hY t0).deriv
  have hd2 : deriv (deriv Y) t0 =
      fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y t0) ((1 : ℝ), A t0 (Y t0) * Y t0) * Y t0 +
          A t0 (Y t0) * (A t0 (Y t0) * Y t0) := by
    rw [hdY]
    exact hG.deriv
  obtain ⟨C3, hC3, hb3⟩ := taylor3 Y hY3 t0
  obtain ⟨C2, hC2, hb2⟩ := taylor2 Y (hY3.of_le (by norm_num)) t0
  refine ⟨max C2 C3, le_max_of_le_left hC2, fun h hh => ⟨?_, ?_⟩⟩
  · have := hb2 h hh
    rw [hd1] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have := hb3 h hh
    rw [hd1, hd2] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hh.1 3))

theorem assemble_low (Yh Y0 A0 Eh : 𝔸) (h CY B1 : ℝ)
    (hY : ‖Yh - Y0 - h • (A0 * Y0)‖ ≤ CY * h ^ 2)
    (hE : ‖Eh - 1 - h • A0‖ ≤ B1 * ‖A0‖ ^ 2 * h ^ 2) :
    ‖Yh - Eh * Y0‖ ≤ (CY + B1 * ‖A0‖ ^ 2 * ‖Y0‖) * h ^ 2 := by
  have e : Yh - Eh * Y0 = (Yh - Y0 - h • (A0 * Y0)) - (Eh - 1 - h • A0) * Y0 := by
    rw [sub_mul, sub_mul, one_mul, smul_mul_assoc]
    abel
  rw [e]
  calc _ ≤ ‖Yh - Y0 - h • (A0 * Y0)‖ + ‖(Eh - 1 - h • A0) * Y0‖ := norm_sub_le _ _
    _ ≤ CY * h ^ 2 + (B1 * ‖A0‖ ^ 2 * h ^ 2) * ‖Y0‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    _ = (CY + B1 * ‖A0‖ ^ 2 * ‖Y0‖) * h ^ 2 := by ring

theorem high_identity (Yh Y0 A0 L1 Kh Eh : 𝔸) (h : ℝ) :
    Yh - Eh * Y0 = (Yh - Y0 - h • (A0 * Y0) - (h ^ 2 / 2) • (L1 * Y0 + A0 * (A0 * Y0))) -
      ((Eh - 1 - h • Kh - (h ^ 2 / 2) • (Kh * Kh)) + h • (Kh - A0 - h • ((1 / 2 : ℝ) • L1)) +
        (h ^ 2 / 2) • (Kh * (Kh - A0) + (Kh - A0) * A0)) * Y0 := by
  simp only [add_mul, sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    one_mul, smul_sub, smul_add, smul_smul]
  module

theorem assemble_high (Yh Y0 A0 L1 Kh Eh : 𝔸) (h CY CK B2 BK : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hY : ‖Yh - Y0 - h • (A0 * Y0) - (h ^ 2 / 2) • (L1 * Y0 + A0 * (A0 * Y0))‖ ≤ CY * h ^ 3)
    (hK : ‖Kh - A0 - h • ((1 / 2 : ℝ) • L1)‖ ≤ CK * h ^ 2)
    (hE : ‖Eh - 1 - h • Kh - (h ^ 2 / 2) • (Kh * Kh)‖ ≤ B2 * ‖Kh‖ ^ 3 * h ^ 3)
    (hB2 : 0 ≤ B2) (hKb : ‖Kh‖ ≤ BK) (hCK : 0 ≤ CK) :
    ‖Yh - Eh * Y0‖ ≤
      (CY + (B2 * BK ^ 3 + CK + (BK + ‖A0‖) * (CK + ‖(1 / 2 : ℝ) • L1‖)) * ‖Y0‖) * h ^ 3 := by
  obtain ⟨h0, h1⟩ := hh
  have hBK : 0 ≤ BK := (norm_nonneg _).trans hKb
  set D2 : 𝔸 := (1 / 2 : ℝ) • L1 with hD2
  set R : 𝔸 := Kh - A0 - h • D2 with hR
  set W : 𝔸 := Kh * (Kh - A0) + (Kh - A0) * A0 with hW
  set E3 : 𝔸 := Eh - 1 - h • Kh - (h ^ 2 / 2) • (Kh * Kh) with hE3
  have hh2 : h ^ 2 ≤ h := pow_le_of_le_one h0 h1 (by norm_num)
  have n1 : ‖E3‖ ≤ B2 * BK ^ 3 * h ^ 3 := hE.trans (by gcongr)
  have n2 : ‖h • R‖ ≤ CK * h ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg h0]
    calc h * ‖R‖ ≤ h * (CK * h ^ 2) := by gcongr
      _ = CK * h ^ 3 := by ring
  have hKA : ‖Kh - A0‖ ≤ (CK + ‖D2‖) * h := by
    have e : Kh - A0 = R + h • D2 := by rw [hR]; abel
    rw [e]
    calc ‖R + h • D2‖ ≤ ‖R‖ + ‖h • D2‖ := norm_add_le _ _
      _ = ‖R‖ + h * ‖D2‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
      _ ≤ CK * h + h * ‖D2‖ := by
          gcongr
          exact hK.trans (mul_le_mul_of_nonneg_left hh2 hCK)
      _ = (CK + ‖D2‖) * h := by ring
  have hWn : ‖W‖ ≤ (BK + ‖A0‖) * ((CK + ‖D2‖) * h) := by
    calc ‖W‖ ≤ ‖Kh * (Kh - A0)‖ + ‖(Kh - A0) * A0‖ := norm_add_le _ _
      _ ≤ ‖Kh‖ * ‖Kh - A0‖ + ‖Kh - A0‖ * ‖A0‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ BK * ((CK + ‖D2‖) * h) + ((CK + ‖D2‖) * h) * ‖A0‖ := by gcongr
      _ = (BK + ‖A0‖) * ((CK + ‖D2‖) * h) := by ring
  have n3 : ‖(h ^ 2 / 2) • W‖ ≤ (BK + ‖A0‖) * (CK + ‖D2‖) * h ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hP : 0 ≤ (BK + ‖A0‖) * (CK + ‖D2‖) * h ^ 3 := by positivity
    calc h ^ 2 / 2 * ‖W‖ ≤ h ^ 2 / 2 * ((BK + ‖A0‖) * ((CK + ‖D2‖) * h)) := by gcongr
      _ = (BK + ‖A0‖) * (CK + ‖D2‖) * h ^ 3 / 2 := by ring
      _ ≤ (BK + ‖A0‖) * (CK + ‖D2‖) * h ^ 3 := by linarith
  have hsum : ‖E3 + h • R + (h ^ 2 / 2) • W‖ ≤
      (B2 * BK ^ 3 + CK + (BK + ‖A0‖) * (CK + ‖D2‖)) * h ^ 3 := by
    calc _ ≤ ‖E3 + h • R‖ + ‖(h ^ 2 / 2) • W‖ := norm_add_le _ _
      _ ≤ ‖E3‖ + ‖h • R‖ + ‖(h ^ 2 / 2) • W‖ := by gcongr; exact norm_add_le _ _
      _ ≤ B2 * BK ^ 3 * h ^ 3 + CK * h ^ 3 + (BK + ‖A0‖) * (CK + ‖D2‖) * h ^ 3 := by
          gcongr
      _ = _ := by ring
  rw [high_identity Yh Y0 A0 L1 Kh Eh h]
  calc _ ≤ ‖Yh - Y0 - h • (A0 * Y0) - (h ^ 2 / 2) • (L1 * Y0 + A0 * (A0 * Y0))‖ +
        ‖(E3 + h • R + (h ^ 2 / 2) • W) * Y0‖ := norm_sub_le _ _
    _ ≤ CY * h ^ 3 + ((B2 * BK ^ 3 + CK + (BK + ‖A0‖) * (CK + ‖D2‖)) * h ^ 3) * ‖Y0‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
    _ = _ := by ring

theorem est (A : ℝ → 𝔸 → 𝔸) (Y : ℝ → 𝔸) (t0 : ℝ)
    (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (hY : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) :
    ∃ C, 0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1,
      ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 ∧
      ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖
        ≤ C * h ^ 3 := by
  obtain ⟨CY, hCY, hYb⟩ := Y_exp A Y t0 hA hY
  obtain ⟨CK, hCK, hKb⟩ := K_exp A hA t0 (Y t0)
  have hKc : Continuous (fun h : ℝ => A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) :=
    (K_cont A hA t0 (A t0 (Y t0)) (Y t0)).continuous
  obtain ⟨B1, hB1⟩ := exp_bound (fun _ : ℝ => A t0 (Y t0)) continuous_const
  obtain ⟨B2, hB2⟩ := exp_bound _ hKc
  obtain ⟨BK, hBK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hKc.continuousOn
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0 hz 0 hz)
  have hB2n : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0 hz 0 hz)
  refine ⟨max (CY + B1 * ‖A t0 (Y t0)‖ ^ 2 * ‖Y t0‖)
    (CY + (B2 * BK ^ 3 + CK + (BK + ‖A t0 (Y t0)‖) * (CK + ‖(1 / 2 : ℝ) •
      fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y t0) ((1 : ℝ), A t0 (Y t0) * Y t0)‖)) *
        ‖Y t0‖), le_max_of_le_left (by positivity), fun h hh => ⟨?_, ?_⟩⟩
  · have hlow := assemble_low (Y (t0 + h)) (Y t0) (A t0 (Y t0)) (exp (h • A t0 (Y t0))) h CY B1
      (hYb h hh).1 (exp2 (A t0 (Y t0)) B1 (fun s hs => hB1 0 hz s hs) h hh)
    exact hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hhigh := assemble_high (Y (t0 + h)) (Y t0) (A t0 (Y t0))
      (fderiv ℝ (fun p : ℝ × 𝔸 => A p.1 p.2) (t0, Y t0) ((1 : ℝ), A t0 (Y t0) * Y t0))
      (A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0))
      (exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0))) h CY CK B2 BK hh
      (hYb h hh).2 (hKb h hh)
      (exp3 _ B2 (fun s hs => hB2 h hh s hs) h hh) hB2n (hBK h hh) hCK
    exact hhigh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.1 3))

end Main


section SUpart

open Matrix

theorem exp_skew_unitary {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) :
    exp X ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hX,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel, exp_zero]

theorem exp_skew_det {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X)
    (htr : X.trace = 0) : (exp X).det = 1 := by
  have hH : (Complex.I • X).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hX]
    simp
  have hX' : X = (-Complex.I) • (Complex.I • X) := by
    rw [smul_smul]
    simp
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hUs : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hUinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUs
  have hUunit : IsUnit U := by
    have hUs' : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    exact ⟨⟨U, star U, hUs', hUs⟩, rfl⟩
  set v : Fin n → ℂ := fun i => -Complex.I * (hH.eigenvalues i : ℂ) with hv
  have hXc : X = U * diagonal v * U⁻¹ := by
    have e : (-Complex.I) • diagonal (RCLike.ofReal ∘ hH.eigenvalues) = diagonal v := by
      rw [← Matrix.diagonal_smul]
      congr 1
    rw [hUinv, ← e, Matrix.mul_smul, Matrix.smul_mul, ← hspec]
    exact hX'
  have hsum : ∑ i, v i = 0 := by
    have htr' : (Complex.I • X).trace = ∑ i, (hH.eigenvalues i : ℂ) :=
      hH.trace_eq_sum_eigenvalues
    rw [Matrix.trace_smul, htr, smul_zero] at htr'
    rw [hv]
    simp only
    rw [← Finset.mul_sum, ← htr', mul_zero]
  rw [hXc, Matrix.exp_conj _ _ hUunit, Matrix.det_conj hUunit, Matrix.exp_diagonal,
    Matrix.det_diagonal]
  simp only [Pi.coe_exp]
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_sum, hsum, Complex.exp_zero]

theorem su_exp_mul {n : ℕ} (X Y0 : Mat n) (s : ℝ) (hX : X ∈ su n) (hY : Y0 ∈ SU n) :
    exp (s • X) * Y0 ∈ SU n := by
  have hsX : (s • X)ᴴ = -(s • X) := by
    rw [Matrix.conjTranspose_smul, hX.1]
    simp
  have htr : (s • X).trace = 0 := by
    rw [Matrix.trace_smul, hX.2, smul_zero]
  have hmem : exp (s • X) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨exp_skew_unitary _ hsX, exp_skew_det _ hsX htr⟩
  exact Submonoid.mul_mem _ hmem hY

end SUpart

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_88620.main := by
  intro n A Y t0 hA hsu hY hY0
  letI : NormedRing (Mat n) := matNormedRing
  letI : NormedAlgebra ℝ (Mat n) := matNormedAlgebra
  haveI : CompleteSpace (Mat n) := FiniteDimensional.complete ℝ (Mat n)
  have hhalf : ∀ h : ℝ, half A t0 (Y t0) h ∈ SU n := fun h =>
    Sol.su_exp_mul _ _ (h / 2) (hsu t0 _ hY0) hY0
  refine ⟨fun h => ⟨?_, hhalf h, ?_⟩, ?_⟩
  · exact Sol.su_exp_mul _ _ h (hsu t0 _ hY0) hY0
  · exact Sol.su_exp_mul _ _ h (hsu _ _ (hhalf h)) hY0
  obtain ⟨C, hC0, hest⟩ := Sol.est A Y t0 hA hY
  have hlow : ∀ h, 0 ≤ h → h ≤ 1 → ‖Y (t0 + h) - low A t0 (Y t0) h‖ ≤ C * h ^ 2 :=
    fun h h0 h1 => (hest h ⟨h0, h1⟩).1
  have hhigh : ∀ h, 0 ≤ h → h ≤ 1 → ‖Y (t0 + h) - high A t0 (Y t0) h‖ ≤ C * h ^ 3 :=
    fun h h0 h1 => (hest h ⟨h0, h1⟩).2
  have hdiff : ∀ h, 0 ≤ h → h ≤ 1 →
      ‖high A t0 (Y t0) h - low A t0 (Y t0) h‖ ≤ ‖Y (t0 + h) - high A t0 (Y t0) h‖ +
        ‖Y (t0 + h) - low A t0 (Y t0) h‖ := by
    intro h _ _
    calc _ = ‖(Y (t0 + h) - low A t0 (Y t0) h) - (Y (t0 + h) - high A t0 (Y t0) h)‖ := by
          congr 1
          abel
      _ ≤ ‖Y (t0 + h) - low A t0 (Y t0) h‖ + ‖Y (t0 + h) - high A t0 (Y t0) h‖ :=
          norm_sub_le _ _
      _ = _ := add_comm _ _
  refine ⟨C, 1, one_pos, fun h h0 h1 => ⟨hlow h h0 h1, hhigh h h0 h1, ?_⟩, ?_⟩
  · calc _ ≤ ‖(high A t0 (Y t0) h - low A t0 (Y t0) h) - (Y (t0 + h) - low A t0 (Y t0) h)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖Y (t0 + h) - high A t0 (Y t0) h‖ := by
          rw [sub_sub_sub_cancel_right, norm_sub_rev]
      _ ≤ C * h ^ 3 := hhigh h h0 h1
  · intro tol H htol hH
    set ε : ℝ := min 1 (tol / (2 * C + 1)) with hε
    have hεpos : 0 < ε := lt_min one_pos (div_pos htol (by linarith))
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hεpos hH) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨j, ?_⟩
    set h : ℝ := H / 2 ^ j with hhdef
    have hh0 : 0 ≤ h := by positivity
    have hhε : h ≤ ε := by
      have e : h = H * (1 / 2) ^ j := by rw [hhdef, one_div, inv_pow, div_eq_mul_inv]
      rw [e]
      have := mul_lt_mul_of_pos_left hj hH
      rw [mul_div_cancel₀ _ hH.ne'] at this
      exact this.le
    have hh1 : h ≤ 1 := hhε.trans (min_le_left _ _)
    have hhtol : (2 * C + 1) * h ≤ tol := by
      have := hhε.trans (min_le_right _ _)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    have hh2 : h ^ 2 ≤ h := pow_le_of_le_one hh0 hh1 (by norm_num)
    have hh3 : h ^ 3 ≤ h := pow_le_of_le_one hh0 hh1 (by norm_num)
    have L := hlow h hh0 hh1
    have Hh := hhigh h hh0 hh1
    have D := hdiff h hh0 hh1
    have c2 : C * h ^ 2 ≤ C * h := mul_le_mul_of_nonneg_left hh2 hC0
    have c3 : C * h ^ 3 ≤ C * h := mul_le_mul_of_nonneg_left hh3 hC0
    constructor
    · linarith
    · linarith
