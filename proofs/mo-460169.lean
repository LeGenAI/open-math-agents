import OMAStatements.S_mo_460169

namespace Sol

open OMA.S_mo_460169 Filter Topology

abbrev G2 := Matrix.GeneralLinearGroup (Fin 2) ℝ

/-! Part 1 -/

theorem negId_val (n : ℕ) : (negId n).val = -1 := rfl

theorem negId_mul_self (n : ℕ) : negId n * negId n = 1 := by
  apply Units.ext
  show (-1 : Matrix (Fin n) (Fin n) ℝ) * (-1) = 1
  simp

theorem negId_center (n : ℕ) :
    negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  show g.val * (-1) = (-1) * g.val
  rw [mul_neg_one, neg_one_mul]

theorem cont_aux (n : ℕ) (Θ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hΘ : ∀ g, Θ (negId n * g) = c * Θ g) (x y : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (hxy : negId n * x = y) (h : ContinuousAt Θ y) : ContinuousAt Θ x := by
  have hL : ContinuousAt (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ => negId n * g) x :=
    (continuous_const.mul continuous_id).continuousAt
  have key : ContinuousAt (fun g => c⁻¹ * Θ (negId n * g)) x :=
    continuousAt_const.mul (h.comp_of_eq hL hxy)
  convert key using 1
  funext g
  rw [hΘ g, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem part1 (n : ℕ) :
    negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) ∧
      ∀ (Θ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ) (c : ℝ),
        c ≠ 0 →
        (∀ g, Θ (negId n * g) = c * Θ g) →
        (ContinuousAt Θ (negId n) ↔ ContinuousAt Θ 1) := by
  refine ⟨negId_center n, fun Θ c hc hΘ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact cont_aux n Θ c hc hΘ 1 (negId n) (mul_one _) h
  · exact cont_aux n Θ c hc hΘ (negId n) 1 (negId_mul_self n) h

/-! Coordinates -/

def dF (M : Fin 2 → Fin 2 → ℝ) : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0

def qF (M : Fin 2 → Fin 2 → ℝ) : ℝ := (M 0 0 + M 1 1) ^ 2 - 4 * dF M

theorem det_eq (A : Matrix (Fin 2) (Fin 2) ℝ) : A.det = dF A := by
  rw [Matrix.det_fin_two]
  rfl

theorem disc_eq (A : Matrix (Fin 2) (Fin 2) ℝ) : gl2Disc A = qF A := by
  rw [gl2Disc, Matrix.trace_fin_two, det_eq]
  rfl

theorem dF_contDiff : ContDiff ℝ (⊤ : WithTop ℕ∞) dF := by
  show ContDiff ℝ (⊤ : WithTop ℕ∞)
    (fun M : Fin 2 → Fin 2 → ℝ => M 0 0 * M 1 1 - M 0 1 * M 1 0)
  exact ((contDiff_apply_apply ℝ ℝ (0 : Fin 2) (0 : Fin 2)).mul
    (contDiff_apply_apply ℝ ℝ (1 : Fin 2) (1 : Fin 2))).sub
    ((contDiff_apply_apply ℝ ℝ (0 : Fin 2) (1 : Fin 2)).mul
    (contDiff_apply_apply ℝ ℝ (1 : Fin 2) (0 : Fin 2)))

theorem qF_contDiff : ContDiff ℝ (⊤ : WithTop ℕ∞) qF := by
  show ContDiff ℝ (⊤ : WithTop ℕ∞)
    (fun M : Fin 2 → Fin 2 → ℝ => (M 0 0 + M 1 1) ^ 2 - 4 * dF M)
  exact (((contDiff_apply_apply ℝ ℝ (0 : Fin 2) (0 : Fin 2)).add
    (contDiff_apply_apply ℝ ℝ (1 : Fin 2) (1 : Fin 2))).pow 2).sub
    (contDiff_const.mul dF_contDiff)

theorem det_ne (g : G2) : g.val.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (Units.mul_inv g)

/-! Part 2 -/

theorem disc_cont : Continuous (fun g : G2 => gl2Disc g.val) := by
  have h : (fun g : G2 => gl2Disc g.val) = fun g => qF g.val := funext fun g => disc_eq _
  rw [h]
  have hv : Continuous (fun g : G2 => (g.val : Matrix (Fin 2) (Fin 2) ℝ)) := Units.continuous_val
  exact qF_contDiff.continuous.comp hv

theorem reg_open : IsOpen gl2Reg := by
  show IsOpen {g : G2 | gl2Disc g.val ≠ 0}
  exact isOpen_ne_fun disc_cont continuous_const

theorem det_conj (g h : G2) : (h * g * h⁻¹).val.det = g.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    mul_comm (Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ)), mul_assoc, ← Matrix.det_mul,
    Units.mul_inv, Matrix.det_one, mul_one]

theorem trace_conj (g h : G2) : (h * g * h⁻¹).val.trace = g.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem disc_conj (g h : G2) : gl2Disc (h * g * h⁻¹).val = gl2Disc g.val := by
  simp only [gl2Disc, trace_conj, det_conj]

theorem reg_conj (g h : G2) (hg : g ∈ gl2Reg) : h * g * h⁻¹ ∈ gl2Reg := by
  show gl2Disc (h * g * h⁻¹).val ≠ 0
  rw [disc_conj]
  exact hg

theorem negId_disc : gl2Disc (negId 2).val = 0 := by
  rw [negId_val, disc_eq]
  simp [qF, dF] <;> norm_num

theorem negId_not_reg : negId 2 ∉ gl2Reg := fun h => h negId_disc

noncomputable def Ed (t : ℝ) : G2 :=
  ⟨!![1 + t ^ 2, 0; 0, 1], !![(1 + t ^ 2)⁻¹, 0; 0, 1], by
    have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [h], by
    have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [h]⟩

theorem Ed_val (t : ℝ) : (Ed t).val = !![1 + t ^ 2, 0; 0, 1] := rfl

theorem Ed_zero : Ed 0 = 1 := by
  apply Units.ext
  rw [Ed_val, Units.val_one, Matrix.one_fin_two]
  simp

theorem Ed_cont : Continuous Ed := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous (fun t : ℝ => !![1 + t ^ 2, 0; 0, (1 : ℝ)])
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · have hinv : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
      (continuous_const.add (continuous_pow 2)).inv₀
        fun x => (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    show Continuous (fun t : ℝ => !![(1 + t ^ 2)⁻¹, 0; 0, (1 : ℝ)])
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> first | exact hinv | fun_prop

theorem disc_entries (a b c d s : ℝ) :
    gl2Disc (!![a, b; c, d] * !![s, 0; 0, 1]) =
      a ^ 2 * s ^ 2 + (2 * a * d - 4 * (a * d - b * c)) * s + d ^ 2 := by
  rw [Matrix.mul_fin_two, gl2Disc, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  ring

theorem quad_zero (p q r s1 s2 s3 : ℝ) (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (e1 : p * s1 ^ 2 + q * s1 + r = 0) (e2 : p * s2 ^ 2 + q * s2 + r = 0)
    (e3 : p * s3 ^ 2 + q * s3 + r = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have h1 : p * (s1 + s2) + q = 0 := by
    have hm : (s1 - s2) * (p * (s1 + s2) + q) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 hm with h | h
    · exact absurd (sub_eq_zero.1 h) h12
    · exact h
  have h2 : p * (s1 + s3) + q = 0 := by
    have hm : (s1 - s3) * (p * (s1 + s3) + q) = 0 := by linear_combination e1 - e3
    rcases mul_eq_zero.1 hm with h | h
    · exact absurd (sub_eq_zero.1 h) h13
    · exact h
  have hp : p = 0 := by
    have hm : (s2 - s3) * p = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 hm with h | h
    · exact absurd (sub_eq_zero.1 h) h23
    · exact h
  have hq : q = 0 := by linear_combination h1 - (s1 + s2) * hp
  have hr : r = 0 := by linear_combination e1 - s1 ^ 2 * hp - s1 * hq
  exact ⟨hp, hq, hr⟩

theorem reg_dense : Dense gl2Reg := by
  intro g
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨a, b, c, d, hA⟩ : ∃ a b c d : ℝ, g.val = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two g.val⟩
  have hdet : a * d - b * c ≠ 0 := by
    have h := det_ne g
    rwa [hA, Matrix.det_fin_two_of] at h
  have hγ : Continuous (fun t : ℝ => g * Ed t) := continuous_const.mul Ed_cont
  have hU' : (fun t : ℝ => g * Ed t) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply hγ.continuousAt.preimage_mem_nhds
    show U ∈ 𝓝 (g * Ed 0)
    rw [Ed_zero, mul_one]
    exact hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
  have hmem : ∀ t : ℝ, 0 < t → t < ε → g * Ed t ∈ U := by
    intro t ht1 ht2
    have ht : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht1]
      exact ht2
    exact hball ht
  have hdisc : ∀ t : ℝ, gl2Disc (g * Ed t).val =
      a ^ 2 * (1 + t ^ 2) ^ 2 + (2 * a * d - 4 * (a * d - b * c)) * (1 + t ^ 2) + d ^ 2 := by
    intro t
    rw [Units.val_mul, Ed_val, hA, disc_entries]
  by_contra hne
  have hzero : ∀ t : ℝ, 0 < t → t < ε → gl2Disc (g * Ed t).val = 0 := by
    intro t ht1 ht2
    by_contra hz
    exact hne ⟨g * Ed t, hmem t ht1 ht2, hz⟩
  have e1 := hzero (ε / 2) (by positivity) (by linarith)
  have e2 := hzero (ε / 3) (by positivity) (by linarith)
  have e3 := hzero (ε / 4) (by positivity) (by linarith)
  rw [hdisc] at e1
  rw [hdisc] at e2
  rw [hdisc] at e3
  have hε2 := pow_pos hε 2
  have h12 : (1 + (ε / 2) ^ 2 : ℝ) ≠ 1 + (ε / 3) ^ 2 :=
    (show (1 + (ε / 3) ^ 2 : ℝ) < 1 + (ε / 2) ^ 2 by nlinarith).ne'
  have h13 : (1 + (ε / 2) ^ 2 : ℝ) ≠ 1 + (ε / 4) ^ 2 :=
    (show (1 + (ε / 4) ^ 2 : ℝ) < 1 + (ε / 2) ^ 2 by nlinarith).ne'
  have h23 : (1 + (ε / 3) ^ 2 : ℝ) ≠ 1 + (ε / 4) ^ 2 :=
    (show (1 + (ε / 4) ^ 2 : ℝ) < 1 + (ε / 3) ^ 2 by nlinarith).ne'
  obtain ⟨ha, hb, -⟩ := quad_zero _ _ _ _ _ _ h12 h13 h23 e1 e2 e3
  have ha' : a = 0 := by nlinarith
  apply hdet
  linear_combination (-1 / 4 : ℝ) * hb + (d / 2) * ha'

/-! Part 3 -/

theorem char_conj (g h : G2) :
    gl2PrincipalChar (h * g * h⁻¹).val = gl2PrincipalChar g.val := by
  simp only [gl2PrincipalChar, disc_conj, det_conj]

theorem neg_val (g : G2) : (negId 2 * g).val = -g.val := by
  rw [Units.val_mul, negId_val, neg_one_mul]

theorem det_negmul (g : G2) : (negId 2 * g).val.det = g.val.det := by
  rw [neg_val, det_eq, det_eq]
  simp only [dF, Matrix.neg_apply]
  ring

theorem disc_negmul (g : G2) : gl2Disc (negId 2 * g).val = gl2Disc g.val := by
  rw [neg_val, disc_eq, disc_eq]
  simp only [qF, dF, Matrix.neg_apply]
  ring

theorem char_negmul (g : G2) :
    gl2PrincipalChar (negId 2 * g).val = gl2PrincipalChar g.val := by
  simp only [gl2PrincipalChar, disc_negmul, det_negmul]

theorem char_of (M : Fin 2 → Fin 2 → ℝ) : gl2PrincipalChar (Matrix.of M) =
    if 0 < qF M then 2 * √(√(dF M ^ 2)) / √(qF M) else 0 := by
  rw [gl2PrincipalChar, disc_eq, det_eq, Real.sqrt_sq_eq_abs]
  rfl

theorem F_contDiffAt (P : Fin 2 → Fin 2 → ℝ) (hd : dF P ≠ 0) (hq : 0 < qF P) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M => 2 * √(√(dF M ^ 2)) / √(qF M)) P := by
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M => √(dF M ^ 2)) P :=
    (dF_contDiff.contDiffAt.pow 2).sqrt (pow_ne_zero 2 hd)
  have h1' : √(dF P ^ 2) ≠ 0 := by
    rw [Real.sqrt_sq_eq_abs]
    exact abs_ne_zero.2 hd
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M => √(√(dF M ^ 2))) P := h1.sqrt h1'
  have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M => √(qF M)) P :=
    qF_contDiff.contDiffAt.sqrt hq.ne'
  have h4 : √(qF P) ≠ 0 := Real.sqrt_ne_zero'.2 hq
  exact ((contDiffAt_const (c := (2 : ℝ))).mul h2).div h3 h4

theorem smooth_at (g : G2) (hg : g ∈ gl2Reg) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val := by
  have hq : qF g.val ≠ 0 := by
    rw [← disc_eq]
    exact hg
  have hd : dF g.val ≠ 0 := by
    rw [← det_eq]
    exact det_ne g
  have hfun : (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) =
      fun M => if 0 < qF M then 2 * √(√(dF M ^ 2)) / √(qF M) else 0 := funext char_of
  rw [hfun]
  have hqc : Continuous qF := qF_contDiff.continuous
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hev : ∀ᶠ M in 𝓝 (g.val : Fin 2 → Fin 2 → ℝ), qF M < 0 :=
      Filter.Tendsto.eventually hqc.continuousAt (gt_mem_nhds hneg)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with M hM
    rw [if_neg (not_lt.2 hM.le)]
  · have hev : ∀ᶠ M in 𝓝 (g.val : Fin 2 → Fin 2 → ℝ), 0 < qF M :=
      Filter.Tendsto.eventually hqc.continuousAt (lt_mem_nhds hpos)
    refine (F_contDiffAt _ hd hpos).congr_of_eventuallyEq ?_
    filter_upwards [hev] with M hM
    rw [if_pos hM]

theorem char_smooth (g : G2) (hg : g ∈ gl2Reg) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val ∧
    ContinuousAt (fun x : G2 => gl2PrincipalChar x.val) g := by
  refine ⟨smooth_at g hg, ?_⟩
  have hv : ContinuousAt (fun x : G2 => (x.val : Matrix (Fin 2) (Fin 2) ℝ)) g :=
    Units.continuous_val.continuousAt
  exact (smooth_at g hg).continuousAt.comp_of_eq hv rfl

/-! Part 4 -/

theorem blow_char (t : ℝ) (ht : 0 < t) :
    gl2Disc (negId 2 * Ed t).val = t ^ 4 ∧
      gl2PrincipalChar (negId 2 * Ed t).val = 2 * √(1 + t ^ 2) / t ^ 2 := by
  have hv : (negId 2 * Ed t).val = !![-(1 + t ^ 2), 0; 0, -1] := by
    rw [Units.val_mul, negId_val, Ed_val, neg_one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdisc : gl2Disc (negId 2 * Ed t).val = t ^ 4 := by
    rw [hv, gl2Disc, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    ring
  refine ⟨hdisc, ?_⟩
  have h4 : (0 : ℝ) < t ^ 4 := by positivity
  rw [gl2PrincipalChar, hdisc, if_pos h4, hv, Matrix.det_fin_two_of]
  have h1 : -(1 + t ^ 2) * -1 - 0 * 0 = 1 + t ^ 2 := by ring
  rw [h1, abs_of_pos (by positivity), show t ^ 4 = (t ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

theorem blowup (U : Set G2) (hU : U ∈ 𝓝 (negId 2)) (M : ℝ) :
    ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val := by
  have hγ : Continuous (fun t : ℝ => negId 2 * Ed t) := continuous_const.mul Ed_cont
  have hU' : (fun t : ℝ => negId 2 * Ed t) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply hγ.continuousAt.preimage_mem_nhds
    show U ∈ 𝓝 (negId 2 * Ed 0)
    rw [Ed_zero, mul_one]
    exact hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
  have hM1 : (0 : ℝ) < |M| + 1 := by positivity
  obtain ⟨t, ht0, htε, htM⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ≤ 1 / (|M| + 1) :=
    ⟨min (ε / 2) (1 / (|M| + 1)), lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  have hmem : negId 2 * Ed t ∈ U := by
    have ht : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htε
    exact hball ht
  obtain ⟨hdisc, hchar⟩ := blow_char t ht0
  refine ⟨negId 2 * Ed t, ⟨hmem, ?_⟩, ?_⟩
  · show gl2Disc (negId 2 * Ed t).val ≠ 0
    rw [hdisc]
    positivity
  · rw [hchar]
    have h1 : t * (|M| + 1) ≤ 1 := by rwa [le_div_iff₀ hM1] at htM
    have h2 : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    have h3 : M ≤ |M| := le_abs_self M
    have habs : 0 ≤ |M| := abs_nonneg M
    have ht1 : t ≤ 1 := by nlinarith
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    rw [lt_div_iff₀ ht2]
    nlinarith [mul_le_mul_of_nonneg_right h3 ht2.le, mul_le_mul_of_nonneg_left h1 ht0.le]

theorem not_cont : ¬ ContinuousAt (fun x : G2 => gl2PrincipalChar x.val) (negId 2) := by
  intro h
  have hev : ∀ᶠ x in 𝓝 (negId 2),
      gl2PrincipalChar (x : G2).val < gl2PrincipalChar (negId 2).val + 1 :=
    Filter.Tendsto.eventually h (gt_mem_nhds (lt_add_one _))
  obtain ⟨g, ⟨hgU, -⟩, hg⟩ := blowup _ hev (gl2PrincipalChar (negId 2).val + 1)
  have hgU' : gl2PrincipalChar g.val < gl2PrincipalChar (negId 2).val + 1 := hgU
  exact lt_irrefl _ (hg.trans hgU')

theorem no_cont_ext (f : G2 → ℝ) (hf : ContinuousAt f (negId 2)) (U : Set G2)
    (hU : U ∈ 𝓝 (negId 2)) : ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
  have hev : ∀ᶠ x in 𝓝 (negId 2), f x < f (negId 2) + 1 :=
    Filter.Tendsto.eventually hf (gt_mem_nhds (lt_add_one _))
  obtain ⟨g, ⟨⟨hgU, hgV⟩, hgreg⟩, hg⟩ := blowup _ (Filter.inter_mem hU hev) (f (negId 2) + 1)
  have hgV' : f g < f (negId 2) + 1 := hgV
  exact ⟨g, ⟨hgU, hgreg⟩, ne_of_lt (lt_trans hgV' hg)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_460169.main :=
  ⟨Sol.part1, ⟨Sol.reg_open, Sol.reg_dense, Sol.reg_conj, Sol.negId_not_reg⟩,
    ⟨Sol.char_conj, Sol.char_negmul, Sol.char_smooth⟩,
    ⟨Sol.blowup, Sol.not_cont, Sol.no_cont_ext⟩⟩
