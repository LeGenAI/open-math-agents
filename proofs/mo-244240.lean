import OMAStatements.S_mo_244240

namespace KeplerLevelSetProof

open OMA.S_mo_244240

private abbrev Phase := ℝ × ℝ × ℝ × ℝ

private noncomputable def radius (z : Phase) : ℝ :=
  Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)

private noncomputable def momentumSq (z : Phase) : ℝ :=
  z.2.2.1 ^ 2 + z.2.2.2 ^ 2

private noncomputable def angular (z : Phase) : ℝ :=
  z.1 * z.2.2.2 - z.2.1 * z.2.2.1

private theorem mem_levelSet_iff {E l : ℝ} {z : Phase} :
    z ∈ levelSet E l ↔ (momentumSq z / 2 - E) * radius z = 1 ∧ angular z = l := by
  change ((z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ momentumSq z / 2 - 1 / radius z = E ∧
    angular z = l) ↔ (momentumSq z / 2 - E) * radius z = 1 ∧ angular z = l
  constructor
  · rintro ⟨hq, henergy, hangular⟩
    have hr : 0 < radius z := by
      change 0 < Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)
      apply Real.sqrt_pos.mpr
      rcases hq with h₁ | h₂
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    have hdiv : momentumSq z / 2 - E = 1 / radius z := by
      linarith only [henergy]
    exact ⟨(eq_div_iff hr.ne').mp hdiv, hangular⟩
  · rintro ⟨henergy, hangular⟩
    have hr : radius z ≠ 0 := by
      intro hzero
      simp only [hzero, mul_zero, zero_ne_one] at henergy
    have hdiv := (eq_div_iff hr).mpr henergy
    refine ⟨?_, by linarith only [hdiv], hangular⟩
    by_cases h₁ : z.1 = 0
    · right
      intro h₂
      apply hr
      simp only [radius, h₁, h₂, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_zero]
    · exact Or.inl h₁

private theorem level_closed (E l : ℝ) : IsClosed (levelSet E l) := by
  have hset : levelSet E l =
      {z : Phase | (momentumSq z / 2 - E) * radius z = 1} ∩ {z : Phase | angular z = l} := by
    apply Set.ext
    intro z
    exact mem_levelSet_iff (z := z)
  have hs : Continuous (fun z : Phase => z.2) := continuous_snd
  have h₁ : Continuous (fun z : Phase => z.1) := continuous_fst
  have h₂ : Continuous (fun z : Phase => z.2.1) := hs.fst
  have h₃ : Continuous (fun z : Phase => z.2.2.1) := hs.snd.fst
  have h₄ : Continuous (fun z : Phase => z.2.2.2) := hs.snd.snd
  have hr : Continuous radius := ((h₁.pow 2).add (h₂.pow 2)).sqrt
  have hp : Continuous momentumSq := (h₃.pow 2).add (h₄.pow 2)
  have ha : Continuous angular := (h₁.mul h₄).sub (h₂.mul h₃)
  have he : Continuous (fun z : Phase => (momentumSq z / 2 - E) * radius z) :=
    ((hp.div_const 2).sub continuous_const).mul hr
  rw [hset]
  exact (isClosed_eq he (continuous_const (y := (1 : ℝ)))).inter
    (isClosed_eq ha (continuous_const (y := l)))

private theorem level_bounds {E l : ℝ} (hE : E < 0) (hl : l ≠ 0)
    {z : Phase} (hz : z ∈ levelSet E l) :
    radius z ≤ 1 / (-E) ∧ momentumSq z ≤ 2 / (l ^ 2 / 2) := by
  obtain ⟨henergy, hangular⟩ := mem_levelSet_iff.mp hz
  have hr : 0 ≤ radius z := Real.sqrt_nonneg (z.1 ^ 2 + z.2.1 ^ 2)
  have hp : 0 ≤ momentumSq z := add_nonneg (sq_nonneg z.2.2.1) (sq_nonneg z.2.2.2)
  have hpr : momentumSq z * radius z ≤ 2 := by
    nlinarith only [henergy, mul_nonpos_of_nonpos_of_nonneg hE.le hr]
  have hqBound : radius z ≤ 1 / (-E) := by
    apply (le_div_iff₀ (neg_pos.mpr hE)).mpr
    nlinarith only [henergy, mul_nonneg hp hr]
  have hrSq : radius z ^ 2 = z.1 ^ 2 + z.2.1 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2.1))
  have hlSq : l ^ 2 ≤ radius z ^ 2 * momentumSq z := by
    rw [← hangular, hrSq]
    unfold angular momentumSq
    nlinarith only [sq_nonneg (z.1 * z.2.2.1 + z.2.1 * z.2.2.2)]
  have hrLower : l ^ 2 / 2 ≤ radius z := by
    nlinarith only [hlSq, mul_le_mul_of_nonneg_left hpr hr]
  have hlPos : 0 < l ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hl) (by norm_num)
  exact ⟨hqBound, (le_div_iff₀ hlPos).mpr ((mul_le_mul_of_nonneg_left hrLower hp).trans hpr)⟩

private theorem coord_abs_bounds {x y B : ℝ} (h : x ^ 2 + y ^ 2 ≤ B) :
    |x| ≤ Real.sqrt B ∧ |y| ≤ Real.sqrt B := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg y)).trans h)
  · rw [← Real.sqrt_sq_eq_abs y]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg x)).trans h)

private theorem level_bounded {E l : ℝ} (hE : E < 0) (hl : l ≠ 0) :
    Bornology.IsBounded (levelSet E l) := by
  let qMax : ℝ := 1 / (-E)
  let pMax : ℝ := Real.sqrt (2 / (l ^ 2 / 2))
  refine (Metric.isBounded_iff_subset_closedBall (0 : Phase)).mpr ⟨max qMax pMax, ?_⟩
  intro z hz
  obtain ⟨hq, hp⟩ := level_bounds hE hl hz
  have hqCoords : |z.1| ≤ radius z ∧ |z.2.1| ≤ radius z :=
    coord_abs_bounds (x := z.1) (y := z.2.1) le_rfl
  have hpCoords : |z.2.2.1| ≤ pMax ∧ |z.2.2.2| ≤ pMax :=
    coord_abs_bounds (x := z.2.2.1) (y := z.2.2.2) hp
  have hqMax : radius z ≤ max qMax pMax := hq.trans (le_max_left qMax pMax)
  have hpMax : pMax ≤ max qMax pMax := le_max_right qMax pMax
  simp only [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs]
  exact ⟨hqCoords.1.trans hqMax, hqCoords.2.trans hqMax,
    hpCoords.1.trans hpMax, hpCoords.2.trans hpMax⟩

private theorem exists_level_point {E l R : ℝ} (hE : 0 ≤ E) (hR : 0 < R)
    (hlR : l ^ 2 ≤ R) : ∃ z ∈ levelSet E l, z.1 = R := by
  have hratio : (l / R) ^ 2 ≤ 1 / R := by
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hR.ne') hR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlR hR.le]
  let a : ℝ := 2 * E + 2 * (1 / R) - (l / R) ^ 2
  have ha : 0 ≤ a := by
    dsimp only [a]
    linarith only [hE, hratio, div_nonneg zero_le_one hR.le]
  refine ⟨(R, 0, Real.sqrt a, l / R), ?_, rfl⟩
  change (R ≠ 0 ∨ (0 : ℝ) ≠ 0) ∧
    ((Real.sqrt a) ^ 2 + (l / R) ^ 2) / 2 - 1 / Real.sqrt (R ^ 2 + (0 : ℝ) ^ 2) = E ∧
    R * (l / R) - (0 : ℝ) * Real.sqrt a = l
  refine ⟨Or.inl hR.ne', ?_, ?_⟩
  · rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hR.le, Real.sq_sqrt ha]
    dsimp only [a]
    ring
  · rw [zero_mul, sub_zero, mul_div_cancel₀ l hR.ne']

private theorem noncompact_of_nonneg {E l : ℝ} (hE : 0 ≤ E) : ¬ IsCompact (levelSet E l) := by
  intro hc
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Phase)).mp hc.isBounded
  let R : ℝ := max B (l ^ 2) + 1
  have hBR : B < R := (le_max_left B (l ^ 2)).trans_lt (lt_add_one _)
  have hlR : l ^ 2 < R := (le_max_right B (l ^ 2)).trans_lt (lt_add_one _)
  have hR : 0 < R := (sq_nonneg l).trans_lt hlR
  obtain ⟨z, hz, hz₁⟩ := exists_level_point hE hR hlR.le
  have hzB : ‖z‖ ≤ B := mem_closedBall_zero_iff.mp (hB hz)
  have hRB : R ≤ B := by
    simpa only [Real.norm_eq_abs, hz₁, abs_of_pos hR] using (norm_fst_le z).trans hzB
  exact (not_lt_of_ge hRB) hBR

theorem main_proof : ∀ E l : ℝ, l ≠ 0 → (IsCompact (levelSet E l) ↔ E < 0) := by
  intro E l hl
  constructor
  · intro hc
    by_contra hE
    exact noncompact_of_nonneg (not_lt.mp hE) hc
  · intro hE
    exact Metric.isCompact_of_isClosed_isBounded (level_closed E l) (level_bounded hE hl)

end KeplerLevelSetProof

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := KeplerLevelSetProof.main_proof
