import OMAStatements.S_mo_229620_c2

namespace OMA.S_mo_229620_c2

open MeasureTheory Filter Topology

private noncomputable def gap (x : ℝ) (n : ℕ) : ℝ :=
  |(n : ℝ) * x - round ((n : ℝ) * x)|

private noncomputable def rootTerm (x : ℝ) (n : ℕ) : ℝ :=
  gap x n ^ (1 / (n : ℝ))

private noncomputable def rate (x : ℝ) (n : ℕ) : ℝ :=
  -Real.log (gap x n) / (n : ℝ)

variable {x : ℝ}

private lemma gap_nonneg (x : ℝ) (n : ℕ) : 0 ≤ gap x n :=
  abs_nonneg ((n : ℝ) * x - round ((n : ℝ) * x))

private lemma gap_le_one (x : ℝ) (n : ℕ) : gap x n ≤ 1 :=
  le_trans (abs_sub_round ((n : ℝ) * x)) (by norm_num)

private lemma gap_pos (hx : Irrational x) {n : ℕ} (hn : 0 < n) : 0 < gap x n :=
  abs_pos.mpr (sub_ne_zero.mpr ((hx.natCast_mul hn.ne').ne_int (round ((n : ℝ) * x))))

private lemma rate_nonneg (x : ℝ) (n : ℕ) : 0 ≤ rate x n :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (gap_nonneg x n) (gap_le_one x n)))
    (Nat.cast_nonneg n)

-- The upper bound holds even at index zero. Thus a liminf of one gives convergence.
private lemma roots_tendsto (h : R x = 1) : Tendsto (rootTerm x) atTop (𝓝 1) := by
  change liminf (rootTerm x) atTop = 1 at h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rw [← h] at ha
    have hb : ∀ᶠ n in atTop, 0 ≤ rootTerm x n :=
      Eventually.of_forall fun n => Real.rpow_nonneg (gap_nonneg x n) (1 / (n : ℝ))
    exact eventually_lt_of_lt_liminf ha (isBoundedUnder_of_eventually_ge hb)
  · intro a ha
    refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ ha
    exact Real.rpow_le_one (gap_nonneg x n) (gap_le_one x n)
      (by positivity : 0 ≤ 1 / (n : ℝ))

private lemma rate_of_radius (hx : Irrational x) (h : R x = 1) :
    Tendsto (rate x) atTop (𝓝 0) := by
  have hl := ((roots_tendsto h).log one_ne_zero).neg
  rw [Real.log_one, neg_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change -Real.log (rootTerm x n) = rate x n
  rw [rootTerm, Real.log_rpow (gap_pos hx hn), rate, mul_comm (1 / (n : ℝ)),
    mul_one_div, neg_div]

private lemma radius_of_rate (hx : Irrational x) (h : Tendsto (rate x) atTop (𝓝 0)) :
    R x = 1 := by
  have he := h.neg.rexp
  rw [neg_zero, Real.exp_zero] at he
  suffices ht : Tendsto (rootTerm x) atTop (𝓝 1) from ht.liminf_eq
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change Real.exp (-(rate x n)) = rootTerm x n
  rw [rootTerm, Real.rpow_def_of_pos (gap_pos hx hn), rate, neg_div, neg_neg, mul_one_div]

private lemma scaled_error (x a : ℝ) {b : ℝ} (hb : 0 < b) :
    |b * x - a| = b * |x - a / b| := by
  calc
    _ = |b * (x - a / b)| := by rw [mul_sub, mul_div_cancel₀ a hb.ne']
    _ = _ := by rw [abs_mul, abs_of_pos hb]

-- A single failed Liouville exponent gives a uniform lower bound for the gaps.
private lemma polynomial_bound (hx : Irrational x) (hl : ¬ Liouville x) :
    ∃ m : ℕ, ∀ n : ℕ, 1 < n → 1 / (n : ℝ) ^ m ≤ gap x n := by
  unfold Liouville at hl
  obtain ⟨m, hm⟩ := not_forall.mp hl
  refine ⟨m, ?_⟩
  intro n hn
  let a := round ((n : ℝ) * x)
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn.le
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have h : 1 / (n : ℝ) ^ m ≤ |x - (a : ℝ) / n| := by
    apply le_of_not_gt
    intro hlt
    refine hm ⟨a, (n : ℤ), ?_, hx.ne_rational a (n : ℤ), ?_⟩
    · exact Nat.one_lt_cast.mpr hn
    · rw [Int.cast_natCast]
      exact hlt
  change 1 / (n : ℝ) ^ m ≤ |(n : ℝ) * x - (a : ℝ)|
  rw [scaled_error x _ hn0]
  have hmul := mul_le_mul_of_nonneg_right hn1 (abs_nonneg (x - (a : ℝ) / n))
  rw [one_mul] at hmul
  exact le_trans h hmul

private lemma rate_le_log {n m : ℕ} (hn : 0 < n) (hb : 1 / (n : ℝ) ^ m ≤ gap x n) :
    rate x n ≤ (m : ℝ) * (Real.log (n : ℝ) / n) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := Real.log_le_log (by positivity : 0 < 1 / (n : ℝ) ^ m) hb
  rw [one_div, Real.log_inv, Real.log_pow] at h
  rw [rate, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn0.le

private lemma radius_of_not_liouville (hx : Irrational x) (hl : ¬ Liouville x) :
    R x = 1 := by
  obtain ⟨m, hm⟩ := polynomial_bound hx hl
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := ht.const_mul (m : ℝ)
  rw [mul_zero] at hu
  apply radius_of_rate hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (rate_nonneg x)) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  exact rate_le_log (n := n) (by omega) (hm n hn)

private lemma radius_ae : ∀ᵐ x : ℝ, R x = 1 := by
  have hi : ∀ᵐ x : ℝ, Irrational x :=
    (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  filter_upwards [hi, ae_not_liouville] with x hx hl
  exact radius_of_not_liouville hx hl

private noncomputable def cfNum (x : ℝ) (k : ℕ) : ℝ :=
  (GenContFract.of x).nums k

private noncomputable def cfDen (x : ℝ) (k : ℕ) : ℝ :=
  (GenContFract.of x).dens k

private noncomputable def growth (x : ℝ) (k : ℕ) : ℝ :=
  Real.log (cfDen x (k + 1)) / cfDen x k

private lemma not_terminated (hx : Irrational x) (k : ℕ) :
    ¬ (GenContFract.of x).TerminatedAt k := by
  intro hk
  have ht : (GenContFract.of x).Terminates := ⟨k, hk⟩
  obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat x).mp ht
  exact hx.ne_rat q hq

private lemma den_step (x : ℝ) (k : ℕ) : cfDen x k ≤ cfDen x (k + 1) :=
  GenContFract.of_den_mono (v := x) (n := k)

private lemma den_one (x : ℝ) (k : ℕ) : 1 ≤ cfDen x k := by
  induction k with
  | zero => exact le_of_eq (GenContFract.zeroth_den_eq_one (g := GenContFract.of x)).symm
  | succ k ih => exact le_trans ih (den_step x k)

private lemma den_pos (x : ℝ) (k : ℕ) : 0 < cfDen x k :=
  lt_of_lt_of_le zero_lt_one (den_one x k)

private lemma den_tendsto (hx : Irrational x) : Tendsto (cfDen x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with k hk
  have hf : k ≤ Nat.fib (k + 1) :=
    le_trans (by omega : k ≤ k + 1) (Nat.le_fib_self (by omega))
  calc
    (k : ℝ) ≤ (Nat.fib (k + 1) : ℝ) := Nat.cast_le.mpr hf
    _ ≤ cfDen x k := GenContFract.succ_nth_fib_le_of_nth_den
      (v := x) (n := k) (Or.inr (not_terminated hx (k - 1)))

-- Mathlib computes the continuants in the ambient field. Track integer witnesses
-- through two consecutive entries of the recurrence, starting at (1,0) and (⌊x⌋,1).
private def integralAux (x : ℝ) (k : ℕ) : Prop :=
  ∃ p q : ℤ, (GenContFract.of x).contsAux k = ⟨(p : ℝ), (q : ℝ)⟩

private lemma integral_step (hx : Irrational x) (k : ℕ)
    (h₀ : integralAux x k) (h₁ : integralAux x (k + 1)) : integralAux x (k + 2) := by
  unfold integralAux at h₀ h₁ ⊢
  obtain ⟨p, q, hpq⟩ := h₀
  obtain ⟨r, s, hrs⟩ := h₁
  have hn : (GenContFract.of x).s.get? k ≠ none := not_terminated hx k
  obtain ⟨gp, hg⟩ : ∃ gp, (GenContFract.of x).s.get? k = some gp :=
    Option.ne_none_iff_exists'.mp hn
  obtain ⟨ha, z, hb⟩ := GenContFract.of_partNum_eq_one_and_exists_int_partDen_eq hg
  refine ⟨z * r + p, z * s + q, ?_⟩
  rw [GenContFract.contsAux_recurrence hg hpq hrs, ha, hb]
  simp only [Int.cast_add, Int.cast_mul, one_mul]

private lemma integral_consecutive (hx : Irrational x) (k : ℕ) :
    integralAux x k ∧ integralAux x (k + 1) := by
  induction k with
  | zero =>
    constructor
    · refine ⟨1, 0, ?_⟩
      rw [GenContFract.zeroth_contAux_eq_one_zero, Int.cast_one, Int.cast_zero]
    · change integralAux x 1
      refine ⟨⌊x⌋, 1, ?_⟩
      rw [GenContFract.first_contAux_eq_h_one, GenContFract.of_h_eq_floor, Int.cast_one]
  | succ k ih => exact ⟨ih.2, integral_step hx k ih.1 ih.2⟩

private lemma integral_continuants (hx : Irrational x) (k : ℕ) :
    (∃ p : ℤ, cfNum x k = (p : ℝ)) ∧ (∃ q : ℤ, cfDen x k = (q : ℝ)) := by
  obtain ⟨p, q, h⟩ := (integral_consecutive hx k).2
  refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · rw [cfNum, GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, h]
  · rw [cfDen, GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, h]

private lemma natural_den (hx : Irrational x) (k : ℕ) :
    ∃ n : ℕ, cfDen x k = (n : ℝ) := by
  obtain ⟨q, hq⟩ := (integral_continuants hx k).2
  refine ⟨q.natAbs, ?_⟩
  rw [Nat.cast_natAbs, Int.cast_abs, ← hq, abs_of_pos (den_pos x k)]

private lemma convergent_error (hx : Irrational x) (k : ℕ) :
    |cfDen x k * x - cfNum x k| ≤ 1 / cfDen x (k + 1) := by
  have h : |x - cfNum x k / cfDen x k| ≤ 1 / (cfDen x k * cfDen x (k + 1)) :=
    GenContFract.abs_sub_convs_le (not_terminated hx k)
  have hq := den_pos x k
  rw [scaled_error x _ hq]
  calc
    _ ≤ cfDen x k * (1 / (cfDen x k * cfDen x (k + 1))) :=
      mul_le_mul_of_nonneg_left h hq.le
    _ = _ := by rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hq.ne']

private lemma to_zero_of_upper {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n < ε) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, h⟩
  intro a ha
  exact Eventually.of_forall fun n => lt_of_lt_of_le ha (hu n)

private lemma gap_at_den (hx : Irrational x) {k n : ℕ} (he : cfDen x k = (n : ℝ)) :
    gap x n ≤ 1 / cfDen x (k + 1) := by
  obtain ⟨p, hp⟩ := (integral_continuants hx k).1
  have h := convergent_error hx k
  rw [he, hp] at h
  exact le_trans (round_le ((n : ℝ) * x) p) h

private lemma growth_le_rate (hx : Irrational x) {k n : ℕ} (he : cfDen x k = (n : ℝ)) :
    growth x k ≤ rate x n := by
  have hn := den_pos x k
  rw [he] at hn
  have h := Real.log_le_log (gap_pos hx (Nat.cast_pos.mp hn)) (gap_at_den hx he)
  rw [one_div, Real.log_inv] at h
  rw [growth, he, rate]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le

private lemma growth_of_radius (hx : Irrational x) (h : R x = 1) :
    Tendsto (growth x) atTop (𝓝 0) := by
  apply to_zero_of_upper
  · intro k
    exact div_nonneg (Real.log_nonneg (den_one x (k + 1))) (den_pos x k).le
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp (rate_of_radius hx h)).2 ε hε)
  filter_upwards [(den_tendsto hx).eventually_ge_atTop (N : ℝ)] with k hk
  obtain ⟨n, he⟩ := natural_den hx k
  rw [he] at hk
  exact lt_of_le_of_lt (growth_le_rate hx he) (hN n (Nat.cast_le.mp hk))

-- For a candidate a/n, the cross product with a convergent is an integer.
private lemma cross_bound (hx : Irrational x) (k n : ℕ) (a : ℤ)
    (hne : (n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k ≠ 0) :
    1 ≤ |(n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k| := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := integral_continuants hx k
  let z : ℤ := (n : ℤ) * p - a * q
  have he : (n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k = (z : ℝ) := by
    simp only [hp, hq, z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [he] at hne ⊢
  have hz : z ≠ 0 := Int.cast_ne_zero.mp hne
  have hh := (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs hz)
  rw [Int.cast_one, Int.cast_abs] at hh
  exact hh

private lemma determinant_eq (hx : Irrational x) (k : ℕ) :
    cfNum x k * cfDen x (k + 1) - cfDen x k * cfNum x (k + 1) = (-1 : ℝ) ^ (k + 1) :=
  SimpContFract.determinant (s := SimpContFract.of x) (n := k) (not_terminated hx k)

-- If the next cross product vanished, the determinant would make n an
-- integer multiple of the next denominator. Take absolute values to remove the sign.
private lemma cross_identity (hx : Irrational x) (k n : ℕ) (a : ℤ)
    (hn : 0 < (n : ℝ))
    (he : (n : ℝ) * cfNum x (k + 1) - (a : ℝ) * cfDen x (k + 1) = 0) :
    (n : ℝ) = |(n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k| * cfDen x (k + 1) := by
  have hprod : (n : ℝ) * (-1 : ℝ) ^ (k + 1) =
      ((n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k) * cfDen x (k + 1) := by
    rw [← determinant_eq hx k]
    calc
      _ = ((n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k) * cfDen x (k + 1) -
          cfDen x k * ((n : ℝ) * cfNum x (k + 1) - (a : ℝ) * cfDen x (k + 1)) := by ring
      _ = _ := by rw [he, mul_zero, sub_zero]
  calc
    (n : ℝ) = |(n : ℝ) * (-1 : ℝ) ^ (k + 1)| := by
      rw [abs_mul, abs_of_pos hn, abs_neg_one_pow, mul_one]
    _ = _ := by rw [hprod, abs_mul, abs_of_pos (den_pos x (k + 1))]

private lemma cross_large (hx : Irrational x) (k n : ℕ) (a : ℤ)
    (hn : 0 < (n : ℝ)) (hlt : (n : ℝ) < cfDen x (k + 1)) :
    1 ≤ |(n : ℝ) * cfNum x (k + 1) - (a : ℝ) * cfDen x (k + 1)| := by
  apply cross_bound hx
  intro he
  have hid := cross_identity hx k n a hn he
  have hne : (n : ℝ) * cfNum x k - (a : ℝ) * cfDen x k ≠ 0 := by
    intro hz
    rw [hz, abs_zero, zero_mul] at hid
    exact hn.ne' hid
  have hm := mul_le_mul_of_nonneg_right (cross_bound hx k n a hne) (den_pos x (k + 1)).le
  rw [one_mul, ← hid] at hm
  exact hlt.not_ge hm

private lemma cross_upper (x a p : ℝ) {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    |t * p - a * q| ≤ q * |t * x - a| + t * |q * x - p| := by
  have he : t * p - a * q = q * (t * x - a) + t * (p - q * x) := by ring
  calc
    _ = |q * (t * x - a) + t * (p - q * x)| := by rw [he]
    _ ≤ |q * (t * x - a)| + |t * (p - q * x)| := abs_add_le _ _
    _ = _ := by
      rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos ht, abs_sub_comm p (q * x)]

-- As soon as the denominator is at least 2n, the error of its convergent,
-- multiplied by n, accounts for at most half of the integer lower bound.
private lemma half_error (hx : Irrational x) (j n : ℕ)
    (hu : 2 * (n : ℝ) ≤ cfDen x j) :
    (n : ℝ) * |cfDen x j * x - cfNum x j| ≤ 1 / 2 := by
  have h := mul_le_mul_of_nonneg_left (convergent_error hx j) (Nat.cast_nonneg n)
  rw [mul_one_div] at h
  refine le_trans h ((div_le_iff₀ (den_pos x (j + 1))).mpr ?_)
  linarith only [hu, den_step x j]

private lemma gap_lower (hx : Irrational x) (k n : ℕ) (hn : 0 < (n : ℝ))
    (hu : 2 * (n : ℝ) ≤ cfDen x (k + 1)) :
    1 / (2 * cfDen x (k + 1)) ≤ gap x n := by
  let a := round ((n : ℝ) * x)
  have hq := den_pos x (k + 1)
  have h₁ := cross_large hx k n a hn (by linarith only [hn, hu])
  have h₂ : 1 ≤ cfDen x (k + 1) * gap x n +
      (n : ℝ) * |cfDen x (k + 1) * x - cfNum x (k + 1)| :=
    le_trans h₁ (cross_upper x (a : ℝ) (cfNum x (k + 1)) hn hq)
  apply (div_le_iff₀' (by positivity : 0 < 2 * cfDen x (k + 1))).mpr
  rw [mul_assoc]
  linarith only [h₂, half_error hx (k + 1) n hu]

private lemma log_gap_upper {d q : ℝ} (hq : 2 ≤ q) (hd : 1 / (2 * q) ≤ d) :
    -Real.log d ≤ 2 * Real.log q := by
  have hq0 : 0 < q := by linarith
  have h := Real.log_le_log (by positivity : 0 < 1 / (2 * q)) hd
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hq0.ne'] at h
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq
  linarith only [h, h₂]

private lemma rate_small (hx : Irrational x) {ε : ℝ} (hε : 0 < ε) (k n : ℕ)
    (hn : 1 ≤ (n : ℝ)) (hl : cfDen x k < 2 * (n : ℝ))
    (hu : 2 * (n : ℝ) ≤ cfDen x (k + 1)) (hg : growth x k < ε / 4) :
    rate x n < ε := by
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hq : 2 ≤ cfDen x (k + 1) := by linarith only [hn, hu]
  have hd := log_gap_upper hq (gap_lower hx k n hn0 hu)
  unfold growth at hg
  have hlog : Real.log (cfDen x (k + 1)) < ε / 4 * cfDen x k :=
    (div_lt_iff₀ (den_pos x k)).mp hg
  have hm := mul_le_mul_of_nonneg_left hl.le hε.le
  unfold rate
  apply (div_lt_iff₀ hn0).mpr
  linarith only [hd, hlog, hm]

-- Find the crossing after any prescribed index K. No strict increase is needed.
private lemma den_crossing (hx : Irrational x) (K : ℕ) {t : ℝ} (ht : cfDen x K < t) :
    ∃ k : ℕ, K ≤ k ∧ cfDen x k < t ∧ t ≤ cfDen x (k + 1) := by
  by_contra h
  have hall : ∀ j : ℕ, K ≤ j → cfDen x j < t := by
    intro j hj
    induction hj with
    | refl => exact ht
    | @step i hi ih =>
      exact lt_of_not_ge fun hge => h ⟨i, hi, ih, hge⟩
  obtain ⟨j, hj, hge⟩ :=
    ((eventually_ge_atTop K).and ((den_tendsto hx).eventually_ge_atTop t)).exists
  exact (hall j hj).not_ge hge

private lemma rate_of_growth (hx : Irrational x) (h : Tendsto (growth x) atTop (𝓝 0)) :
    Tendsto (rate x) atTop (𝓝 0) := by
  apply to_zero_of_upper (rate_nonneg x)
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.mp h).2 (ε / 4) (by positivity))
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (cfDen x K)] with n hn
  have hn1 : 1 ≤ (n : ℝ) := le_trans (den_one x K) hn
  have hlt : cfDen x K < 2 * (n : ℝ) := by linarith only [hn, hn1]
  obtain ⟨k, hk, hl, hu⟩ := den_crossing hx K hlt
  exact rate_small hx hε k n hn1 hl hu (hK k hk)

theorem main_proof : (∀ᵐ ω : ℝ, R ω = 1) ∧
    ∀ ω : ℝ, Irrational ω → (R ω = 1 ↔ Tendsto (fun k : ℕ =>
      Real.log ((GenContFract.of ω).dens (k + 1)) / (GenContFract.of ω).dens k) atTop (𝓝 0)) := by
  refine ⟨radius_ae, ?_⟩
  intro ω hω
  change R ω = 1 ↔ Tendsto (growth ω) atTop (𝓝 0)
  exact ⟨growth_of_radius hω, fun h => radius_of_rate hω (rate_of_growth hω h)⟩

end OMA.S_mo_229620_c2

theorem OMA.solution : type_of% @OMA.S_mo_229620_c2.main := OMA.S_mo_229620_c2.main_proof
