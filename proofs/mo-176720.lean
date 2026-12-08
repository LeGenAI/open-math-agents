import OMAStatements.S_mo_176720

namespace MeanOscillationProof

open OMA.S_mo_176720

private lemma mul_div_self_cancel {a b : ℝ} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [div_eq_mul_inv]
  calc b * (a * b⁻¹) = a * (b * b⁻¹) := by ring
    _ = a * 1 := by rw [mul_inv_cancel₀ hb]
    _ = a := mul_one a

private lemma intervalIntegrable_const_real (c p q : ℝ) :
    IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume p q := by
  simp only [intervalIntegrable_const]

private lemma intervalIntegrable_sub_const {u : ℝ → ℝ}
    (hu : ∀ p q : ℝ, IntervalIntegrable u MeasureTheory.volume p q) (c p q : ℝ) :
    IntervalIntegrable (fun x => u x - c) MeasureTheory.volume p q :=
  (hu p q).sub (intervalIntegrable_const_real c p q)

private lemma intervalIntegrable_abs_sub {u : ℝ → ℝ}
    (hu : ∀ p q : ℝ, IntervalIntegrable u MeasureTheory.volume p q) (c p q : ℝ) :
    IntervalIntegrable (fun x => |u x - c|) MeasureTheory.volume p q := by
  have h : IntervalIntegrable (fun x => ‖u x - c‖) MeasureTheory.volume p q :=
    (intervalIntegrable_sub_const hu c p q).norm
  have heq : (fun x => ‖u x - c‖) = (fun x => |u x - c|) :=
    funext fun x => Real.norm_eq_abs (u x - c)
  rw [← heq]
  exact h

private lemma abs_integral_le {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : IntervalIntegrable f MeasureTheory.volume p q)
    (habs : IntervalIntegrable (fun x => |f x|) MeasureTheory.volume p q) :
    |∫ x in p..q, f x| ≤ ∫ x in p..q, |f x| := by
  have h1 : 0 ≤ ∫ x in p..q, (|f x| - f x) :=
    intervalIntegral.integral_nonneg hpq (fun x _ => sub_nonneg.mpr (le_abs_self (f x)))
  have h1eq : ∫ x in p..q, (|f x| - f x) = (∫ x in p..q, |f x|) - (∫ x in p..q, f x) :=
    intervalIntegral.integral_sub habs hf
  have h2 : 0 ≤ ∫ x in p..q, (|f x| + f x) :=
    intervalIntegral.integral_nonneg hpq (fun x _ => by
      have hneg : -f x ≤ |f x| := by
        rw [← abs_neg (f x)]
        exact le_abs_self (-f x)
      linarith)
  have h2eq : ∫ x in p..q, (|f x| + f x) = (∫ x in p..q, |f x|) + (∫ x in p..q, f x) :=
    intervalIntegral.integral_add habs hf
  rw [h1eq] at h1
  rw [h2eq] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_avg_sub_le {u : ℝ → ℝ}
    (hu : ∀ p q : ℝ, IntervalIntegrable u MeasureTheory.volume p q)
    {p q : ℝ} (hpq : p < q) (c : ℝ) :
    |avg u p q - c| ≤ (q - p)⁻¹ * ∫ x in p..q, |u x - c| := by
  have hpos : 0 < q - p := sub_pos.mpr hpq
  have hne : q - p ≠ 0 := ne_of_gt hpos
  have hc : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume p q :=
    intervalIntegrable_const_real c p q
  have hsub : ∫ x in p..q, (u x - c) = (∫ x in p..q, u x) - (∫ _ in p..q, c) :=
    intervalIntegral.integral_sub (hu p q) hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
  have heq : avg u p q - c = (q - p)⁻¹ * ∫ x in p..q, (u x - c) := by
    unfold avg
    rw [hsub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hint : |∫ x in p..q, (u x - c)| ≤ ∫ x in p..q, |u x - c| :=
    abs_integral_le hpq.le (intervalIntegrable_sub_const hu c p q)
      (intervalIntegrable_abs_sub hu c p q)
  exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)

private lemma avg_abs_sub_le_add {u : ℝ → ℝ}
    (hu : ∀ p q : ℝ, IntervalIntegrable u MeasureTheory.volume p q)
    {p q : ℝ} (hpq : p < q) (c₁ c₂ : ℝ) :
    (q - p)⁻¹ * ∫ x in p..q, |u x - c₁| ≤
      ((q - p)⁻¹ * ∫ x in p..q, |u x - c₂|) + |c₂ - c₁| := by
  have hpos : 0 < q - p := sub_pos.mpr hpq
  have hne : q - p ≠ 0 := ne_of_gt hpos
  have h1 : IntervalIntegrable (fun x => |u x - c₁|) MeasureTheory.volume p q :=
    intervalIntegrable_abs_sub hu c₁ p q
  have h2 : IntervalIntegrable (fun x => |u x - c₂|) MeasureTheory.volume p q :=
    intervalIntegrable_abs_sub hu c₂ p q
  have hc : IntervalIntegrable (fun _ : ℝ => |c₂ - c₁|) MeasureTheory.volume p q :=
    intervalIntegrable_const_real |c₂ - c₁| p q
  have h0 : 0 ≤ ∫ x in p..q, ((|u x - c₂| + |c₂ - c₁|) - |u x - c₁|) :=
    intervalIntegral.integral_nonneg hpq.le (fun x _ => by
      have htri : |u x - c₁| ≤ |u x - c₂| + |c₂ - c₁| := abs_sub_le (u x) c₂ c₁
      linarith)
  have hsub : ∫ x in p..q, ((|u x - c₂| + |c₂ - c₁|) - |u x - c₁|) =
      (∫ x in p..q, (|u x - c₂| + |c₂ - c₁|)) - (∫ x in p..q, |u x - c₁|) :=
    intervalIntegral.integral_sub (h2.add hc) h1
  have hadd : ∫ x in p..q, (|u x - c₂| + |c₂ - c₁|) =
      (∫ x in p..q, |u x - c₂|) + (∫ _ in p..q, |c₂ - c₁|) :=
    intervalIntegral.integral_add h2 hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hadd
  rw [hsub, hadd] at h0
  have hint : ∫ x in p..q, |u x - c₁| ≤ (∫ x in p..q, |u x - c₂|) + (q - p) * |c₂ - c₁| := by
    linarith
  have hmul : (q - p)⁻¹ * ∫ x in p..q, |u x - c₁| ≤
      (q - p)⁻¹ * ((∫ x in p..q, |u x - c₂|) + (q - p) * |c₂ - c₁|) :=
    mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hmul
  exact hmul

private lemma osc_le_two_mul_avg_abs_sub {u : ℝ → ℝ}
    (hu : ∀ p q : ℝ, IntervalIntegrable u MeasureTheory.volume p q)
    {p q : ℝ} (hpq : p < q) (c : ℝ) :
    osc u p q ≤ 2 * ((q - p)⁻¹ * ∫ x in p..q, |u x - c|) := by
  have h1 : osc u p q ≤ ((q - p)⁻¹ * ∫ x in p..q, |u x - c|) + |c - avg u p q| :=
    avg_abs_sub_le_add hu hpq (avg u p q) c
  have h2 : |avg u p q - c| ≤ (q - p)⁻¹ * ∫ x in p..q, |u x - c| :=
    abs_avg_sub_le hu hpq c
  rw [abs_sub_comm c (avg u p q)] at h1
  linarith

private lemma abs_avg_sub_avg_adjacent {u : ℝ → ℝ}
    (hu : ∀ p q : ℝ, IntervalIntegrable u MeasureTheory.volume p q)
    {x h : ℝ} (hh : 0 < h) :
    |avg u (x + h) (x + 2 * h) - avg u x (x + h)| ≤ 2 * osc u x (x + 2 * h) := by
  let μ : ℝ := avg u x (x + 2 * h)
  have hx1 : x < x + h := by linarith
  have hx2 : x + h < x + 2 * h := by linarith
  have h1 : |avg u x (x + h) - μ| ≤ (x + h - x)⁻¹ * ∫ t in x..(x + h), |u t - μ| :=
    abs_avg_sub_le hu hx1 μ
  have h2 : |avg u (x + h) (x + 2 * h) - μ| ≤
      (x + 2 * h - (x + h))⁻¹ * ∫ t in (x + h)..(x + 2 * h), |u t - μ| :=
    abs_avg_sub_le hu hx2 μ
  have hlen1 : x + h - x = h := by ring
  have hlen2 : x + 2 * h - (x + h) = h := by ring
  have hlen3 : x + 2 * h - x = 2 * h := by ring
  rw [hlen1] at h1
  rw [hlen2] at h2
  have htri : |avg u (x + h) (x + 2 * h) - avg u x (x + h)| ≤
      |avg u (x + h) (x + 2 * h) - μ| + |μ - avg u x (x + h)| :=
    abs_sub_le (avg u (x + h) (x + 2 * h)) μ (avg u x (x + h))
  rw [abs_sub_comm μ (avg u x (x + h))] at htri
  have hadj : (∫ t in x..(x + h), |u t - μ|) + (∫ t in (x + h)..(x + 2 * h), |u t - μ|) =
      ∫ t in x..(x + 2 * h), |u t - μ| :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_sub hu μ x (x + h))
      (intervalIntegrable_abs_sub hu μ (x + h) (x + 2 * h))
  have hsum : |avg u (x + h) (x + 2 * h) - avg u x (x + h)| ≤
      h⁻¹ * ∫ t in x..(x + 2 * h), |u t - μ| := by
    calc |avg u (x + h) (x + 2 * h) - avg u x (x + h)|
        ≤ |avg u (x + h) (x + 2 * h) - μ| + |avg u x (x + h) - μ| := htri
      _ ≤ (h⁻¹ * ∫ t in (x + h)..(x + 2 * h), |u t - μ|) +
          (h⁻¹ * ∫ t in x..(x + h), |u t - μ|) := add_le_add h2 h1
      _ = h⁻¹ * ((∫ t in x..(x + h), |u t - μ|) +
          (∫ t in (x + h)..(x + 2 * h), |u t - μ|)) := by ring
      _ = h⁻¹ * ∫ t in x..(x + 2 * h), |u t - μ| := by rw [hadj]
  have h2h : 2 * h ≠ 0 := by linarith
  have hhne : h ≠ 0 := ne_of_gt hh
  have hinv : 2 * (2 * h)⁻¹ = h⁻¹ := by
    have hmul : (2 * (2 * h)⁻¹) * h = 1 := by
      calc (2 * (2 * h)⁻¹) * h = (2 * h) * (2 * h)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h2h
    calc 2 * (2 * h)⁻¹ = (2 * (2 * h)⁻¹) * (h * h⁻¹) := by rw [mul_inv_cancel₀ hhne, mul_one]
      _ = ((2 * (2 * h)⁻¹) * h) * h⁻¹ := by ring
      _ = 1 * h⁻¹ := by rw [hmul]
      _ = h⁻¹ := one_mul h⁻¹
  have hosc : 2 * osc u x (x + 2 * h) = h⁻¹ * ∫ t in x..(x + 2 * h), |u t - μ| := by
    unfold osc
    change 2 * ((x + 2 * h - x)⁻¹ * ∫ t in x..(x + 2 * h), |u t - μ|) =
      h⁻¹ * ∫ t in x..(x + 2 * h), |u t - μ|
    rw [hlen3, ← mul_assoc, hinv]
  rw [← hosc] at hsum
  exact hsum

private lemma abs_sub_zero_le_mul {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ i : ℕ, |f (i + 1) - f i| ≤ C) (i : ℕ) :
    |f i - f 0| ≤ (i : ℝ) * C := by
  induction i with
  | zero =>
    simp only [sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ i ih =>
    have htri : |f (i + 1) - f 0| ≤ |f (i + 1) - f i| + |f i - f 0| :=
      abs_sub_le (f (i + 1)) (f i) (f 0)
    have hstep : |f (i + 1) - f i| ≤ C := hf i
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hcast, add_mul, one_mul]
    linarith

private lemma integral_partition {f : ℝ → ℝ}
    (hf : ∀ p q : ℝ, IntervalIntegrable f MeasureTheory.volume p q)
    (a h : ℝ) (n : ℕ) :
    ∫ t in a..(a + (n : ℝ) * h), f t =
      ∑ i ∈ Finset.range n,
        (∫ t in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), f t) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty,
      intervalIntegral.integral_same]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf a (a + (n : ℝ) * h))
      (hf (a + (n : ℝ) * h) (a + ((n + 1 : ℕ) : ℝ) * h))).symm

theorem main_proof : ∀ (u : ℝ → ℝ), (∀ a b : ℝ, IntervalIntegrable u MeasureTheory.volume a b) →
    ∀ r M : ℝ, 0 < r → 0 ≤ M → (∀ c d : ℝ, c < d → d - c ≤ r → osc u c d ≤ M) →
    ∀ a b : ℝ, a < b → b - a ≤ 1 → osc u a b ≤ (10 + 16 / r) * M := by
  intro u hu r M hr hM hosc a b hab hba
  let k : ℕ := Nat.floor (2 / r)
  let n : ℕ := k + 1
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hk_le : (k : ℝ) ≤ 2 / r :=
    Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le)
  have hn_eq : (n : ℝ) = (k : ℝ) + 1 := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
  have hn_gt : 2 / r < (n : ℝ) := by
    rw [hn_eq]
    exact Nat.lt_floor_add_one (2 / r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let h : ℝ := (b - a) / (n : ℝ)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  have hh_pos : 0 < h := div_pos hba_pos hn_pos
  have hnh : (n : ℝ) * h = b - a := by
    dsimp only [h]
    exact mul_div_self_cancel hn_ne
  have h2h_le : 2 * h ≤ r := by
    have h2lt : 2 < r * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hn_gt hr
      have hcancel : r * (2 / r) = 2 := mul_div_self_cancel hr_ne
      linarith
    have h2le : 2 * (b - a) ≤ r * (n : ℝ) := by linarith
    have hmul2 : (2 * h) * (n : ℝ) ≤ r * (n : ℝ) := by
      have heq : (2 * h) * (n : ℝ) = 2 * (b - a) := by
        calc (2 * h) * (n : ℝ) = 2 * ((n : ℝ) * h) := by ring
          _ = 2 * (b - a) := by rw [hnh]
      linarith
    exact le_of_mul_le_mul_right hmul2 hn_pos
  have hh_le : h ≤ r := by linarith
  let x : ℕ → ℝ := fun i => a + (i : ℝ) * h
  let m : ℕ → ℝ := fun i => avg u (x i) (x (i + 1))
  have hx_succ : ∀ i : ℕ, x (i + 1) = x i + h := by
    intro i
    dsimp only [x]
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hx_succ2 : ∀ i : ℕ, x (i + 2) = x i + 2 * h := by
    intro i
    have h1 : x (i + 2) = x (i + 1) + h := hx_succ (i + 1)
    rw [h1, hx_succ i]
    ring
  have hosc_step : ∀ i : ℕ, osc u (x i) (x (i + 1)) ≤ M := by
    intro i
    apply hosc (x i) (x (i + 1))
    · rw [hx_succ i]; linarith
    · rw [hx_succ i]; linarith
  have hosc_step2 : ∀ i : ℕ, osc u (x i) (x (i + 2)) ≤ M := by
    intro i
    apply hosc (x i) (x (i + 2))
    · rw [hx_succ2 i]; linarith
    · rw [hx_succ2 i]; linarith
  have hm_adj : ∀ i : ℕ, |m (i + 1) - m i| ≤ 2 * M := by
    intro i
    have hadj : |avg u (x i + h) (x i + 2 * h) - avg u (x i) (x i + h)| ≤
        2 * osc u (x i) (x i + 2 * h) :=
      abs_avg_sub_avg_adjacent hu hh_pos
    have hm1 : m (i + 1) = avg u (x i + h) (x i + 2 * h) := by
      dsimp only [m]
      have h2 : x ((i + 1) + 1) = x i + 2 * h := hx_succ2 i
      rw [hx_succ i, h2]
    have hm0 : m i = avg u (x i) (x i + h) := by
      dsimp only [m]
      rw [hx_succ i]
    have hosc2 : osc u (x i) (x i + 2 * h) ≤ M := by
      rw [← hx_succ2 i]
      exact hosc_step2 i
    rw [hm1, hm0]
    linarith
  have hm_diff : ∀ i : ℕ, |m i - m 0| ≤ (i : ℝ) * (2 * M) :=
    abs_sub_zero_le_mul hm_adj
  have hterm : ∀ i ∈ Finset.range n,
      ∫ t in x i..x (i + 1), |u t - m 0| ≤ h * (M + (k : ℝ) * (2 * M)) := by
    intro i hi
    have hilt : i < n := Finset.mem_range.mp hi
    have hile : i ≤ k := Nat.lt_succ_iff.mp hilt
    have hileR : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hile
    have hxi_lt : x i < x (i + 1) := by rw [hx_succ i]; linarith
    have hxi_len : x (i + 1) - x i = h := by rw [hx_succ i]; ring
    have havg : (x (i + 1) - x i)⁻¹ * ∫ t in x i..x (i + 1), |u t - m 0| ≤
        ((x (i + 1) - x i)⁻¹ * ∫ t in x i..x (i + 1), |u t - m i|) + |m i - m 0| :=
      avg_abs_sub_le_add hu hxi_lt (m 0) (m i)
    have hosc_i : (x (i + 1) - x i)⁻¹ * ∫ t in x i..x (i + 1), |u t - m i| ≤ M :=
      hosc_step i
    have hmi_le : |m i - m 0| ≤ (k : ℝ) * (2 * M) :=
      le_trans (hm_diff i) (mul_le_mul_of_nonneg_right hileR (by linarith))
    have hbound : h⁻¹ * ∫ t in x i..x (i + 1), |u t - m 0| ≤ M + (k : ℝ) * (2 * M) := by
      rw [hxi_len] at havg hosc_i
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound hh_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hh_pos), one_mul] at hmul
    exact hmul
  have hpart : ∫ t in a..b, |u t - m 0| =
      ∑ i ∈ Finset.range n, (∫ t in x i..x (i + 1), |u t - m 0|) := by
    have hp := integral_partition (fun p q => intervalIntegrable_abs_sub hu (m 0) p q) a h n
    have hab_eq : a + (n : ℝ) * h = b := by linarith
    rw [hab_eq] at hp
    exact hp
  have hsum : ∫ t in a..b, |u t - m 0| ≤ (b - a) * (M + (k : ℝ) * (2 * M)) := by
    rw [hpart]
    have hs : ∑ i ∈ Finset.range n, (∫ t in x i..x (i + 1), |u t - m 0|) ≤
        ∑ _i ∈ Finset.range n, (h * (M + (k : ℝ) * (2 * M))) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hrhs : (n : ℝ) * (h * (M + (k : ℝ) * (2 * M))) =
        (b - a) * (M + (k : ℝ) * (2 * M)) := by
      rw [← mul_assoc, hnh]
    rw [hrhs] at hs
    exact hs
  have havg_ab : (b - a)⁻¹ * ∫ t in a..b, |u t - m 0| ≤ M + (k : ℝ) * (2 * M) := by
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hba_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hba_ne, one_mul] at hmul
    exact hmul
  have hosc_ab : osc u a b ≤ 2 * ((b - a)⁻¹ * ∫ t in a..b, |u t - m 0|) :=
    osc_le_two_mul_avg_abs_sub hu hab (m 0)
  have hk_mul : (k : ℝ) * (2 * M) ≤ (2 / r) * (2 * M) :=
    mul_le_mul_of_nonneg_right hk_le (by linarith)
  have hfinal : osc u a b ≤ (2 + 8 / r) * M := by
    calc osc u a b ≤ 2 * ((b - a)⁻¹ * ∫ t in a..b, |u t - m 0|) := hosc_ab
      _ ≤ 2 * (M + (k : ℝ) * (2 * M)) :=
        mul_le_mul_of_nonneg_left havg_ab (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ 2 * (M + (2 / r) * (2 * M)) := by linarith
      _ = (2 + 8 / r) * M := by simp only [div_eq_mul_inv]; ring
  have hdiff_nonneg : 0 ≤ (8 + 8 / r) * M := by
    apply mul_nonneg
    · have h8r : 0 < 8 / r := div_pos (by norm_num : (0 : ℝ) < 8) hr
      linarith
    · exact hM
  have hdiff_eq : (10 + 16 / r) * M - (2 + 8 / r) * M = (8 + 8 / r) * M := by
    simp only [div_eq_mul_inv]
    ring
  linarith

end MeanOscillationProof

theorem OMA.solution : type_of% @OMA.S_mo_176720.main := MeanOscillationProof.main_proof
