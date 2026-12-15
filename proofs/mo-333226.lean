import OMAStatements.S_mo_333226

namespace KaramataProof

open OMA.S_mo_333226
open Filter
open scoped Topology

noncomputable def mass (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * ∑' i, a i * x ^ i

noncomputable def weighted (a : ℕ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * ∑' i, a i * x ^ i * g (x ^ i)

lemma approach : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
  tendsto_id'.2 nhdsWithin_le_nhds

lemma power_approach (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ (n + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [one_pow] using approach.pow (n + 1)
  · filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact pow_lt_one₀ hx.1 hx.2 (Nat.succ_ne_zero n)

lemma geom_limit (n : ℕ) :
    Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j)
      (𝓝[<] 1) (𝓝 ((n : ℝ) + 1)) := by
  have h := tendsto_finsetSum (f := fun (j : ℕ) (x : ℝ) => x ^ j)
    (a := fun j => (1 : ℝ) ^ j) (Finset.range (n + 1)) (fun j _ => approach.pow j)
  simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_add_one] using h

lemma monomial_identity (a : ℕ → ℝ) (n : ℕ) (c x : ℝ)
    (hd : (∑ j ∈ Finset.range (n + 1), x ^ j) ≠ 0) :
    c * (mass a (x ^ (n + 1)) / (∑ j ∈ Finset.range (n + 1), x ^ j)) =
      weighted a (fun t => c * t ^ n) x := by
  have hs : (∑' i, a i * x ^ i * (c * (x ^ i) ^ n)) =
      c * ∑' i, a i * (x ^ (n + 1)) ^ i := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [pow_right_comm x (n + 1) i, pow_succ]
    ring
  unfold mass weighted
  rw [hs, ← geom_sum_mul_neg x (n + 1), mul_assoc _ (1 - x) _,
    mul_div_cancel_left₀ _ hd]
  ring

lemma monomial_limit {a : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto (mass a) (𝓝[<] 1) (𝓝 L)) (n : ℕ) (c : ℝ) :
    Tendsto (weighted a (fun t => c * t ^ n)) (𝓝[<] 1)
      (𝓝 (L * ∫ t in (0 : ℝ)..1, c * t ^ n)) := by
  have hd : (n : ℝ) + 1 ≠ 0 := by positivity
  have h := ((hL.comp (power_approach n)).div (geom_limit n) hd).const_mul c
  have hi : L * (∫ t in (0 : ℝ)..1, c * t ^ n) = c * (L / ((n : ℝ) + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero]
    ring
  rw [hi]
  refine h.congr' ?_
  filter_upwards [(geom_limit n).eventually_ne hd] with x hx
  exact monomial_identity a n c x hx

lemma power_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) :
    x ^ i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2.le⟩

lemma weighted_summable {a : ℕ → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hs : Summable (fun i => a i * x ^ i))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Summable (fun i => a i * x ^ i * g (x ^ i)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Summable.of_norm_bounded (hs.mul_right C) ?_
  intro i
  change ‖a i * x ^ i * g (x ^ i)‖ ≤ a i * x ^ i * C
  have hi := mul_nonneg (ha i) (pow_nonneg hx.1 i)
  have hb := hC (x ^ i) (power_mem hx i)
  rw [Real.norm_eq_abs] at hb
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left hb hi

lemma weighted_add {a : ℕ → ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Summable (fun i => a i * x ^ i * f (x ^ i)))
    (hg : Summable (fun i => a i * x ^ i * g (x ^ i))) :
    weighted a f x + weighted a g x = weighted a (fun t => f t + g t) x := by
  simp only [weighted, mul_add]
  rw [hf.tsum_add hg, mul_add]

lemma weighted_add_limit {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfl : Tendsto (weighted a f) (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, f t)))
    (hgl : Tendsto (weighted a g) (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, g t))) :
    Tendsto (weighted a (fun t => f t + g t)) (𝓝[<] 1)
      (𝓝 (L * ∫ t in (0 : ℝ)..1, f t + g t)) := by
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1), mul_add]
  refine (hfl.add hgl).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hsf := weighted_summable (a := a) (g := f) (x := x) ha hx (hs x hx) hf.continuousOn
  have hsg := weighted_summable (a := a) (g := g) (x := x) ha hx (hs x hx) hg.continuousOn
  exact weighted_add (a := a) (f := f) (g := g) (x := x) hsf hsg

lemma polynomial_limit {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (hL : Tendsto (mass a) (𝓝[<] 1) (𝓝 L)) (p : Polynomial ℝ) :
    Tendsto (weighted a (fun t => p.eval t)) (𝓝[<] 1)
      (𝓝 (L * ∫ t in (0 : ℝ)..1, p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact weighted_add_limit (a := a) (L := L) ha hs (fun t => p.eval t)
      (fun t => q.eval t) p.continuous q.continuous hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact monomial_limit hL n c

lemma weighted_dist {a : ℕ → ℝ} {g f : ℝ → ℝ} {x δ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hs : Summable (fun i => a i * x ^ i))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - f t| ≤ δ) :
    dist (weighted a g x) (weighted a f x) ≤ mass a x * δ := by
  have hg' := weighted_summable ha hx hs hg
  have hf' := weighted_summable ha hx hs hf
  have hb : ‖(∑' i, a i * x ^ i * g (x ^ i)) - (∑' i, a i * x ^ i * f (x ^ i))‖ ≤
      (∑' i, a i * x ^ i) * δ := by
    refine (hg'.hasSum.sub hf'.hasSum).norm_le_of_bounded (hs.hasSum.mul_right δ) ?_
    intro i
    change ‖a i * x ^ i * g (x ^ i) - a i * x ^ i * f (x ^ i)‖ ≤ a i * x ^ i * δ
    have hi := mul_nonneg (ha i) (pow_nonneg hx.1 i)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hi]
    exact mul_le_mul_of_nonneg_left (hclose _ (power_mem hx i)) hi
  have hpos : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  rw [Real.norm_eq_abs] at hb
  unfold weighted mass
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hpos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hpos

lemma integral_dist {g f : ℝ → ℝ} {δ : ℝ} (L : ℝ)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - f t| ≤ δ) :
    dist (L * ∫ t in (0 : ℝ)..1, f t) (L * ∫ t in (0 : ℝ)..1, g t) ≤ |L| * δ := by
  have hb : ‖∫ t in (0 : ℝ)..1, g t - f t‖ ≤ δ * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
    rw [Real.norm_eq_abs]
    exact hclose t ⟨ht.1.le, ht.2⟩
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc zero_le_one)
    (hf.intervalIntegrable_of_Icc zero_le_one), Real.norm_eq_abs,
    sub_zero, abs_one, mul_one] at hb
  rw [dist_comm, Real.dist_eq, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg L)

lemma error_budget {L M δ ε : ℝ} (hδ : 0 < δ)
    (hscale : δ * (2 * |L| + 1) = ε / 2) (hM : M < |L| + 1) :
    M * δ + ε / 2 + |L| * δ ≤ ε := by
  calc
    M * δ + ε / 2 + |L| * δ ≤ (|L| + 1) * δ + ε / 2 + |L| * δ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hM.le hδ.le) le_rfl) le_rfl
    _ = δ * (2 * |L| + 1) + ε / 2 := by ring
    _ = ε := by rw [hscale]; ring

theorem main_proof : ∀ (a : ℕ → ℝ) (L : ℝ) (g : ℝ → ℝ),
    (∀ i, 0 ≤ a i) →
    (∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i)) →
    Filter.Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i)
      (nhdsWithin 1 (Set.Iio 1)) (nhds L) →
    ContinuousOn g (Set.Icc (0 : ℝ) 1) →
    Filter.Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * g (x ^ i))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (L * ∫ t in (0 : ℝ)..1, g t)) := by
  intro a L g ha hs hL hg
  change Tendsto (mass a) (𝓝[<] 1) (𝓝 L) at hL
  change Tendsto (weighted a g) (𝓝[<] 1) (𝓝 (L * ∫ t in (0 : ℝ)..1, g t))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := (ε / 2) / (2 * |L| + 1)
  have hd : 0 < 2 * |L| + 1 := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hscale : δ * (2 * |L| + 1) = ε / 2 := div_mul_cancel₀ _ hd.ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t - p.eval t| ≤ δ := by
    intro t ht
    rw [abs_sub_comm]
    exact (hp t ht).le
  have hi := integral_dist L hg p.continuous.continuousOn hclose
  have hpoly := polynomial_limit ha hs hL p
  have hm := hL.eventually_lt_const (show L < |L| + 1 by linarith [le_abs_self L])
  filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num), hm,
    Metric.tendsto_nhds.mp hpoly (ε / 2) (by positivity)] with x hx hmx hpx
  have hw := weighted_dist ha hx (hs x hx) hg p.continuous.continuousOn hclose
  have hb := error_budget hδ hscale hmx
  refine lt_of_le_of_lt (dist_triangle4 (weighted a g x)
    (weighted a (fun t => p.eval t) x) (L * ∫ t in (0 : ℝ)..1, p.eval t)
    (L * ∫ t in (0 : ℝ)..1, g t)) ?_
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hw hpx) hi) hb

end KaramataProof

theorem OMA.solution : type_of% @OMA.S_mo_333226.main := KaramataProof.main_proof
