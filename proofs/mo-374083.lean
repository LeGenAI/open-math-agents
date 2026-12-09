import OMAStatements.S_mo_374083

namespace ContinuedFractionProof

open OMA.S_mo_374083
open Filter

private def triangle (k : ℕ) : ℕ := k * (k + 1) / 2

private theorem triangle_double (k : ℕ) : 2 * triangle k = k * (k + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

private theorem triangle_succ (k : ℕ) : triangle (k + 1) = triangle k + (k + 1) := by
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  have h₀ := triangle_double k
  have h₁ := triangle_double (k + 1)
  omega

private theorem triangle_add_two (k : ℕ) :
    triangle (k + 2) = triangle k + (2 * k + 3) := by
  have h₀ := triangle_succ k
  have h₁ : triangle (k + 2) = triangle (k + 1) + (k + 2) := triangle_succ (k + 1)
  omega

private theorem triangle_difference (k : ℕ) (hk : 1 ≤ k) :
    (k - 1) * (k + 2) / 2 + 1 = triangle k := by
  cases k with
  | zero => omega
  | succ k =>
    change (k + 1 - 1) * (k + 1 + 2) / 2 + 1 = triangle (k + 1)
    rw [show k + 1 - 1 = k by omega]
    have h : (k + 1) * (k + 1 + 1) = k * (k + 1 + 2) + 2 := by ring
    have ht := triangle_double (k + 1)
    omega

private noncomputable def normalized (x : ℝ) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  s k / x ^ triangle k

private theorem normalized_step {x : ℝ} (hx : 0 < x) {s : ℕ → ℝ}
    (hs : ∀ k : ℕ, s (k + 2) = x ^ (k + 2) * s (k + 1) + s k) (k : ℕ) :
    normalized x s (k + 2) =
      normalized x s (k + 1) + normalized x s k * (1 / x) ^ (2 * k + 3) := by
  have hn : triangle (k + 2) = triangle (k + 1) + (k + 2) := triangle_succ (k + 1)
  have hfirst :
      x ^ (k + 2) * s (k + 1) / x ^ triangle (k + 2) = s (k + 1) / x ^ triangle (k + 1) := by
    rw [hn, pow_add x (triangle (k + 1)) (k + 2), mul_comm (x ^ (k + 2)) (s (k + 1))]
    exact mul_div_mul_right _ _ (pow_pos hx (k + 2)).ne'
  have hsecond :
      s k / x ^ triangle (k + 2) = (s k / x ^ triangle k) * (1 / x) ^ (2 * k + 3) := by
    rw [triangle_add_two k, pow_add x (triangle k) (2 * k + 3), one_div_pow,
      div_mul_eq_div_mul_one_div]
  unfold normalized
  rw [hs k, add_div, hfirst, hsecond]

private theorem normalized_tendsto {r : ℝ} {u : ℕ → ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hu₀ : 0 ≤ u 0) (hu₀₁ : u 0 ≤ u 1)
    (hu : ∀ k : ℕ, u (k + 2) = u (k + 1) + u k * r ^ (2 * k + 3)) :
    ∃ C : ℝ, u 1 ≤ C ∧ Tendsto u atTop (nhds C) := by
  have hnonneg (k : ℕ) : 0 ≤ u k := by
    induction k using Nat.twoStepInduction with
    | zero => exact hu₀
    | one => exact hu₀.trans hu₀₁
    | more k ih₀ ih₁ =>
      change 0 ≤ u (k + 2)
      rw [hu k]
      exact add_nonneg ih₁ (mul_nonneg ih₀ (pow_nonneg hr₀ _))
  have hmono : Monotone u := by
    apply monotone_nat_of_le_succ
    intro k
    cases k with
    | zero => exact hu₀₁
    | succ k =>
      change u (k + 1) ≤ u (k + 2)
      rw [hu k]
      exact le_add_of_nonneg_right (mul_nonneg (hnonneg k) (pow_nonneg hr₀ _))
  have hden : 0 < 1 - r ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hr₀ hr₁ (by decide : (2 : ℕ) ≠ 0))
  let B : ℕ → ℝ := fun k => (r ^ 3 - r ^ (2 * k + 3)) / (1 - r ^ 2)
  have hB₀ : B 0 = 0 := by
    change (r ^ 3 - r ^ 3) / (1 - r ^ 2) = 0
    rw [sub_self, zero_div]
  have hBstep (k : ℕ) : B (k + 1) = B k + r ^ (2 * k + 3) := by
    change (r ^ 3 - r ^ (2 * (k + 1) + 3)) / (1 - r ^ 2) =
      (r ^ 3 - r ^ (2 * k + 3)) / (1 - r ^ 2) + r ^ (2 * k + 3)
    rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add r (2 * k + 3) 2]
    apply (div_eq_iff hden.ne').2
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hBbound (k : ℕ) : B k ≤ r ^ 3 / (1 - r ^ 2) := by
    change (r ^ 3 - r ^ (2 * k + 3)) / (1 - r ^ 2) ≤ r ^ 3 / (1 - r ^ 2)
    exact (div_le_div_iff_of_pos_right hden).2 (sub_le_self _ (pow_nonneg hr₀ _))
  have hbound (k : ℕ) : u (k + 1) ≤ u 1 * Real.exp (B k) := by
    induction k with
    | zero => simpa only [hB₀, Real.exp_zero, mul_one] using (le_rfl : u 1 ≤ u 1)
    | succ k ih =>
      change u (k + 2) ≤ u 1 * Real.exp (B (k + 1))
      calc
        u (k + 2) = u (k + 1) + u k * r ^ (2 * k + 3) := hu k
        _ ≤ u (k + 1) + u (k + 1) * r ^ (2 * k + 3) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (hmono (Nat.le_succ k)) (pow_nonneg hr₀ _))
        _ = u (k + 1) * (r ^ (2 * k + 3) + 1) := by ring
        _ ≤ u (k + 1) * Real.exp (r ^ (2 * k + 3)) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hnonneg (k + 1))
        _ ≤ (u 1 * Real.exp (B k)) * Real.exp (r ^ (2 * k + 3)) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = u 1 * Real.exp (B (k + 1)) := by rw [hBstep k, Real.exp_add, mul_assoc]
  have hbdd : BddAbove (Set.range u) := by
    refine ⟨u 1 * Real.exp (r ^ 3 / (1 - r ^ 2)), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hmono (Nat.le_succ k)).trans ((hbound k).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le (hBbound k)) (hnonneg 1)))
  exact ⟨iSup u, le_ciSup hbdd 1, tendsto_atTop_ciSup hmono hbdd⟩

theorem main_proof : ∀ x : ℝ, 1 < x →
    ∃ L R : ℝ, 1 ≤ L ∧ 1 < R ∧
      Filter.Tendsto (fun k : ℕ => P k x / Q k x) Filter.atTop (nhds R) ∧
      Filter.Tendsto (fun k : ℕ => Q k x / x ^ (k * (k + 1) / 2)) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => P k x / (R * x ^ (k * (k + 1) / 2))) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun k : ℕ => (P k x - Q k x) / x ^ ((k - 1) * (k + 2) / 2))
        Filter.atTop (nhds (x * L * (R - 1))) := by
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  let r : ℝ := 1 / x
  have hr₀ : 0 < r := one_div_pos.mpr hx₀
  have hr₁ : r < 1 := (div_lt_one₀ hx₀).mpr hx
  let q : ℕ → ℝ := fun k => Q k x
  let d : ℕ → ℝ := fun k => P k x - Q k x
  let u := normalized x q
  let v := normalized x d
  have hq (k : ℕ) : q (k + 2) = x ^ (k + 2) * q (k + 1) + q k := by
    simp only [q, Q]
  have hd (k : ℕ) : d (k + 2) = x ^ (k + 2) * d (k + 1) + d k := by
    simp only [d, P, Q]
    ring
  have hu₀ : u 0 = 1 := by
    change Q 0 x / x ^ (0 : ℕ) = 1
    simp only [Q, pow_zero, div_one]
  have hu₁ : u 1 = 1 := by
    change Q 1 x / x ^ (1 : ℕ) = 1
    simp only [Q, pow_one, div_self hx₀.ne']
  have hv₀ : v 0 = 0 := by
    change (P 0 x - Q 0 x) / x ^ (0 : ℕ) = 0
    simp only [P, Q, sub_self, zero_div]
  have hv₁ : v 1 = r := by
    change (P 1 x - Q 1 x) / x ^ (1 : ℕ) = 1 / x
    simp only [P, Q, pow_one, show x + 1 - x = 1 by ring]
  have hu₀nonneg : 0 ≤ u 0 := by simpa only [hu₀] using (zero_le_one : (0 : ℝ) ≤ 1)
  have hu₀₁ : u 0 ≤ u 1 := by simpa only [hu₀, hu₁] using (le_rfl : (1 : ℝ) ≤ 1)
  have hv₀nonneg : 0 ≤ v 0 := by simpa only [hv₀] using (le_rfl : (0 : ℝ) ≤ 0)
  have hv₀₁ : v 0 ≤ v 1 := by simpa only [hv₀, hv₁] using hr₀.le
  obtain ⟨L, hLu, hL⟩ :=
    normalized_tendsto (u := u) (r := r) hr₀.le hr₁ hu₀nonneg hu₀₁ (normalized_step hx₀ hq)
  obtain ⟨M, hMv, hM⟩ :=
    normalized_tendsto (u := v) (r := r) hr₀.le hr₁ hv₀nonneg hv₀₁ (normalized_step hx₀ hd)
  have hLone : 1 ≤ L := by simpa only [hu₁] using hLu
  have hLpos : 0 < L := zero_lt_one.trans_le hLone
  have hMr : r ≤ M := by simpa only [hv₁] using hMv
  have hMpos : 0 < M := hr₀.trans_le hMr
  let R : ℝ := 1 + M / L
  have hR : 1 < R := by
    change 1 < 1 + M / L
    linarith [div_pos hMpos hLpos]
  have hRsub : R - 1 = M / L := by
    dsimp only [R]
    ring
  have hLR : L * R = L + M := by
    change L * (1 + M / L) = L + M
    rw [mul_add, mul_one, mul_comm L (M / L), div_mul_cancel₀ _ hLpos.ne']
  have hsum (k : ℕ) : u k + v k = P k x / x ^ triangle k := by
    change Q k x / x ^ triangle k + (P k x - Q k x) / x ^ triangle k =
      P k x / x ^ triangle k
    rw [← add_div, show Q k x + (P k x - Q k x) = P k x by ring]
  have hratio : Tendsto (fun k : ℕ => P k x / Q k x) atTop (nhds R) := by
    have hlimit : (L + M) / L = R := by
      change (L + M) / L = 1 + M / L
      rw [add_div, div_self hLpos.ne']
    have h := (hL.add hM).div hL hLpos.ne'
    rw [hlimit] at h
    refine h.congr ?_
    intro k
    change (u k + v k) / u k = P k x / Q k x
    rw [hsum]
    exact div_div_div_cancel_right₀ (pow_pos hx₀ (triangle k)).ne' _ _
  refine ⟨L, R, hLone, hR, hratio, hL, ?_, ?_⟩
  · have hlimit : (L + M) / R = L :=
      (div_eq_iff (zero_lt_one.trans hR).ne').2 hLR.symm
    have h := (hL.add hM).div_const R
    rw [hlimit] at h
    refine h.congr ?_
    intro k
    change (u k + v k) / R = P k x / (R * x ^ triangle k)
    rw [hsum, div_div, mul_comm (x ^ triangle k) R]
  · have hlimit : x * M = x * L * (R - 1) := by
      rw [hRsub, mul_assoc, mul_comm L (M / L), div_mul_cancel₀ _ hLpos.ne']
    have h := hM.const_mul x
    rw [hlimit] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    change x * ((P k x - Q k x) / x ^ triangle k) =
      (P k x - Q k x) / x ^ ((k - 1) * (k + 2) / 2)
    rw [← triangle_difference k hk, pow_succ, ← mul_div_assoc,
      mul_comm x (P k x - Q k x), mul_div_mul_right _ _ hx₀.ne']

end ContinuedFractionProof

theorem OMA.solution : type_of% @OMA.S_mo_374083.main := ContinuedFractionProof.main_proof
