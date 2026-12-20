import OMAStatements.S_mo_464723
import Mathlib

open OMA.S_mo_464723

namespace Sol

/-! Part 1: associated generators -/

theorem smul_apply' (k : ℤ) (v : Fin 2 → ℤ) (i : Fin 2) : (k • v) i = k * v i := by
  first
  | rfl
  | simp

theorem assoc_cases {v w : Fin 2 → ℤ} (h : IsAssociated v w) :
    det2 v w = 1 ∨ det2 v w = -1 :=
  (abs_eq zero_le_one).1 h

theorem det2_add_smul (v w : Fin 2 → ℤ) (k : ℤ) : det2 v (w + k • v) = det2 v w := by
  simp only [det2, Pi.add_apply, smul_apply']
  ring

theorem det2_neg (v w : Fin 2 → ℤ) : det2 v (-w) = -det2 v w := by
  simp only [det2, Pi.neg_apply]
  ring

theorem det2_sub (v w w' : Fin 2 → ℤ) : det2 v (w - w') = det2 v w - det2 v w' := by
  simp only [det2, Pi.sub_apply]
  ring

theorem det2_add (v w w' : Fin 2 → ℤ) : det2 v (w + w') = det2 v w + det2 v w' := by
  simp only [det2, Pi.add_apply]
  ring

theorem exists_assoc {v : Fin 2 → ℤ} (hv : IsPrimitive v) : ∃ w, IsAssociated v w := by
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨![-b, a], ?_⟩
  have h1 : det2 v ![-b, a] = 1 := by
    simp [det2]
    linear_combination hab
  show |det2 v ![-b, a]| = 1
  rw [h1, abs_one]

theorem assoc_primitive {v w : Fin 2 → ℤ} (h : IsAssociated v w) : IsPrimitive w := by
  show IsCoprime (w 0) (w 1)
  rcases assoc_cases h with h1 | h1
  · unfold det2 at h1
    exact ⟨-v 1, v 0, by linear_combination h1⟩
  · unfold det2 at h1
    exact ⟨v 1, -v 0, by linear_combination -h1⟩

theorem ker_det {v u : Fin 2 → ℤ} (hv : IsPrimitive v) (h : det2 v u = 0) :
    ∃ k : ℤ, u = k • v := by
  obtain ⟨a, b, hab⟩ := hv
  unfold det2 at h
  refine ⟨a * u 0 + b * u 1, ?_⟩
  funext i
  rw [smul_apply']
  fin_cases i
  · show u 0 = (a * u 0 + b * u 1) * v 0
    linear_combination (-u 0) * hab + (-b) * h
  · show u 1 = (a * u 0 + b * u 1) * v 1
    linear_combination (-u 1) * hab + a * h

theorem assoc_iff {v w₀ w : Fin 2 → ℤ} (hv : IsPrimitive v) (h₀ : IsAssociated v w₀) :
    IsAssociated v w ↔ ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := by
  constructor
  · intro h
    have hsame : det2 v (w - w₀) = 0 →
        ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := fun hd => by
      obtain ⟨k, hk⟩ := ker_det hv hd
      exact ⟨k, Or.inl (by rw [← hk]; abel)⟩
    have hopp : det2 v (w + w₀) = 0 →
        ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := fun hd => by
      obtain ⟨k, hk⟩ := ker_det hv hd
      exact ⟨k, Or.inr (by rw [← hk]; abel)⟩
    rcases assoc_cases h₀ with e₀ | e₀ <;> rcases assoc_cases h with e | e
    · exact hsame (by rw [det2_sub]; linarith)
    · exact hopp (by rw [det2_add]; linarith)
    · exact hopp (by rw [det2_add]; linarith)
    · exact hsame (by rw [det2_sub]; linarith)
  · rintro ⟨k, rfl | rfl⟩
    · show |det2 v (w₀ + k • v)| = 1
      rw [det2_add_smul]
      exact h₀
    · show |det2 v (-w₀ + k • v)| = 1
      rw [det2_add_smul, det2_neg, abs_neg]
      exact h₀

theorem part1 : ∀ v : Fin 2 → ℤ, IsPrimitive v →
      (∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀) ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → IsPrimitive w) ∧
      (∀ w₀ w : Fin 2 → ℤ, IsAssociated v w₀ →
        (IsAssociated v w ↔
          ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v)) :=
  fun _ hv => ⟨exists_assoc hv, fun _ h => assoc_primitive h, fun _ _ h₀ => assoc_iff hv h₀⟩

/-! Part 2: shortest associated generator -/

theorem toR2_add (v w : Fin 2 → ℤ) : toR2 (v + w) = toR2 v + toR2 w := by
  funext i
  simp [toR2]

theorem toR2_neg (v : Fin 2 → ℤ) : toR2 (-v) = -toR2 v := by
  funext i
  simp [toR2]

theorem toR2_smul (k : ℤ) (v : Fin 2 → ℤ) : toR2 (k • v) = (k : ℝ) • toR2 v := by
  funext i
  simp [toR2, smul_apply']

theorem add_eq_add_one (w v : Fin 2 → ℤ) : w + v = w + (1 : ℤ) • v := by
  funext i
  simp only [Pi.add_apply, smul_apply'] <;> ring

theorem sub_eq_add_negone (w v : Fin 2 → ℤ) : w - v = w + (-1 : ℤ) • v := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, smul_apply'] <;> ring

theorem real_min (f : ℝ → ℝ) (hf : Continuous f) (c d : ℝ) (hc : 0 < c)
    (hg : ∀ t, |t| * c - d ≤ f t) : ∃ t₀, ∀ t, f t₀ ≤ f t := by
  have h0 : -d ≤ f 0 := by
    have := hg 0
    rw [abs_zero, zero_mul, zero_sub] at this
    exact this
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (d + f 0) / c := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact div_nonneg (by linarith) hc.le
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, Set.mem_Icc.2 ⟨by linarith, hR0⟩⟩ hf.continuousOn
  rw [isMinOn_iff] at ht₀
  refine ⟨t₀, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-R) R
  · exact ht₀ t ht
  · have hle : f t₀ ≤ f 0 := ht₀ 0 (Set.mem_Icc.2 ⟨by linarith, hR0⟩)
    have hlt : R < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact ht
    rw [hR, div_lt_iff₀ hc] at hlt
    linarith [hg t]

theorem int_min (g : ℤ → ℝ) (c d : ℝ) (hc : 0 < c)
    (hg : ∀ m : ℤ, |(m : ℝ)| * c - d ≤ g m) : ∃ k, ∀ m, g k ≤ g m := by
  have h0 : -d ≤ g 0 := by
    have := hg 0
    rw [Int.cast_zero, abs_zero, zero_mul, zero_sub] at this
    exact this
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈(d + g 0) / c⌉ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact Int.ceil_nonneg (div_nonneg (by linarith) hc.le)
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-K) K := Finset.mem_Icc.2 ⟨by omega, hK0⟩
  obtain ⟨k, -, hk⟩ := (Finset.Icc (-K) K).exists_min_image g ⟨0, hmem0⟩
  refine ⟨k, fun m => ?_⟩
  by_cases hm : m ∈ Finset.Icc (-K) K
  · exact hk m hm
  · have h00 : g k ≤ g 0 := hk 0 hmem0
    have hKm : K < |m| := by
      rw [Finset.mem_Icc] at hm
      rcases le_or_gt 0 m with h | h
      · rw [abs_of_nonneg h]
        omega
      · rw [abs_of_neg h]
        omega
    have h1 : (d + g 0) / c ≤ (K : ℝ) := by
      rw [hK]
      exact Int.le_ceil _
    have h2 : (K : ℝ) < |(m : ℝ)| := by
      have := hKm
      exact_mod_cast this
    have h3 : (d + g 0) / c < |(m : ℝ)| := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hc] at h3
    linarith [hg m]

theorem part2 (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ u, N u = 0 → u = 0)
    (v : Fin 2 → ℤ) (hv : IsPrimitive v) :
    ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
          (∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
          N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
          N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
          ∃ h : ℝ,
            (∀ w : Fin 2 → ℤ, IsAssociated v w →
              ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
            (∃ t₀ : ℝ, N (toR2 w₀ + t₀ • toR2 v) = h) ∧
            h ≤ N (toR2 w₀) ∧
            N (toR2 w₀) ≤ h + N (toR2 v) / 2 := by
  obtain ⟨w₁, hw₁⟩ := exists_assoc hv
  have hv0 : toR2 v ≠ 0 := by
    intro h0
    have h00 : v 0 = 0 := by
      have := congrFun h0 0
      simpa [toR2] using this
    have h01 : v 1 = 0 := by
      have := congrFun h0 1
      simpa [toR2] using this
    have hv' : IsCoprime (v 0) (v 1) := hv
    rw [h00, h01] at hv'
    exact not_isCoprime_zero_zero hv'
  have hvpos : 0 < N (toR2 v) :=
    lt_of_le_of_ne (apply_nonneg N _) (fun h => hv0 (hN _ h.symm))
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ t, f t = N (toR2 w₁ + t • toR2 v) :=
    ⟨fun t => N (toR2 w₁ + t • toR2 v), fun _ => rfl⟩
  have hL : LipschitzWith (Real.toNNReal (N (toR2 v))) f := by
    apply LipschitzWith.of_dist_le'
    intro s t
    rw [Real.dist_eq, Real.dist_eq, hf, hf]
    have h1 := abs_sub_map_le_sub N (toR2 w₁ + s • toR2 v) (toR2 w₁ + t • toR2 v)
    have e : toR2 w₁ + s • toR2 v - (toR2 w₁ + t • toR2 v) = (s - t) • toR2 v := by
      rw [sub_smul]
      abel
    rw [e, map_smul_eq_mul, Real.norm_eq_abs] at h1
    rw [mul_comm]
    exact h1
  have hfcont : Continuous f := hL.continuous
  have hfcoer : ∀ t, |t| * N (toR2 v) - N (toR2 w₁) ≤ f t := by
    intro t
    have h1 := map_sub_le_add N (toR2 w₁ + t • toR2 v) (toR2 w₁)
    have e : toR2 w₁ + t • toR2 v - toR2 w₁ = t • toR2 v := by abel
    rw [e, map_smul_eq_mul, Real.norm_eq_abs] at h1
    rw [hf]
    linarith
  obtain ⟨t₀, ht₀⟩ := real_min f hfcont (N (toR2 v)) (N (toR2 w₁)) hvpos hfcoer
  obtain ⟨k, hk⟩ := int_min (fun m : ℤ => f m) (N (toR2 v)) (N (toR2 w₁)) hvpos
    (fun m => hfcoer m)
  have hk' : ∀ m : ℤ, f k ≤ f m := hk
  have hcase : ∀ w, IsAssociated v w → ∃ m : ℤ, N (toR2 w) = f m ∧
      ∀ t : ℝ, ∃ s : ℝ, N (toR2 w + t • toR2 v) = f s := by
    intro w hw
    obtain ⟨j, rfl | rfl⟩ := (assoc_iff hv hw₁).1 hw
    · refine ⟨j, ?_, fun t => ⟨j + t, ?_⟩⟩
      · rw [hf, toR2_add, toR2_smul]
      · rw [hf, toR2_add, toR2_smul, add_smul, add_assoc]
    · refine ⟨-j, ?_, fun t => ⟨-(j + t), ?_⟩⟩
      · rw [hf, toR2_add, toR2_neg, toR2_smul,
          ← map_neg_eq_map N (toR2 w₁ + ((-j : ℤ) : ℝ) • toR2 v)]
        congr 1
        rw [Int.cast_neg, neg_smul]
        abel
      · rw [hf, toR2_add, toR2_neg, toR2_smul,
          ← map_neg_eq_map N (toR2 w₁ + (-((j : ℝ) + t)) • toR2 v)]
        congr 1
        rw [neg_smul, add_smul]
        abel
  have hw₀ : IsAssociated v (w₁ + k • v) := (assoc_iff hv hw₁).2 ⟨k, Or.inl rfl⟩
  have hNw₀ : N (toR2 (w₁ + k • v)) = f k := by
    rw [hf, toR2_add, toR2_smul]
  have hmin : ∀ w, IsAssociated v w → N (toR2 (w₁ + k • v)) ≤ N (toR2 w) := by
    intro w hw
    obtain ⟨m, hm, -⟩ := hcase w hw
    rw [hNw₀, hm]
    exact hk' m
  have hr : f (round t₀ : ℤ) ≤ f t₀ + N (toR2 v) / 2 := by
    have e : toR2 w₁ + ((round t₀ : ℤ) : ℝ) • toR2 v =
        (toR2 w₁ + t₀ • toR2 v) + (((round t₀ : ℤ) : ℝ) - t₀) • toR2 v := by
      rw [sub_smul]
      abel
    have h1 := map_add_le_add N (toR2 w₁ + t₀ • toR2 v)
      ((((round t₀ : ℤ) : ℝ) - t₀) • toR2 v)
    rw [← e, map_smul_eq_mul, Real.norm_eq_abs] at h1
    have h2 : |((round t₀ : ℤ) : ℝ) - t₀| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round t₀
    have h3 := mul_le_mul_of_nonneg_right h2 (apply_nonneg N (toR2 v))
    rw [hf, hf]
    linarith
  refine ⟨w₁ + k • v, hw₀, hmin,
    hmin _ ((assoc_iff hv hw₀).2 ⟨1, Or.inl (add_eq_add_one _ _)⟩),
    hmin _ ((assoc_iff hv hw₀).2 ⟨-1, Or.inl (sub_eq_add_negone _ _)⟩),
    f t₀, ?_, ⟨t₀ - k, ?_⟩, ?_, ?_⟩
  · intro w hw t
    obtain ⟨m, -, hs⟩ := hcase w hw
    obtain ⟨s, hs'⟩ := hs t
    rw [hs']
    exact ht₀ s
  · rw [hf, toR2_add, toR2_smul]
    congr 1
    rw [sub_smul]
    abel
  · rw [hNw₀]
    exact ht₀ k
  · rw [hNw₀]
    exact (hk' _).trans hr

/-! Part 3: Vieta steps and the collar inequality -/

theorem vieta_ok (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y) := by
  have e : x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y) := by
    linear_combination h
  refine ⟨?_, e⟩
  have h1 : y * (x * z - y) = x ^ 2 + z ^ 2 := by linear_combination -h
  have hx0 : 0 < x ^ 2 := pow_pos (by linarith) 2
  have hz0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hpos : 0 < x * z - y := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ y)
    linarith
  by_contra hc
  push_neg at hc
  have hxz : 0 ≤ x * z * (2 - (x * z - y)) :=
    mul_nonneg (mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < z)).le
      (by linarith)
  nlinarith [sq_nonneg (x - z), pow_pos hpos 2]

theorem vieta_ok2 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y := by
  obtain ⟨h1, h2⟩ := vieta_ok x z y hx hz hy (by linear_combination h)
  exact ⟨h1, by linear_combination h2⟩

theorem key_ineq (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    4 * (x ^ 2 + y ^ 2) ≤ x ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (2 * z - x * y)]

theorem part3 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
      (2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y)) ∧
      (2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y) ∧
      1 / x ^ 2 + 1 / y ^ 2 ≤ 1 / 4 ∧
      ∀ l l' : ℝ, 0 < l → 0 < l' →
        x = 2 * Real.cosh (l / 2) → y = 2 * Real.cosh (l' / 2) →
        1 ≤ Real.sinh (l / 2) * Real.sinh (l' / 2) := by
  refine ⟨vieta_ok x y z hx hy hz h, vieta_ok2 x y z hx hy hz h, ?_, ?_⟩
  · have hk := key_ineq x y z h
    have hx2 : 0 < x ^ 2 := pow_pos (by linarith) 2
    have hy2 : 0 < y ^ 2 := pow_pos (by linarith) 2
    rw [div_add_div _ _ hx2.ne' hy2.ne', div_le_div_iff₀ (mul_pos hx2 hy2) (by norm_num)]
    nlinarith
  · intro l l' hl hl' hxl hyl
    have hk := key_ineq x y z h
    rw [hxl, hyl] at hk
    have hs : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (by linarith)
    have hs' : 0 < Real.sinh (l' / 2) := Real.sinh_pos_iff.2 (by linarith)
    have ca := Real.cosh_sq (l / 2)
    have cb := Real.cosh_sq (l' / 2)
    have hprod : Real.cosh (l / 2) ^ 2 * Real.cosh (l' / 2) ^ 2 =
        (Real.sinh (l / 2) ^ 2 + 1) * (Real.sinh (l' / 2) ^ 2 + 1) := by
      rw [ca, cb]
    have hsq : 1 ≤ (Real.sinh (l / 2) * Real.sinh (l' / 2)) ^ 2 := by nlinarith
    have hpos := mul_pos hs hs'
    nlinarith

/-! Part 4: the Vieta orbit -/

def Good (x : ℝ) (p : ℝ × ℝ) : Prop :=
  2 < p.1 ∧ 2 < p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = x * p.1 * p.2

theorem good_step {x : ℝ} (hx : 2 < x) {p : ℝ × ℝ} (h : Good x p) :
    Good x (vietaStep x p) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := vieta_ok x p.1 p.2 hx h1 h2 h3
  exact ⟨h2, a, b⟩

theorem good_prev {x : ℝ} (hx : 2 < x) {p : ℝ × ℝ} (h : Good x p) :
    Good x (vietaPrev x p) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := vieta_ok2 x p.1 p.2 hx h1 h2 h3
  exact ⟨a, h1, b⟩

theorem orbit_ofNat (x y z : ℝ) (k : ℕ) :
    vietaOrbit x y z (Int.ofNat k) = (vietaStep x)^[k] (y, z) := rfl

theorem orbit_negSucc (x y z : ℝ) (k : ℕ) :
    vietaOrbit x y z (Int.negSucc k) = (vietaPrev x)^[k + 1] (y, z) := rfl

theorem step_prev (x : ℝ) (p : ℝ × ℝ) : vietaStep x (vietaPrev x p) = p := by
  unfold vietaStep vietaPrev
  ext
  · rfl
  · show x * p.1 - (x * p.1 - p.2) = p.2
    ring

theorem orbit_succ (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n + 1) = vietaStep x (vietaOrbit x y z n) := by
  rcases n with k | k
  · have e : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
      first
      | rfl
      | omega
    rw [e, orbit_ofNat, orbit_ofNat, Function.iterate_succ_apply' (vietaStep x) k (y, z)]
  · rcases k with _ | m
    · have e : Int.negSucc 0 + 1 = Int.ofNat 0 := by
        first
        | rfl
        | omega
      rw [e, orbit_ofNat, orbit_negSucc]
      exact (step_prev x (y, z)).symm
    · have e : Int.negSucc (m + 1) + 1 = Int.negSucc m := by
        first
        | rfl
        | omega
      rw [e, orbit_negSucc, orbit_negSucc,
        Function.iterate_succ_apply' (vietaPrev x) (m + 1) (y, z), step_prev]

theorem good_orbit {x y z : ℝ} (hx : 2 < x) (h0 : Good x (y, z)) (n : ℤ) :
    Good x (vietaOrbit x y z n) := by
  rcases n with k | k
  · rw [orbit_ofNat]
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact good_step hx ih
  · rw [orbit_negSucc]
    induction k with
    | zero => exact good_prev hx h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact good_prev hx ih

theorem seq_right (a : ℤ → ℝ) (h : ∀ n, a (n + 1) - a n ≤ a (n + 1 + 1) - a (n + 1))
    (n₀ : ℤ) (h0 : a n₀ ≤ a (n₀ + 1)) :
    ∀ m : ℕ, a n₀ ≤ a (n₀ + m) ∧ a (n₀ + m) ≤ a (n₀ + m + 1) := by
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have e : n₀ + ((m + 1 : ℕ) : ℤ) = n₀ + (m : ℤ) + 1 := by omega
    rw [e]
    have := h (n₀ + m)
    constructor <;> linarith [ih.1, ih.2]

theorem seq_left (a : ℤ → ℝ) (h : ∀ n, a (n + 1) - a n ≤ a (n + 1 + 1) - a (n + 1))
    (n₀ : ℤ) (h0 : a n₀ ≤ a (n₀ - 1)) :
    ∀ m : ℕ, a n₀ ≤ a (n₀ - m) ∧ a (n₀ - m) ≤ a (n₀ - m - 1) := by
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have e : n₀ - ((m + 1 : ℕ) : ℤ) = n₀ - (m : ℤ) - 1 := by omega
    rw [e]
    have := h (n₀ - (m : ℤ) - 1 - 1)
    have e1 : n₀ - (m : ℤ) - 1 - 1 + 1 = n₀ - (m : ℤ) - 1 := by omega
    have e2 : n₀ - (m : ℤ) - 1 - 1 + 1 + 1 = n₀ - (m : ℤ) := by omega
    rw [e2, e1] at this
    constructor <;> linarith [ih.1, ih.2]

theorem seq_global (a : ℤ → ℝ) (h : ∀ n, a (n + 1) - a n ≤ a (n + 1 + 1) - a (n + 1))
    (n₀ : ℤ) (h1 : a n₀ ≤ a (n₀ + 1)) (h2 : a n₀ ≤ a (n₀ - 1)) : ∀ n, a n₀ ≤ a n := by
  intro n
  rcases le_total n₀ n with hn | hn
  · have e : n = n₀ + ((n - n₀).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hn)]
      ring
    rw [e]
    exact (seq_right a h n₀ h1 _).1
  · have e : n = n₀ - ((n₀ - n).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hn)]
      ring
    rw [e]
    exact (seq_left a h n₀ h2 _).1

theorem seq_exists (a : ℤ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ n, a (n + 1) - a n + c ≤ a (n + 1 + 1) - a (n + 1)) :
    ∃ n₀, a n₀ ≤ a (n₀ + 1) ∧ a n₀ ≤ a (n₀ - 1) := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ → ℝ, ∀ n, D n = a (n + 1) - a n := ⟨_, fun _ => rfl⟩
  have hstep : ∀ n, D n + c ≤ D (n + 1) := by
    intro n
    rw [hD, hD]
    exact h n
  have hmono : Monotone D := monotone_int_of_le_succ (fun n => by linarith [hstep n])
  have hup : ∀ m : ℕ, D 0 + m * c ≤ D m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e3 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      have e4 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      rw [e3, e4]
      linarith [hstep m]
  have hdown : ∀ m : ℕ, D (-(m : ℤ)) ≤ D 0 - m * c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (-(m : ℤ) - 1)
      have e : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by omega
      rw [e] at h1
      have e3 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      have e4 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by omega
      rw [e3, e4]
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (|D 0| / c)
  have hM' : |D 0| < M * c := by
    rw [div_lt_iff₀ hc] at hM
    exact hM
  have hpos : 0 ≤ D M := by
    have := hup M
    have := neg_abs_le (D 0)
    linarith
  have hneg : D (-(M : ℤ)) < 0 := by
    have := hdown M
    have := le_abs_self (D 0)
    linarith
  obtain ⟨n₀, hn₀, hleast⟩ := Int.exists_least_of_bdd (P := fun n => 0 ≤ D n)
    ⟨-(M : ℤ), fun z hz => by
      have hz' : 0 ≤ D z := hz
      by_contra hlt
      push_neg at hlt
      have := hmono hlt.le
      linarith⟩
    ⟨M, hpos⟩
  have hn₀' : 0 ≤ D n₀ := hn₀
  refine ⟨n₀, ?_, ?_⟩
  · have := hD n₀
    linarith
  · have hlt : D (n₀ - 1) < 0 := by
      by_contra hge
      push_neg at hge
      have := hleast (n₀ - 1) hge
      omega
    have := hD (n₀ - 1)
    rw [sub_add_cancel] at this
    linarith

theorem part4 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
      (∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2) ∧
      (∃ n₀ : ℤ, ∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1) ∧
      (∀ n₀ : ℤ,
        ((vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ + 1)).1 ∧
         (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ - 1)).1) ↔
        (∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1)) := by
  have hgood : ∀ n, Good x (vietaOrbit x y z n) := good_orbit hx ⟨hy, hz, h⟩
  have hrec : ∀ n : ℤ, (vietaOrbit x y z (n + 1 + 1)).1 =
      x * (vietaOrbit x y z (n + 1)).1 - (vietaOrbit x y z n).1 := by
    intro n
    rw [orbit_succ x y z (n + 1), orbit_succ x y z n]
    all_goals rfl
  have hconv : ∀ n : ℤ,
      (vietaOrbit x y z (n + 1)).1 - (vietaOrbit x y z n).1 + 2 * (x - 2) ≤
        (vietaOrbit x y z (n + 1 + 1)).1 - (vietaOrbit x y z (n + 1)).1 := by
    intro n
    have h1 := hrec n
    have h2 : 2 < (vietaOrbit x y z (n + 1)).1 := (hgood (n + 1)).1
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 h2)]
  have hconv' : ∀ n : ℤ,
      (vietaOrbit x y z (n + 1)).1 - (vietaOrbit x y z n).1 ≤
        (vietaOrbit x y z (n + 1 + 1)).1 - (vietaOrbit x y z (n + 1)).1 := by
    intro n
    have := hconv n
    linarith
  refine ⟨fun n => hgood n, ?_, fun n₀ =>
    ⟨fun hl => seq_global (fun n => (vietaOrbit x y z n).1) hconv' n₀ hl.1 hl.2,
     fun hg => ⟨hg _, hg _⟩⟩⟩
  obtain ⟨n₀, h1, h2⟩ := seq_exists (fun n => (vietaOrbit x y z n).1) (2 * (x - 2))
    (by linarith) hconv
  exact ⟨n₀, seq_global (fun n => (vietaOrbit x y z n).1) hconv' n₀ h1 h2⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  refine ⟨Sol.part1, fun N hN v hv => Sol.part2 N hN v hv,
    fun x y z hx hy hz h => Sol.part3 x y z hx hy hz h,
    fun x y z hx hy hz h => Sol.part4 x y z hx hy hz h⟩
