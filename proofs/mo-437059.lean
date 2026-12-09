import OMAStatements.S_mo_437059

namespace RootFourthMomentProof

open OMA.S_mo_437059

private noncomputable def moment {n : ℕ} (p : ℕ) (l : Fin n → ℝ) : ℝ :=
  ∑ i, l i ^ p

private theorem moment_succ {n : ℕ} (p : ℕ) (l : Fin (n + 1) → ℝ) :
    moment p l = l 0 ^ p + moment p (fun i => l i.succ) :=
  Fin.sum_univ_succ (fun i => l i ^ p)

private theorem moment_cons {n : ℕ} (p : ℕ) (a : ℝ) (l : Fin n → ℝ) :
    moment p (Fin.cons a l) = a ^ p + moment p l := by
  simp only [moment_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_pm (f : ℝ → ℝ) : (∑ s ∈ pm, f s) = f 1 + f (-1) := by
  classical
  unfold pm
  exact Finset.sum_pair (f := f) (by norm_num : (1 : ℝ) ≠ -1)

private theorem signed_fourth (x : ℝ) : (∑ s ∈ pm, (s * x) ^ 4) = 2 * x ^ 4 := by
  rw [sum_pm]
  ring

private theorem signed_pair (x y : ℝ) :
    (∑ s ∈ pm, ∑ t ∈ pm, (s * x + t * y) ^ 4) =
      4 * x ^ 4 + (24 * x ^ 2) * y ^ 2 + 4 * y ^ 4 := by
  simp only [sum_pm]
  ring

private theorem short_formula {n : ℕ} (c : ℝ) (l : Fin n → ℝ) :
    sumShort c l = (2 * c ^ 4) * moment 4 l := by
  calc
    sumShort c l = ∑ i, (2 * c ^ 4) * l i ^ 4 := by
      unfold sumShort
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sum_pm]
      ring
    _ = _ := by rw [moment, Finset.mul_sum]

private theorem long_succ {n : ℕ} (l : Fin (n + 1) → ℝ) :
    sumLong l = (∑ j : Fin n, ∑ s ∈ pm, ∑ t ∈ pm, (s * l 0 + t * l j.succ) ^ 4) +
      sumLong (fun i : Fin n => l i.succ) := by
  simp only [sumLong, Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ]

private theorem long_row {n : ℕ} (x : ℝ) (l : Fin n → ℝ) :
    (∑ j, ∑ s ∈ pm, ∑ t ∈ pm, (s * x + t * l j) ^ 4) =
      (n : ℝ) * (4 * x ^ 4) + (24 * x ^ 2) * moment 2 l + 4 * moment 4 l := by
  simp only [signed_pair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, moment] <;> ring

private theorem long_formula {n : ℕ} (l : Fin n → ℝ) :
    sumLong l = (4 * (n : ℝ) - 16) * moment 4 l + 12 * (moment 2 l) ^ 2 := by
  induction n with
  | zero => norm_num [sumLong, moment, Fin.sum_univ_zero]
  | succ n ih =>
    rw [long_succ l, long_row (l 0) (fun i : Fin n => l i.succ), ih (fun i => l i.succ)]
    simp only [moment_succ 4 l, moment_succ 2 l, Nat.cast_succ]
    ring

private theorem type_a_formula {n : ℕ} (l : Fin n → ℝ) (hl : ∑ i, l i = 0) :
    sumA l = 2 * (n : ℝ) * moment 4 l + 6 * (moment 2 l) ^ 2 := by
  have row (x : ℝ) :
      (∑ j, (x - l j) ^ 4) =
        (n : ℝ) * x ^ 4 + (6 * x ^ 2) * moment 2 l - (4 * x) * moment 3 l + moment 4 l := by
    calc
      (∑ j, (x - l j) ^ 4) =
          (∑ j : Fin n, (x ^ 4 - (4 * x ^ 3) * l j + (6 * x ^ 2) * l j ^ 2 -
            (4 * x) * l j ^ 3 + l j ^ 4)) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hl, mul_zero, sub_zero, moment]
  calc
    sumA l = ∑ i, ∑ j, (l i - l j) ^ 4 := by
      unfold sumA
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Finset.sum_erase Finset.univ (f := fun j => (l i - l j) ^ 4) (a := i)
        (by norm_num)
    _ = (∑ i : Fin n, ((n : ℝ) * l i ^ 4 + (6 * l i ^ 2) * moment 2 l -
          (4 * l i) * moment 3 l + moment 4 l)) :=
      Finset.sum_congr rfl (fun i _ => row (l i))
    _ = _ := by
      simp only [moment, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hl, mul_zero,
        zero_mul, sub_zero]
      ring

private theorem third_coordinate (l : Fin 3 → ℝ) (hl : ∑ i, l i = 0) :
    l 2 = -l 0 - l 1 := by
  rw [Fin.sum_univ_three] at hl
  linarith only [hl]

private theorem type_a_two (l : Fin 2 → ℝ) (hl : ∑ i, l i = 0) :
    2 * moment 4 l = (moment 2 l) ^ 2 := by
  rw [Fin.sum_univ_two] at hl
  have hlast : l 1 = -l 0 := by linarith only [hl]
  simp only [moment, Fin.sum_univ_two, hlast]
  ring

private theorem type_a_three (l : Fin 3 → ℝ) (hl : ∑ i, l i = 0) :
    2 * moment 4 l = (moment 2 l) ^ 2 := by
  simp only [moment, Fin.sum_univ_three, third_coordinate l hl]
  ring

private theorem type_a (n : ℕ) (hn : 1 ≤ n) :
    Admits (sumA : (Fin (n + 1) → ℝ) → ℝ) (fun l => ∑ i, l i = 0) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra hlarge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    obtain ⟨N, hN⟩ := h
    let u : Fin (k + 4) → ℝ :=
      Fin.cons 1 (Fin.cons (-1) (Fin.cons 0 (Fin.cons 0 (fun _ : Fin k => 0))))
    let v : Fin (k + 4) → ℝ :=
      Fin.cons 1 (Fin.cons 1 (Fin.cons (-1) (Fin.cons (-1) (fun _ : Fin k => 0))))
    have hu : ∑ i, u i = 0 := by
      suffices moment 1 u = 0 by simpa only [moment, pow_one] using this
      simp only [u, moment_cons]
      norm_num [moment, Finset.sum_const_zero]
    have hv : ∑ i, v i = 0 := by
      suffices moment 1 v = 0 by simpa only [moment, pow_one] using this
      simp only [v, moment_cons]
      norm_num [moment, Finset.sum_const_zero]
    have huN : sumA u = N * (moment 2 u) ^ 2 := hN u hu
    have hvN : sumA v = N * (moment 2 v) ^ 2 := hN v hv
    rw [type_a_formula u hu] at huN
    rw [type_a_formula v hv] at hvN
    simp only [u, moment_cons] at huN
    simp only [v, moment_cons] at hvN
    norm_num [moment, Finset.sum_const_zero, Nat.cast_add] at huN hvN
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [huN, hvN, hk]
  · intro hsmall
    refine ⟨((n + 1 : ℕ) : ℝ) + 6, ?_⟩
    intro l hl
    change (∑ i, l i) = 0 at hl
    change sumA l = (((n + 1 : ℕ) : ℝ) + 6) * (moment 2 l) ^ 2
    have hm : 2 * moment 4 l = (moment 2 l) ^ 2 := by
      have hd : n = 1 ∨ n = 2 := by omega
      rcases hd with hd | hd
      · subst n
        exact type_a_two l hl
      · subst n
        exact type_a_three l hl
    rw [type_a_formula l hl, ← hm]
    ring

private theorem coefficient_zero {n : ℕ} (hn : 2 ≤ n) (a N : ℝ)
    (h : ∀ l : Fin n → ℝ,
      a * moment 4 l + 12 * (moment 2 l) ^ 2 = N * (moment 2 l) ^ 2) : a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let u : Fin (k + 2) → ℝ := Fin.cons 1 (Fin.cons 0 (fun _ : Fin k => 0))
  let v : Fin (k + 2) → ℝ := Fin.cons 1 (Fin.cons 1 (fun _ : Fin k => 0))
  have hu := h u
  have hv := h v
  simp only [u, moment_cons] at hu
  simp only [v, moment_cons] at hv
  norm_num [moment, Finset.sum_const_zero] at hu hv
  linarith only [hu, hv]

private theorem short_added_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (h : Admits (fun l : Fin n → ℝ => sumLong l + sumShort c l) (fun _ => True)) :
    4 * (n : ℝ) - 16 + 2 * c ^ 4 = 0 := by
  obtain ⟨N, hN⟩ := h
  apply coefficient_zero hn _ N
  intro l
  calc
    _ = sumLong l + sumShort c l := by
      rw [long_formula, short_formula]
      ring
    _ = _ := hN l trivial

private theorem type_b (n : ℕ) (hn : 2 ≤ n) :
    ¬ Admits (fun l : Fin n → ℝ => sumLong l + sumShort 1 l) (fun _ => True) := by
  intro h
  have hc := short_added_zero hn h
  have hr : (4 : ℝ) * (n : ℝ) = 14 := by linarith only [hc]
  have hint : 4 * n = 14 := by exact_mod_cast hr
  omega

private theorem type_c (n : ℕ) (hn : 2 ≤ n) :
    ¬ Admits (fun l : Fin n → ℝ => sumLong l + sumShort 2 l) (fun _ => True) := by
  intro h
  have hc := short_added_zero hn h
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith only [hc, hnonneg]

private theorem type_d (n : ℕ) (hn : 3 ≤ n) :
    Admits (sumLong : (Fin n → ℝ) → ℝ) (fun _ => True) ↔ n = 4 := by
  constructor
  · rintro ⟨N, hN⟩
    have hc : 4 * (n : ℝ) - 16 = 0 := by
      apply coefficient_zero (by omega : 2 ≤ n) _ N
      intro l
      have hl : sumLong l = N * (moment 2 l) ^ 2 := hN l trivial
      simpa only [long_formula] using hl
    have hr : (n : ℝ) = 4 := by linarith only [hc]
    exact_mod_cast hr
  · rintro rfl
    refine ⟨12, ?_⟩
    intro l _
    change sumLong l = 12 * (moment 2 l) ^ 2
    norm_num [long_formula]

private theorem type_g : Admits sumG2 (fun l => ∑ i, l i = 0) := by
  refine ⟨90, ?_⟩
  intro l hl
  have hlast := third_coordinate l hl
  simp only [sumG2, signed_fourth, Fin.sum_univ_three, hlast]
  ring

private theorem half_sign_pair (x y z : ℝ) :
    (∑ c ∈ pm, ∑ d ∈ pm, ((x + c * y + d * z) / 2) ^ 4) =
      (x ^ 4 + 6 * x ^ 2 * (y ^ 2 + z ^ 2) + y ^ 4 + 6 * y ^ 2 * z ^ 2 + z ^ 4) / 4 := by
  simp only [sum_pm, one_mul, neg_one_mul]
  ring

private theorem half_signs (w x y z : ℝ) :
    (∑ a ∈ pm, ∑ b ∈ pm, ∑ c ∈ pm, ∑ d ∈ pm,
      ((a * w + b * x + c * y + d * z) / 2) ^ 4) =
      3 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 2 * (w ^ 4 + x ^ 4 + y ^ 4 + z ^ 4) := by
  simp only [half_sign_pair]
  simp only [sum_pm, one_mul, neg_one_mul]
  ring

private theorem type_f : Admits sumF4 (fun _ => True) := by
  refine ⟨15, ?_⟩
  intro l _
  simp only [sumF4, long_formula, short_formula, half_signs, moment, Fin.sum_univ_four]
  norm_num <;> ring

theorem main_proof :
    (∀ n : ℕ, 1 ≤ n → (Admits (sumA : (Fin (n + 1) → ℝ) → ℝ) (fun l => ∑ i, l i = 0) ↔ n ≤ 2)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ Admits (fun l : Fin n → ℝ => sumLong l + sumShort 1 l) (fun _ => True)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ Admits (fun l : Fin n → ℝ => sumLong l + sumShort 2 l) (fun _ => True)) ∧
    (∀ n : ℕ, 3 ≤ n → (Admits (sumLong : (Fin n → ℝ) → ℝ) (fun _ => True) ↔ n = 4)) ∧
    Admits sumG2 (fun l => ∑ i, l i = 0) ∧
    Admits sumF4 (fun _ => True) := by
  exact ⟨type_a, type_b, type_c, type_d, type_g, type_f⟩

end RootFourthMomentProof

theorem OMA.solution : type_of% @OMA.S_mo_437059.main := RootFourthMomentProof.main_proof
