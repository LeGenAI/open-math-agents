import OMAStatements.S_mo_182290

namespace DegreeCorrelationProof

open OMA.S_mo_182290

private theorem column_sum {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hs : ∀ i j, X i j = X j i) (j : Fin n) : (∑ i, X i j) = deg X j :=
  Finset.sum_congr rfl (fun i _ => hs i j)

private theorem sum_four_factors {n : ℕ} (X : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (r : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, r * f a * g b * X c d) =
      r * (∑ a, f a) * (∑ b, g b) * (∑ c, deg X c) := by
  have htail (s : ℝ) : (∑ c, ∑ d, s * X c d) = s * ∑ c, deg X c := by
    simp only [← Finset.mul_sum, deg]
  simp only [htail]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

private theorem common_term {n : ℕ} (X : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, X i j * X i k * X a b * X a c) =
      (∑ i, deg X i ^ 2) ^ 2 := by
  have htail (r : ℝ) :
      (∑ a, ∑ b, ∑ c, r * X a b * X a c) = r * ∑ a, deg X a ^ 2 := by
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, deg, pow_two]
  simp only [htail]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, deg, pow_two]

private theorem numer_moments {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hs : ∀ i j, X i j = X j i) :
    numer X = (∑ i, deg X i) * (∑ i, ∑ j, X i j * deg X i * deg X j) -
      (∑ i, deg X i ^ 2) ^ 2 := by
  rw [numer, common_term X]
  calc
    _ = (∑ i, ∑ j, X i j * deg X i * deg X j) * (∑ i, deg X i) -
        (∑ i, deg X i ^ 2) ^ 2 := by
      simp only [sum_four_factors X, column_sum X hs]
      simp only [← Finset.sum_mul, deg]
    _ = _ := by ring

private theorem denom_moments {n : ℕ} (X : Fin n → Fin n → ℝ) :
    denom X = (∑ i, deg X i) * (∑ i, deg X i ^ 3) - (∑ i, deg X i ^ 2) ^ 2 := by
  rw [denom, common_term X]
  calc
    _ = (∑ i, deg X i * deg X i * deg X i) * (∑ i, deg X i) -
        (∑ i, deg X i ^ 2) ^ 2 := by
      simp only [sum_four_factors X]
      simp only [← Finset.sum_mul, deg]
    _ = _ := by
      simp only [pow_three']
      ring

private theorem denom_as_square_sum {n : ℕ} (X : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, deg X i * deg X j * (deg X i - deg X j) ^ 2) = 2 * denom X := by
  let d := deg X
  change (∑ i, ∑ j, d i * d j * (d i - d j) ^ 2) = 2 * denom X
  rw [denom_moments]
  calc
    _ = ∑ i, ∑ j, (d i ^ 3 * d j + d i * d j ^ 3 - 2 * (d i ^ 2 * d j ^ 2)) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    _ = (∑ i, ∑ j, d i ^ 3 * d j) + (∑ i, ∑ j, d i * d j ^ 3) -
        2 * (∑ i, ∑ j, d i ^ 2 * d j ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
      change _ = 2 * ((∑ i, d i) * (∑ i, d i ^ 3) - (∑ i, d i ^ 2) ^ 2)
      simp only [← Fintype.sum_mul_sum]
      ring

private theorem denom_properties {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hd : ∀ i, 0 ≤ deg X i) :
    0 ≤ denom X ∧
      (denom X = 0 ↔ ∀ i j, 0 < deg X i → 0 < deg X j → deg X i = deg X j) := by
  let V (i j : Fin n) := deg X i * deg X j * (deg X i - deg X j) ^ 2
  have hV : (∑ i, ∑ j, V i j) = 2 * denom X := denom_as_square_sum X
  have hentry (i j : Fin n) : 0 ≤ V i j :=
    mul_nonneg (mul_nonneg (hd i) (hd j)) (sq_nonneg _)
  have hrow (i : Fin n) : 0 ≤ ∑ j, V i j :=
    Finset.sum_nonneg (fun j _ => hentry i j)
  have hsum : 0 ≤ ∑ i, ∑ j, V i j := Finset.sum_nonneg (fun i _ => hrow i)
  rw [hV] at hsum
  refine ⟨by linarith only [hsum], ?_⟩
  constructor
  · intro h i j hi hj
    have hz : (∑ a, ∑ b, V a b) = 0 := by rw [hV, h, mul_zero]
    have hzi : (∑ b, V i b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hrow a)).mp hz i (Finset.mem_univ i)
    have hzij : V i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hentry i b)).mp hzi j (Finset.mem_univ j)
    change deg X i * deg X j * (deg X i - deg X j) ^ 2 = 0 at hzij
    have hsquare : (deg X i - deg X j) ^ 2 = 0 :=
      (mul_eq_zero.mp hzij).resolve_left (ne_of_gt (mul_pos hi hj))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsquare)
  · intro h
    have hz : (∑ i, ∑ j, V i j) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      change deg X i * deg X j * (deg X i - deg X j) ^ 2 = 0
      by_cases hi : deg X i = 0
      · simp only [hi, zero_mul]
      by_cases hj : deg X j = 0
      · simp only [hj, mul_zero, zero_mul]
      have hij := h i j (lt_of_le_of_ne (hd i) (Ne.symm hi))
        (lt_of_le_of_ne (hd j) (Ne.symm hj))
      simp only [hij, sub_self, pow_two, mul_zero]
    rw [hV] at hz
    linarith only [hz]

private theorem numer_abs_le_denom {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hs : ∀ i j, X i j = X j i) (hX : ∀ i j, 0 ≤ X i j) : |numer X| ≤ denom X := by
  let d := deg X
  let m : ℝ := ∑ i, d i
  let S : ℝ := ∑ i, d i ^ 2
  let T : ℝ := ∑ i, d i ^ 3
  let E : ℝ := ∑ i, ∑ j, X i j * d i * d j
  have hm : 0 ≤ m :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hX i j))
  have hD : denom X = m * T - S ^ 2 := denom_moments X
  have hN : numer X = m * E - S ^ 2 := numer_moments X hs
  have hRows (f : Fin n → ℝ) : (∑ i, ∑ j, X i j * f i) = ∑ i, d i * f i := by
    simp only [← Finset.sum_mul, d, deg]
  have hCols (f : Fin n → ℝ) : (∑ i, ∑ j, X i j * f j) = ∑ j, d j * f j := by
    calc
      _ = ∑ j, ∑ i, X i j * f j := Finset.sum_comm
      _ = _ := by simp only [← Finset.sum_mul, column_sum X hs, d]
  have hMean : (∑ i, ∑ j, X i j * (d i + d j)) = 2 * S := by
    simp only [mul_add, Finset.sum_add_distrib, hRows d, hCols d, ← pow_two, two_mul, S]
  have hQuad (t : ℝ) :
      (∑ i, ∑ j, X i j * (d i + t * d j) ^ 2) = T + t ^ 2 * T + (2 * t) * E := by
    have cube (x : ℝ) : x * x ^ 2 = x ^ 3 := by ring
    calc
      _ = ∑ i, ∑ j, (X i j * d i ^ 2 + t ^ 2 * (X i j * d j ^ 2) +
          (2 * t) * (X i j * d i * d j)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          hRows (fun i => d i ^ 2), hCols (fun i => d i ^ 2), cube, T, E]
  have hDifference : 0 ≤ T + (-1 : ℝ) ^ 2 * T + (2 * (-1)) * E := by
    rw [← hQuad (-1)]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hX i j) (sq_nonneg _)))
  have hET : E ≤ T := by linarith only [hDifference]
  have hUpper : numer X ≤ denom X := by
    rw [hN, hD]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hET hm) _
  have hPlus : (∑ i, ∑ j, X i j * (d i + d j) ^ 2) = T + T + 2 * E := by
    simpa only [one_mul, mul_one, one_pow] using hQuad 1
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin n × Fin n))
    (f := fun p => X p.1 p.2)
    (g := fun p => X p.1 p.2 * (d p.1 + d p.2) ^ 2)
    (r := fun p => X p.1 p.2 * (d p.1 + d p.2))
    (fun p _ => hX p.1 p.2)
    (fun p _ => mul_nonneg (hX p.1 p.2) (sq_nonneg _))
    (fun p _ => le_of_eq (by ring))
  simp only [Fintype.sum_prod_type] at hCS
  change (∑ i, ∑ j, X i j * (d i + d j)) ^ 2 ≤
    m * (∑ i, ∑ j, X i j * (d i + d j) ^ 2) at hCS
  rw [hMean, hPlus] at hCS
  have hLower : -denom X ≤ numer X := by
    rw [hD, hN]
    nlinarith only [hCS]
  exact abs_le.mpr ⟨hLower, hUpper⟩

theorem main_proof : ∀ (n : ℕ) (X : Fin n → Fin n → ℝ),
    (∀ i j, X i j = X j i) → (∀ i j, X i j = 0 ∨ X i j = 1) → (∀ i, X i i = 0) →
    0 ≤ denom X ∧ |numer X| ≤ denom X ∧
    (denom X = 0 ↔ ∀ i j, 0 < deg X i → 0 < deg X j → deg X i = deg X j) := by
  intro n X hs h01 _
  have hX (i j : Fin n) : 0 ≤ X i j := by
    rcases h01 i j with h | h <;> rw [h] <;> norm_num
  have hd (i : Fin n) : 0 ≤ deg X i := Finset.sum_nonneg (fun j _ => hX i j)
  obtain ⟨hD, hZero⟩ := denom_properties X hd
  exact ⟨hD, numer_abs_le_denom X hs hX, hZero⟩

end DegreeCorrelationProof

theorem OMA.solution : type_of% @OMA.S_mo_182290.main := DegreeCorrelationProof.main_proof
