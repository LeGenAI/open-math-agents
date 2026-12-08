import OMAStatements.S_mo_349145

namespace NormAdjProof

open OMA.S_mo_349145

lemma sqrt_degree_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) (v : V) :
    Real.sqrt (G.degree v) ≠ 0 := by
  have hpos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hdeg v)
  exact ne_of_gt (Real.sqrt_pos.mpr hpos)

lemma diagonal_mul_entry {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R]
    (d : V → R) (M : Matrix V V R) (i j : V) :
    (Matrix.diagonal d * M) i j = d i * M i j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply, if_pos (rfl : i = i)]
  · intro k _ hki
    rw [Matrix.diagonal_apply, if_neg hki.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma mul_diagonal_entry {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R]
    (M : Matrix V V R) (d : V → R) (i j : V) :
    (M * Matrix.diagonal d) i j = M i j * d j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.diagonal_apply, if_pos (rfl : j = j)]
  · intro k _ hkj
    rw [Matrix.diagonal_apply, if_neg hkj, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

lemma sqrt_mul_walkMat_mul_inv_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) (i j : V) :
    Real.sqrt (G.degree i) * walkMat G i j * (Real.sqrt (G.degree j))⁻¹ = normMat G i j := by
  have hsi : Real.sqrt (G.degree i) ≠ 0 := sqrt_degree_ne_zero G hdeg i
  have hsj : Real.sqrt (G.degree j) ≠ 0 := sqrt_degree_ne_zero G hdeg j
  have hdi : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hdeg i))
  have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg (G.degree i))
  simp only [walkMat, normMat, Matrix.of_apply]
  rw [eq_div_iff (mul_ne_zero hsi hsj)]
  calc Real.sqrt (G.degree i) * ((if G.Adj i j then (1 : ℝ) else 0) / (G.degree i : ℝ)) *
          (Real.sqrt (G.degree j))⁻¹ * (Real.sqrt (G.degree i) * Real.sqrt (G.degree j))
      = ((if G.Adj i j then (1 : ℝ) else 0) / (G.degree i : ℝ) *
          (Real.sqrt (G.degree i) * Real.sqrt (G.degree i))) *
          ((Real.sqrt (G.degree j))⁻¹ * Real.sqrt (G.degree j)) := by ring
    _ = (if G.Adj i j then (1 : ℝ) else 0) / (G.degree i : ℝ) * (G.degree i : ℝ) := by
          rw [hsq, inv_mul_cancel₀ hsj, mul_one]
    _ = (if G.Adj i j then (1 : ℝ) else 0) * ((G.degree i : ℝ)⁻¹ * (G.degree i : ℝ)) := by
          rw [div_eq_mul_inv, mul_assoc]
    _ = if G.Adj i j then (1 : ℝ) else 0 := by
          rw [inv_mul_cancel₀ hdi, mul_one]

lemma sum_ite_adj_eq_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
  have hfilt : Finset.univ.filter (fun j => G.Adj i j) = G.neighborFinset i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
  calc (∑ j : V, if G.Adj i j then (1 : ℝ) else 0)
      = ∑ j ∈ Finset.univ.filter (fun j => G.Adj i j), (1 : ℝ) := by rw [Finset.sum_filter]
    _ = ∑ j ∈ G.neighborFinset i, (1 : ℝ) := by rw [hfilt]
    _ = ((G.neighborFinset i).card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (G.degree i : ℝ) := by rw [SimpleGraph.card_neighborFinset_eq_degree]

lemma normMat_isSymm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (normMat G).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp only [Matrix.transpose_apply, normMat, Matrix.of_apply]
  have hite : (if G.Adj j i then (1 : ℝ) else 0) = if G.Adj i j then (1 : ℝ) else 0 := by
    by_cases h : G.Adj i j
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  rw [hite, mul_comm (Real.sqrt (G.degree j))]

lemma normMat_charpoly_eq_walkMat_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) :
    (normMat G).charpoly = (walkMat G).charpoly := by
  have hC_mul : ∀ a b : ℝ, Polynomial.C a * Polynomial.C b = Polynomial.C (a * b) :=
    fun a b => (map_mul (Polynomial.C : ℝ →+* Polynomial ℝ) a b).symm
  have hC_one : Polynomial.C (1 : ℝ) = (1 : Polynomial ℝ) :=
    map_one (Polynomial.C : ℝ →+* Polynomial ℝ)
  let P : Matrix V V (Polynomial ℝ) :=
    Matrix.diagonal (fun i => Polynomial.C (Real.sqrt (G.degree i)))
  let Q : Matrix V V (Polynomial ℝ) :=
    Matrix.diagonal (fun i => Polynomial.C ((Real.sqrt (G.degree i))⁻¹))
  have hPQ : P * Q = 1 := by
    ext i j
    dsimp only [P, Q]
    rw [diagonal_mul_entry, Matrix.diagonal_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos (rfl : i = i), if_pos (rfl : i = i), hC_mul,
        mul_inv_cancel₀ (sqrt_degree_ne_zero G hdeg i), hC_one]
    · rw [if_neg h, if_neg h, mul_zero]
  have hcm : P * (walkMat G).charmatrix * Q = (normMat G).charmatrix := by
    refine Matrix.ext fun i j => ?_
    dsimp only [P, Q]
    rw [mul_diagonal_entry, diagonal_mul_entry]
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
      have h1 : Polynomial.C (Real.sqrt (G.degree i)) *
          Polynomial.C ((Real.sqrt (G.degree i))⁻¹) = 1 := by
        rw [hC_mul, mul_inv_cancel₀ (sqrt_degree_ne_zero G hdeg i), hC_one]
      have h2 : Polynomial.C (Real.sqrt (G.degree i)) * Polynomial.C (walkMat G i i) *
          Polynomial.C ((Real.sqrt (G.degree i))⁻¹) = Polynomial.C (normMat G i i) := by
        rw [hC_mul, hC_mul, sqrt_mul_walkMat_mul_inv_sqrt G hdeg i i]
      calc Polynomial.C (Real.sqrt (G.degree i)) *
              (Polynomial.X - Polynomial.C (walkMat G i i)) *
              Polynomial.C ((Real.sqrt (G.degree i))⁻¹)
          = (Polynomial.C (Real.sqrt (G.degree i)) *
              Polynomial.C ((Real.sqrt (G.degree i))⁻¹)) * Polynomial.X -
              Polynomial.C (Real.sqrt (G.degree i)) * Polynomial.C (walkMat G i i) *
              Polynomial.C ((Real.sqrt (G.degree i))⁻¹) := by ring
        _ = 1 * Polynomial.X - Polynomial.C (normMat G i i) := by rw [h1, h2]
        _ = Polynomial.X - Polynomial.C (normMat G i i) := by rw [one_mul]
    · rw [Matrix.charmatrix_apply_ne]
      · rw [Matrix.charmatrix_apply_ne]
        · have h2 : Polynomial.C (Real.sqrt (G.degree i)) * Polynomial.C (walkMat G i j) *
              Polynomial.C ((Real.sqrt (G.degree j))⁻¹) = Polynomial.C (normMat G i j) := by
            rw [hC_mul, hC_mul, sqrt_mul_walkMat_mul_inv_sqrt G hdeg i j]
          calc Polynomial.C (Real.sqrt (G.degree i)) * -Polynomial.C (walkMat G i j) *
                  Polynomial.C ((Real.sqrt (G.degree j))⁻¹)
              = -(Polynomial.C (Real.sqrt (G.degree i)) * Polynomial.C (walkMat G i j) *
                  Polynomial.C ((Real.sqrt (G.degree j))⁻¹)) := by ring
            _ = -Polynomial.C (normMat G i j) := by rw [h2]
        · exact h
      · exact h
  change (normMat G).charmatrix.det = (walkMat G).charmatrix.det
  rw [← hcm, Matrix.det_mul, Matrix.det_mul]
  have hdet : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  calc P.det * (walkMat G).charmatrix.det * Q.det
      = (P.det * Q.det) * (walkMat G).charmatrix.det := by ring
    _ = 1 * (walkMat G).charmatrix.det := by rw [hdet]
    _ = (walkMat G).charmatrix.det := one_mul _

lemma normMat_mulVec_sqrt_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) :
    (normMat G).mulVec (fun i => Real.sqrt (G.degree i)) =
      (fun i => Real.sqrt (G.degree i)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  have hsi : Real.sqrt (G.degree i) ≠ 0 := sqrt_degree_ne_zero G hdeg i
  have hterm : ∀ j : V, normMat G i j * Real.sqrt (G.degree j) =
      (if G.Adj i j then (1 : ℝ) else 0) / Real.sqrt (G.degree i) := by
    intro j
    have hsj : Real.sqrt (G.degree j) ≠ 0 := sqrt_degree_ne_zero G hdeg j
    simp only [normMat, Matrix.of_apply]
    rw [eq_div_iff hsi]
    calc (if G.Adj i j then (1 : ℝ) else 0) /
            (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) *
            Real.sqrt (G.degree j) * Real.sqrt (G.degree i)
        = (if G.Adj i j then (1 : ℝ) else 0) /
            (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) *
            (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) := by ring
      _ = (if G.Adj i j then (1 : ℝ) else 0) *
            ((Real.sqrt (G.degree i) * Real.sqrt (G.degree j))⁻¹ *
            (Real.sqrt (G.degree i) * Real.sqrt (G.degree j))) := by
            rw [div_eq_mul_inv, mul_assoc]
      _ = if G.Adj i j then (1 : ℝ) else 0 := by
            rw [inv_mul_cancel₀ (mul_ne_zero hsi hsj), mul_one]
  calc ∑ j : V, normMat G i j * Real.sqrt (G.degree j)
      = ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) / Real.sqrt (G.degree i) :=
          Finset.sum_congr rfl (fun j _ => hterm j)
    _ = (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) / Real.sqrt (G.degree i) := by
          rw [Finset.sum_div]
    _ = (G.degree i : ℝ) / Real.sqrt (G.degree i) := by
          rw [sum_ite_adj_eq_degree]
    _ = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) / Real.sqrt (G.degree i) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg (G.degree i))]
    _ = Real.sqrt (G.degree i) := by
          rw [mul_div_assoc, div_self hsi, mul_one]

lemma walkMat_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) : 0 ≤ walkMat G i j := by
  simp only [walkMat, Matrix.of_apply]
  apply div_nonneg
  · by_cases h : G.Adj i j
    · rw [if_pos h]
      exact zero_le_one
    · rw [if_neg h]
  · exact Nat.cast_nonneg _

lemma sum_walkMat_row {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) (i : V) :
    ∑ j : V, walkMat G i j = 1 := by
  simp only [walkMat, Matrix.of_apply]
  rw [← Finset.sum_div, sum_ite_adj_eq_degree]
  exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt (hdeg i)))

lemma normMat_eigenvalue_abs_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, 0 < G.degree v) (μ : ℝ)
    (hx : ∃ x : V → ℝ, x ≠ 0 ∧ (normMat G).mulVec x = μ • x) : |μ| ≤ 1 := by
  rcases hx with ⟨x, hx0, hμ⟩
  let y : V → ℝ := fun i => x i / Real.sqrt (G.degree i)
  have hy_eig : ∀ i : V, (∑ j : V, walkMat G i j * y j) = μ * y i := by
    intro i
    have hsi : Real.sqrt (G.degree i) ≠ 0 := sqrt_degree_ne_zero G hdeg i
    have hrow : ∑ j : V, normMat G i j * x j = μ * x i := by
      have h := congrFun hμ i
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
    have hterm : ∀ j : V, walkMat G i j * y j =
        (normMat G i j * x j) / Real.sqrt (G.degree i) := by
      intro j
      dsimp only [y]
      rw [eq_div_iff hsi]
      calc walkMat G i j * (x j / Real.sqrt (G.degree j)) * Real.sqrt (G.degree i)
          = (Real.sqrt (G.degree i) * walkMat G i j * (Real.sqrt (G.degree j))⁻¹) * x j := by
              rw [div_eq_mul_inv]; ring
        _ = normMat G i j * x j := by rw [sqrt_mul_walkMat_mul_inv_sqrt G hdeg i j]
    calc ∑ j : V, walkMat G i j * y j
        = ∑ j : V, (normMat G i j * x j) / Real.sqrt (G.degree i) :=
            Finset.sum_congr rfl (fun j _ => hterm j)
      _ = (∑ j : V, normMat G i j * x j) / Real.sqrt (G.degree i) := by rw [Finset.sum_div]
      _ = (μ * x i) / Real.sqrt (G.degree i) := by rw [hrow]
      _ = μ * y i := by dsimp only [y]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  have hv₀ : ∃ v₀ : V, x v₀ ≠ 0 := by
    by_contra h
    apply hx0
    ext v
    simp only [Pi.zero_apply]
    by_contra hv
    exact h ⟨v, hv⟩
  rcases hv₀ with ⟨v₀, hv₀⟩
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  rcases Finset.exists_max_image Finset.univ (fun i => |y i|) hne with ⟨i₀, _, hi₀⟩
  have hyi₀_pos : 0 < |y i₀| := by
    have hv₀_pos : 0 < |y v₀| := by
      dsimp only [y]
      exact abs_pos.mpr (div_ne_zero hv₀ (sqrt_degree_ne_zero G hdeg v₀))
    exact lt_of_lt_of_le hv₀_pos (hi₀ v₀ (Finset.mem_univ v₀))
  have hle1 : μ * y i₀ ≤ |y i₀| := by
    calc μ * y i₀
        = ∑ j : V, walkMat G i₀ j * y j := (hy_eig i₀).symm
      _ ≤ ∑ j : V, walkMat G i₀ j * |y i₀| := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left
              (abs_le.mp (hi₀ j (Finset.mem_univ j))).2
              (walkMat_nonneg G i₀ j)
      _ = (∑ j : V, walkMat G i₀ j) * |y i₀| := by rw [Finset.sum_mul]
      _ = |y i₀| := by rw [sum_walkMat_row G hdeg i₀, one_mul]
  have hle2 : -|y i₀| ≤ μ * y i₀ := by
    calc -|y i₀|
        = (∑ j : V, walkMat G i₀ j) * (-|y i₀|) := by rw [sum_walkMat_row G hdeg i₀, one_mul]
      _ = ∑ j : V, walkMat G i₀ j * (-|y i₀|) := by rw [Finset.sum_mul]
      _ ≤ ∑ j : V, walkMat G i₀ j * y j := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left
              (abs_le.mp (hi₀ j (Finset.mem_univ j))).1
              (walkMat_nonneg G i₀ j)
      _ = μ * y i₀ := hy_eig i₀
  have habs : |μ| * |y i₀| ≤ |y i₀| := by
    rw [← abs_mul, abs_le]
    exact ⟨hle2, hle1⟩
  by_contra h
  simp only [not_le] at h
  have h2 : 1 * |y i₀| < |μ| * |y i₀| := mul_lt_mul_of_pos_right h hyi₀_pos
  linarith

theorem main_proof : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, 0 < G.degree v) →
    (normMat G).IsSymm ∧
    (normMat G).charpoly = (walkMat G).charpoly ∧
    (normMat G).mulVec (fun i => Real.sqrt (G.degree i)) = (fun i => Real.sqrt (G.degree i)) ∧
    (∀ μ : ℝ, (∃ x : V → ℝ, x ≠ 0 ∧ (normMat G).mulVec x = μ • x) → |μ| ≤ 1) := by
  intro V _ _ G _ hdeg
  exact ⟨normMat_isSymm G,
    normMat_charpoly_eq_walkMat_charpoly G hdeg,
    normMat_mulVec_sqrt_degree G hdeg,
    normMat_eigenvalue_abs_le_one G hdeg⟩

end NormAdjProof

theorem OMA.solution : type_of% @OMA.S_mo_349145.main := NormAdjProof.main_proof
