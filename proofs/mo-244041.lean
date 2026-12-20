import OMAStatements.S_mo_244041

namespace Sol

open OMA.S_mo_244041

theorem det_all (k : ℤ) (i : Fin 4) : det2 (ray k i) (ray k (i + 1)) = 1 := by
  fin_cases i
  · show (1 : ℤ) * 1 - 0 * 0 = 1
    ring
  · show (0 : ℤ) * k - 1 * (-1) = 1
    ring
  · show (-1 : ℤ) * (-1) - k * 0 = 1
    ring
  · show (0 : ℤ) * 0 - (-1) * 1 = 1
    ring

theorem weakData_eq (k : ℤ) : weakData k = ({(0, 0)}, 1) := by
  unfold weakData
  refine Prod.ext ?_ rfl
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0' : m.1 * 1 + m.2 * 0 = 0 := h 0 (by decide)
    have h3' : m.1 * 0 + m.2 * (-1) = 0 := h 3 (by decide)
    have h0 : m.1 = 0 := by linarith
    have h3 : m.2 = 0 := by linarith
    exact Prod.ext h0 h3
  · rintro rfl i _
    show (0 : ℤ) * (ray k i).1 + 0 * (ray k i).2 = 0
    ring

theorem intersects_iff (k : ℤ) (J : Fin 4 → ℤ) : intersects k J ↔ J = ![1, -k, 1, 0] := by
  unfold intersects
  constructor
  · rintro ⟨h0, h2, h3, hm⟩
    have h := hm (0, 1)
    rw [Fin.sum_univ_four] at h
    have h' : ((0 : ℤ) * 1 + 1 * 0) * J 0 + (0 * 0 + 1 * 1) * J 1 + (0 * (-1) + 1 * k) * J 2
        + (0 * 0 + 1 * (-1)) * J 3 = 0 := h
    rw [h0, h2, h3] at h'
    have h1 : J 1 = -k := by linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro rfl
    refine ⟨rfl, rfl, rfl, fun m => ?_⟩
    rw [Fin.sum_univ_four]
    show (m.1 * 1 + m.2 * 0) * 1 + (m.1 * 0 + m.2 * 1) * (-k) + (m.1 * (-1) + m.2 * k) * 1
        + (m.1 * 0 + m.2 * (-1)) * 0 = 0
    ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_244041.main := by
  constructor
  · intro k
    refine ⟨Sol.det_all k, ?_, Sol.weakData_eq k, Sol.intersects_iff k, ?_⟩
    · intro x y
      by_cases hx : 0 ≤ x
      · by_cases hy : 0 ≤ y
        · refine ⟨0, x, y, hx, hy, ?_, ?_⟩
          · show x = x * ((1 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
          · show y = x * ((0 : ℤ) : ℝ) + y * ((1 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
        · refine ⟨3, -y, x, by linarith, hx, ?_, ?_⟩
          · show x = -y * ((0 : ℤ) : ℝ) + x * ((1 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
          · show y = -y * ((-1 : ℤ) : ℝ) + x * ((0 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
      · by_cases hyk : 0 ≤ y + (k : ℝ) * x
        · refine ⟨1, y + (k : ℝ) * x, -x, hyk, by linarith, ?_, ?_⟩
          · show x = (y + (k : ℝ) * x) * ((0 : ℤ) : ℝ) + -x * ((-1 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
          · show y = (y + (k : ℝ) * x) * ((1 : ℤ) : ℝ) + -x * (k : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
        · refine ⟨2, -x, -(k : ℝ) * x - y, by linarith, by linarith, ?_, ?_⟩
          · show x = -x * ((-1 : ℤ) : ℝ) + (-(k : ℝ) * x - y) * ((0 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
          · show y = -x * (k : ℝ) + (-(k : ℝ) * x - y) * ((-1 : ℤ) : ℝ)
            simp only [Int.cast_one, Int.cast_zero, Int.cast_neg]
            ring
    · intro J hJ hk n m
      have hJe := (Sol.intersects_iff k J).mp hJ
      subst hJe
      have hnn : 0 ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg (fun i _ => by omega)
      show -k ≠ ∑ i, (m i : ℤ)
      omega
  · rintro ⟨rule, hrule⟩
    have e1 := hrule 1 (by norm_num) _ ((Sol.intersects_iff 1 _).mpr rfl)
    have e2 := hrule 2 (by norm_num) _ ((Sol.intersects_iff 2 _).mpr rfl)
    rw [Sol.weakData_eq] at e1 e2
    have h12 : (-1 : ℤ) = -2 := e1.symm.trans e2
    omega
