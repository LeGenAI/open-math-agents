import OMAStatements.S_mo_492780

namespace P492780
open OMA.S_mo_492780

abbrev gA : G := PresentedGroup.of 0
abbrev gB : G := PresentedGroup.of 1
abbrev gC : G := PresentedGroup.of 2

theorem braid (i j : Fin 3) :
    (PresentedGroup.of i : G) * PresentedGroup.of j * PresentedGroup.of i =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) (Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

theorem abc : gA * gB * gC = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) (Or.inr rfl)
  simp only [map_mul] at h
  exact h

theorem brAB : gA * gB * gA = gB * gA * gB := braid 0 1

theorem rAB (t : G) : gA * (gB * (gA * t)) = gB * (gA * (gB * t)) := by
  simp only [← mul_assoc, brAB]

theorem brAC : gA * gC * gA = gC * gA * gC := braid 0 2

theorem rAC (t : G) : gA * (gC * (gA * t)) = gC * (gA * (gC * t)) := by
  simp only [← mul_assoc, brAC]

theorem brBC : gB * gC * gB = gC * gB * gC := braid 1 2

theorem rBC (t : G) : gB * (gC * (gB * t)) = gC * (gB * (gC * t)) := by
  simp only [← mul_assoc, brBC]

theorem rABC (t : G) : gA * (gB * (gC * t)) = t := by
  simp only [← mul_assoc, abc, one_mul]

noncomputable def w0 : G := 1
noncomputable def w1 : G := w0 * gA
noncomputable def w3 : G := w0 * gB
noncomputable def w5 : G := w0 * gC
noncomputable def w7 : G := w1 * gA
noncomputable def w6 : G := w1 * gB
noncomputable def w9 : G := w1 * gC
noncomputable def w16 : G := w3 * gB
noncomputable def w2 : G := w3 * gC
noncomputable def w4 : G := w5 * gA
noncomputable def w19 : G := w5 * gC
noncomputable def w21 : G := w7 * gA
noncomputable def w10 : G := w7 * gB
noncomputable def w17 : G := w7 * gC
noncomputable def w15 : G := w6 * gB
noncomputable def w8 : G := w9 * gA
noncomputable def w12 : G := w9 * gC
noncomputable def w14 : G := w2 * gC
noncomputable def w11 : G := w21 * gA
noncomputable def w18 : G := w21 * gB
noncomputable def w20 : G := w21 * gC
noncomputable def w13 : G := w10 * gB
noncomputable def w22 : G := w17 * gA
noncomputable def w23 : G := w11 * gC

theorem e_0_0 : w0 * gA = w1 := rfl
theorem t_0_0 (t : G) : w0 * (gA * t) = w1 * t := by
  rw [← mul_assoc, e_0_0]

theorem e_0_1 : w0 * gB = w3 := rfl
theorem t_0_1 (t : G) : w0 * (gB * t) = w3 * t := by
  rw [← mul_assoc, e_0_1]

theorem e_0_2 : w0 * gC = w5 := rfl
theorem t_0_2 (t : G) : w0 * (gC * t) = w5 * t := by
  rw [← mul_assoc, e_0_2]

theorem e_1_0 : w1 * gA = w7 := rfl
theorem t_1_0 (t : G) : w1 * (gA * t) = w7 * t := by
  rw [← mul_assoc, e_1_0]

theorem e_1_1 : w1 * gB = w6 := rfl
theorem t_1_1 (t : G) : w1 * (gB * t) = w6 * t := by
  rw [← mul_assoc, e_1_1]

theorem e_1_2 : w1 * gC = w9 := rfl
theorem t_1_2 (t : G) : w1 * (gC * t) = w9 * t := by
  rw [← mul_assoc, e_1_2]

theorem e_3_1 : w3 * gB = w16 := rfl
theorem t_3_1 (t : G) : w3 * (gB * t) = w16 * t := by
  rw [← mul_assoc, e_3_1]

theorem e_3_2 : w3 * gC = w2 := rfl
theorem t_3_2 (t : G) : w3 * (gC * t) = w2 * t := by
  rw [← mul_assoc, e_3_2]

theorem e_5_0 : w5 * gA = w4 := rfl
theorem t_5_0 (t : G) : w5 * (gA * t) = w4 * t := by
  rw [← mul_assoc, e_5_0]

theorem e_5_2 : w5 * gC = w19 := rfl
theorem t_5_2 (t : G) : w5 * (gC * t) = w19 * t := by
  rw [← mul_assoc, e_5_2]

theorem e_7_0 : w7 * gA = w21 := rfl
theorem t_7_0 (t : G) : w7 * (gA * t) = w21 * t := by
  rw [← mul_assoc, e_7_0]

theorem e_7_1 : w7 * gB = w10 := rfl
theorem t_7_1 (t : G) : w7 * (gB * t) = w10 * t := by
  rw [← mul_assoc, e_7_1]

theorem e_7_2 : w7 * gC = w17 := rfl
theorem t_7_2 (t : G) : w7 * (gC * t) = w17 * t := by
  rw [← mul_assoc, e_7_2]

theorem e_6_1 : w6 * gB = w15 := rfl
theorem t_6_1 (t : G) : w6 * (gB * t) = w15 * t := by
  rw [← mul_assoc, e_6_1]

theorem e_9_0 : w9 * gA = w8 := rfl
theorem t_9_0 (t : G) : w9 * (gA * t) = w8 * t := by
  rw [← mul_assoc, e_9_0]

theorem e_9_2 : w9 * gC = w12 := rfl
theorem t_9_2 (t : G) : w9 * (gC * t) = w12 * t := by
  rw [← mul_assoc, e_9_2]

theorem e_2_2 : w2 * gC = w14 := rfl
theorem t_2_2 (t : G) : w2 * (gC * t) = w14 * t := by
  rw [← mul_assoc, e_2_2]

theorem e_21_0 : w21 * gA = w11 := rfl
theorem t_21_0 (t : G) : w21 * (gA * t) = w11 * t := by
  rw [← mul_assoc, e_21_0]

theorem e_21_1 : w21 * gB = w18 := rfl
theorem t_21_1 (t : G) : w21 * (gB * t) = w18 * t := by
  rw [← mul_assoc, e_21_1]

theorem e_21_2 : w21 * gC = w20 := rfl
theorem t_21_2 (t : G) : w21 * (gC * t) = w20 * t := by
  rw [← mul_assoc, e_21_2]

theorem e_10_1 : w10 * gB = w13 := rfl
theorem t_10_1 (t : G) : w10 * (gB * t) = w13 * t := by
  rw [← mul_assoc, e_10_1]

theorem e_17_0 : w17 * gA = w22 := rfl
theorem t_17_0 (t : G) : w17 * (gA * t) = w22 * t := by
  rw [← mul_assoc, e_17_0]

theorem e_11_2 : w11 * gC = w23 := rfl
theorem t_11_2 (t : G) : w11 * (gC * t) = w23 * t := by
  rw [← mul_assoc, e_11_2]

theorem e_4_2 : w4 * gC = w8 := by
  have h : ∀ t : G, w4 * (gC * t) = w8 * t := by
    intro t
    calc w4 * (gC * t)
        _ = w5 * (gA * (gC * t)) := (t_5_0 _).symm
        _ = w0 * (gC * (gA * (gC * t))) := (t_0_2 _).symm
        _ = w0 * (gA * (gC * (gA * t))) := congrArg (fun z => w0 * z) (rAC t).symm
        _ = w1 * (gC * (gA * t)) := t_0_0 _
        _ = w9 * (gA * t) := t_1_2 _
        _ = w8 * t := t_9_0 _
  simpa only [mul_one] using h 1

theorem t_4_2 (t : G) : w4 * (gC * t) = w8 * t := by
  rw [← mul_assoc, e_4_2]

theorem e_8_2 : w8 * gC = w22 := by
  have h : ∀ t : G, w8 * (gC * t) = w22 * t := by
    intro t
    calc w8 * (gC * t)
        _ = w9 * (gA * (gC * t)) := (t_9_0 _).symm
        _ = w1 * (gC * (gA * (gC * t))) := (t_1_2 _).symm
        _ = w1 * (gA * (gC * (gA * t))) := congrArg (fun z => w1 * z) (rAC t).symm
        _ = w7 * (gC * (gA * t)) := t_1_0 _
        _ = w17 * (gA * t) := t_7_2 _
        _ = w22 * t := t_17_0 _
  simpa only [mul_one] using h 1

theorem t_8_2 (t : G) : w8 * (gC * t) = w22 * t := by
  rw [← mul_assoc, e_8_2]

theorem e_6_2 : w6 * gC = w0 := by
  have h : ∀ t : G, w6 * (gC * t) = w0 * t := by
    intro t
    calc w6 * (gC * t)
        _ = w1 * (gB * (gC * t)) := (t_1_1 _).symm
        _ = w0 * (gA * (gB * (gC * t))) := (t_0_0 _).symm
        _ = w0 * t := congrArg (fun z => w0 * z) (rABC t)
  simpa only [mul_one] using h 1

theorem t_6_2 (t : G) : w6 * (gC * t) = w0 * t := by
  rw [← mul_assoc, e_6_2]

theorem e_10_2 : w10 * gC = w1 := by
  have h : ∀ t : G, w10 * (gC * t) = w1 * t := by
    intro t
    calc w10 * (gC * t)
        _ = w7 * (gB * (gC * t)) := (t_7_1 _).symm
        _ = w1 * (gA * (gB * (gC * t))) := (t_1_0 _).symm
        _ = w1 * t := congrArg (fun z => w1 * z) (rABC t)
  simpa only [mul_one] using h 1

theorem t_10_2 (t : G) : w10 * (gC * t) = w1 * t := by
  rw [← mul_assoc, e_10_2]

theorem e_2_0 : w2 * gA = w0 := by
  have h : ∀ t : G, w2 * (gA * (gB * (gC * t))) = w0 * (gB * (gC * t)) := by
    intro t
    calc w2 * (gA * (gB * (gC * t)))
        _ = w2 * t := congrArg (fun z => w2 * z) (rABC t)
        _ = w3 * (gC * t) := (t_3_2 _).symm
        _ = w0 * (gB * (gC * t)) := (t_0_1 _).symm
  have h1 := h (gC⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_2_0 (t : G) : w2 * (gA * t) = w0 * t := by
  rw [← mul_assoc, e_2_0]

theorem e_4_1 : w4 * gB = w0 := by
  have h : ∀ t : G, w4 * (gB * (gC * t)) = w0 * (gC * t) := by
    intro t
    calc w4 * (gB * (gC * t))
        _ = w5 * (gA * (gB * (gC * t))) := (t_5_0 _).symm
        _ = w5 * t := congrArg (fun z => w5 * z) (rABC t)
        _ = w0 * (gC * t) := (t_0_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_4_1 (t : G) : w4 * (gB * t) = w0 * t := by
  rw [← mul_assoc, e_4_1]

theorem e_18_2 : w18 * gC = w7 := by
  have h : ∀ t : G, w18 * (gC * t) = w7 * t := by
    intro t
    calc w18 * (gC * t)
        _ = w21 * (gB * (gC * t)) := (t_21_1 _).symm
        _ = w7 * (gA * (gB * (gC * t))) := (t_7_0 _).symm
        _ = w7 * t := congrArg (fun z => w7 * z) (rABC t)
  simpa only [mul_one] using h 1

theorem t_18_2 (t : G) : w18 * (gC * t) = w7 * t := by
  rw [← mul_assoc, e_18_2]

theorem e_8_1 : w8 * gB = w1 := by
  have h : ∀ t : G, w8 * (gB * (gC * t)) = w1 * (gC * t) := by
    intro t
    calc w8 * (gB * (gC * t))
        _ = w9 * (gA * (gB * (gC * t))) := (t_9_0 _).symm
        _ = w9 * t := congrArg (fun z => w9 * z) (rABC t)
        _ = w1 * (gC * t) := (t_1_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_8_1 (t : G) : w8 * (gB * t) = w1 * t := by
  rw [← mul_assoc, e_8_1]

theorem e_22_1 : w22 * gB = w7 := by
  have h : ∀ t : G, w22 * (gB * (gC * t)) = w7 * (gC * t) := by
    intro t
    calc w22 * (gB * (gC * t))
        _ = w17 * (gA * (gB * (gC * t))) := (t_17_0 _).symm
        _ = w17 * t := congrArg (fun z => w17 * z) (rABC t)
        _ = w7 * (gC * t) := (t_7_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_22_1 (t : G) : w22 * (gB * t) = w7 * t := by
  rw [← mul_assoc, e_22_1]

theorem e_5_1 : w5 * gB = w9 := by
  have h : ∀ t : G, w5 * (gB * (gA * (gB * t))) = w9 * (gA * (gB * t)) := by
    intro t
    calc w5 * (gB * (gA * (gB * t)))
        _ = w5 * (gA * (gB * (gA * t))) := congrArg (fun z => w5 * z) (rAB t).symm
        _ = w4 * (gB * (gA * t)) := t_5_0 _
        _ = w0 * (gA * t) := t_4_1 _
        _ = w1 * t := t_0_0 _
        _ = w8 * (gB * t) := (t_8_1 _).symm
        _ = w9 * (gA * (gB * t)) := (t_9_0 _).symm
  have h1 := h (gB⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_5_1 (t : G) : w5 * (gB * t) = w9 * t := by
  rw [← mul_assoc, e_5_1]

theorem e_9_1 : w9 * gB = w17 := by
  have h : ∀ t : G, w9 * (gB * (gA * (gB * t))) = w17 * (gA * (gB * t)) := by
    intro t
    calc w9 * (gB * (gA * (gB * t)))
        _ = w9 * (gA * (gB * (gA * t))) := congrArg (fun z => w9 * z) (rAB t).symm
        _ = w8 * (gB * (gA * t)) := t_9_0 _
        _ = w1 * (gA * t) := t_8_1 _
        _ = w7 * t := t_1_0 _
        _ = w22 * (gB * t) := (t_22_1 _).symm
        _ = w17 * (gA * (gB * t)) := (t_17_0 _).symm
  have h1 := h (gB⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_9_1 (t : G) : w9 * (gB * t) = w17 * t := by
  rw [← mul_assoc, e_9_1]

theorem e_2_1 : w2 * gB = w12 := by
  have h : ∀ t : G, w2 * (gB * t) = w12 * t := by
    intro t
    calc w2 * (gB * t)
        _ = w3 * (gC * (gB * t)) := (t_3_2 _).symm
        _ = w0 * (gB * (gC * (gB * t))) := (t_0_1 _).symm
        _ = w0 * (gC * (gB * (gC * t))) := congrArg (fun z => w0 * z) (rBC t)
        _ = w5 * (gB * (gC * t)) := t_0_2 _
        _ = w9 * (gC * t) := t_5_1 _
        _ = w12 * t := t_9_2 _
  simpa only [mul_one] using h 1

theorem t_2_1 (t : G) : w2 * (gB * t) = w12 * t := by
  rw [← mul_assoc, e_2_1]

theorem e_17_2 : w17 * gC = w3 := by
  have h : ∀ t : G, w17 * (gC * t) = w3 * t := by
    intro t
    calc w17 * (gC * t)
        _ = w9 * (gB * (gC * t)) := (t_9_1 _).symm
        _ = w1 * (gC * (gB * (gC * t))) := (t_1_2 _).symm
        _ = w1 * (gB * (gC * (gB * t))) := congrArg (fun z => w1 * z) (rBC t).symm
        _ = w6 * (gC * (gB * t)) := t_1_1 _
        _ = w0 * (gB * t) := t_6_2 _
        _ = w3 * t := t_0_1 _
  simpa only [mul_one] using h 1

theorem t_17_2 (t : G) : w17 * (gC * t) = w3 * t := by
  rw [← mul_assoc, e_17_2]

theorem e_13_2 : w13 * gC = w4 := by
  have h : ∀ t : G, w13 * (gC * (gB * t)) = w4 * (gB * t) := by
    intro t
    calc w13 * (gC * (gB * t))
        _ = w10 * (gB * (gC * (gB * t))) := (t_10_1 _).symm
        _ = w10 * (gC * (gB * (gC * t))) := congrArg (fun z => w10 * z) (rBC t)
        _ = w1 * (gB * (gC * t)) := t_10_2 _
        _ = w6 * (gC * t) := t_1_1 _
        _ = w0 * t := t_6_2 _
        _ = w4 * (gB * t) := (t_4_1 _).symm
  have h1 := h (gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_13_2 (t : G) : w13 * (gC * t) = w4 * t := by
  rw [← mul_assoc, e_13_2]

theorem e_18_1 : w18 * gB = w4 := by
  have h : ∀ t : G, w18 * (gB * (gC * (gB * t))) = w4 * (gC * (gB * t)) := by
    intro t
    calc w18 * (gB * (gC * (gB * t)))
        _ = w18 * (gC * (gB * (gC * t))) := congrArg (fun z => w18 * z) (rBC t)
        _ = w7 * (gB * (gC * t)) := t_18_2 _
        _ = w10 * (gC * t) := t_7_1 _
        _ = w1 * t := t_10_2 _
        _ = w8 * (gB * t) := (t_8_1 _).symm
        _ = w4 * (gC * (gB * t)) := (t_4_2 _).symm
  have h1 := h (gB⁻¹ * gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_18_1 (t : G) : w18 * (gB * t) = w4 * t := by
  rw [← mul_assoc, e_18_1]

theorem e_3_0 : w3 * gA = w9 := by
  have h : ∀ t : G, w3 * (gA * (gB * (gC * t))) = w9 * (gB * (gC * t)) := by
    intro t
    calc w3 * (gA * (gB * (gC * t)))
        _ = w3 * t := congrArg (fun z => w3 * z) (rABC t)
        _ = w17 * (gC * t) := (t_17_2 _).symm
        _ = w9 * (gB * (gC * t)) := (t_9_1 _).symm
  have h1 := h (gC⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_3_0 (t : G) : w3 * (gA * t) = w9 * t := by
  rw [← mul_assoc, e_3_0]

theorem e_4_0 : w4 * gA = w10 := by
  have h : ∀ t : G, w4 * (gA * (gB * (gC * t))) = w10 * (gB * (gC * t)) := by
    intro t
    calc w4 * (gA * (gB * (gC * t)))
        _ = w4 * t := congrArg (fun z => w4 * z) (rABC t)
        _ = w13 * (gC * t) := (t_13_2 _).symm
        _ = w10 * (gB * (gC * t)) := (t_10_1 _).symm
  have h1 := h (gC⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_4_0 (t : G) : w4 * (gA * t) = w10 * t := by
  rw [← mul_assoc, e_4_0]

theorem e_8_0 : w8 * gA = w18 := by
  have h : ∀ t : G, w8 * (gA * (gB * (gC * t))) = w18 * (gB * (gC * t)) := by
    intro t
    calc w8 * (gA * (gB * (gC * t)))
        _ = w8 * t := congrArg (fun z => w8 * z) (rABC t)
        _ = w4 * (gC * t) := (t_4_2 _).symm
        _ = w18 * (gB * (gC * t)) := (t_18_1 _).symm
  have h1 := h (gC⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_8_0 (t : G) : w8 * (gA * t) = w18 * t := by
  rw [← mul_assoc, e_8_0]

theorem e_12_0 : w12 * gA = w5 := by
  have h : ∀ t : G, w12 * (gA * (gB * (gC * t))) = w5 * (gB * (gC * t)) := by
    intro t
    calc w12 * (gA * (gB * (gC * t)))
        _ = w12 * t := congrArg (fun z => w12 * z) (rABC t)
        _ = w9 * (gC * t) := (t_9_2 _).symm
        _ = w5 * (gB * (gC * t)) := (t_5_1 _).symm
  have h1 := h (gC⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_12_0 (t : G) : w12 * (gA * t) = w5 * t := by
  rw [← mul_assoc, e_12_0]

theorem e_6_0 : w6 * gA = w17 := by
  have h : ∀ t : G, w6 * (gA * t) = w17 * t := by
    intro t
    calc w6 * (gA * t)
        _ = w1 * (gB * (gA * t)) := (t_1_1 _).symm
        _ = w0 * (gA * (gB * (gA * t))) := (t_0_0 _).symm
        _ = w0 * (gB * (gA * (gB * t))) := congrArg (fun z => w0 * z) (rAB t)
        _ = w3 * (gA * (gB * t)) := t_0_1 _
        _ = w9 * (gB * t) := t_3_0 _
        _ = w17 * t := t_9_1 _
  simpa only [mul_one] using h 1

theorem t_6_0 (t : G) : w6 * (gA * t) = w17 * t := by
  rw [← mul_assoc, e_6_0]

theorem e_13_0 : w13 * gA = w6 := by
  have h : ∀ t : G, w13 * (gA * t) = w6 * t := by
    intro t
    calc w13 * (gA * t)
        _ = w10 * (gB * (gA * t)) := (t_10_1 _).symm
        _ = w4 * (gA * (gB * (gA * t))) := (t_4_0 _).symm
        _ = w4 * (gB * (gA * (gB * t))) := congrArg (fun z => w4 * z) (rAB t)
        _ = w0 * (gA * (gB * t)) := t_4_1 _
        _ = w1 * (gB * t) := t_0_0 _
        _ = w6 * t := t_1_1 _
  simpa only [mul_one] using h 1

theorem t_13_0 (t : G) : w13 * (gA * t) = w6 * t := by
  rw [← mul_assoc, e_13_0]

theorem e_14_0 : w14 * gA = w13 := by
  have h : ∀ t : G, w14 * (gA * (gC * t)) = w13 * (gC * t) := by
    intro t
    calc w14 * (gA * (gC * t))
        _ = w2 * (gC * (gA * (gC * t))) := (t_2_2 _).symm
        _ = w2 * (gA * (gC * (gA * t))) := congrArg (fun z => w2 * z) (rAC t).symm
        _ = w0 * (gC * (gA * t)) := t_2_0 _
        _ = w5 * (gA * t) := t_0_2 _
        _ = w4 * t := t_5_0 _
        _ = w13 * (gC * t) := (t_13_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_14_0 (t : G) : w14 * (gA * t) = w13 * t := by
  rw [← mul_assoc, e_14_0]

theorem e_22_0 : w22 * gA = w19 := by
  have h : ∀ t : G, w22 * (gA * t) = w19 * t := by
    intro t
    calc w22 * (gA * t)
        _ = w8 * (gC * (gA * t)) := (t_8_2 _).symm
        _ = w9 * (gA * (gC * (gA * t))) := (t_9_0 _).symm
        _ = w9 * (gC * (gA * (gC * t))) := congrArg (fun z => w9 * z) (rAC t)
        _ = w12 * (gA * (gC * t)) := t_9_2 _
        _ = w5 * (gC * t) := t_12_0 _
        _ = w19 * t := t_5_2 _
  simpa only [mul_one] using h 1

theorem t_22_0 (t : G) : w22 * (gA * t) = w19 * t := by
  rw [← mul_assoc, e_22_0]

theorem e_15_2 : w15 * gC = w13 := by
  have h : ∀ t : G, w15 * (gC * t) = w13 * t := by
    intro t
    calc w15 * (gC * t)
        _ = w6 * (gB * (gC * t)) := (t_6_1 _).symm
        _ = w13 * (gA * (gB * (gC * t))) := (t_13_0 _).symm
        _ = w13 * t := congrArg (fun z => w13 * z) (rABC t)
  simpa only [mul_one] using h 1

theorem t_15_2 (t : G) : w15 * (gC * t) = w13 * t := by
  rw [← mul_assoc, e_15_2]

theorem e_13_1 : w13 * gB = w2 := by
  have h : ∀ t : G, w13 * (gB * (gC * t)) = w2 * (gC * t) := by
    intro t
    calc w13 * (gB * (gC * t))
        _ = w14 * (gA * (gB * (gC * t))) := (t_14_0 _).symm
        _ = w14 * t := congrArg (fun z => w14 * z) (rABC t)
        _ = w2 * (gC * t) := (t_2_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_13_1 (t : G) : w13 * (gB * t) = w2 * t := by
  rw [← mul_assoc, e_13_1]

theorem e_19_1 : w19 * gB = w8 := by
  have h : ∀ t : G, w19 * (gB * (gC * t)) = w8 * (gC * t) := by
    intro t
    calc w19 * (gB * (gC * t))
        _ = w22 * (gA * (gB * (gC * t))) := (t_22_0 _).symm
        _ = w22 * t := congrArg (fun z => w22 * z) (rABC t)
        _ = w8 * (gC * t) := (t_8_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_19_1 (t : G) : w19 * (gB * t) = w8 * t := by
  rw [← mul_assoc, e_19_1]

theorem e_12_1 : w12 * gB = w22 := by
  have h : ∀ t : G, w12 * (gB * (gA * (gB * t))) = w22 * (gA * (gB * t)) := by
    intro t
    calc w12 * (gB * (gA * (gB * t)))
        _ = w12 * (gA * (gB * (gA * t))) := congrArg (fun z => w12 * z) (rAB t).symm
        _ = w5 * (gB * (gA * t)) := t_12_0 _
        _ = w9 * (gA * t) := t_5_1 _
        _ = w8 * t := t_9_0 _
        _ = w19 * (gB * t) := (t_19_1 _).symm
        _ = w22 * (gA * (gB * t)) := (t_22_0 _).symm
  have h1 := h (gB⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_12_1 (t : G) : w12 * (gB * t) = w22 * t := by
  rw [← mul_assoc, e_12_1]

theorem e_15_0 : w15 * gA = w3 := by
  have h : ∀ t : G, w15 * (gA * t) = w3 * t := by
    intro t
    calc w15 * (gA * t)
        _ = w6 * (gB * (gA * t)) := (t_6_1 _).symm
        _ = w13 * (gA * (gB * (gA * t))) := (t_13_0 _).symm
        _ = w13 * (gB * (gA * (gB * t))) := congrArg (fun z => w13 * z) (rAB t)
        _ = w2 * (gA * (gB * t)) := t_13_1 _
        _ = w0 * (gB * t) := t_2_0 _
        _ = w3 * t := t_0_1 _
  simpa only [mul_one] using h 1

theorem t_15_0 (t : G) : w15 * (gA * t) = w3 * t := by
  rw [← mul_assoc, e_15_0]

theorem e_14_1 : w14 * gB = w5 := by
  have h : ∀ t : G, w14 * (gB * (gA * (gB * t))) = w5 * (gA * (gB * t)) := by
    intro t
    calc w14 * (gB * (gA * (gB * t)))
        _ = w14 * (gA * (gB * (gA * t))) := congrArg (fun z => w14 * z) (rAB t).symm
        _ = w13 * (gB * (gA * t)) := t_14_0 _
        _ = w2 * (gA * t) := t_13_1 _
        _ = w0 * t := t_2_0 _
        _ = w4 * (gB * t) := (t_4_1 _).symm
        _ = w5 * (gA * (gB * t)) := (t_5_0 _).symm
  have h1 := h (gB⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_14_1 (t : G) : w14 * (gB * t) = w5 * t := by
  rw [← mul_assoc, e_14_1]

theorem e_19_0 : w19 * gA = w14 := by
  have h : ∀ t : G, w19 * (gA * (gB * (gA * t))) = w14 * (gB * (gA * t)) := by
    intro t
    calc w19 * (gA * (gB * (gA * t)))
        _ = w19 * (gB * (gA * (gB * t))) := congrArg (fun z => w19 * z) (rAB t)
        _ = w8 * (gA * (gB * t)) := t_19_1 _
        _ = w18 * (gB * t) := t_8_0 _
        _ = w4 * t := t_18_1 _
        _ = w5 * (gA * t) := (t_5_0 _).symm
        _ = w14 * (gB * (gA * t)) := (t_14_1 _).symm
  have h1 := h (gA⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_19_0 (t : G) : w19 * (gA * t) = w14 * t := by
  rw [← mul_assoc, e_19_0]

theorem e_14_2 : w14 * gC = w18 := by
  have h : ∀ t : G, w14 * (gC * t) = w18 * t := by
    intro t
    calc w14 * (gC * t)
        _ = w19 * (gA * (gC * t)) := (t_19_0 _).symm
        _ = w5 * (gC * (gA * (gC * t))) := (t_5_2 _).symm
        _ = w5 * (gA * (gC * (gA * t))) := congrArg (fun z => w5 * z) (rAC t).symm
        _ = w4 * (gC * (gA * t)) := t_5_0 _
        _ = w8 * (gA * t) := t_4_2 _
        _ = w18 * t := t_8_0 _
  simpa only [mul_one] using h 1

theorem t_14_2 (t : G) : w14 * (gC * t) = w18 * t := by
  rw [← mul_assoc, e_14_2]

theorem e_19_2 : w19 * gC = w21 := by
  have h : ∀ t : G, w19 * (gC * t) = w21 * t := by
    intro t
    calc w19 * (gC * t)
        _ = w22 * (gA * (gC * t)) := (t_22_0 _).symm
        _ = w8 * (gC * (gA * (gC * t))) := (t_8_2 _).symm
        _ = w8 * (gA * (gC * (gA * t))) := congrArg (fun z => w8 * z) (rAC t).symm
        _ = w18 * (gC * (gA * t)) := t_8_0 _
        _ = w7 * (gA * t) := t_18_2 _
        _ = w21 * t := t_7_0 _
  simpa only [mul_one] using h 1

theorem t_19_2 (t : G) : w19 * (gC * t) = w21 * t := by
  rw [← mul_assoc, e_19_2]

theorem e_18_0 : w18 * gA = w23 := by
  have h : ∀ t : G, w18 * (gA * t) = w23 * t := by
    intro t
    calc w18 * (gA * t)
        _ = w14 * (gC * (gA * t)) := (t_14_2 _).symm
        _ = w19 * (gA * (gC * (gA * t))) := (t_19_0 _).symm
        _ = w19 * (gC * (gA * (gC * t))) := congrArg (fun z => w19 * z) (rAC t)
        _ = w21 * (gA * (gC * t)) := t_19_2 _
        _ = w11 * (gC * t) := t_21_0 _
        _ = w23 * t := t_11_2 _
  simpa only [mul_one] using h 1

theorem t_18_0 (t : G) : w18 * (gA * t) = w23 * t := by
  rw [← mul_assoc, e_18_0]

theorem e_22_2 : w22 * gC = w16 := by
  have h : ∀ t : G, w22 * (gC * t) = w16 * t := by
    intro t
    calc w22 * (gC * t)
        _ = w12 * (gB * (gC * t)) := (t_12_1 _).symm
        _ = w9 * (gC * (gB * (gC * t))) := (t_9_2 _).symm
        _ = w9 * (gB * (gC * (gB * t))) := congrArg (fun z => w9 * z) (rBC t).symm
        _ = w17 * (gC * (gB * t)) := t_9_1 _
        _ = w3 * (gB * t) := t_17_2 _
        _ = w16 * t := t_3_1 _
  simpa only [mul_one] using h 1

theorem t_22_2 (t : G) : w22 * (gC * t) = w16 * t := by
  rw [← mul_assoc, e_22_2]

theorem e_16_2 : w16 * gC = w15 := by
  have h : ∀ t : G, w16 * (gC * t) = w15 * t := by
    intro t
    calc w16 * (gC * t)
        _ = w3 * (gB * (gC * t)) := (t_3_1 _).symm
        _ = w15 * (gA * (gB * (gC * t))) := (t_15_0 _).symm
        _ = w15 * t := congrArg (fun z => w15 * z) (rABC t)
  simpa only [mul_one] using h 1

theorem t_16_2 (t : G) : w16 * (gC * t) = w15 * t := by
  rw [← mul_assoc, e_16_2]

theorem e_16_0 : w16 * gA = w12 := by
  have h : ∀ t : G, w16 * (gA * (gB * (gC * t))) = w12 * (gB * (gC * t)) := by
    intro t
    calc w16 * (gA * (gB * (gC * t)))
        _ = w16 * t := congrArg (fun z => w16 * z) (rABC t)
        _ = w22 * (gC * t) := (t_22_2 _).symm
        _ = w12 * (gB * (gC * t)) := (t_12_1 _).symm
  have h1 := h (gC⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_16_0 (t : G) : w16 * (gA * t) = w12 * t := by
  rw [← mul_assoc, e_16_0]

theorem e_23_1 : w23 * gB = w14 := by
  have h : ∀ t : G, w23 * (gB * (gC * t)) = w14 * (gC * t) := by
    intro t
    calc w23 * (gB * (gC * t))
        _ = w18 * (gA * (gB * (gC * t))) := (t_18_0 _).symm
        _ = w18 * t := congrArg (fun z => w18 * z) (rABC t)
        _ = w14 * (gC * t) := (t_14_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_23_1 (t : G) : w23 * (gB * t) = w14 * t := by
  rw [← mul_assoc, e_23_1]

theorem e_11_1 : w11 * gB = w19 := by
  have h : ∀ t : G, w11 * (gB * (gC * t)) = w19 * (gC * t) := by
    intro t
    calc w11 * (gB * (gC * t))
        _ = w21 * (gA * (gB * (gC * t))) := (t_21_0 _).symm
        _ = w21 * t := congrArg (fun z => w21 * z) (rABC t)
        _ = w19 * (gC * t) := (t_19_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_11_1 (t : G) : w11 * (gB * t) = w19 * t := by
  rw [← mul_assoc, e_11_1]

theorem e_11_0 : w11 * gA = w2 := by
  have h : ∀ t : G, w11 * (gA * (gB * (gA * t))) = w2 * (gB * (gA * t)) := by
    intro t
    calc w11 * (gA * (gB * (gA * t)))
        _ = w11 * (gB * (gA * (gB * t))) := congrArg (fun z => w11 * z) (rAB t)
        _ = w19 * (gA * (gB * t)) := t_11_1 _
        _ = w14 * (gB * t) := t_19_0 _
        _ = w5 * t := t_14_1 _
        _ = w12 * (gA * t) := (t_12_0 _).symm
        _ = w2 * (gB * (gA * t)) := (t_2_1 _).symm
  have h1 := h (gA⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_11_0 (t : G) : w11 * (gA * t) = w2 * t := by
  rw [← mul_assoc, e_11_0]

theorem e_15_1 : w15 * gB = w11 := by
  have h : ∀ t : G, w15 * (gB * (gA * (gB * t))) = w11 * (gA * (gB * t)) := by
    intro t
    calc w15 * (gB * (gA * (gB * t)))
        _ = w15 * (gA * (gB * (gA * t))) := congrArg (fun z => w15 * z) (rAB t).symm
        _ = w3 * (gB * (gA * t)) := t_15_0 _
        _ = w16 * (gA * t) := t_3_1 _
        _ = w12 * t := t_16_0 _
        _ = w2 * (gB * t) := (t_2_1 _).symm
        _ = w11 * (gA * (gB * t)) := (t_11_0 _).symm
  have h1 := h (gB⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_15_1 (t : G) : w15 * (gB * t) = w11 * t := by
  rw [← mul_assoc, e_15_1]

theorem e_16_1 : w16 * gB = w21 := by
  have h : ∀ t : G, w16 * (gB * (gA * (gB * t))) = w21 * (gA * (gB * t)) := by
    intro t
    calc w16 * (gB * (gA * (gB * t)))
        _ = w16 * (gA * (gB * (gA * t))) := congrArg (fun z => w16 * z) (rAB t).symm
        _ = w12 * (gB * (gA * t)) := t_16_0 _
        _ = w22 * (gA * t) := t_12_1 _
        _ = w19 * t := t_22_0 _
        _ = w11 * (gB * t) := (t_11_1 _).symm
        _ = w21 * (gA * (gB * t)) := (t_21_0 _).symm
  have h1 := h (gB⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_16_1 (t : G) : w16 * (gB * t) = w21 * t := by
  rw [← mul_assoc, e_16_1]

theorem e_23_0 : w23 * gA = w15 := by
  have h : ∀ t : G, w23 * (gA * (gB * (gA * t))) = w15 * (gB * (gA * t)) := by
    intro t
    calc w23 * (gA * (gB * (gA * t)))
        _ = w23 * (gB * (gA * (gB * t))) := congrArg (fun z => w23 * z) (rAB t)
        _ = w14 * (gA * (gB * t)) := t_23_1 _
        _ = w13 * (gB * t) := t_14_0 _
        _ = w2 * t := t_13_1 _
        _ = w11 * (gA * t) := (t_11_0 _).symm
        _ = w15 * (gB * (gA * t)) := (t_15_1 _).symm
  have h1 := h (gA⁻¹ * gB⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_23_0 (t : G) : w23 * (gA * t) = w15 * t := by
  rw [← mul_assoc, e_23_0]

theorem e_20_0 : w20 * gA = w16 := by
  have h : ∀ t : G, w20 * (gA * t) = w16 * t := by
    intro t
    calc w20 * (gA * t)
        _ = w21 * (gC * (gA * t)) := (t_21_2 _).symm
        _ = w7 * (gA * (gC * (gA * t))) := (t_7_0 _).symm
        _ = w7 * (gC * (gA * (gC * t))) := congrArg (fun z => w7 * z) (rAC t)
        _ = w17 * (gA * (gC * t)) := t_7_2 _
        _ = w22 * (gC * t) := t_17_0 _
        _ = w16 * t := t_22_2 _
  simpa only [mul_one] using h 1

theorem t_20_0 (t : G) : w20 * (gA * t) = w16 * t := by
  rw [← mul_assoc, e_20_0]

theorem e_12_2 : w12 * gC = w11 := by
  have h : ∀ t : G, w12 * (gC * (gA * (gC * t))) = w11 * (gA * (gC * t)) := by
    intro t
    calc w12 * (gC * (gA * (gC * t)))
        _ = w12 * (gA * (gC * (gA * t))) := congrArg (fun z => w12 * z) (rAC t).symm
        _ = w5 * (gC * (gA * t)) := t_12_0 _
        _ = w19 * (gA * t) := t_5_2 _
        _ = w14 * t := t_19_0 _
        _ = w2 * (gC * t) := (t_2_2 _).symm
        _ = w11 * (gA * (gC * t)) := (t_11_0 _).symm
  have h1 := h (gC⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_12_2 (t : G) : w12 * (gC * t) = w11 * t := by
  rw [← mul_assoc, e_12_2]

theorem e_23_2 : w23 * gC = w10 := by
  have h : ∀ t : G, w23 * (gC * t) = w10 * t := by
    intro t
    calc w23 * (gC * t)
        _ = w18 * (gA * (gC * t)) := (t_18_0 _).symm
        _ = w14 * (gC * (gA * (gC * t))) := (t_14_2 _).symm
        _ = w14 * (gA * (gC * (gA * t))) := congrArg (fun z => w14 * z) (rAC t).symm
        _ = w13 * (gC * (gA * t)) := t_14_0 _
        _ = w4 * (gA * t) := t_13_2 _
        _ = w10 * t := t_4_0 _
  simpa only [mul_one] using h 1

theorem t_23_2 (t : G) : w23 * (gC * t) = w10 * t := by
  rw [← mul_assoc, e_23_2]

theorem e_10_0 : w10 * gA = w20 := by
  have h : ∀ t : G, w10 * (gA * t) = w20 * t := by
    intro t
    calc w10 * (gA * t)
        _ = w23 * (gC * (gA * t)) := (t_23_2 _).symm
        _ = w18 * (gA * (gC * (gA * t))) := (t_18_0 _).symm
        _ = w18 * (gC * (gA * (gC * t))) := congrArg (fun z => w18 * z) (rAC t)
        _ = w7 * (gA * (gC * t)) := t_18_2 _
        _ = w21 * (gC * t) := t_7_0 _
        _ = w20 * t := t_21_2 _
  simpa only [mul_one] using h 1

theorem t_10_0 (t : G) : w10 * (gA * t) = w20 * t := by
  rw [← mul_assoc, e_10_0]

theorem e_20_2 : w20 * gC = w6 := by
  have h : ∀ t : G, w20 * (gC * (gA * (gC * t))) = w6 * (gA * (gC * t)) := by
    intro t
    calc w20 * (gC * (gA * (gC * t)))
        _ = w20 * (gA * (gC * (gA * t))) := congrArg (fun z => w20 * z) (rAC t).symm
        _ = w16 * (gC * (gA * t)) := t_20_0 _
        _ = w15 * (gA * t) := t_16_2 _
        _ = w3 * t := t_15_0 _
        _ = w17 * (gC * t) := (t_17_2 _).symm
        _ = w6 * (gA * (gC * t)) := (t_6_0 _).symm
  have h1 := h (gC⁻¹ * gA⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_20_2 (t : G) : w20 * (gC * t) = w6 * t := by
  rw [← mul_assoc, e_20_2]

theorem e_17_1 : w17 * gB = w20 := by
  have h : ∀ t : G, w17 * (gB * (gC * t)) = w20 * (gC * t) := by
    intro t
    calc w17 * (gB * (gC * t))
        _ = w7 * (gC * (gB * (gC * t))) := (t_7_2 _).symm
        _ = w7 * (gB * (gC * (gB * t))) := congrArg (fun z => w7 * z) (rBC t).symm
        _ = w10 * (gC * (gB * t)) := t_7_1 _
        _ = w1 * (gB * t) := t_10_2 _
        _ = w6 * t := t_1_1 _
        _ = w20 * (gC * t) := (t_20_2 _).symm
  have h1 := h (gC⁻¹)
  simp only [mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
  exact h1

theorem t_17_1 (t : G) : w17 * (gB * t) = w20 * t := by
  rw [← mul_assoc, e_17_1]

theorem e_20_1 : w20 * gB = w23 := by
  have h : ∀ t : G, w20 * (gB * t) = w23 * t := by
    intro t
    calc w20 * (gB * t)
        _ = w21 * (gC * (gB * t)) := (t_21_2 _).symm
        _ = w16 * (gB * (gC * (gB * t))) := (t_16_1 _).symm
        _ = w16 * (gC * (gB * (gC * t))) := congrArg (fun z => w16 * z) (rBC t)
        _ = w15 * (gB * (gC * t)) := t_16_2 _
        _ = w11 * (gC * t) := t_15_1 _
        _ = w23 * t := t_11_2 _
  simpa only [mul_one] using h 1

theorem t_20_1 (t : G) : w20 * (gB * t) = w23 * t := by
  rw [← mul_assoc, e_20_1]

noncomputable def W : Fin 24 → G := ![w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23]

theorem step (i : Fin 24) (k : Fin 3) : ∃ j, W j = W i * PresentedGroup.of k := by
  fin_cases i <;> fin_cases k
  exacts [⟨1, e_0_0.symm⟩, ⟨3, e_0_1.symm⟩, ⟨5, e_0_2.symm⟩, ⟨7, e_1_0.symm⟩, ⟨6, e_1_1.symm⟩, ⟨9, e_1_2.symm⟩, ⟨0, e_2_0.symm⟩, ⟨12, e_2_1.symm⟩, ⟨14, e_2_2.symm⟩, ⟨9, e_3_0.symm⟩, ⟨16, e_3_1.symm⟩, ⟨2, e_3_2.symm⟩, ⟨10, e_4_0.symm⟩, ⟨0, e_4_1.symm⟩, ⟨8, e_4_2.symm⟩, ⟨4, e_5_0.symm⟩, ⟨9, e_5_1.symm⟩, ⟨19, e_5_2.symm⟩, ⟨17, e_6_0.symm⟩, ⟨15, e_6_1.symm⟩, ⟨0, e_6_2.symm⟩, ⟨21, e_7_0.symm⟩, ⟨10, e_7_1.symm⟩, ⟨17, e_7_2.symm⟩, ⟨18, e_8_0.symm⟩, ⟨1, e_8_1.symm⟩, ⟨22, e_8_2.symm⟩, ⟨8, e_9_0.symm⟩, ⟨17, e_9_1.symm⟩, ⟨12, e_9_2.symm⟩, ⟨20, e_10_0.symm⟩, ⟨13, e_10_1.symm⟩, ⟨1, e_10_2.symm⟩, ⟨2, e_11_0.symm⟩, ⟨19, e_11_1.symm⟩, ⟨23, e_11_2.symm⟩, ⟨5, e_12_0.symm⟩, ⟨22, e_12_1.symm⟩, ⟨11, e_12_2.symm⟩, ⟨6, e_13_0.symm⟩, ⟨2, e_13_1.symm⟩, ⟨4, e_13_2.symm⟩, ⟨13, e_14_0.symm⟩, ⟨5, e_14_1.symm⟩, ⟨18, e_14_2.symm⟩, ⟨3, e_15_0.symm⟩, ⟨11, e_15_1.symm⟩, ⟨13, e_15_2.symm⟩, ⟨12, e_16_0.symm⟩, ⟨21, e_16_1.symm⟩, ⟨15, e_16_2.symm⟩, ⟨22, e_17_0.symm⟩, ⟨20, e_17_1.symm⟩, ⟨3, e_17_2.symm⟩, ⟨23, e_18_0.symm⟩, ⟨4, e_18_1.symm⟩, ⟨7, e_18_2.symm⟩, ⟨14, e_19_0.symm⟩, ⟨8, e_19_1.symm⟩, ⟨21, e_19_2.symm⟩, ⟨16, e_20_0.symm⟩, ⟨23, e_20_1.symm⟩, ⟨6, e_20_2.symm⟩, ⟨11, e_21_0.symm⟩, ⟨18, e_21_1.symm⟩, ⟨20, e_21_2.symm⟩, ⟨19, e_22_0.symm⟩, ⟨7, e_22_1.symm⟩, ⟨16, e_22_2.symm⟩, ⟨15, e_23_0.symm⟩, ⟨14, e_23_1.symm⟩, ⟨10, e_23_2.symm⟩]

theorem stepInv (i : Fin 24) (k : Fin 3) : ∃ j, W j = W i * (PresentedGroup.of k)⁻¹ := by
  fin_cases i <;> fin_cases k
  exacts [⟨2, eq_mul_inv_of_mul_eq e_2_0⟩, ⟨4, eq_mul_inv_of_mul_eq e_4_1⟩, ⟨6, eq_mul_inv_of_mul_eq e_6_2⟩, ⟨0, eq_mul_inv_of_mul_eq e_0_0⟩, ⟨8, eq_mul_inv_of_mul_eq e_8_1⟩, ⟨10, eq_mul_inv_of_mul_eq e_10_2⟩, ⟨11, eq_mul_inv_of_mul_eq e_11_0⟩, ⟨13, eq_mul_inv_of_mul_eq e_13_1⟩, ⟨3, eq_mul_inv_of_mul_eq e_3_2⟩, ⟨15, eq_mul_inv_of_mul_eq e_15_0⟩, ⟨0, eq_mul_inv_of_mul_eq e_0_1⟩, ⟨17, eq_mul_inv_of_mul_eq e_17_2⟩, ⟨5, eq_mul_inv_of_mul_eq e_5_0⟩, ⟨18, eq_mul_inv_of_mul_eq e_18_1⟩, ⟨13, eq_mul_inv_of_mul_eq e_13_2⟩, ⟨12, eq_mul_inv_of_mul_eq e_12_0⟩, ⟨14, eq_mul_inv_of_mul_eq e_14_1⟩, ⟨0, eq_mul_inv_of_mul_eq e_0_2⟩, ⟨13, eq_mul_inv_of_mul_eq e_13_0⟩, ⟨1, eq_mul_inv_of_mul_eq e_1_1⟩, ⟨20, eq_mul_inv_of_mul_eq e_20_2⟩, ⟨1, eq_mul_inv_of_mul_eq e_1_0⟩, ⟨22, eq_mul_inv_of_mul_eq e_22_1⟩, ⟨18, eq_mul_inv_of_mul_eq e_18_2⟩, ⟨9, eq_mul_inv_of_mul_eq e_9_0⟩, ⟨19, eq_mul_inv_of_mul_eq e_19_1⟩, ⟨4, eq_mul_inv_of_mul_eq e_4_2⟩, ⟨3, eq_mul_inv_of_mul_eq e_3_0⟩, ⟨5, eq_mul_inv_of_mul_eq e_5_1⟩, ⟨1, eq_mul_inv_of_mul_eq e_1_2⟩, ⟨4, eq_mul_inv_of_mul_eq e_4_0⟩, ⟨7, eq_mul_inv_of_mul_eq e_7_1⟩, ⟨23, eq_mul_inv_of_mul_eq e_23_2⟩, ⟨21, eq_mul_inv_of_mul_eq e_21_0⟩, ⟨15, eq_mul_inv_of_mul_eq e_15_1⟩, ⟨12, eq_mul_inv_of_mul_eq e_12_2⟩, ⟨16, eq_mul_inv_of_mul_eq e_16_0⟩, ⟨2, eq_mul_inv_of_mul_eq e_2_1⟩, ⟨9, eq_mul_inv_of_mul_eq e_9_2⟩, ⟨14, eq_mul_inv_of_mul_eq e_14_0⟩, ⟨10, eq_mul_inv_of_mul_eq e_10_1⟩, ⟨15, eq_mul_inv_of_mul_eq e_15_2⟩, ⟨19, eq_mul_inv_of_mul_eq e_19_0⟩, ⟨23, eq_mul_inv_of_mul_eq e_23_1⟩, ⟨2, eq_mul_inv_of_mul_eq e_2_2⟩, ⟨23, eq_mul_inv_of_mul_eq e_23_0⟩, ⟨6, eq_mul_inv_of_mul_eq e_6_1⟩, ⟨16, eq_mul_inv_of_mul_eq e_16_2⟩, ⟨20, eq_mul_inv_of_mul_eq e_20_0⟩, ⟨3, eq_mul_inv_of_mul_eq e_3_1⟩, ⟨22, eq_mul_inv_of_mul_eq e_22_2⟩, ⟨6, eq_mul_inv_of_mul_eq e_6_0⟩, ⟨9, eq_mul_inv_of_mul_eq e_9_1⟩, ⟨7, eq_mul_inv_of_mul_eq e_7_2⟩, ⟨8, eq_mul_inv_of_mul_eq e_8_0⟩, ⟨21, eq_mul_inv_of_mul_eq e_21_1⟩, ⟨14, eq_mul_inv_of_mul_eq e_14_2⟩, ⟨22, eq_mul_inv_of_mul_eq e_22_0⟩, ⟨11, eq_mul_inv_of_mul_eq e_11_1⟩, ⟨5, eq_mul_inv_of_mul_eq e_5_2⟩, ⟨10, eq_mul_inv_of_mul_eq e_10_0⟩, ⟨17, eq_mul_inv_of_mul_eq e_17_1⟩, ⟨21, eq_mul_inv_of_mul_eq e_21_2⟩, ⟨7, eq_mul_inv_of_mul_eq e_7_0⟩, ⟨16, eq_mul_inv_of_mul_eq e_16_1⟩, ⟨19, eq_mul_inv_of_mul_eq e_19_2⟩, ⟨17, eq_mul_inv_of_mul_eq e_17_0⟩, ⟨12, eq_mul_inv_of_mul_eq e_12_1⟩, ⟨8, eq_mul_inv_of_mul_eq e_8_2⟩, ⟨18, eq_mul_inv_of_mul_eq e_18_0⟩, ⟨20, eq_mul_inv_of_mul_eq e_20_1⟩, ⟨11, eq_mul_inv_of_mul_eq e_11_2⟩]

theorem W_surj : Function.Surjective W := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 3 → G)) := by
    rw [PresentedGroup.closure_range_of]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, rfl⟩
  | mul_right x hx y hy ih =>
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨i, rfl⟩ := ih
    exact step i k
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨i, rfl⟩ := ih
    exact stepInv i k

def pa : Equiv.Perm (Fin 8) :=
  ⟨![1, 0, 3, 4, 5, 6, 7, 2], ![1, 0, 7, 2, 3, 4, 5, 6], by decide, by decide⟩

def pb : Equiv.Perm (Fin 8) :=
  ⟨![3, 6, 0, 5, 7, 1, 2, 4], ![2, 5, 6, 0, 7, 3, 1, 4], by decide, by decide⟩

def pc : Equiv.Perm (Fin 8) :=
  ⟨![5, 2, 4, 6, 0, 7, 3, 1], ![4, 7, 1, 6, 2, 0, 3, 5], by decide, by decide⟩

theorem hrel : ∀ r ∈ relations, FreeGroup.lift (![pa, pb, pc] : Fin 3 → Equiv.Perm (Fin 8)) r = 1 := by
  intro r hr
  rcases hr with ⟨i, j, rfl⟩ | rfl
  · fin_cases i <;> fin_cases j <;> simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;> decide
  · simp only [map_mul, FreeGroup.lift_apply_of]; decide

noncomputable def ψ : G →* Equiv.Perm (Fin 8) := PresentedGroup.toGroup hrel

theorem psi0 : ψ gA = pa := PresentedGroup.toGroup.of hrel
theorem psi1 : ψ gB = pb := PresentedGroup.toGroup.of hrel
theorem psi2 : ψ gC = pc := PresentedGroup.toGroup.of hrel

def q0 : Equiv.Perm (Fin 8) := 1
def q1 : Equiv.Perm (Fin 8) := q0 * pa
def q3 : Equiv.Perm (Fin 8) := q0 * pb
def q5 : Equiv.Perm (Fin 8) := q0 * pc
def q7 : Equiv.Perm (Fin 8) := q1 * pa
def q6 : Equiv.Perm (Fin 8) := q1 * pb
def q9 : Equiv.Perm (Fin 8) := q1 * pc
def q16 : Equiv.Perm (Fin 8) := q3 * pb
def q2 : Equiv.Perm (Fin 8) := q3 * pc
def q4 : Equiv.Perm (Fin 8) := q5 * pa
def q19 : Equiv.Perm (Fin 8) := q5 * pc
def q21 : Equiv.Perm (Fin 8) := q7 * pa
def q10 : Equiv.Perm (Fin 8) := q7 * pb
def q17 : Equiv.Perm (Fin 8) := q7 * pc
def q15 : Equiv.Perm (Fin 8) := q6 * pb
def q8 : Equiv.Perm (Fin 8) := q9 * pa
def q12 : Equiv.Perm (Fin 8) := q9 * pc
def q14 : Equiv.Perm (Fin 8) := q2 * pc
def q11 : Equiv.Perm (Fin 8) := q21 * pa
def q18 : Equiv.Perm (Fin 8) := q21 * pb
def q20 : Equiv.Perm (Fin 8) := q21 * pc
def q13 : Equiv.Perm (Fin 8) := q10 * pb
def q22 : Equiv.Perm (Fin 8) := q17 * pa
def q23 : Equiv.Perm (Fin 8) := q11 * pc

theorem psi_w0 : ψ w0 = q0 := map_one ψ
theorem psi_w1 : ψ w1 = q1 := by
  show ψ (w0 * gA) = q0 * pa
  rw [map_mul, psi_w0, psi0]
theorem psi_w3 : ψ w3 = q3 := by
  show ψ (w0 * gB) = q0 * pb
  rw [map_mul, psi_w0, psi1]
theorem psi_w5 : ψ w5 = q5 := by
  show ψ (w0 * gC) = q0 * pc
  rw [map_mul, psi_w0, psi2]
theorem psi_w7 : ψ w7 = q7 := by
  show ψ (w1 * gA) = q1 * pa
  rw [map_mul, psi_w1, psi0]
theorem psi_w6 : ψ w6 = q6 := by
  show ψ (w1 * gB) = q1 * pb
  rw [map_mul, psi_w1, psi1]
theorem psi_w9 : ψ w9 = q9 := by
  show ψ (w1 * gC) = q1 * pc
  rw [map_mul, psi_w1, psi2]
theorem psi_w16 : ψ w16 = q16 := by
  show ψ (w3 * gB) = q3 * pb
  rw [map_mul, psi_w3, psi1]
theorem psi_w2 : ψ w2 = q2 := by
  show ψ (w3 * gC) = q3 * pc
  rw [map_mul, psi_w3, psi2]
theorem psi_w4 : ψ w4 = q4 := by
  show ψ (w5 * gA) = q5 * pa
  rw [map_mul, psi_w5, psi0]
theorem psi_w19 : ψ w19 = q19 := by
  show ψ (w5 * gC) = q5 * pc
  rw [map_mul, psi_w5, psi2]
theorem psi_w21 : ψ w21 = q21 := by
  show ψ (w7 * gA) = q7 * pa
  rw [map_mul, psi_w7, psi0]
theorem psi_w10 : ψ w10 = q10 := by
  show ψ (w7 * gB) = q7 * pb
  rw [map_mul, psi_w7, psi1]
theorem psi_w17 : ψ w17 = q17 := by
  show ψ (w7 * gC) = q7 * pc
  rw [map_mul, psi_w7, psi2]
theorem psi_w15 : ψ w15 = q15 := by
  show ψ (w6 * gB) = q6 * pb
  rw [map_mul, psi_w6, psi1]
theorem psi_w8 : ψ w8 = q8 := by
  show ψ (w9 * gA) = q9 * pa
  rw [map_mul, psi_w9, psi0]
theorem psi_w12 : ψ w12 = q12 := by
  show ψ (w9 * gC) = q9 * pc
  rw [map_mul, psi_w9, psi2]
theorem psi_w14 : ψ w14 = q14 := by
  show ψ (w2 * gC) = q2 * pc
  rw [map_mul, psi_w2, psi2]
theorem psi_w11 : ψ w11 = q11 := by
  show ψ (w21 * gA) = q21 * pa
  rw [map_mul, psi_w21, psi0]
theorem psi_w18 : ψ w18 = q18 := by
  show ψ (w21 * gB) = q21 * pb
  rw [map_mul, psi_w21, psi1]
theorem psi_w20 : ψ w20 = q20 := by
  show ψ (w21 * gC) = q21 * pc
  rw [map_mul, psi_w21, psi2]
theorem psi_w13 : ψ w13 = q13 := by
  show ψ (w10 * gB) = q10 * pb
  rw [map_mul, psi_w10, psi1]
theorem psi_w22 : ψ w22 = q22 := by
  show ψ (w17 * gA) = q17 * pa
  rw [map_mul, psi_w17, psi0]
theorem psi_w23 : ψ w23 = q23 := by
  show ψ (w11 * gC) = q11 * pc
  rw [map_mul, psi_w11, psi2]

def Q : Fin 24 → Equiv.Perm (Fin 8) := ![q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23]

theorem Q_inj : Function.Injective Q := by decide

theorem psiW (i : Fin 24) : ψ (W i) = Q i := by
  fin_cases i
  exacts [psi_w0, psi_w1, psi_w2, psi_w3, psi_w4, psi_w5, psi_w6, psi_w7, psi_w8, psi_w9, psi_w10, psi_w11, psi_w12, psi_w13, psi_w14, psi_w15, psi_w16, psi_w17, psi_w18, psi_w19, psi_w20, psi_w21, psi_w22, psi_w23]

theorem W_inj : Function.Injective W := by
  intro i j h
  apply Q_inj
  rw [← psiW i, ← psiW j, h]

theorem word_one : gC * gB * gB * gC * (gC * gA) = 1 := by
  have h : w0 * (gC * (gB * (gB * (gC * (gC * (gA * 1)))))) = w0 * 1 := by
    calc w0 * (gC * (gB * (gB * (gC * (gC * (gA * 1))))))
        _ = w5 * (gB * (gB * (gC * (gC * (gA * 1))))) := t_0_2 _
        _ = w9 * (gB * (gC * (gC * (gA * 1)))) := t_5_1 _
        _ = w17 * (gC * (gC * (gA * 1))) := t_9_1 _
        _ = w3 * (gC * (gA * 1)) := t_17_2 _
        _ = w2 * (gA * 1) := t_3_2 _
        _ = w0 * 1 := t_2_0 _
  simpa only [w0, one_mul, mul_one, mul_assoc] using h

theorem main_proof :
    Nat.card G = 24 ∧
    (PresentedGroup.of 2 * PresentedGroup.of 1 * PresentedGroup.of 1 * PresentedGroup.of 2 *
        (PresentedGroup.of 2 * PresentedGroup.of 0) : G) = 1 := by
  refine ⟨?_, word_one⟩
  rw [← Nat.card_eq_of_bijective W ⟨W_inj, W_surj⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

end P492780

theorem OMA.solution : type_of% @OMA.S_mo_492780.main := P492780.main_proof
