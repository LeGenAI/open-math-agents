import OMAStatements.S_mo_123661

namespace BorelDiagonalProof

open OMA.S_mo_123661

private def upperTriangular {F : Type*} [Field F] (a b d : F) (had : a * d = 1) :
    borelSL2 F :=
  ⟨⟨!![a, b; 0, d], by
      simpa only [Matrix.det_fin_two_of, mul_zero, sub_zero] using had⟩, by
    change (!![a, b; 0, d] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rfl⟩

private theorem square_of_conjugation {F : Type*} [Field F] (c : Fˣ) (P : borelSL2 F)
    (hP : ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) :
    ∃ u : Fˣ, u ^ 2 = c := by
  have hdet : P.1.1 0 0 * P.1.1 1 1 = 1 := by
    have h : P.1.1.det = 1 := P.1.2
    have hz : P.1.1 1 0 = 0 := P.2
    simpa only [Matrix.det_fin_two, hz, mul_zero, sub_zero] using h
  have hp : P.1.1 0 0 ≠ 0 := by
    intro hp0
    rw [hp0, zero_mul] at hdet
    exact zero_ne_one hdet
  let T : borelSL2 F := upperTriangular 1 1 1 (one_mul 1)
  have hmul : diagAuto F c T * P = P * T := by
    rw [hP T, inv_mul_cancel_right]
  have hentry := congrArg (fun X : borelSL2 F => X.1.1 0 1) hmul
  change ((!![1, (c : F) * 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) * P.1.1) 0 1 =
    (P.1.1 * (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F)) 0 1 at hentry
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one] at hentry
  have hc : (c : F) * P.1.1 1 1 = P.1.1 0 0 :=
    add_left_cancel (hentry.trans (add_comm _ _))
  refine ⟨Units.mk0 (P.1.1 0 0) hp, Units.ext ?_⟩
  change (((Units.mk0 (P.1.1 0 0) hp) ^ 2 : Fˣ) : F) = (c : F)
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_two]
  calc
    P.1.1 0 0 * P.1.1 0 0 = P.1.1 0 0 * ((c : F) * P.1.1 1 1) :=
      congrArg (fun x : F => P.1.1 0 0 * x) hc.symm
    _ = (c : F) * (P.1.1 0 0 * P.1.1 1 1) := mul_left_comm _ _ _
    _ = (c : F) := by rw [hdet, mul_one]

private theorem conjugation_of_square {F : Type*} [Field F] (u : Fˣ) :
    ∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F (u ^ 2) M = P * M * P⁻¹ := by
  let P : borelSL2 F := upperTriangular (u : F) 0 ((u⁻¹ : Fˣ) : F) u.mul_inv
  have hP : P.1.1 = !![(u : F), 0; 0, ((u⁻¹ : Fˣ) : F)] := rfl
  refine ⟨P, ?_⟩
  intro M
  have hz : M.1.1 1 0 = 0 := M.2
  have hscale :
      (((u ^ 2 : Fˣ) : F) * M.1.1 0 1) * ((u⁻¹ : Fˣ) : F) = (u : F) * M.1.1 0 1 := by
    rw [Units.val_pow_eq_pow_val]
    calc
      ((u : F) ^ 2 * M.1.1 0 1) * ((u⁻¹ : Fˣ) : F) =
          ((u : F) * ((u⁻¹ : Fˣ) : F)) * ((u : F) * M.1.1 0 1) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]
  apply eq_mul_inv_of_mul_eq
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  change ∀ i j : Fin 2,
    ((!![M.1.1 0 0, ((u ^ 2 : Fˣ) : F) * M.1.1 0 1; 0, M.1.1 1 1] :
      Matrix (Fin 2) (Fin 2) F) * P.1.1) i j = (P.1.1 * M.1.1) i j
  simp only [hP, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hz, zero_mul, mul_zero, zero_add, add_zero]
  · exact mul_comm _ _
  · exact hscale
  · exact mul_comm _ _

private theorem inner_iff_square (F : Type*) [Field F] (c : Fˣ) :
    (∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) ↔
      ∃ u : Fˣ, u ^ 2 = c := by
  constructor
  · rintro ⟨P, hP⟩
    exact square_of_conjugation c P hP
  · rintro ⟨u, rfl⟩
    exact conjugation_of_square u

private theorem neg_one_not_square_zmod_three :
    ¬ ∃ u : (ZMod 3)ˣ, u ^ 2 = -1 := by
  have h : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by decide
  rintro ⟨u, hu⟩
  apply h (u : ZMod 3)
  simpa only [Units.val_pow_eq_pow_val, Units.coe_neg_one] using
    congrArg (fun v : (ZMod 3)ˣ => (v : ZMod 3)) hu

theorem main_proof :
    (∀ (F : Type*) [Field F] (c : Fˣ),
      (∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) ↔
        ∃ u : Fˣ, u ^ 2 = c) ∧
    (¬ ∃ P : borelSL2 (ZMod 3),
      ∀ M : borelSL2 (ZMod 3), diagAuto (ZMod 3) (-1 : (ZMod 3)ˣ) M = P * M * P⁻¹) := by
  refine ⟨inner_iff_square, ?_⟩
  intro h
  exact neg_one_not_square_zmod_three ((inner_iff_square (ZMod 3) (-1)).mp h)

end BorelDiagonalProof

theorem OMA.solution : type_of% @OMA.S_mo_123661.main := BorelDiagonalProof.main_proof
