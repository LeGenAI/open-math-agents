import OMAStatements.S_mo_69591

namespace RotationChart

open OMA.S_mo_69591
open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec := Fin 3 → ℝ
abbrev Rot := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)
abbrev Domain := { A : Rot // A ∉ branchCut }

theorem orthogonal (A : Rot) : (A.1)ᵀ * A.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1

theorem det_rotation (A : Rot) : A.1.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).2

theorem adj_rotation (A : Rot) : A.1.adjugate = (A.1)ᵀ := by
  have h : A.1.adjugate * A.1 = 1 := by
    rw [Matrix.adjugate_mul, det_rotation, one_smul]
  exact Matrix.left_inv_eq_left_inv h (orthogonal A)

-- The three principal minors of order two give the trace of the adjugate.
theorem det_add_identity (M : Mat) :
    (M + 1).det = M.det + M.adjugate.trace + M.trace + 1 := by
  rw [Matrix.det_fin_three (M + 1), Matrix.det_fin_three M,
    Matrix.adjugate_fin_three, Matrix.trace_fin_three_of, Matrix.trace_fin_three M]
  change (M 0 0 + 1) * (M 1 1 + 1) * (M 2 2 + 1)
    - (M 0 0 + 1) * (M 1 2 + 0) * (M 2 1 + 0)
    - (M 0 1 + 0) * (M 1 0 + 0) * (M 2 2 + 1)
    + (M 0 1 + 0) * (M 1 2 + 0) * (M 2 0 + 0)
    + (M 0 2 + 0) * (M 1 0 + 0) * (M 2 1 + 0)
    - (M 0 2 + 0) * (M 1 1 + 1) * (M 2 0 + 0) = _
  ring

theorem cut_iff_singular (A : Rot) : A ∈ branchCut ↔ (A.1 + 1).det = 0 := by
  change A.1.trace = -1 ↔ _
  rw [det_add_identity, adj_rotation, Matrix.trace_transpose, det_rotation,
    show (1 : ℝ) + A.1.trace + A.1.trace + 1 = 2 * (A.1.trace + 1) by ring,
    mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), add_eq_zero_iff_eq_neg]

theorem singular_iff_kernel (M : Mat) :
    M.det = 0 ↔ ∃ v : Vec, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have hu : Function.Injective M.mulVec ↔ M.det ≠ 0 := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro h
    have hn : ¬Function.Injective M.mulVec := fun hi => hu.mp hi h
    obtain ⟨v, w, he, hne⟩ := Function.not_injective_iff.mp hn
    refine ⟨v - w, sub_ne_zero.mpr hne, ?_⟩
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact he
  · rintro ⟨v, hv, he⟩
    by_contra h
    exact hv (hu.mpr h (he.trans (Matrix.mulVec_zero M).symm))

theorem cut_iff_eigen (A : Rot) :
    A ∈ branchCut ↔ ∃ v : Vec, v ≠ 0 ∧ A.1 *ᵥ v = -v := by
  rw [cut_iff_singular, singular_iff_kernel]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg]

theorem plus_unit (A : Domain) : IsUnit (A.1.1 + 1).det :=
  isUnit_iff_ne_zero.mpr (fun h => A.2 ((cut_iff_singular A.1).mpr h))

-- Coordinates are the entries strictly above the diagonal.
noncomputable def skew (v : Vec) : Mat :=
  !![0, v 0, v 1; -v 0, 0, v 2; -v 1, -v 2, 0]

noncomputable def coords (M : Mat) : Vec := ![M 0 1, M 0 2, M 1 2]

theorem transpose_skew (v : Vec) : (skew v)ᵀ = -skew v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (neg_zero : -(0 : ℝ) = 0).symm
  · rfl
  · rfl
  · exact (neg_neg (v 0)).symm
  · exact (neg_zero : -(0 : ℝ) = 0).symm
  · rfl
  · exact (neg_neg (v 1)).symm
  · exact (neg_neg (v 2)).symm
  · exact (neg_zero : -(0 : ℝ) = 0).symm

theorem coords_skew (v : Vec) : coords (skew v) = v := by
  funext i
  fin_cases i <;> rfl

theorem skew_coords {S : Mat} (h : Sᵀ = -S) : skew (coords S) = S := by
  have e (i j : Fin 3) : S j i = -S i j :=
    congrArg (fun M : Mat => M i j) h
  have d (i : Fin 3) : S i i = 0 := by
    have hz : 2 * S i i = 0 := by
      rw [two_mul, add_eq_zero_iff_eq_neg]
      exact e i i
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (d 0).symm
  · rfl
  · rfl
  · exact (e 0 1).symm
  · exact (d 1).symm
  · rfl
  · exact (e 0 2).symm
  · exact (e 1 2).symm
  · exact (d 2).symm

theorem det_skew (v : Vec) :
    (1 - skew v).det = 1 + (v 0)^2 + (v 1)^2 + (v 2)^2 := by
  rw [Matrix.det_fin_three]
  change (1 - (0 : ℝ)) * (1 - 0) * (1 - 0)
    - (1 - 0) * (0 - v 2) * (0 - -v 2)
    - (0 - v 0) * (0 - -v 0) * (1 - 0)
    + (0 - v 0) * (0 - v 2) * (0 - -v 1)
    + (0 - v 1) * (0 - -v 0) * (0 - -v 2)
    - (0 - v 1) * (1 - 0) * (0 - -v 1) = _
  ring

theorem minus_unit (v : Vec) : IsUnit (1 - skew v).det := by
  rw [isUnit_iff_ne_zero, det_skew]
  exact ne_of_gt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))

-- Both directions of the chart solve the same equation.
theorem cayley_eq (S A : Mat) : S * (A + 1) = A - 1 ↔ (1 - S) * A = 1 + S := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    eq_sub_iff_add_eq, sub_eq_iff_eq_add,
    show S * A + S + 1 = 1 + S + S * A by abel, eq_comm]

noncomputable def forward (A : Domain) : Mat :=
  (A.1.1 - 1) * (A.1.1 + 1)⁻¹

theorem forward_eq (A : Domain) : forward A * (A.1.1 + 1) = A.1.1 - 1 :=
  Matrix.nonsing_inv_mul_cancel_right (A.1.1 + 1) (A.1.1 - 1) (plus_unit A)

theorem skew_of_eq {A S : Mat} (ho : Aᵀ * A = 1) (hu : IsUnit (A + 1).det)
    (hs : S * (A + 1) = A - 1) : Sᵀ = -S := by
  have h : (A - 1)ᵀ * (A + 1) = -((A + 1)ᵀ * (A - 1)) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one, ho]
    abel
  rw [← hs, Matrix.transpose_mul] at h
  have u : IsUnit (A + 1) := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  apply u.mul_right_cancel
  apply ((Matrix.isUnit_transpose _).mpr u).mul_left_cancel
  rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  exact h

noncomputable def backward (v : Vec) : Mat :=
  (1 - skew v)⁻¹ * (1 + skew v)

theorem backward_eq (v : Vec) : (1 - skew v) * backward v = 1 + skew v :=
  Matrix.mul_nonsing_inv_cancel_left (1 - skew v) (1 + skew v) (minus_unit v)

theorem transpose_minus (v : Vec) : (1 - skew v)ᵀ = 1 + skew v := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_skew, sub_neg_eq_add]

theorem backward_orthogonal (v : Vec) : backward v * (backward v)ᵀ = 1 := by
  have ht : (backward v)ᵀ * (1 - skew v)ᵀ = 1 - skew v := by
    rw [← Matrix.transpose_mul, backward_eq, ← transpose_minus, Matrix.transpose_transpose]
  have u : IsUnit (1 - skew v) := (Matrix.isUnit_iff_isUnit_det _).mpr (minus_unit v)
  apply u.mul_left_cancel
  apply ((Matrix.isUnit_transpose _).mpr u).mul_right_cancel
  calc
    (1 - skew v) * (backward v * (backward v)ᵀ) * (1 - skew v)ᵀ =
        ((1 - skew v) * backward v) * ((backward v)ᵀ * (1 - skew v)ᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = (1 + skew v) * (1 - skew v) := by rw [backward_eq, ht]
    _ = (1 - skew v) * 1 * (1 - skew v)ᵀ := by
      rw [transpose_minus]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_one]
      abel

theorem backward_det (v : Vec) : (backward v).det = 1 := by
  apply (minus_unit v).mul_left_cancel
  rw [← Matrix.det_mul, backward_eq, ← transpose_minus, Matrix.det_transpose, mul_one]

theorem backward_regular (v : Vec) : (backward v + 1).det ≠ 0 := by
  have h : (1 - skew v) * (backward v + 1) = 1 + 1 := by
    rw [Matrix.mul_add, backward_eq, Matrix.mul_one]
    abel
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, ← two_smul ℝ (1 : Mat), Matrix.det_smul, Matrix.det_one, mul_one] at hd
  intro hz
  rw [hz, mul_zero] at hd
  exact pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0) hd.symm

noncomputable def rotation (v : Vec) : Rot :=
  ⟨backward v, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).mpr (backward_orthogonal v),
      backward_det v⟩⟩

noncomputable def fromVec (v : Vec) : Domain :=
  ⟨rotation v, fun h => backward_regular v ((cut_iff_singular (rotation v)).mp h)⟩

noncomputable def toVec (A : Domain) : Vec := coords (forward A)

theorem left_inverse (A : Domain) : fromVec (toVec A) = A := by
  have hs : skew (toVec A) = forward A :=
    skew_coords (skew_of_eq (orthogonal A.1) (plus_unit A) (forward_eq A))
  apply Subtype.ext
  apply Subtype.ext
  change backward (toVec A) = A.1.1
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr (minus_unit (toVec A))).mul_left_cancel
  rw [backward_eq, hs]
  exact ((cayley_eq _ _).mp (forward_eq A)).symm

theorem right_inverse (v : Vec) : toVec (fromVec v) = v := by
  have hs : forward (fromVec v) = skew v := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr (plus_unit (fromVec v))).mul_right_cancel
    rw [forward_eq]
    exact ((cayley_eq _ _).mpr (backward_eq v)).symm
  unfold toVec
  rw [hs, coords_skew]

theorem continuous_coords : Continuous coords := by
  have h : Continuous (fun M : Mat => M) := continuous_id
  apply continuous_pi
  intro i
  fin_cases i
  · exact h.matrix_elem 0 1
  · exact h.matrix_elem 0 2
  · exact h.matrix_elem 1 2

theorem continuous_skew : Continuous skew := by
  have c (i : Fin 3) : Continuous (fun v : Vec => v i) := continuous_apply i
  have z : Continuous (fun _ : Vec => (0 : ℝ)) := continuous_const
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact z
  · exact c 0
  · exact c 1
  · exact (c 0).neg
  · exact z
  · exact c 2
  · exact (c 1).neg
  · exact (c 2).neg
  · exact z

theorem continuous_inverse {X : Type} [TopologicalSpace X] {f : X → Mat}
    (hf : Continuous f) (hu : ∀ x, IsUnit (f x).det) :
    Continuous (fun x => (f x)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ContinuousAt Ring.inverse (f x).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hu x).ne_zero
  exact (continuousAt_matrix_inv (f x) h).comp' (hf.continuousAt (x := x))

theorem continuous_val : Continuous (fun A : Rot => A.1) :=
  continuous_subtype_val

theorem continuous_toVec : Continuous toVec := by
  have h : Continuous (fun A : Domain => A.1.1) :=
    continuous_val.comp (show Continuous (fun A : Domain => A.1) from continuous_subtype_val)
  have c : Continuous (fun _ : Domain => (1 : Mat)) := continuous_const
  have hp : Continuous (fun A : Domain => A.1.1 + 1) := h.add c
  have hm : Continuous (fun A : Domain => A.1.1 - 1) := h.sub c
  have hf : Continuous forward := hm.matrix_mul (continuous_inverse hp plus_unit)
  exact continuous_coords.comp hf

theorem continuous_fromVec : Continuous fromVec := by
  have c : Continuous (fun _ : Vec => (1 : Mat)) := continuous_const
  have hm : Continuous (fun v : Vec => 1 - skew v) := c.sub continuous_skew
  have hp : Continuous (fun v : Vec => 1 + skew v) := c.add continuous_skew
  have hb : Continuous backward := (continuous_inverse hm minus_unit).matrix_mul hp
  have hr : Continuous rotation :=
    hb.subtype_mk (p := fun M => M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (fun v => (rotation v).2)
  exact hr.subtype_mk (p := fun A => A ∉ branchCut) (fun v => (fromVec v).2)

noncomputable def chart : Domain ≃ₜ Vec where
  toFun := toVec
  invFun := fromVec
  left_inv := left_inverse
  right_inv := right_inverse
  continuous_toFun := continuous_toVec
  continuous_invFun := continuous_fromVec

theorem main_proof :
    IsClosed branchCut ∧
    (∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      A ∈ branchCut ↔ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ A.1 *ᵥ v = -v) ∧
    Nonempty ({ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ // A ∉ branchCut } ≃ₜ (Fin 3 → ℝ)) := by
  refine ⟨?_, cut_iff_eigen, ⟨chart⟩⟩
  exact isClosed_eq continuous_val.matrix_trace
    (show Continuous (fun _ : Rot => (-1 : ℝ)) from continuous_const)

end RotationChart

theorem OMA.solution : type_of% @OMA.S_mo_69591.main := RotationChart.main_proof
