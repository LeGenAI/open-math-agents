import OMAStatements.S_mo_337233

namespace SymplecticIrreducibleProof

open OMA.S_mo_337233
open scoped BigOperators Matrix

local instance matrixLieRing (n : ℕ) :
    LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  LieRing.ofAssociativeRing

private abbrev Index := Fin 4 ⊕ Fin 4
private abbrev Mat := Matrix Index Index ℂ
private abbrev Block := Matrix (Fin 4) (Fin 4) ℂ

private noncomputable def weights : Fin 4 → ℂ := ![7, 1, -3, -5]

private noncomputable def d : Index → ℂ := Sum.elim weights (fun i => -weights i)

private noncomputable def H : Mat :=
  Matrix.fromBlocks (Matrix.diagonal weights) 0 0 (-(Matrix.diagonal weights))

private noncomputable def E : Mat :=
  let A : Block := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 6; 0, 0, 0, 0]
  Matrix.fromBlocks A
    !![0, 0, 0, -7; 0, 140, 0, 0; 0, 0, 0, 0; -7, 0, 0, 0]
    !![0, 0, 0, 0; 0, 0, 1 / 7, 0; 0, 1 / 7, 0, 0; 0, 0, 0, 0]
    (-Aᵀ)

private noncomputable def F : Mat :=
  let A : Block := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 2, 0]
  Matrix.fromBlocks A
    !![0, 0, 0, 0; 0, 0, 105, 0; 0, 105, 0, 0; 0, 0, 0, 0]
    !![0, 0, 0, -1; 0, 4 / 35, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0]
    (-Aᵀ)

private lemma H_diagonal : H = Matrix.diagonal d := by
  simp only [H, Matrix.diagonal_neg, Matrix.fromBlocks_diagonal, d]

private lemma H_ne_zero : H ≠ 0 := by
  intro h
  have hentry := congrArg (fun A : Mat => A (Sum.inl 0) (Sum.inl 0)) h
  norm_num [H, weights] at hentry

private lemma d_injective : Function.Injective d := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
  all_goals
    first | rfl | norm_num [d, weights, Fin.isValue, Fin.reduceFinMk, Nat.succ_eq_add_one,
      Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ'] at h

set_option maxHeartbeats 800000 in
private lemma bracket_HE : ⁅H, E⁆ = (2 : ℕ) • E := by
  rw [Ring.lie_def, two_nsmul, H_diagonal]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
  all_goals
    norm_num [E, d, weights, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero', Matrix.cons_val_succ']

set_option maxHeartbeats 800000 in
private lemma bracket_HF : ⁅H, F⁆ = -((2 : ℕ) • F) := by
  rw [Ring.lie_def, two_nsmul, H_diagonal]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
  all_goals
    norm_num [F, d, weights, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ']

set_option maxHeartbeats 1200000 in
private lemma bracket_EF : ⁅E, F⁆ = H := by
  rw [Ring.lie_def, H_diagonal]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
  all_goals
    norm_num [E, F, d, weights, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero',
      Matrix.cons_val_succ', Fin.ext_iff] <;>
      simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.cons_val_zero'] <;>
      norm_num
  all_goals first | exact Sum.inl_ne_inr | exact Sum.inr_ne_inl

private lemma triple : IsSl2Triple H E F :=
  ⟨H_ne_zero, bracket_EF, bracket_HE, bracket_HF⟩

private noncomputable def L : LieSubalgebra ℂ Mat := triple.toLieSubalgebra ℂ

private lemma mem_L_iff {X : Mat} :
    X ∈ L ↔ ∃ a b c : ℂ, X = a • E + b • F + c • H := by
  simpa only [L, triple.lie_e_f] using
    (IsSl2Triple.mem_toLieSubalgebra_iff (R := ℂ) (t := triple) (x := X))

private lemma block_mem_sp (A B C : Block) (hB : Bᵀ = B) (hC : Cᵀ = C) :
    Matrix.fromBlocks A B C (-Aᵀ) ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_neg]
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, hB, hC,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_neg, neg_zero]

private lemma H_sp : H ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  simpa only [H, Matrix.diagonal_transpose] using
    (block_mem_sp (Matrix.diagonal weights) 0 0 Matrix.transpose_zero Matrix.transpose_zero)

private lemma E_sp : E ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  unfold E
  apply block_mem_sp <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> rfl

private lemma F_sp : F ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  unfold F
  apply block_mem_sp <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> rfl

private lemma L_le_sp : L ≤ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  intro X hX
  obtain ⟨a, b, c, rfl⟩ := mem_L_iff.mp hX
  let S := LieAlgebra.Symplectic.sp (Fin 4) ℂ
  exact S.add_mem (S.add_mem (S.smul_mem a E_sp) (S.smul_mem b F_sp)) (S.smul_mem c H_sp)

private lemma trace_center_blocks (A B C D : Block) :
    Matrix.trace (centerGen 4 * Matrix.fromBlocks A B C D) =
      (∑ i, A i i) - (∑ i, D i i) := by
  simp only [centerGen, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
    Matrix.neg_mul, add_zero, zero_add, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
    Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma trace_generators :
    Matrix.trace (centerGen 4 * H) = 0 ∧
    Matrix.trace (centerGen 4 * E) = 0 ∧
    Matrix.trace (centerGen 4 * F) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [H, E, F, trace_center_blocks, Fin.sum_univ_four, Matrix.diagonal_apply_eq,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, weights, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] <;>
      norm_num

private lemma trace_L (X : Mat) (hX : X ∈ L) : Matrix.trace (centerGen 4 * X) = 0 := by
  obtain ⟨a, b, c, rfl⟩ := mem_L_iff.mp hX
  obtain ⟨hH, hE, hF⟩ := trace_generators
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    hH, hE, hF, smul_zero, add_zero]

private noncomputable def basisVec (i : Index) : Index → ℂ := Pi.single i 1

private def weightChain : Fin 8 → Index :=
  ![Sum.inr 0, Sum.inl 3, Sum.inl 2, Sum.inr 1,
    Sum.inl 1, Sum.inr 2, Sum.inr 3, Sum.inl 0]

private noncomputable def eCoeff : Fin 7 → ℂ := ![-7, 6, 1 / 7, 140, 1 / 7, -6, -7]
private noncomputable def fCoeff : Fin 7 → ℂ := ![-1, 2, 105, 4 / 35, 105, -2, -1]

private lemma weightChain_surjective : Function.Surjective weightChain := by
  intro i
  rcases i with i | i
  · fin_cases i
    · exact ⟨7, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  · fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩

private lemma eCoeff_ne_zero (k : Fin 7) : eCoeff k ≠ 0 := by
  fin_cases k <;>
    norm_num [eCoeff, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_succ']

private lemma fCoeff_ne_zero (k : Fin 7) : fCoeff k ≠ 0 := by
  fin_cases k <;>
    norm_num [fCoeff, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_succ']

private lemma chain_castSucc (k : Fin 7) :
    k.castSucc = (⟨k.val, Nat.lt_trans k.isLt (by decide : 7 < 8)⟩ : Fin 8) := by
  cases k
  rfl

set_option maxHeartbeats 800000 in
private lemma E_step (k : Fin 7) :
    Matrix.mulVec E (basisVec (weightChain k.castSucc)) =
      eCoeff k • basisVec (weightChain k.succ) := by
  simp only [basisVec, Matrix.mulVec_single_one]
  funext i
  change E i (weightChain k.castSucc) = _
  rcases i with i | i <;> fin_cases i <;> fin_cases k
  all_goals
    norm_num [E, eCoeff, weightChain, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ', chain_castSucc, Fin.succ,
      Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;>
      simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.cons_val_zero'] <;>
      norm_num

set_option maxHeartbeats 800000 in
private lemma F_step (k : Fin 7) :
    Matrix.mulVec F (basisVec (weightChain k.succ)) =
      fCoeff k • basisVec (weightChain k.castSucc) := by
  simp only [basisVec, Matrix.mulVec_single_one]
  funext i
  change F i (weightChain k.succ) = _
  rcases i with i | i <;> fin_cases i <;> fin_cases k
  all_goals
    norm_num [F, fCoeff, weightChain, Matrix.of_apply, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ', chain_castSucc, Fin.succ,
      Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl, Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;>
      simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_succ',
        Matrix.cons_val_zero, Matrix.cons_val_zero'] <;>
      norm_num

private lemma unscale (W : Submodule ℂ (Index → ℂ)) {a : ℂ} {v : Index → ℂ}
    (ha : a ≠ 0) (hv : a • v ∈ W) : v ∈ W := by
  simpa only [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hv

private lemma spectral_product_mem (W : Submodule ℂ (Index → ℂ))
    (hH : ∀ v ∈ W, Matrix.mulVec H v ∈ W)
    (v : Index → ℂ) (hv : v ∈ W) (s : Finset Index) :
    (fun k => (∏ j ∈ s, (d k - d j)) * v k) ∈ W := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, one_mul] using hv
  | insert j s hjs ih =>
      let w : Index → ℂ := fun k => (∏ l ∈ s, (d k - d l)) * v k
      have hw : w ∈ W := ih
      have hstep : Matrix.mulVec H w - d j • w =
          (fun k => (∏ l ∈ insert j s, (d k - d l)) * v k) := by
        funext k
        simp only [Pi.sub_apply, H_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply,
          smul_eq_mul, w, Finset.prod_insert hjs]
        ring
      rw [← hstep]
      exact W.sub_mem (hH w hw) (W.smul_mem (d j) hw)

private lemma some_basisVec_mem (W : Submodule ℂ (Index → ℂ))
    (hH : ∀ v ∈ W, Matrix.mulVec H v ∈ W) (hW : W ≠ ⊥) :
    ∃ i, basisVec i ∈ W := by
  classical
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hcoord : ∃ i, v i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv0 (funext fun i => h i)
  obtain ⟨i, hvi⟩ := hcoord
  let s : Finset Index := Finset.univ.erase i
  let a : ℂ := (∏ j ∈ s, (d i - d j)) * v i
  have ha : a ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) hvi
    intro j hj
    intro he
    exact (Finset.mem_erase.mp hj).1 (d_injective (sub_eq_zero.mp he)).symm
  have hproject : (fun k => (∏ j ∈ s, (d k - d j)) * v k) = a • basisVec i := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [basisVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, a]
    · have hks : k ∈ s := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
      have hz : (∏ j ∈ s, (d k - d j)) = 0 :=
        Finset.prod_eq_zero (f := fun j => d k - d j) hks (sub_self (d k))
      simp only [hz, zero_mul, basisVec, Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero]
  have hm := spectral_product_mem W hH v hv s
  rw [hproject] at hm
  exact ⟨i, unscale W ha hm⟩

private lemma basisVec_sum (v : Index → ℂ) : (∑ i : Index, v i • basisVec i) = v := by
  simpa only [basisVec] using (pi_eq_sum_univ' v).symm

private lemma irreducible : IsIrreducibleAction (n := 4) L := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hHm : H ∈ L := mem_L_iff.mpr ⟨0, 0, 1, by simp only [zero_smul, one_smul, zero_add]⟩
  have hEm : E ∈ L := mem_L_iff.mpr ⟨1, 0, 0, by simp only [zero_smul, one_smul, add_zero]⟩
  have hFm : F ∈ L := mem_L_iff.mpr ⟨0, 1, 0, by simp only [zero_smul, one_smul, zero_add, add_zero]⟩
  have step (k : Fin 7) : basisVec (weightChain k.castSucc) ∈ W ↔
      basisVec (weightChain k.succ) ∈ W := by
    constructor
    · intro hk
      have hm := hW E hEm _ hk
      rw [E_step k] at hm
      exact unscale W (eCoeff_ne_zero k) hm
    · intro hk
      have hm := hW F hFm _ hk
      rw [F_step k] at hm
      exact unscale W (fCoeff_ne_zero k) hm
  have chain (k : Fin 8) : basisVec (weightChain k) ∈ W ↔ basisVec (weightChain 0) ∈ W := by
    induction k using Fin.induction with
    | zero => exact Iff.rfl
    | succ k ih => exact (step k).symm.trans ih
  obtain ⟨i, hi⟩ := some_basisVec_mem W (hW H hHm) hbot
  obtain ⟨k, hk⟩ := weightChain_surjective i
  have h0 : basisVec (weightChain 0) ∈ W := (chain k).mp (by simpa only [hk] using hi)
  have hb (j : Index) : basisVec j ∈ W := by
    obtain ⟨l, rfl⟩ := weightChain_surjective j
    exact (chain l).mpr h0
  apply Submodule.eq_top_iff'.mpr
  intro v
  have hv : (∑ j : Index, v j • basisVec j) ∈ W :=
    W.sum_mem fun j _ => W.smul_mem (v j) (hb j)
  rwa [basisVec_sum] at hv

theorem main_proof :
    ∃ (n : ℕ) (L : LieSubalgebra ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)),
      0 < n ∧
      L ≤ LieAlgebra.Symplectic.sp (Fin n) ℂ ∧
      (∀ X ∈ L, Matrix.trace (centerGen n * X) = 0) ∧
      IsIrreducibleAction L := by
  exact ⟨4, L, by decide, L_le_sp, trace_L, irreducible⟩

end SymplecticIrreducibleProof

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := SymplecticIrreducibleProof.main_proof
