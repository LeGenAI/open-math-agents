import OMAStatements.S_mo_179842
import Mathlib

namespace Sol

open OMA.S_mo_179842

theorem matMul_apply {K : Type*} [Field K] (A B : Fin 2 → Fin 2 → K) (i j : Fin 2) :
    matMul A B i j = A i 0 * B 0 j + A i 1 * B 1 j := rfl

theorem up00 {K : Type*} [Field K] (a c : K) : upMatrix a c 0 0 = a := rfl
theorem up01 {K : Type*} [Field K] (a c : K) : upMatrix a c 0 1 = 1 := rfl
theorem up10 {K : Type*} [Field K] (a c : K) : upMatrix a c 1 0 = -c := rfl
theorem up11 {K : Type*} [Field K] (a c : K) : upMatrix a c 1 1 = 0 := rfl

theorem diag00 {K : Type*} [Field K] (x y : K) : matDiag x y 0 0 = x := rfl
theorem diag01 {K : Type*} [Field K] (x y : K) : matDiag x y 0 1 = 0 := rfl
theorem diag10 {K : Type*} [Field K] (x y : K) : matDiag x y 1 0 = 0 := rfl
theorem diag11 {K : Type*} [Field K] (x y : K) : matDiag x y 1 1 = y := rfl

theorem id00 {K : Type*} [Field K] : (matId : Fin 2 → Fin 2 → K) 0 0 = 1 := rfl
theorem id01 {K : Type*} [Field K] : (matId : Fin 2 → Fin 2 → K) 0 1 = 0 := rfl
theorem id10 {K : Type*} [Field K] : (matId : Fin 2 → Fin 2 → K) 1 0 = 0 := rfl
theorem id11 {K : Type*} [Field K] : (matId : Fin 2 → Fin 2 → K) 1 1 = 1 := rfl

/-- An explicit `2 × 2` matrix. -/
def mk2 {K : Type*} (a b c d : K) : Fin 2 → Fin 2 → K
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨1, _⟩ => b
  | ⟨1, _⟩, ⟨0, _⟩ => c
  | ⟨1, _⟩, ⟨1, _⟩ => d

theorem mk00 {K : Type*} (a b c d : K) : mk2 a b c d 0 0 = a := rfl
theorem mk01 {K : Type*} (a b c d : K) : mk2 a b c d 0 1 = b := rfl
theorem mk10 {K : Type*} (a b c d : K) : mk2 a b c d 1 0 = c := rfl
theorem mk11 {K : Type*} (a b c d : K) : mk2 a b c d 1 1 = d := rfl

theorem ext2 {K : Type*} {A B : Fin 2 → Fin 2 → K}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  have key : ∀ i j : Fin 2, A i j = B i j := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨h00, h01⟩, h10, h11⟩
  funext i j
  exact key i j

/-- With distinct roots, the eigenvectors `(1, -β)` and `(1, -α)` diagonalise the matrix. -/
theorem diag_of_ne {K : Type*} [Field K] (α β : K) (h : α ≠ β) :
    IsDiagOver (upMatrix (α + β) (α * β)) := by
  have hs : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  obtain ⟨s, hinv⟩ : ∃ s : K, (β - α) * s = 1 := ⟨_, mul_inv_cancel₀ hs⟩
  refine ⟨mk2 1 1 (-β) (-α), mk2 (-α * s) (-s) (β * s) s, α, β, ?_, ?_, ?_⟩
  · apply ext2
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id00]
      linear_combination hinv
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id01]
      ring
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id10]
      ring
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id11]
      linear_combination hinv
  · apply ext2
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id00]
      linear_combination hinv
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id01]
      ring
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id10]
      ring
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, id11]
      linear_combination hinv
  · apply ext2
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, up00, up01, up10, up11, diag00]
      linear_combination α * hinv
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, up00, up01, up10, up11, diag01]
      ring
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, up00, up01, up10, up11, diag10]
      ring
    · simp only [matMul_apply, mk00, mk01, mk10, mk11, up00, up01, up10, up11, diag11]
      linear_combination β * hinv

/-- A column `(x, y)` of eigenvector type for the repeated-root matrix satisfies `y = -α x`. -/
theorem col_eigen {K : Type*} [Field K] (α x y d : K)
    (h0 : (α + α) * x + 1 * y = x * d) (h1 : -(α * α) * x + 0 * y = y * d) :
    y + α * x = 0 := by
  have hsq : (y + α * x) ^ 2 = 0 := by linear_combination y * h0 - x * h1
  exact (pow_eq_zero_iff two_ne_zero).mp hsq

/-- At a repeated root the matrix is not diagonalisable. -/
theorem not_diag {K : Type*} [Field K] (α : K) : ¬ IsDiagOver (upMatrix (α + α) (α * α)) := by
  rintro ⟨P, Q, d1, d2, hPQ, -, hD⟩
  have pq00 : P 0 0 * Q 0 0 + P 0 1 * Q 1 0 = 1 := congrFun (congrFun hPQ 0) 0
  have pq01 : P 0 0 * Q 0 1 + P 0 1 * Q 1 1 = 0 := congrFun (congrFun hPQ 0) 1
  have pq10 : P 1 0 * Q 0 0 + P 1 1 * Q 1 0 = 0 := congrFun (congrFun hPQ 1) 0
  have pq11 : P 1 0 * Q 0 1 + P 1 1 * Q 1 1 = 1 := congrFun (congrFun hPQ 1) 1
  have q00 : Q 0 0 * ((α + α) * P 0 0 + 1 * P 1 0) +
      Q 0 1 * (-(α * α) * P 0 0 + 0 * P 1 0) = d1 := congrFun (congrFun hD 0) 0
  have q01 : Q 0 0 * ((α + α) * P 0 1 + 1 * P 1 1) +
      Q 0 1 * (-(α * α) * P 0 1 + 0 * P 1 1) = 0 := congrFun (congrFun hD 0) 1
  have q10 : Q 1 0 * ((α + α) * P 0 0 + 1 * P 1 0) +
      Q 1 1 * (-(α * α) * P 0 0 + 0 * P 1 0) = 0 := congrFun (congrFun hD 1) 0
  have q11 : Q 1 0 * ((α + α) * P 0 1 + 1 * P 1 1) +
      Q 1 1 * (-(α * α) * P 0 1 + 0 * P 1 1) = d2 := congrFun (congrFun hD 1) 1
  have m00 : (α + α) * P 0 0 + 1 * P 1 0 = P 0 0 * d1 := by
    linear_combination P 0 0 * q00 + P 0 1 * q10 - ((α + α) * P 0 0 + 1 * P 1 0) * pq00 -
      (-(α * α) * P 0 0 + 0 * P 1 0) * pq01
  have m10 : -(α * α) * P 0 0 + 0 * P 1 0 = P 1 0 * d1 := by
    linear_combination P 1 0 * q00 + P 1 1 * q10 - ((α + α) * P 0 0 + 1 * P 1 0) * pq10 -
      (-(α * α) * P 0 0 + 0 * P 1 0) * pq11
  have m01 : (α + α) * P 0 1 + 1 * P 1 1 = P 0 1 * d2 := by
    linear_combination P 0 0 * q01 + P 0 1 * q11 - ((α + α) * P 0 1 + 1 * P 1 1) * pq00 -
      (-(α * α) * P 0 1 + 0 * P 1 1) * pq01
  have m11 : -(α * α) * P 0 1 + 0 * P 1 1 = P 1 1 * d2 := by
    linear_combination P 1 0 * q01 + P 1 1 * q11 - ((α + α) * P 0 1 + 1 * P 1 1) * pq10 -
      (-(α * α) * P 0 1 + 0 * P 1 1) * pq11
  have r0 := col_eigen α (P 0 0) (P 1 0) d1 m00 m10
  have r1 := col_eigen α (P 0 1) (P 1 1) d2 m01 m11
  have h10 : (1 : K) = 0 := by
    linear_combination (-(P 1 0 * Q 0 1 + P 1 1 * Q 1 1)) * pq00 - pq11 +
      (P 1 0 * Q 0 0 + P 1 1 * Q 1 0) * pq01 +
      (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (P 0 0 * r1 - P 0 1 * r0)
  exact one_ne_zero h10

theorem part1 {K : Type*} [Field K] (a c α β : K) (h1 : α + β = a) (h2 : α * β = c) :
    IsDiagOver (upMatrix a c) ↔ α ≠ β := by
  subst h1 h2
  constructor
  · intro hD heq
    subst heq
    exact not_diag _ hD
  · exact diag_of_ne α β

theorem part2 {K : Type*} [Field K] (α : K) :
    upMatrix (α + α) (α * α) ≠ matDiag α α ∧
      matMul (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j)
        (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j) = fun _ _ => 0 := by
  constructor
  · intro h
    have h01 : (1 : K) = 0 := congrFun (congrFun h 0) 1
    exact one_ne_zero h01
  · apply ext2
    · simp only [matMul_apply, up00, up01, up10, up11, diag00, diag01, diag10, diag11]
      ring
    · simp only [matMul_apply, up00, up01, up10, up11, diag00, diag01, diag10, diag11]
      ring
    · simp only [matMul_apply, up00, up01, up10, up11, diag00, diag01, diag10, diag11]
      ring
    · simp only [matMul_apply, up00, up01, up10, up11, diag00, diag01, diag10, diag11]
      ring

theorem part3 (p m : ℕ) (a : ℤ) (hp : IsPrimeNat p) (hm : 1 ≤ m) :
    a * a ≠ 4 * ((p ^ (2 * m - 1) : ℕ) : ℤ) := by
  have hpp : p.Prime := Nat.prime_def.mpr hp
  haveI := Fact.mk hpp
  intro h
  have hn : a.natAbs * a.natAbs = 4 * p ^ (2 * m - 1) := by
    have h' := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using h'
  have hpos : p ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ hpp.ne_zero
  have hn0 : a.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hn
    exact mul_ne_zero (by norm_num) hpos hn.symm
  have e1 : padicValNat p (a.natAbs * a.natAbs) =
      padicValNat p a.natAbs + padicValNat p a.natAbs := padicValNat.mul hn0 hn0
  have e2 : padicValNat p (4 * p ^ (2 * m - 1)) = padicValNat p 4 + (2 * m - 1) := by
    rw [padicValNat.mul (by norm_num : (4 : ℕ) ≠ 0) hpos, padicValNat.prime_pow]
  have e3 : padicValNat p 4 = padicValNat p 2 + padicValNat p 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num,
      padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (2 : ℕ) ≠ 0)]
  rw [hn] at e1
  omega

theorem part4 {K : Type*} [Field K] (p : K) (m : ℕ) :
    ¬ IsDiagOver (upMatrix (p ^ m + p ^ m) (p ^ (2 * m))) := by
  rw [two_mul, pow_add]
  exact not_diag (p ^ m)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_179842.main :=
  ⟨fun _ _ a c α β h1 h2 => Sol.part1 a c α β h1 h2,
    fun _ _ α => Sol.part2 α,
    fun p m a hp hm => Sol.part3 p m a hp hm,
    fun _ _ p m => Sol.part4 p m⟩
