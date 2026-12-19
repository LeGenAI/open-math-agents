import OMAStatements.S_mo_334171
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Sol

open OMA.S_mo_334171

/-- Two `2 × 2` matrices given as functions are equal once their four entries agree. -/
theorem mat_ext {R : Type} [CommRing R] {A B : Fin 2 → Fin 2 → R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11
  | ⟨k + 2, hk⟩, _ => exact absurd hk (by omega)
  | _, ⟨k + 2, hk⟩ => exact absurd hk (by omega)

/-- Part 1: the transition matrix `M(z, s)`, its inverse, and its value at `s = 0`. -/
theorem part1 {R : Type} [CommRing R] (z zInv s : R) (hz : z * zInv = 1) :
    matDet (bundleTrans z s) = z * z ∧
      matMul (bundleTrans z s) (bundleTransInv zInv s) = matOne ∧
      matMul (bundleTransInv zInv s) (bundleTrans z s) = matOne ∧
      bundleTrans z 0 = matDiag (z * z) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show z * z * 1 - s * z * 0 = z * z
    ring
  · refine mat_ext ?_ ?_ ?_ ?_
    · show z * z * (zInv * zInv) + s * z * 0 = 1
      linear_combination (z * zInv + 1) * hz
    · show z * z * (-(s * zInv)) + s * z * 1 = 0
      linear_combination (-(s * z)) * hz
    · show (0 : R) * (zInv * zInv) + 1 * 0 = 0
      ring
    · show (0 : R) * (-(s * zInv)) + 1 * 1 = 1
      ring
  · refine mat_ext ?_ ?_ ?_ ?_
    · show zInv * zInv * (z * z) + -(s * zInv) * 0 = 1
      linear_combination (z * zInv + 1) * hz
    · show zInv * zInv * (s * z) + -(s * zInv) * 1 = 0
      linear_combination (s * zInv) * hz
    · show (0 : R) * (z * z) + 1 * 0 = 0
      ring
    · show (0 : R) * (s * z) + 1 * 1 = 1
      ring
  · refine mat_ext ?_ ?_ ?_ ?_
    · show z * z = z * z
      rfl
    · show (0 : R) * z = 0
      ring
    · show (0 : R) = 0
      rfl
    · show (1 : R) = 1
      rfl

/-- Part 2 with `s = t ^ k` and `sInv = tInv ^ k` abstracted to any `s * sInv = 1`. -/
theorem part2 {R : Type} [CommRing R] (z zInv s sInv : R) (hz : z * zInv = 1)
    (hs : s * sInv = 1) :
    matDet (gaugeInf zInv s) = -s ∧
      matMul (gaugeInf zInv s) (gaugeInfInv zInv sInv) = matOne ∧
      matDet (gaugeZero z sInv) = -sInv ∧
      matMul (gaugeZero z sInv) (gaugeZeroInv z s) = matOne ∧
      matMul (matMul (gaugeInf zInv s) (bundleTrans z s)) (gaugeZero z sInv) =
        matDiag z z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (1 : R) * -s - 0 * zInv = -s
    ring
  · refine mat_ext ?_ ?_ ?_ ?_
    · show (1 : R) * 1 + 0 * (sInv * zInv) = 1
      ring
    · show (1 : R) * 0 + 0 * -sInv = 0
      ring
    · show zInv * 1 + -s * (sInv * zInv) = 0
      linear_combination (-zInv) * hs
    · show zInv * 0 + -s * -sInv = 1
      linear_combination hs
  · show (0 : R) * -(sInv * z) - 1 * sInv = -sInv
    ring
  · refine mat_ext ?_ ?_ ?_ ?_
    · show (0 : R) * z + 1 * 1 = 1
      ring
    · show (0 : R) * s + 1 * 0 = 0
      ring
    · show sInv * z + -(sInv * z) * 1 = 0
      ring
    · show sInv * s + -(sInv * z) * 0 = 1
      linear_combination hs
  · refine mat_ext ?_ ?_ ?_ ?_
    · show (1 * (z * z) + 0 * 0) * 0 + (1 * (s * z) + 0 * 1) * sInv = z
      linear_combination z * hs
    · show (1 * (z * z) + 0 * 0) * 1 + (1 * (s * z) + 0 * 1) * -(sInv * z) = 0
      linear_combination (-(z * z)) * hs
    · show (zInv * (z * z) + -s * 0) * 0 + (zInv * (s * z) + -s * 1) * sInv = 0
      linear_combination (s * sInv) * hz
    · show (zInv * (z * z) + -s * 0) * 1 + (zInv * (s * z) + -s * 1) * -(sInv * z) = z
      linear_combination (z - s * sInv * z) * hz

theorem pow_mul_pow_eq_one {R : Type} [CommRing R] {t tInv : R} (k : ℕ)
    (ht : t * tInv = 1) : t ^ k * tInv ^ k = 1 := by
  rw [← mul_pow, ht, one_pow]

/-- Part 3: `O(2) ⊕ O` is not `O(1) ⊕ O(1)`; the coefficient of `z¹` forces `B(0)` to have
zero second column, so `B(0)` cannot be invertible. -/
theorem part3 {R : Type} [CommRing R] (h01 : (0 : R) ≠ 1) :
    ¬ ∃ (p00 p01 p10 p11 b00 b01 b10 b11 q00 q01 q10 q11 : ℕ → R),
        shiftLaurent 2 (asNegLaurent p00) = shiftLaurent 1 (asPosLaurent b00) ∧
        asNegLaurent p01 = shiftLaurent 1 (asPosLaurent b01) ∧
        shiftLaurent 2 (asNegLaurent p10) = shiftLaurent 1 (asPosLaurent b10) ∧
        asNegLaurent p11 = shiftLaurent 1 (asPosLaurent b11) ∧
        matMul (fun i j => if i = 0 ∧ j = 0 then b00 0 else if i = 0 ∧ j = 1 then b01 0
          else if i = 1 ∧ j = 0 then b10 0 else b11 0)
          (fun i j => if i = 0 ∧ j = 0 then q00 0 else if i = 0 ∧ j = 1 then q01 0
          else if i = 1 ∧ j = 0 then q10 0 else q11 0) = matOne := by
  rintro ⟨p00, p01, p10, p11, b00, b01, b10, b11, q00, q01, q10, q11, -, h2, -, h4, h5⟩
  have hb01 : b01 0 = 0 := by
    have l : asNegLaurent p01 1 = 0 := rfl
    have r : shiftLaurent 1 (asPosLaurent b01) 1 = b01 0 := by
      first
        | rfl
        | (show asPosLaurent b01 (1 - 1) = b01 0
           rw [sub_self]
           rfl)
    exact r.symm.trans ((congrFun h2 1).symm.trans l)
  have hb11 : b11 0 = 0 := by
    have l : asNegLaurent p11 1 = 0 := rfl
    have r : shiftLaurent 1 (asPosLaurent b11) 1 = b11 0 := by
      first
        | rfl
        | (show asPosLaurent b11 (1 - 1) = b11 0
           rw [sub_self]
           rfl)
    exact r.symm.trans ((congrFun h4 1).symm.trans l)
  have m00 : b00 0 * q00 0 + b01 0 * q10 0 = 1 := congrFun (congrFun h5 0) 0
  have m01 : b00 0 * q01 0 + b01 0 * q11 0 = 0 := congrFun (congrFun h5 0) 1
  have m11 : b10 0 * q01 0 + b11 0 * q11 0 = 1 := congrFun (congrFun h5 1) 1
  apply h01
  linear_combination (b10 0 * q01 0) * m00 - (b10 0 * q00 0) * m01 + m11
    - (b10 0 * q01 0 * q10 0) * hb01 + (b10 0 * q00 0 * q11 0) * hb01 - q11 0 * hb11

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_334171.main :=
  ⟨fun z zInv s hz => Sol.part1 z zInv s hz,
    fun k z zInv t tInv hz ht =>
      Sol.part2 z zInv (t ^ k) (tInv ^ k) hz (Sol.pow_mul_pow_eq_one k ht),
    fun h01 => Sol.part3 h01⟩
