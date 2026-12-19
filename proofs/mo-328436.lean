import OMAStatements.S_mo_328436
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

namespace Sol
open OMA.S_mo_328436

section
variable {M : Type*} [AddCommGroup M]

theorem dadd_l (I : IntersectionLattice M) (x y z : M) :
    I.dot (x + y) z = I.dot x z + I.dot y z :=
  LinearMap.map_add₂ _ _ _ _

theorem dadd_r (I : IntersectionLattice M) (x y z : M) :
    I.dot x (y + z) = I.dot x y + I.dot x z :=
  map_add _ _ _

theorem dsub_l (I : IntersectionLattice M) (x y z : M) :
    I.dot (x - y) z = I.dot x z - I.dot y z :=
  LinearMap.map_sub₂ _ _ _ _

theorem dsub_r (I : IntersectionLattice M) (x y z : M) :
    I.dot x (y - z) = I.dot x y - I.dot x z :=
  map_sub _ _ _

theorem dneg_l (I : IntersectionLattice M) (x z : M) :
    I.dot (-x) z = -I.dot x z :=
  LinearMap.map_neg₂ _ _ _

theorem dneg_r (I : IntersectionLattice M) (x z : M) :
    I.dot x (-z) = -I.dot x z :=
  map_neg _ _

theorem dsmul_l (I : IntersectionLattice M) (r : ℤ) (x z : M) :
    I.dot (r • x) z = r * I.dot x z := by
  rw [LinearMap.map_smul₂, smul_eq_mul]

theorem dsmul_r (I : IntersectionLattice M) (r : ℤ) (x z : M) :
    I.dot x (r • z) = r * I.dot x z := by
  rw [map_smul, smul_eq_mul]

/-- `p_a(H) - p_a(B)` for `H = B + D`. -/
theorem diff_id (I : IntersectionLattice M) (K H B D : M) (h : H = B + D) :
    twoPaMinusTwo I K H - twoPaMinusTwo I K B = twoPaMinusTwo I K D + 2 * I.dot B D := by
  subst h
  simp only [twoPaMinusTwo, dadd_l, dadd_r]
  linarith [I.symm D B]

/-- The residual identity for `2H = A + 2B`. -/
theorem four_id (I : IntersectionLattice M) (K H A B : M) (h : (2 : ℤ) • H = A + (2 : ℤ) • B) :
    4 * (twoPaMinusTwo I K H - twoPaMinusTwo I K B) =
      I.dot A ((2 : ℤ) • H + (2 : ℤ) • B + (2 : ℤ) • K) := by
  have hA : A = (2 : ℤ) • H - (2 : ℤ) • B := by
    rw [h]; abel
  subst hA
  simp only [twoPaMinusTwo, dadd_l, dadd_r, dsub_l, dsub_r, dsmul_l, dsmul_r]
  linarith [I.symm B H]

/-- Hodge index: `B · D ≥ 1`. -/
theorem hodge_pos (I : IntersectionLattice M) (H B D : M) (hH : HasHodgeIndex I H)
    (hsum : H = B + D) (hB : 0 < I.dot H B) (hD : 0 < I.dot H D) (hBD : 0 ≤ I.dot B D) :
    1 ≤ I.dot B D := by
  by_contra hlt
  have h0 : I.dot B D = 0 := by omega
  have h0' : I.dot D B = 0 := (I.symm D B).trans h0
  unfold HasHodgeIndex at hH
  obtain ⟨_, hneg⟩ := hH
  have hx0 : I.dot H ((I.dot H H) • B - (I.dot H B) • H) = 0 := by
    simp only [dsub_r, dsmul_r]; ring
  have hx := hneg _ hx0
  subst hsum
  simp only [dadd_l, dadd_r, dsub_l, dsub_r, dsmul_l, dsmul_r, h0, h0', add_zero, zero_add,
    mul_zero, zero_mul, sub_zero] at hx hB hD
  nlinarith [mul_pos (mul_pos hB hD) (add_pos hB hD)]

end

end Sol

open OMA.S_mo_328436 Sol

theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro M _ I K_X L_S H A B D
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [twoPaMinusTwo, dadd_r]; ring
    · intro hL
      subst hL
      simp only [twoPaMinusTwo, dadd_r, dsmul_l, dsmul_r]; ring
    · intro hL hA
      subst hL
      exact four_id I (K_X + (2 : ℤ) • H) H A B hA
    · intro hH
      exact diff_id I _ H B D hH
  · intro M _ I K_S H B D hH hsum hB hD hBD
    have h1 := hodge_pos I H B D hH hsum hB hD hBD
    have hd := diff_id I K_S H B D hsum
    refine ⟨h1, ?_, ?_⟩
    · intro h2; linarith
    · intro h3 h2
      rcases h3 with h3 | h3 <;> linarith
  · intro M _ I K_S L_S H A B hL hA hAL hAB hAK
    subst hL
    have h4 := four_id I K_S H A B hA
    simp only [dadd_r, dsmul_r] at h4 hAL
    linarith
  · have hdot : ∀ u v : ℤ, p2Lattice.dot u v = u * v := fun _ _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold HasHodgeIndex
      refine ⟨?_, ?_⟩
      · norm_num [hdot]
      · intro x hx
        rw [hdot] at hx
        have : x = 0 := by omega
        subst this
        norm_num [hdot]
    · norm_num
    · norm_num [hdot]
    · norm_num [twoPaMinusTwo, hdot]
    · norm_num [twoPaMinusTwo, hdot]
  · intro M _ I H C C' d e hd hC
    dsimp only
    have hC' : C' = e • H - C := by
      rw [← hC]; abel
    subst hC'
    subst hd
    simp only [twoPaMinusTwo, dadd_l, dadd_r, dsub_l, dsub_r, dsmul_l, dsmul_r, I.symm H C]
    constructor <;> ring
  · refine ⟨fun i : Fin 7 => (if i = 0 then 3 else -1 : ℤ),
      fun i : Fin 7 => (if i = 1 ∨ i = 2 then 1 else 0 : ℤ),
      (2 : ℤ) • (fun i : Fin 7 => (if i = 0 then 3 else -1 : ℤ)) -
        (fun i : Fin 7 => (if i = 1 ∨ i = 2 then 1 else 0 : ℤ)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · abel
    · decide
    · simp only [dsub_l, dsmul_l]; decide
    · simp only [twoPaMinusTwo, dadd_r, dneg_r]; decide
    · simp only [twoPaMinusTwo, dadd_l, dadd_r, dsub_l, dsub_r, dsmul_l, dsmul_r, dneg_r]
      decide
