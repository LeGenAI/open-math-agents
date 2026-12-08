import OMAStatements.S_mo_446437

namespace MonsterQuinticProof

open OMA.S_mo_446437
open Polynomial

private theorem perm_isSolvable_of_card_le_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Nat.card α ≤ 3) : Group.IsSolvable (Equiv.Perm α) := by
  letI : IsMulCommutative (alternatingGroup α) :=
    alternatingGroup.isMulCommutative_of_card_le_three hα
  letI : Group.IsSolvable (alternatingGroup α) :=
    Group.isSolvable_of_comm (fun a b => mul_comm' a b)
  refine Group.isSolvable_of_ker_le_range (alternatingGroup α).subtype
    (Equiv.Perm.sign (α := α)) ?_
  intro σ hσ
  have hmem : σ ∈ alternatingGroup α := by
    simpa only [alternatingGroup_eq_sign_ker] using hσ
  exact (MonoidHom.mem_range (f := (alternatingGroup α).subtype)).2
    ⟨⟨σ, hmem⟩, rfl⟩

private theorem gal_isSolvable_of_natDegree_le_three (p : ℚ[X]) (hp : p.natDegree ≤ 3) :
    Group.IsSolvable p.Gal := by
  classical
  letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
    ⟨SplittingField.splits p⟩
  have hcard : Nat.card (p.rootSet p.SplittingField) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact le_trans (p.ncard_rootSet_le p.SplittingField) hp
  letI : Group.IsSolvable (Equiv.Perm (p.rootSet p.SplittingField)) :=
    perm_isSolvable_of_card_le_three hcard
  exact Group.isSolvable_of_isSolvable_injective
    (Gal.galActionHom_injective p p.SplittingField)

private noncomputable def quadratic (a b : ℚ) : ℚ[X] :=
  X ^ 2 + C a * X + C b

private noncomputable def cubic (a b c : ℚ) : ℚ[X] :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

private theorem gal_isSolvable_of_quadratic_mul_cubic {p : ℚ[X]} {a b c d e : ℚ}
    (h : p = quadratic a b * cubic c d e) : Group.IsSolvable p.Gal := by
  subst p
  apply gal_mul_isSolvable
  · apply gal_isSolvable_of_natDegree_le_three
    calc
      (quadratic a b).natDegree ≤ 2 := by
        simpa only [quadratic, C_1, one_mul] using
          (natDegree_quadratic_le (a := (1 : ℚ)) (b := a) (c := b))
      _ ≤ 3 := by decide
  · apply gal_isSolvable_of_natDegree_le_three
    simpa only [cubic, C_1, one_mul] using
      (natDegree_cubic_le (a := (1 : ℚ)) (b := c) (c := d) (d := e))

private theorem factor_one :
    ((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]) =
      quadratic 1881 9280874 * cubic (-1886) (-5733268) 28288005272 := by
  simp only [quadratic, cubic, C_neg, C_ofNat]
  ring

private theorem factor_two :
    (X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]) =
      quadratic (-82) 14641 * cubic 62 (-9407) (-1679616) := by
  simp only [quadratic, cubic, C_neg, C_ofNat]
  ring

private theorem factor_three :
    (X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]) =
      quadratic 15 900 * cubic (-25) (-500) 30000 := by
  simp only [quadratic, cubic, C_neg, C_ofNat]
  ring

theorem main_proof :
    Group.IsSolvable (((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]).Gal) ∧
    Group.IsSolvable ((X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]).Gal) ∧
    Group.IsSolvable ((X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]).Gal) := by
  exact ⟨gal_isSolvable_of_quadratic_mul_cubic factor_one,
    gal_isSolvable_of_quadratic_mul_cubic factor_two,
    gal_isSolvable_of_quadratic_mul_cubic factor_three⟩

end MonsterQuinticProof

theorem OMA.solution : type_of% @OMA.S_mo_446437.main := MonsterQuinticProof.main_proof
