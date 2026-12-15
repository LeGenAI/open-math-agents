import OMAStatements.S_mo_129947

namespace PrincipalCongruenceProof

open OMA.S_mo_129947

lemma reduction_eq_iff (N : ℕ) (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) B ↔
    ∀ i j : Fin 2, (N : ℤ) ∣ (A i j - B i j) := by
  rw [Matrix.SpecialLinearGroup.ext_iff]
  change (∀ i j : Fin 2, (A i j : ZMod N) = (B i j : ZMod N)) ↔ _
  constructor
  · intro h i j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).mp (h i j).symm
  · intro h i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).mpr (h i j)).symm

theorem main_proof :
    ∀ N : ℕ,
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)).ker :
          Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) = Gamma N ∧
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)).ker.Normal := by
  intro N
  let f : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  refine ⟨?_, MonoidHom.normal_ker f⟩
  apply Set.ext
  intro A
  change A ∈ f.ker ↔ A ∈ Gamma N
  rw [MonoidHom.mem_ker, ← map_one f]
  exact reduction_eq_iff N A 1

end PrincipalCongruenceProof

theorem OMA.solution : type_of% @OMA.S_mo_129947.main := PrincipalCongruenceProof.main_proof
