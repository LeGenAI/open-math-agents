import OMAStatements.S_mo_268347

namespace Sol

theorem scalar_eq_one_iff (x : ZMod 5) :
    Matrix.scalar (Fin 4) x = 1 ↔ x = 1 := by
  rw [← map_one (Matrix.scalar (Fin 4) : ZMod 5 →+* Matrix (Fin 4) (Fin 4) (ZMod 5))]
  exact Matrix.scalar_inj

end Sol

open OMA.S_mo_268347 in
theorem OMA.solution : type_of% @OMA.S_mo_268347.main := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hchi : Continuous chi := cyclotomicCharacter.continuous 5 ℚ (AlgebraicClosure ℚ)
  refine ⟨hchi, fun n => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, isConnected_singleton⟩
  · simp only [rho, map_one, Units.val_one, one_pow]
  · intro g h
    simp only [rho, map_mul, Units.val_mul, mul_pow]
  · have hv : Continuous fun g : G => (chi g).val ^ n :=
      (Units.continuous_val.comp hchi).pow n
    have hrho : rho n = fun g => Matrix.diagonal (fun _ : Fin 4 => (chi g).val ^ n) := by
      funext g
      simp only [rho, Matrix.scalar_apply]
    rw [hrho]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => hv)
  · have hnorm : normalized n = fun _ => 1 := by
      funext g
      rw [normalized, rho, ← map_mul (Matrix.scalar (Fin 4)), ← mul_pow, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_pow, map_one]
    rw [hnorm, Set.range_const]
  · intro g
    rw [rhoMod, pow_one]
    exact Sol.scalar_eq_one_iff _
  · intro g
    simp only [rhoMod, map_pow, ZMod.pow_card, pow_one]
