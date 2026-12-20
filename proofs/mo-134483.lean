import OMAStatements.S_mo_134483

namespace Sol

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  intro V _ _ n v hn h
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)
