import OMAStatements.S_mo_315588

namespace Sol

theorem coord (i : Fin 4) (q : Fin 4 → ℂ) :
    AnalyticAt ℂ (fun p : Fin 4 → ℂ => p i) q :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt q

theorem fA (q : Fin 4 → ℂ) :
    AnalyticAt ℂ (fun p : Fin 4 → ℂ => p 0 * p 2 - p 1 ^ 2) q :=
  ((coord 0 q).fun_mul (coord 2 q)).fun_sub ((coord 1 q).fun_pow 2)

theorem gA (q : Fin 4 → ℂ) :
    AnalyticAt ℂ (fun p : Fin 4 → ℂ => p 0 * p 3 ^ 2 - 2 * p 1 * p 2 * p 3 + p 2 ^ 3) q := by
  have h1 : AnalyticAt ℂ (fun p : Fin 4 → ℂ => p 0 * p 3 ^ 2) q :=
    (coord 0 q).fun_mul ((coord 3 q).fun_pow 2)
  have h2 : AnalyticAt ℂ (fun p : Fin 4 → ℂ => 2 * p 1 * p 2 * p 3) q :=
    ((analyticAt_const.fun_mul (coord 1 q)).fun_mul (coord 2 q)).fun_mul (coord 3 q)
  have h3 : AnalyticAt ℂ (fun p : Fin 4 → ℂ => p 2 ^ 3) q := (coord 2 q).fun_pow 3
  exact (h1.fun_sub h2).fun_add h3

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315588.main) := by
  intro h
  apply h
  refine ⟨Set.univ, Filter.univ_mem, fun p => p 0 * p 2 - p 1 ^ 2,
    fun p => p 0 * p 3 ^ 2 - 2 * p 1 * p 2 * p 3 + p 2 ^ 3,
    fun q _ => Sol.fA q, fun q _ => Sol.gA q, ?_⟩
  intro p _
  simp only [OMA.S_mo_315588.wallSurface, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    linear_combination (-(p 2)) * h3 + (p 3) * h2
  · rintro ⟨h1, hg⟩
    refine ⟨h1, ?_, ?_⟩
    · have h4 : (p 0 * p 3 - p 1 * p 2) ^ 2 = 0 := by
        linear_combination (p 0) * hg - (p 2) ^ 2 * h1
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    · have h5 : (p 1 * p 3 - p 2 ^ 2) ^ 2 = 0 := by
        linear_combination (p 2) * hg - (p 3) ^ 2 * h1
      exact (pow_eq_zero_iff two_ne_zero).mp h5
