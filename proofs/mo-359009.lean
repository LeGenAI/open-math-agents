import OMAStatements.S_mo_359009

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h1 h2
  have hA : fiber = 0 ↔ Function.Surjective p.dualMap := by
    constructor
    · intro hf φ
      have hz : (Module.Dual.eval ℝ H fiber) φ = 0 := by
        rw [Module.Dual.eval_apply, hf, map_zero]
      exact (h1 φ).1 hz
    · intro hs
      refine (Module.forall_dual_apply_eq_zero_iff ℝ fiber).1 (fun φ => ?_)
      have hz := (h1 φ).2 (hs φ)
      rwa [Module.Dual.eval_apply] at hz
  have hB : fiber = 0 ↔ psi 1 ≠ 0 := by
    constructor
    · intro hf hpsi
      obtain ⟨φ, hφ⟩ := (h2 1).1 hpsi
      rw [Module.Dual.eval_apply, hf, map_zero] at hφ
      exact zero_ne_one hφ
    · intro hpsi
      by_contra hf
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hf
      apply hpsi
      exact (h2 1).2 ⟨φ, by rw [Module.Dual.eval_apply, hφ]⟩
  exact ⟨hA, hA.symm.trans hB, hA.trans LinearMap.dualMap_surjective_iff⟩
