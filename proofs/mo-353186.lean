import OMAStatements.S_mo_353186

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_353186.main := by
  rintro ⟨W, _, _, ev, coev, C, hC, htri⟩
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (coev 1)
  have hall : ∀ x : ℕ →₀ ℚ,
      x ∈ Submodule.span ℚ ((S.image Prod.fst : Finset (ℕ →₀ ℚ)) : Set (ℕ →₀ ℚ)) := by
    intro x
    have hx : C (coev 1) x = x := by rw [htri, LinearMap.id_apply]
    rw [← hx, hS, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rw [hC]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
  have htop : Submodule.span ℚ ((S.image Prod.fst : Finset (ℕ →₀ ℚ)) : Set (ℕ →₀ ℚ)) = ⊤ :=
    eq_top_iff.2 (fun x _ => hall x)
  exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
    (Module.Finite.of_fg_top ⟨S.image Prod.fst, htop⟩)
