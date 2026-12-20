import OMAStatements.S_mo_363469

open OMA.S_mo_363469 in
theorem OMA.solution : type_of% @OMA.S_mo_363469.main := by
  refine ⟨2, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold cone
    apply isConnected_range
    exact continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  · intro t p q h1 h2
    unfold lineDim
    split_ifs <;> first | omega | simp
  · rintro ⟨h1, -⟩
    have hv : homogeneous 2 2 (0 + 1) (fun i j => if i = 1 ∧ j = 0 then (1 : ℂ) else 0) := by
      intro i j hij
      try dsimp only at hij
      split_ifs at hij with h
      · omega
      · exact absurd rfl hij
    obtain ⟨u, -, hcup⟩ := h1 0 (by norm_num) _ hv
    have e1 := congrFun (congrFun hcup 1) 0
    have e2 := congrFun (congrFun hcup 0) 1
    norm_num [eulerCup] at e1 e2
    rw [e2] at e1
    norm_num at e1
