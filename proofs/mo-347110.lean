import OMAStatements.S_mo_347110

theorem OMA.solution : type_of% @OMA.S_mo_347110.main := by
  intro G A B T H M P U V R cup ap m rest zero add addR one cl tr a b t h act point back tw untw
    hext hrest htw hact hcup happ hzero hadd hcl hgen htradd htrcl
  have part1 : ∀ s z, tr (h s z) = tr z := by
    intro s z
    obtain ⟨ps, rfl⟩ := hgen z
    induction ps with
    | nil => simp only [List.foldr_nil, hzero]
    | cons p ps ih =>
      simp only [List.foldr_cons, hadd, hcl, htradd, htrcl, ih]
  refine ⟨part1, ?_⟩
  intro s x y
  have hm : act s m = m := by
    obtain ⟨fwd, hfb, hq⟩ := hact s
    refine hext _ _ ?_
    intro u l
    rw [hq, hrest, hrest, hfb, htw]
  have key := happ s m (cup x y)
  rw [hm] at key
  rw [hcup, ← key, part1]
