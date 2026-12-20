import OMAStatements.S_mo_262979

theorem OMA.solution : type_of% @OMA.S_mo_262979.main := by
  intro G L P Q G' L' P' _ _ _ _ _ _ _ r d e r' d' D D₀ D₁ h1 h2 h3 hinj hc0 hc1
  refine ⟨fun a l hl => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (h2 (d l)).mpr ⟨l, rfl⟩
  · rw [hc1, hl]
    exact (h3 _).mpr ⟨a, rfl⟩
  · intro m hm
    refine ⟨l - m, ?_, ?_⟩
    · rw [map_sub, hl, hm, sub_self]
    · rw [map_sub]
  · constructor
    · rintro ⟨b, hb0, hb⟩
      obtain ⟨s, hs⟩ := (h1 (l - b)).mp (by rw [map_sub, hb, sub_self])
      refine ⟨s, hinj ?_⟩
      rw [← hc0, hs, map_sub, hl, hb0, sub_zero]
    · rintro ⟨s, hs⟩
      refine ⟨l - r s, ?_, ?_⟩
      · rw [map_sub, hc0, hs, hl, sub_self]
      · rw [map_sub, (h1 (r s)).mpr ⟨s, rfl⟩, sub_zero]
  · intro p hp hDp
    obtain ⟨l, hl⟩ := (h2 p).mp hp
    have h4 : d' (D₀ l) = 0 := by rw [← hc1, hl, hDp]
    obtain ⟨a, ha⟩ := (h3 _).mp h4
    exact ⟨a, l, ha.symm, hl⟩
