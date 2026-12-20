import OMAStatements.S_mo_345222

theorem OMA.solution : type_of% @OMA.S_mo_345222.main := by
  intro A B C D E R zB zC add neg j j' p c c' q unitD unitE subD subE
    H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
  refine ⟨fun a e => ⟨fun h => ?_, fun h => ?_⟩, fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hpa : p a = c' e := H9 _ _ h
    have hja : j a = zC := by rw [← H1 a, hpa, H4 e]
    obtain ⟨d0, hd0⟩ := H2 a hja
    have hq : c' (q d0) = c' e := by rw [H10 d0, hd0, hpa]
    have hz : c' (subE (q d0) e) = zB := by rw [H15, hq, H8]
    obtain ⟨r, hr⟩ := H11 _ hz
    refine ⟨subD d0 (unitD r), ?_, ?_⟩
    · rw [H13, hd0]
    · rw [H14, H12, ← hr, H16]
  · obtain ⟨d, hd, hqd⟩ := h
    rw [← hd, ← hqd, H10, H8]
  · obtain ⟨a, ha⟩ := h
    obtain ⟨e, he⟩ := H3 _ (H6 a b ha)
    exact ⟨a, e, by rw [he, H7]⟩
  · obtain ⟨a, e, rfl⟩ := h
    exact ⟨a, H5 a e⟩
