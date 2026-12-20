import OMAStatements.S_mo_204298

theorem OMA.solution : type_of% @OMA.S_mo_204298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G m i U V h1 h2 hUV hVU x y
    constructor
    · show V (m (U (m (m (V (m (U x) y)) (i (V y))) (V y))) (i y)) = x
      rw [h2, hUV, h1, hVU]
    · show m (V (m (U (V (m (U (m x (V y))) (i y)))) y)) (i (V y)) = x
      rw [hUV, h2, hVU, h1]
  · intro A add neg U V h1 hV hVU x y
    show add (V (add (U x) y)) (neg (V y)) = x
    rw [hV, hVU, h1]
  · decide
  · intro h
    exact absurd (h 1) (by set_option maxRecDepth 100000 in decide)
