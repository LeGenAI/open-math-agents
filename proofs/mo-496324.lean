import OMAStatements.S_mo_496324

theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  intro T A B U V Y X p q hq hz hadd hsub hL hD hbr hpar hsmall
  have hH : ∀ x, q (Y.H x) = X.H (q x) := by
    intro x
    refine (X.project (q x) (q (Y.H x)) ?_ ⟨q (Y.G x), ?_⟩).symm
    · rw [← hL, Y.harm, hz]
    · rw [← hL, Y.split, hsub]
  have hG : ∀ w, q (Y.G w) = X.G (q w) := by
    intro w
    apply X.uniqueG
    · rw [← hL, Y.split, hsub, hH, X.split]
    · rw [← hH, Y.normG, hz]
    · exact X.normG _
  have hsol : ∀ t, X.sol t = p (Y.sol t) := by
    intro t
    apply X.unique t
    · exact hsmall _ (Y.inBall t)
    · have e := congrArg p (Y.fix t)
      rw [hadd, hpar, hD, hG, hbr] at e
      exact e
  have hquad : ∀ s t, OMA.S_mo_496324.quad X s t = q (OMA.S_mo_496324.quad Y s t) := by
    intro s t
    unfold OMA.S_mo_496324.quad
    rw [hH, hbr, hpar, hpar]
  have hkur : ∀ t, OMA.S_mo_496324.kur X t = q (OMA.S_mo_496324.kur Y t) := by
    intro t
    unfold OMA.S_mo_496324.kur
    rw [hH, hbr, hsol]
  refine ⟨hquad, hkur, fun t => ?_, fun t => ?_⟩
  · rw [hkur, ← hz]
    exact ⟨fun h => hq _ _ h, fun h => by rw [h]⟩
  · rw [hquad, ← hz]
    exact ⟨fun h => hq _ _ h, fun h => by rw [h]⟩
