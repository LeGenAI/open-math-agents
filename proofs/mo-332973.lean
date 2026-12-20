import OMAStatements.S_mo_332973

namespace Sol

theorem points_eq : OMA.S_mo_332973.points = 8 := by decide

theorem foldr_lemma {V W : Type} (G : W → W) (addW : W → W → W) (o : W)
    (w : Int → W → W) (cup : V → V → W)
    (hcup : ∀ x y, G (cup x y) = w 49 (cup x y))
    (hGo : G o = o) (hGadd : ∀ x y, G (addW x y) = addW (G x) (G y))
    (hwo : ∀ r, w r o = o) (hwadd : ∀ r x y, w r (addW x y) = addW (w r x) (w r y))
    (l : List (V × V)) :
    G (l.foldr (fun p t => addW (cup p.1 p.2) t) o)
      = w 49 (l.foldr (fun p t => addW (cup p.1 p.2) t) o) := by
  induction l with
  | nil => simp only [List.foldr_nil]; rw [hGo, hwo]
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [hGadd, hwadd, hcup, ih]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_332973.main := by
  refine ⟨by decide, Sol.points_eq, ?_⟩
  intro V W F G addV addW z o v w cup rankH rankW hF hv0 hz hcupv hG hGo hGadd hwo hwadd
    hgen hH hW
  rw [Sol.points_eq] at hF
  have hF2 : ∀ x, F (F x) = v (-7) x := by
    intro x
    have h := hF x
    have h8 : (8 : Int) - ((8 : Nat) : Int) = 0 := by decide
    rw [h8, hv0, hz] at h
    exact h
  have hcup : ∀ x y, G (cup x y) = w 49 (cup x y) := by
    intro x y
    rw [hG, hF2, hF2, hcupv, show ((-7 : Int) * (-7)) = 49 by decide]
  refine ⟨?_, by omega⟩
  intro x
  obtain ⟨l, rfl⟩ := hgen x
  exact Sol.foldr_lemma G addW o w cup hcup hGo hGadd hwo hwadd l
