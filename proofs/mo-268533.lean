import OMAStatements.S_mo_268533

namespace Sol
open OMA.S_mo_268533

theorem invol (i : Sheet) : p (p i) = i ∧ q (q i) = i := by
  cases i <;> exact ⟨rfl, rfl⟩

theorem braid_vals :
    braid Sheet.a = Sheet.c ∧ braid Sheet.c = Sheet.b ∧ braid Sheet.b = Sheet.a :=
  ⟨rfl, rfl, rfl⟩

theorem hurwitz : right (right (right (left (left (left colors))))) = colors := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> cases i <;> rfl

theorem conj_ne (x : Sheet) : p (q (p x)) ≠ p x := by
  cases x
  · intro h
    have h' : Sheet.c = Sheet.b := h
    exact Sheet.noConfusion h'
  · intro h
    have h' : Sheet.b = Sheet.a := h
    exact Sheet.noConfusion h'
  · intro h
    have h' : Sheet.a = Sheet.c := h
    exact Sheet.noConfusion h'

theorem not_intertwines :
    ¬ ∃ f : Sheet → Sheet, (∀ i j, f i = f j → i = j) ∧ intertwines f (left colors) := by
  intro hex
  obtain ⟨f, _, hf⟩ := hex
  have hf' : (∀ i, f (p i) = (left colors).1 (f i)) ∧
      (∀ i, f (q i) = (left colors).2.1 (f i)) ∧
      (∀ i, f (p i) = (left colors).2.2 (f i)) := hf
  have h : (left colors).1 (f Sheet.a) = (left colors).2.2 (f Sheet.a) :=
    (hf'.1 Sheet.a).symm.trans (hf'.2.2 Sheet.a)
  exact conj_ne (f Sheet.a) h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_268533.main :=
  ⟨Sol.invol, Sol.braid_vals, Sol.hurwitz, Sol.not_intertwines⟩
