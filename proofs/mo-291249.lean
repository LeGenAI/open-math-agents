import OMAStatements.S_mo_291249
import Mathlib.Tactic

namespace Sol

theorem part3 : ¬ ∃ n k e f : Int, 0 < n ∧ 0 ≤ e ∧ 0 ≤ f ∧
      n*(OMA.S_mo_291249.deg 0 1).1 = k*e ∧ n*(OMA.S_mo_291249.deg 0 1).2 = k*f := by
  rintro ⟨n, k, e, f, hn, he, hf, h1, h2⟩
  have h1' : n * (0 - 1) = k * e := h1
  have h2' : n * 1 = k * f := h2
  rcases le_or_gt k 0 with hk | hk
  · nlinarith
  · nlinarith

theorem part4 (a b : Int) : ∃ u v : Int, (u+v,v) = (a,b) ∧
      ∀ i j : Int, (i+j,j) = (a,b) → (i,j) = (u,v) := by
  refine ⟨a - b, b, ?_, ?_⟩
  · rw [sub_add_cancel]
  · intro i j h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by omega, h2⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_291249.main := by
  refine ⟨?_, ?_, Sol.part3, Sol.part4⟩
  · intro K _ s t q z l m
    refine ⟨?_, ?_, ?_⟩
    · rw [Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨by grind, by grind, rfl⟩
    · intro h
      grind
    · intro h
      have hl : l = 1 := by grind
      subst hl
      rw [Prod.mk.injEq]
      exact ⟨rfl, by grind⟩
  · intro K _ s t x y hst
    constructor
    · intro h
      rcases hst with hs | ht
      · refine ⟨x / s, ⟨?_, ?_⟩, ?_⟩
        · grind
        · grind
        · rintro r ⟨hr1, -⟩
          grind
      · refine ⟨y / t, ⟨?_, ?_⟩, ?_⟩
        · grind
        · grind
        · rintro r ⟨-, hr2⟩
          grind
    · rintro ⟨q, ⟨hx, hy⟩, -⟩
      rw [← hx, ← hy]
      grind
