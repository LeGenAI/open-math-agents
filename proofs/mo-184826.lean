import OMAStatements.S_mo_184826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p q
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [OMA.S_mo_184826.rel, OMA.S_mo_184826.invariants, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      rw [mul_sub, sub_eq_zero] at h
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      rw [mul_sub, sub_eq_zero]
      exact h
  · intro R _ x z
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      simp only [OMA.S_mo_184826.invariants, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  · intro k _ _
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_184826.mul2]
    · simp [OMA.S_mo_184826.mul2]
    · rintro ⟨⟨a, b, c⟩, y, hf, hs, h1, h2⟩
      simp only [OMA.S_mo_184826.first, OMA.S_mo_184826.second, OMA.S_mo_184826.mul3,
        Prod.mk.injEq] at hf hs h1 h2
      obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨_, rfl⟩ := hs
      have e1 := h1.2
      have e2 := h2.2
      simp only [zero_mul, one_mul, zero_add] at e1 e2
      exact zero_ne_one (e1.symm.trans e2)
