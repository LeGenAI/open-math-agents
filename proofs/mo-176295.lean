import OMAStatements.S_mo_176295
import Mathlib

namespace Sol

theorem down_true {E : Type} (t : E → E) (a : E) :
    OMA.S_mo_176295.down t (true, a) = t a := rfl

theorem down_false {E : Type} (t : E → E) (a : E) :
    OMA.S_mo_176295.down t (false, a) = a := rfl

theorem flip_mk {E : Type} (t : E → E) (b : Bool) (a : E) :
    OMA.S_mo_176295.flip t (b, a) = (!b, t a) := rfl

theorem c1 {E K : Type} [Field K] (t : E → E) (h2 : ∀ a, t a ≠ a) :
    ∀ x : K, ∀ a : E, (-x, t a) ≠ (x, a) := by
  intro x a h
  exact h2 a (congrArg Prod.snd h)

theorem c2 {E : Type} (t : E → E) :
    ∀ a, ∃ p, OMA.S_mo_176295.down t p = a := by
  intro a
  exact ⟨(false, a), down_false t a⟩

theorem c3 {E : Type} (t : E → E) (h1 : ∀ a, t (t a) = a) :
    ∀ p q, OMA.S_mo_176295.down t p = OMA.S_mo_176295.down t q ↔
      p = q ∨ OMA.S_mo_176295.flip t p = q := by
  have inj : ∀ a b, t a = t b → a = b := fun a b h => by rw [← h1 a, h, h1 b]
  rintro ⟨b1, a⟩ ⟨b2, c⟩
  cases b1 <;> cases b2
  · rw [down_false, down_false, flip_mk]
    constructor
    · intro h
      exact Or.inl (by rw [h])
    · rintro (h | h)
      · exact congrArg Prod.snd h
      · simp at h
  · rw [down_false, down_true, flip_mk]
    constructor
    · intro h
      refine Or.inr ?_
      simp [h, h1]
    · rintro (h | h)
      · simp at h
      · have h' : t a = c := congrArg Prod.snd h
        rw [← h', h1]
  · rw [down_true, down_false, flip_mk]
    constructor
    · intro h
      refine Or.inr ?_
      simp [h]
    · rintro (h | h)
      · simp at h
      · exact congrArg Prod.snd h
  · rw [down_true, down_true, flip_mk]
    constructor
    · intro h
      exact Or.inl (by rw [inj a c h])
    · rintro (h | h)
      · have h' : a = c := congrArg Prod.snd h
        rw [h']
      · simp at h

theorem c4 {K : Type} [Field K] :
    ∃ x : K × K, x ≠ (0, 0) ∧ OMA.S_mo_176295.prodQuad 0 x x = (0, 0) := by
  refine ⟨(0, 1), ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrArg Prod.snd h)
  · simp [OMA.S_mo_176295.prodQuad]

theorem c5a {K : Type} [Field K] (s : K) :
    ∀ x y, OMA.S_mo_176295.sheets s (OMA.S_mo_176295.prodQuad (s * s) x y) =
      ((OMA.S_mo_176295.sheets s x).1 * (OMA.S_mo_176295.sheets s y).1,
        (OMA.S_mo_176295.sheets s x).2 * (OMA.S_mo_176295.sheets s y).2) := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩
  simp only [OMA.S_mo_176295.sheets, OMA.S_mo_176295.prodQuad, Prod.mk.injEq]
  constructor <;> ring

theorem c5b {K : Type} [Field K] (s : K) (h2 : (2 : K) ≠ 0) (hs : s ≠ 0) :
    ∀ y, ∃! x, OMA.S_mo_176295.sheets s x = y := by
  rintro ⟨y1, y2⟩
  have hs' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have h2' : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨((y1 + y2) * 2⁻¹, (y1 - y2) * 2⁻¹ * s⁻¹), ?_, ?_⟩
  · simp only [OMA.S_mo_176295.sheets, Prod.mk.injEq]
    constructor
    · linear_combination ((y1 - y2) * 2⁻¹) * hs' + y1 * h2'
    · linear_combination (-(y1 - y2) * 2⁻¹) * hs' + y2 * h2'
  · rintro ⟨x1, x2⟩ hx
    simp only [OMA.S_mo_176295.sheets, Prod.mk.injEq] at hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [Prod.mk.injEq]
    constructor
    · linear_combination 2⁻¹ * hx1 + 2⁻¹ * hx2 - x1 * h2'
    · linear_combination (2⁻¹ * s⁻¹) * hx1 - (2⁻¹ * s⁻¹) * hx2 - x2 * h2' - (2 * 2⁻¹ * x2) * hs'

theorem c5c {K : Type} [Field K] (s : K) (h2 : (2 : K) ≠ 0) (hs : s ≠ 0) :
    ∀ x, OMA.S_mo_176295.prodQuad (s * s) x x = (0, 0) → x = (0, 0) := by
  rintro ⟨x1, x2⟩ hx
  simp only [OMA.S_mo_176295.prodQuad, Prod.mk.injEq] at hx
  obtain ⟨ha, hb⟩ := hx
  have hp : x1 * x2 = 0 := by
    have h' : (2 : K) * (x1 * x2) = 0 := by linear_combination hb
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h h2
    · exact h
  rcases mul_eq_zero.mp hp with h | h
  · have h' : (s * s) * (x2 * x2) = 0 := by linear_combination ha - (x1 + 0) * h
    have hss : s * s ≠ 0 := mul_ne_zero hs hs
    have h3 : x2 * x2 = 0 := (mul_eq_zero.mp h').resolve_left hss
    have h4 : x2 = 0 := mul_self_eq_zero.mp h3
    rw [h, h4]
  · have h' : x1 * x1 = 0 := by linear_combination ha - (s * s * x2) * h
    have h4 : x1 = 0 := mul_self_eq_zero.mp h'
    rw [h, h4]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_176295.main := by
  intro E K _ t h1 h2
  refine ⟨Sol.c1 t h2, Sol.c2 t, Sol.c3 t h1, Sol.c4, ?_⟩
  intro s hs2 hs
  exact ⟨Sol.c5a s, Sol.c5b s hs2 hs, Sol.c5c s hs2 hs⟩
