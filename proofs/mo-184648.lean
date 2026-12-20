import OMAStatements.S_mo_184648
import Mathlib

namespace Sol

theorem part1 (a b c d : Nat) : OMA.S_mo_184648.onCone a b c d ↔
    ∃ r i j k l, OMA.S_mo_184648.normal a b c d r i j k l ∧
      ∀ r' i' j' k' l', OMA.S_mo_184648.normal a b c d r' i' j' k' l' →
        r' = r ∧ i' = i ∧ j' = j ∧ k' = k ∧ l' = l := by
  constructor
  · rintro ⟨i, j, k, l, h1, h2, h3, h4⟩
    refine ⟨a % 5, a / 5, b / 5, c / 5, d / 5, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rintro r' i' j' k' l' ⟨hr, ha, hb, hc, hd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨r, i, j, k, l, ⟨hr, ha, hb, hc, hd⟩, -⟩
    refine ⟨(i : Int) + ((i : Int) + j + k + l) + r, (j : Int) + ((i : Int) + j + k + l) + r,
      (k : Int) + ((i : Int) + j + k + l) + r, (l : Int) + ((i : Int) + j + k + l) + r, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem pow5 {K : Type} [Lean.Grind.CommRing K] (x : K) : x ^ 5 = x * x * x * x * x := by
  grind

theorem eqs {K : Type} [Lean.Grind.CommRing K] (a b c d w : K)
    (h1 : a * b * c * d = w) (h2 : b * c * d = w) (h3 : a * c * d = w)
    (h4 : a * b * d = w) (h5 : a * b * c = w) :
    a * (b * c * d) = 1 * (b * c * d) ∧ b * (a * c * d) = 1 * (a * c * d) ∧
      c * (a * b * d) = 1 * (a * b * d) ∧ d * (a * b * c) = 1 * (a * b * c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem branch_ne {K : Type} [Lean.Grind.CommRing K] (φ a b c d t w : K)
    (hφ : φ ^ 5 ≠ (-5 : K) ^ 5) (E2 : t ^ 5 = a * b * c * d)
    (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 1)
    (h1 : a * b * c * d = w) (h6 : -(5 * t ^ 4) = φ * w) : False := by
  have hw1 : w = 1 := by grind
  have ht : t ^ 5 = 1 := by grind
  have hp : φ = -(5 * t ^ 4) := by grind
  apply hφ
  have key : (-(5 * t ^ 4)) ^ 5 = (-5 : K) ^ 5 * (t ^ 5) ^ 4 := by grind
  rw [hp, key, ht]
  grind

theorem back {K : Type} [Lean.Grind.CommRing K] (φ a b c d t : K) (ht : t = 0)
    (h : OMA.S_mo_184648.twoZero a b c d) :
    ∃ w : K, a * b * c * d = w ∧ b * c * d = w ∧ a * c * d = w ∧ a * b * d = w ∧
      a * b * c = w ∧ -(5 * t ^ 4) = φ * w := by
  refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind

theorem part2 {K : Type} [Lean.Grind.CommRing K]
    (hz : ∀ x y : K, x * y = 0 ↔ x = 0 ∨ y = 0)
    (hc : ∀ x y z : K, z ≠ 0 → x * z = y * z → x = y)
    (φ a b c d t : K) (hφ : φ ^ 5 ≠ (-5 : K) ^ 5) (E2 : t ^ 5 = a * b * c * d) :
    ((∃ w : K, a * b * c * d = w ∧ b * c * d = w ∧ a * c * d = w ∧ a * b * d = w ∧
        a * b * c = w ∧ -(5 * t ^ 4) = φ * w) ↔ t = 0 ∧ OMA.S_mo_184648.twoZero a b c d) := by
  have z2 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => (hz x y).mp h
  have z3 : ∀ x y z : K, x * y * z = 0 → x = 0 ∨ y = 0 ∨ z = 0 := by
    intro x y z h
    rcases z2 _ _ h with h' | h'
    · rcases z2 _ _ h' with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
    · exact Or.inr (Or.inr h')
  have p5 : ∀ x : K, x ^ 5 = 0 → x = 0 := by
    intro x hx
    rw [pow5 x] at hx
    rcases z2 _ _ hx with h | h
    · rcases z2 _ _ h with h | h
      · rcases z2 _ _ h with h | h
        · rcases z2 _ _ h with h | h
          · exact h
          · exact h
        · exact h
      · exact h
    · exact h
  constructor
  · rintro ⟨w, h1, h2, h3, h4, h5, h6⟩
    have hw : w = 0 := by
      by_contra hw
      obtain ⟨e1, e2, e3, e4⟩ := eqs a b c d w h1 h2 h3 h4 h5
      have ea : a = 1 := hc a 1 (b * c * d) (by rw [h2]; exact hw) e1
      have eb : b = 1 := hc b 1 (a * c * d) (by rw [h3]; exact hw) e2
      have ec : c = 1 := hc c 1 (a * b * d) (by rw [h4]; exact hw) e3
      have ed : d = 1 := hc d 1 (a * b * c) (by rw [h5]; exact hw) e4
      exact branch_ne φ a b c d t w hφ E2 ea eb ec ed h1 h6
    refine ⟨p5 t (by rw [E2, h1, hw]), ?_⟩
    have g2 := z3 _ _ _ (h2.trans hw)
    have g3 := z3 _ _ _ (h3.trans hw)
    have g4 := z3 _ _ _ (h4.trans hw)
    have g5 := z3 _ _ _ (h5.trans hw)
    unfold OMA.S_mo_184648.twoZero
    by_cases ha : a = 0
    · rcases g2 with h | h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr (Or.inl ⟨ha, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ha, h⟩))
    · rcases g3 with h | h | h
      · exact absurd h ha
      · rcases g4 with h' | h' | h'
        · exact absurd h' ha
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))
      · rcases g5 with h' | h' | h'
        · exact absurd h' ha
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h', h⟩))))
  · rintro ⟨ht, h⟩
    exact back φ a b c d t ht h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_184648.main := by
  refine ⟨Sol.part1, ?_⟩
  intro K _ hz hc φ a b c d t hφ _ E2
  exact Sol.part2 hz hc φ a b c d t hφ E2
