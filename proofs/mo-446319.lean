import OMAStatements.S_mo_446319

/-!
A six-element poset. Writing `x, a, b, y, t, s` for `0, …, 5`:
`x < a, b < y < s` and `a, b < t < s`, with `t` and `y` incomparable.
The reflective subset is `{t, s}`, so `x, a, b, t` reflect to `t` and `y, s` to `s`.
For `x ≤ y` the only candidates are `z ∈ {x, a, b}` (those reflecting to `t`), and each fails:
`x ≤ a` is inverted with `a ≰ x`, `x ≤ b` with `b ≰ a`, and `x ≤ a` with `a ≰ b`.
-/
namespace PosetReflectorProof

/-- The order relation, row `i` listing the elements above `i`. -/
def rel : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![false, true, false, true, true, true],
    ![false, false, true, true, true, true],
    ![false, false, false, true, false, true],
    ![false, false, false, false, true, true],
    ![false, false, false, false, false, true]]

theorem rel_refl : ∀ a, rel a a = true := by decide

theorem rel_trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by decide

theorem rel_antisymm : ∀ a b, rel a b = true → rel b a = true → a = b := by decide

/-- The partial order given by `rel` (not an instance: `Fin 6` keeps its usual order). -/
abbrev ord6 : PartialOrder (Fin 6) where
  le a b := rel a b = true
  lt a b := rel a b = true ∧ ¬ rel b a = true
  le_refl := rel_refl
  le_trans := rel_trans
  le_antisymm := rel_antisymm
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- The reflection onto `{4, 5}`. -/
def refl6 : Fin 6 → Fin 6 := ![4, 4, 4, 5, 4, 5]

theorem key :
    (∀ x : Fin 6, (refl6 x = 4 ∨ refl6 x = 5) ∧ rel x (refl6 x) = true ∧
      ∀ d : Fin 6, (d = 4 ∨ d = 5) → rel x d = true → rel (refl6 x) d = true) ∧
    ∃ x y : Fin 6, rel x y = true ∧ ¬ ∃ z : Fin 6, rel x z = true ∧ rel z y = true ∧
      refl6 x = refl6 z ∧ ∀ u v : Fin 6, rel u v = true → refl6 u = refl6 v →
        rel u z = true → rel v y = true → rel v z = true :=
  ⟨by decide, 0, 3, by decide, by decide⟩

theorem main_proof : ∃ (P : Type) (_ : PartialOrder P) (D : Set P) (L : P → P),
    (∀ x, L x ∈ D ∧ x ≤ L x ∧ ∀ d ∈ D, x ≤ d → L x ≤ d) ∧
    ∃ x y : P, x ≤ y ∧ ¬ ∃ z : P, x ≤ z ∧ z ≤ y ∧ L x = L z ∧
      ∀ u v : P, u ≤ v → L u = L v → u ≤ z → v ≤ y → v ≤ z :=
  ⟨Fin 6, ord6, {d | d = 4 ∨ d = 5}, refl6, key⟩

end PosetReflectorProof

theorem OMA.solution : type_of% @OMA.S_mo_446319.main := PosetReflectorProof.main_proof
