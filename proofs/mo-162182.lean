import OMAStatements.S_mo_162182

namespace Sol

open OMA.S_mo_162182

theorem power_formula {V : Type} (z : V) (r : Nat) (f : Nat → V)
    (hf : ∀ i, r < i → f i = z) : ∀ n i,
    power z r f n i = if n ≤ i ∧ i ≤ r then f (i - n) else z := by
  intro n
  induction n with
  | zero =>
    intro i
    show f i = _
    by_cases h : i ≤ r
    · have hc : 0 ≤ i ∧ i ≤ r := ⟨Nat.zero_le i, h⟩
      rw [if_pos hc, Nat.sub_zero]
    · have hc : ¬(0 ≤ i ∧ i ≤ r) := fun hc => h hc.2
      rw [if_neg hc]
      exact hf i (by omega)
  | succ n ih =>
    intro i
    show (if 0 < i ∧ i ≤ r then power z r f n (i - 1) else z) = _
    by_cases h1 : 0 < i ∧ i ≤ r
    · rw [if_pos h1, ih (i - 1)]
      obtain ⟨h1a, h1b⟩ := h1
      by_cases h2 : n + 1 ≤ i
      · have h3 : n ≤ i - 1 ∧ i - 1 ≤ r := ⟨by omega, by omega⟩
        have h4 : n + 1 ≤ i ∧ i ≤ r := ⟨h2, h1b⟩
        rw [if_pos h3, if_pos h4, show i - 1 - n = i - (n + 1) by omega]
      · have h3 : ¬(n ≤ i - 1 ∧ i - 1 ≤ r) := by
          intro hc
          have hc1 := hc.1
          omega
        have h4 : ¬(n + 1 ≤ i ∧ i ≤ r) := fun hc => h2 hc.1
        rw [if_neg h3, if_neg h4]
    · have h4 : ¬(n + 1 ≤ i ∧ i ≤ r) := by
        intro hc
        have hc1 := hc.1
        exact h1 ⟨by omega, hc.2⟩
      rw [if_neg h1, if_neg h4]

def Lmap {V : Type} (z : V) (r : Nat) (f : slice z r 0) : slice z r r :=
  Subtype.mk (power z r f.val r) (by
    intro i hi
    rw [power_formula z r f.val (fun j hj => f.property j (Or.inr hj)) r i]
    have hn : ¬(r ≤ i ∧ i ≤ r) := by
      intro hc
      obtain ⟨hc1, hc2⟩ := hc
      rcases hi with hi | hi <;> omega
    rw [if_neg hn])

def Imap {V : Type} (z : V) (r : Nat) (g : slice z r r) : slice z r 0 :=
  Subtype.mk (fun i => if i = 0 then g.val r else z) (by
    intro i hi
    have hn : i ≠ 0 := by rcases hi with hi | hi <;> omega
    show (if i = 0 then g.val r else z) = z
    rw [if_neg hn])

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_162182.main := by
  intro V z r
  refine ⟨fun f hf => Sol.power_formula z r f hf, Sol.Lmap z r, Sol.Imap z r, ?_, ?_, ?_, ?_⟩
  · intro f
    rfl
  · intro g
    show (if (0 : Nat) = 0 then g.val r else z) = g.val r
    exact if_pos rfl
  · intro f
    apply Subtype.ext
    funext i
    show (if i = 0 then OMA.S_mo_162182.power z r f.val r r else z) = f.val i
    rw [Sol.power_formula z r f.val (fun j hj => f.property j (Or.inr hj)) r r]
    have hrr : r ≤ r ∧ r ≤ r := ⟨Nat.le_refl r, Nat.le_refl r⟩
    rw [if_pos hrr, Nat.sub_self]
    by_cases hi : i = 0
    · rw [if_pos hi, hi]
    · rw [if_neg hi]
      exact (f.property i (Or.inl hi)).symm
  · intro g
    apply Subtype.ext
    funext i
    show OMA.S_mo_162182.power z r (Sol.Imap z r g).val r i = g.val i
    have hI : ∀ j, r < j → (Sol.Imap z r g).val j = z :=
      fun j hj => (Sol.Imap z r g).property j (Or.inr hj)
    rw [Sol.power_formula z r (Sol.Imap z r g).val hI r i]
    by_cases hi : i = r
    · have hrr : r ≤ i ∧ i ≤ r := ⟨Nat.le_of_eq hi.symm, Nat.le_of_eq hi⟩
      rw [if_pos hrr, hi, Nat.sub_self]
      show (if (0 : Nat) = 0 then g.val r else z) = g.val r
      exact if_pos rfl
    · have hn : ¬(r ≤ i ∧ i ≤ r) := fun hc => hi (Nat.le_antisymm hc.2 hc.1)
      rw [if_neg hn]
      exact (g.property i (Or.inl hi)).symm
