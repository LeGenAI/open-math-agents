import OMAStatements.S_mo_102658
import Mathlib

namespace Sol

theorem forest_bound {D : Nat} (hD : 0 < D) :
    ∀ {m a k : Nat}, OMA.S_mo_102658.Forest D m a k → k ≤ a * D ^ m := by
  intro m a k h
  induction h with
  | empty m => simp
  | leaf m δ hδ =>
    calc 1 ≤ D ^ m := Nat.one_le_pow _ _ hD
      _ ≤ δ * D ^ m := Nat.le_mul_of_pos_left _ hδ
  | @split m a b h₁ k₁ _ _ ih1 ih2 =>
    rw [Nat.add_mul]
    exact Nat.add_le_add ih1 ih2
  | @cut m a b k₁ hb _ ih =>
    calc k₁ ≤ b * D ^ m := ih
      _ ≤ (a * D) * D ^ m := Nat.mul_le_mul hb (le_refl _)
      _ = a * D ^ (m + 1) := by rw [pow_succ]; ring

theorem total_le (f : Nat → Nat) (B : Nat) :
    ∀ n, (∀ i, i < n → f i ≤ B) → OMA.S_mo_102658.total f n ≤ n * B := by
  intro n
  induction n with
  | zero => intro _; simp [OMA.S_mo_102658.total]
  | succ n ih =>
    intro hf
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf n (Nat.lt_succ_self n)
    simp only [OMA.S_mo_102658.total]
    calc OMA.S_mo_102658.total f n + f n ≤ n * B + B := Nat.add_le_add h1 h2
      _ = (n + 1) * B := by ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  intro N q R n c f hn hc hf
  have hD : 0 < R + 1 := Nat.succ_pos R
  have hb : ∀ i, i < n → f i ≤ (R + 1) ^ (q * (N - q)) := by
    intro i hi
    have h := Sol.forest_bound hD (hf i hi)
    simpa using h
  calc c ≤ OMA.S_mo_102658.total f n := hc
    _ ≤ n * (R + 1) ^ (q * (N - q)) := Sol.total_le f _ n hb
    _ ≤ 2 ^ N * (R + 1) ^ (q * (N - q)) := Nat.mul_le_mul hn (le_refl _)
