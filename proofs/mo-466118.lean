import OMAStatements.S_mo_466118
import Mathlib

open OMA.S_mo_466118

namespace Sol

theorem vassExt_succ {K : Type} [Field K] (C : CubicalSet) (v : C.Cell 0 → K) (n : ℕ)
    (c : C.Cell (n + 1)) :
    vassExt C v (n + 1) c =
      vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ true c) -
      vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ false c) := by
  first
  | rfl
  | simp only [vassExt]

/-- Every crossing difference of the skein extension equals the next level. -/
theorem key {K : Type} [Field K] (C : CubicalSet) (v : C.Cell 0 → K) :
    ∀ (n : ℕ) (c : C.Cell (n + 1)) (i : Fin (n + 1)),
      vassExt C v n (C.face n i true c) - vassExt C v n (C.face n i false c) =
        vassExt C v (n + 1) c := by
  intro n
  induction n with
  | zero =>
    intro c i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (show i.val = 0 by have := i.isLt; omega)
    subst hi
    exact (vassExt_succ C v 0 c).symm
  | succ n ih =>
    intro c i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hi0
      subst hi
      exact (vassExt_succ C v (n + 1) c).symm
    · have hlt := i.isLt
      obtain ⟨j, hj⟩ : ∃ j : ℕ, i.val = j + 1 := ⟨i.val - 1, by omega⟩
      have hj1 : j + 1 < n + 1 + 1 := by omega
      have hj' : j < n + 1 := by omega
      have hi : i = ⟨j + 1, hj1⟩ := Fin.ext hj
      subst hi
      have hcomm : ∀ ε δ : Bool,
          C.face n ⟨0, Nat.zero_lt_succ n⟩ δ (C.face (n + 1) ⟨j + 1, hj1⟩ ε c) =
          C.face n ⟨j, hj'⟩ ε (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ δ c) := by
        intro ε δ
        first
        | exact C.face_comm n 0 (j + 1) (Nat.zero_lt_succ n) hj1 (Nat.succ_pos j) δ ε c
        | (rw [C.face_comm n 0 (j + 1) (Nat.zero_lt_succ n) hj1 (Nat.succ_pos j) δ ε c]; rfl)
      have e1 : vassExt C v (n + 1) (C.face (n + 1) ⟨j + 1, hj1⟩ true c) =
          vassExt C v n (C.face n ⟨j, hj'⟩ true
            (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ true c)) -
          vassExt C v n (C.face n ⟨j, hj'⟩ true
            (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ false c)) := by
        rw [vassExt_succ, hcomm, hcomm]
      have e2 : vassExt C v (n + 1) (C.face (n + 1) ⟨j + 1, hj1⟩ false c) =
          vassExt C v n (C.face n ⟨j, hj'⟩ false
            (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ true c)) -
          vassExt C v n (C.face n ⟨j, hj'⟩ false
            (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ false c)) := by
        rw [vassExt_succ, hcomm, hcomm]
      have e3 := vassExt_succ C v (n + 1) c
      have ihP := ih (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ true c) ⟨j, hj'⟩
      have ihQ := ih (C.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ false c) ⟨j, hj'⟩
      linear_combination e1 - e2 - e3 + ihP - ihQ

theorem resolving_eq {K : Type} [Field K] [CharZero K] (C : CubicalSet) (v : C.Cell 0 → K)
    (n : ℕ) : resolvingDual C (vassExt C v n) = vassExt C v (n + 1) := by
  funext c
  have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hsum : (∑ i : Fin (n + 1),
      (vassExt C v n (C.face n i true c) - vassExt C v n (C.face n i false c))) =
      ((n + 1 : ℕ) : K) * vassExt C v (n + 1) c := by
    rw [Finset.sum_congr rfl (fun i _ => key C v n c i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  unfold resolvingDual
  rw [hsum]
  exact mul_div_cancel_left₀ _ hne

theorem iter_eq {K : Type} [Field K] [CharZero K] (C : CubicalSet) (v : C.Cell 0 → K) :
    ∀ n, iterateDual C v n = vassExt C v n := by
  intro n
  induction n with
  | zero =>
    first
    | rfl
    | (funext c; rfl)
  | succ n ih =>
    show resolvingDual C (iterateDual C v n) = vassExt C v (n + 1)
    rw [ih]
    exact resolving_eq C v n

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_466118.main := by
  intro K _ _ C v n
  have h1 := Sol.iter_eq C v n
  have h2 := Sol.iter_eq C v (n + 1)
  refine ⟨h1, ⟨fun h c => ?_, fun h c => ?_⟩, ⟨fun h c i => ?_, fun h c => ?_⟩⟩
  · rw [h2]
    exact h c
  · rw [← h2]
    exact h c
  · rw [h1, ← sub_eq_zero, Sol.key C v n c i]
    exact h c
  · have := h c ⟨0, Nat.zero_lt_succ n⟩
    rw [h1, ← sub_eq_zero, Sol.key C v n c] at this
    exact this
