import OMAStatements.S_mo_165140
import Mathlib

namespace Sol

open OMA.S_mo_165140

variable {V : Type}

theorem sign_xor (x y : Bool) : sign (xor x y) = sign x * sign y := by
  cases x <;> cases y <;> decide

/-- The local product along a loop is the sign of the xor of the two parities. -/
theorem localProduct_eq (D : Data V) (c : Loop V) :
    localProduct D c = sign (xor (parity (opposing D) c) (parity (leaves D) c)) := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    simp only [localProduct, parity, ih, sign_xor]
    ring

theorem handle_aux (x y : Bool) :
    1 - sign x - sign y - sign x * sign y = sign (xor true x && xor true y) * 2 := by
  cases x <;> cases y <;> decide

/-- Each handle contributes `2` times the sign of `q a ∧ q b`. -/
theorem handle (D : Data V) (a b : Loop V) :
    1 - localProduct D a - localProduct D b - localProduct D a * localProduct D b
      = sign (q D a && q D b) * 2 := by
  rw [localProduct_eq, localProduct_eq]
  exact handle_aux _ _

theorem stateSum_eq (D : Data V) (cycles : Basis V) :
    stateSum D cycles = sign (arf D cycles) * (2 : Int) ^ cycles.length := by
  induction cycles with
  | nil => simp [stateSum, arf, sign]
  | cons h t ih =>
    obtain ⟨a, b⟩ := h
    simp only [stateSum, arf, List.length_cons]
    rw [ih, handle, sign_xor, pow_succ]
    ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_165140.main := by
  intro V D cycles
  exact Sol.stateSum_eq D cycles
