import OMAStatements.S_mo_104023
import Mathlib

namespace Sol

open OMA.S_mo_104023

theorem c4_val : c4 1 1 = -23 := by
  norm_num [c4]

theorem discr_val : discr 1 1 1 0 = -26 := by
  norm_num [discr]

theorem coprime_part (d : Int) (h1 : d ∣ c4 1 1) (h2 : d ∣ discr 1 1 1 0) : d ∣ 1 := by
  have h3 : d ∣ 9 * c4 1 1 - 8 * discr 1 1 1 0 :=
    dvd_sub (dvd_mul_of_dvd_right h1 9) (dvd_mul_of_dvd_right h2 8)
  have h4 : (9 * c4 1 1 - 8 * discr 1 1 1 0 : Int) = 1 := by
    rw [c4_val, discr_val]
    norm_num
  rwa [h4] at h3

theorem tangent_part (x : Int) : equation x 0 = -(x * x * x) := by
  unfold equation
  ring

theorem point_part : equation 0 (-1) = 0 := by
  norm_num [equation]

theorem sign_part (i : Bool) : sign (!i) = -sign i := by
  cases i <;> decide

theorem fix_part : inertiaDiff testPoint = testPoint := by
  funext i
  cases i <;> decide

theorem iterate_part (m : Nat) : iterateDiff m = testPoint := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show inertiaDiff (iterateDiff m) = testPoint
    rw [ih, fix_part]

theorem last_part : inertiaDiff (inertiaDiff testPoint) true ≠ 0 := by
  rw [fix_part, fix_part]
  decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_104023.main := by
  refine ⟨Sol.c4_val, Sol.discr_val, Sol.coprime_part, Sol.tangent_part, Sol.point_part,
    ?_, ?_, Sol.sign_part, Sol.iterate_part, Sol.last_part⟩
  · omega
  · omega
