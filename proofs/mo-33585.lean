import OMAStatements.S_mo_33585
import Mathlib

namespace Sol

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  refine ⟨{ piece := fun a b n => A.piece a b (n : ZMod 2),
            unit_mem := ?_, mul_mem := ?_, d_mem := ?_, leib := ?_ }, fun _ _ _ => rfl⟩
  · intro a
    have h := A.unit_mem a
    simpa only [Int.cast_zero] using h
  · intro a b c i j y x hy hx
    have h := A.mul_mem hy hx
    simpa only [Int.cast_add] using h
  · intro a b i x hx
    have h := A.d_mem hx
    simpa only [Int.cast_add, Int.cast_one] using h
  · intro a b c i y x hy
    exact A.leib x hy
