import OMAStatements.S_mo_286068
import Mathlib

namespace Sol

open OMA.S_mo_286068

theorem carries_eq (d f : Nat) (hd : 0 < d) (n : Nat) : carries d f n = n * f / d := by
  induction n with
  | zero => simp [carries]
  | succ j ih =>
    rw [carries, ih]
    have h1 := Nat.mod_add_div (j * f) d
    have h : (j + 1) * f = (j * f % d + f) + d * (j * f / d) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h, Nat.add_mul_div_left _ _ hd]
    omega

theorem restricted_eq (d e f m : Nat) (hd : 0 < d) : restricted d e f m = (e * f) * m := by
  unfold restricted
  rw [carries_eq d f hd, Nat.mul_div_cancel_left f hd]
  ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_286068.main := by
  constructor
  · intro d e f m hd
    refine ⟨Sol.restricted_eq d e f m hd, ?_⟩
    intro k
    rw [Sol.restricted_eq d e f m hd]
    unfold OMA.S_mo_286068.same
    exact ⟨0, k, by ring⟩
  · intro e f he hf Q cls cor hsame hcor m d hd
    have hpos : 0 < e * f * d := Nat.mul_pos (Nat.mul_pos he hf) hd
    have hs : OMA.S_mo_286068.same m d (e * f * m) (e * f * d) := by
      unfold OMA.S_mo_286068.same
      exact ⟨0, 0, by ring⟩
    have h1 : cls m d = cls (e * f * m) (e * f * d) := hsame _ _ _ _ hd hpos hs
    have h2 := hcor m (e * f * d) hpos
    rw [Sol.restricted_eq _ _ _ _ hpos] at h2
    rw [h1, h2]
