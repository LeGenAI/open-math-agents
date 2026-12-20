import OMAStatements.S_mo_199154
import Mathlib

namespace Sol

theorem first_eq {K X : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ}
    (g : Equiv.Perm X) (W : Matrix (Fin n) (Fin n) K) :
    OMA.S_mo_199154.first g W =
      ((Finset.univ.filter fun x => g x = x).card : K) * W.trace := by
  unfold OMA.S_mo_199154.first
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem second_eq {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (n : ℕ) :
    OMA.S_mo_199154.second g n K =
      ((Finset.univ.filter fun x => g x = x).card : K) * n := by
  have h1 : ∀ u : X × Fin n, (if u = (g u.1, u.2) then (1 : K) else 0)
      = if g u.1 = u.1 then 1 else 0 := by
    intro u
    by_cases hx : g u.1 = u.1
    · rw [if_pos hx, if_pos (show u = (g u.1, u.2) from Prod.ext hx.symm rfl)]
    · rw [if_neg hx, if_neg (fun h => hx (congrArg Prod.fst h).symm)]
  calc OMA.S_mo_199154.second g n K
      = ∑ u : X × Fin n, (if g u.1 = u.1 then (1 : K) else 0) := by
        unfold OMA.S_mo_199154.second
        rw [Matrix.trace]
        exact Finset.sum_congr rfl fun u _ => h1 u
    _ = ∑ x : X, ∑ _y : Fin n, (if g x = x then (1 : K) else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ x : X, (n : K) * (if g x = x then (1 : K) else 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : K) * ((Finset.univ.filter fun x => g x = x).card : K) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ = _ := mul_comm _ _

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_199154.main := by
  refine ⟨fun K X _ _ _ _ g n W => ?_, fun K _ _ => ?_⟩
  · have hc : ((Finset.univ.filter fun x => g x = x).card : K) = 0 ↔ ∀ x, g x ≠ x := by
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp
    refine ⟨?_, ?_⟩
    · rw [Sol.first_eq, Sol.second_eq, mul_eq_mul_left_iff, hc, or_comm]
    · rw [Sol.first_eq, Sol.second_eq, Matrix.trace_one, Fintype.card_fin]
  · have h1 : OMA.S_mo_199154.first (Equiv.refl Unit)
        ((-1 : (Matrix (Fin 1) (Fin 1) K)ˣ) : Matrix (Fin 1) (Fin 1) K) = -1 := by
      rw [Sol.first_eq, Units.val_neg, Units.val_one, Matrix.trace_neg, Matrix.trace_one]
      simp
    have h2 : OMA.S_mo_199154.second (Equiv.refl Unit) 1 K = 1 := by
      rw [Sol.second_eq]
      simp
    refine ⟨-1, h1, h2, ?_⟩
    rw [h1, h2]
    norm_num
