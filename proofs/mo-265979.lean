import OMAStatements.S_mo_265979

namespace Sol

open OMA.S_mo_265979

universe u v

theorem walk_eq (V : Type u) (R : Type v) [Fintype V] [DecidableEq V] [Semiring R]
    (A : Matrix V V R) :
    ∀ (n : ℕ) (i j : V), (A ^ n) i j = ∑ p : Prefixes V n, walkWeight A n i j p := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    show (if i = j then (1 : R) else 0) = ∑ _p : PUnit.{u+1}, (if i = j then (1 : R) else 0)
    first
      | (rw [Fintype.sum_unique]; done)
      | simp
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    show ∑ k, (A ^ n) i k * A k j =
      ∑ q : Prefixes V n × V, walkWeight A n i q.2 q.1 * A q.2 j
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    calc (A ^ n) i k * A k j = (∑ p : Prefixes V n, walkWeight A n i k p) * A k j := by
          rw [ih i k]
      _ = ∑ p : Prefixes V n, walkWeight A n i k p * A k j := by
          rw [Finset.sum_mul]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n i j
  exact Sol.walk_eq V R A n i j
