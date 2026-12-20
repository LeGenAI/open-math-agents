import OMAStatements.S_mo_199110
import Mathlib.Data.Set.Finite.Basic

namespace Sol

/-- `mulN x n` is the `n`-fold sum `x + ... + x` in a `Lean.Grind` field. -/
def mulN {K : Type} [Lean.Grind.Field K] (x : K) : Nat → K
  | 0 => 0
  | n + 1 => mulN x n + x

theorem rep_eq {K E : Type} [Lean.Grind.Field K] (add : E → E → E) (e : E) (f : K → E)
    (hf0 : f 0 = e) (hadd : ∀ x y, f (x + y) = add (f x) (f y)) (x : K) :
    ∀ n, OMA.S_mo_199110.rep add e (f x) n = f (mulN x n) := by
  intro n
  induction n with
  | zero => exact hf0.symm
  | succ n ih =>
    show add (OMA.S_mo_199110.rep add e (f x) n) (f x) = f (mulN x n + x)
    rw [ih, hadd]

theorem rep_e {E : Type} (add : E → E → E) (e : E) (hid : ∀ a, add e a = a) :
    ∀ n, OMA.S_mo_199110.rep add e e n = e := by
  intro n
  induction n with
  | zero => exact rfl
  | succ n ih =>
    show add (OMA.S_mo_199110.rep add e e n) e = e
    rw [ih, hid]

theorem mulN_add {K : Type} [Lean.Grind.Field K] (x : K) (a : Nat) :
    ∀ d, mulN x (a + d) = mulN x a + mulN x d := by
  intro d
  induction d with
  | zero => exact (Lean.Grind.Semiring.add_zero (mulN x a)).symm
  | succ d ih =>
    show mulN x (a + d) + x = mulN x a + (mulN x d + x)
    rw [ih, Lean.Grind.Semiring.add_assoc]

theorem mulN_mul {K : Type} [Lean.Grind.Field K] (x : K) (a : Nat) :
    ∀ b, mulN x (a * b) = mulN (mulN x a) b := by
  intro b
  induction b with
  | zero => exact rfl
  | succ b ih =>
    show mulN x (a * b + a) = mulN (mulN x a) b + mulN x a
    rw [mulN_add, ih]

theorem mulN_eq_mul {K : Type} [Lean.Grind.Field K] (x : K) :
    ∀ n, mulN x n = mulN 1 n * x := by
  intro n
  induction n with
  | zero => exact (Lean.Grind.Semiring.zero_mul x).symm
  | succ n ih =>
    show mulN x n + x = (mulN 1 n + 1) * x
    rw [ih, Lean.Grind.Semiring.right_distrib, Lean.Grind.Semiring.one_mul]

theorem cancel {K : Type} [Lean.Grind.Field K] (a b : K) (h : a + b = a) : b = 0 := by
  have h2 : -a + (a + b) = -a + a := by rw [h]
  rw [← Lean.Grind.Semiring.add_assoc, Lean.Grind.Ring.neg_add_cancel,
    Lean.Grind.Semiring.add_comm, Lean.Grind.Semiring.add_zero] at h2
  exact h2

theorem mul_eq_zero_left {K : Type} [Lean.Grind.Field K] (c x : K) (hx : x ≠ 0)
    (h : c * x = 0) : c = 0 :=
  calc c = c * 1 := (Lean.Grind.Semiring.mul_one c).symm
    _ = c * (x * x⁻¹) := by rw [Lean.Grind.Field.mul_inv_cancel hx]
    _ = c * x * x⁻¹ := (Lean.Grind.Semiring.mul_assoc c x x⁻¹).symm
    _ = 0 * x⁻¹ := by rw [h]
    _ = 0 := Lean.Grind.Semiring.zero_mul _

theorem pigeon {α : Type} (l : List α) (g : Nat → α) (h : ∀ k, g k ∈ l) :
    ∃ a b, a < b ∧ g a = g b := by
  refine Classical.byContradiction fun hne => ?_
  have hinj : Function.Injective g := by
    intro a b hab
    rcases Nat.lt_trichotomy a b with h1 | h1 | h1
    · exact (hne ⟨a, b, h1, hab⟩).elim
    · exact h1
    · exact (hne ⟨b, a, h1, hab.symm⟩).elim
  exact Set.infinite_of_injective_forall_mem (s := {x | x ∈ l}) hinj h (List.finite_toSet l)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_199110.main := by
  intro K E inst add e f hf0 hadd hid hfin htor hnot hsurj
  obtain ⟨a, n, hae, hn, hrep⟩ := htor
  obtain ⟨x, hx⟩ := hsurj a
  subst hx
  have hw : f (Sol.mulN x n) = e := (Sol.rep_eq add e f hf0 hadd x n).symm.trans hrep
  have hker : ∀ k, f (Sol.mulN (Sol.mulN x n) k) = e := fun k =>
    (Sol.rep_eq add e f hf0 hadd (Sol.mulN x n) k).symm.trans
      (by rw [hw]; exact Sol.rep_e add e hid k)
  rcases hfin with hall | ⟨l, hl⟩
  · exact hae (hall x)
  · obtain ⟨i, j, hij, hg⟩ :=
      Sol.pigeon l (Sol.mulN (Sol.mulN x n)) (fun k => hl _ (hker k))
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d :=
      ⟨j - i, (Nat.add_sub_of_le (Nat.le_of_lt hij)).symm⟩
    have hd : 0 < d := by omega
    have hz : Sol.mulN (Sol.mulN x n) d = 0 := by
      apply Sol.cancel (Sol.mulN (Sol.mulN x n) i)
      rw [← Sol.mulN_add]
      exact hg.symm
    have hN : Sol.mulN x (n * d) = 0 := by
      rw [Sol.mulN_mul]
      exact hz
    have hx0 : x ≠ 0 := fun h0 => hae (by rw [h0]; exact hf0)
    have hc : Sol.mulN (1 : K) (n * d) = 0 :=
      Sol.mul_eq_zero_left _ x hx0 ((Sol.mulN_eq_mul x (n * d)).symm.trans hN)
    have hzero : ∀ y : K, Sol.mulN y (n * d) = 0 := fun y => by
      rw [Sol.mulN_eq_mul y (n * d), hc]
      exact Lean.Grind.Semiring.zero_mul y
    obtain ⟨b, hb⟩ := hnot (n * d) (Nat.mul_pos hn hd)
    obtain ⟨y, hy⟩ := hsurj b
    subst hy
    apply hb
    rw [Sol.rep_eq add e f hf0 hadd y (n * d), hzero y]
    exact hf0
