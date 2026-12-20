import OMAStatements.S_mo_223093
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Subtype

namespace Sol

/-- Finite stages of the system `δ n (x n) (x (n+1)) = z n`, with prescribed last value. -/
theorem finite_stage (P : Nat → Type) (zero : ∀ n, P n) (δ : ∀ n, P n → P (n+1) → P n)
    (st : ∀ n, P n → P (n+1) → P n) (hst : ∀ n z y, δ n (st n z y) y = z)
    (z : ∀ j, P j) :
    ∀ k (y : P k), ∃ x : ∀ j, P j, x k = y ∧ ∀ n < k, δ n (x n) (x (n+1)) = z n := by
  intro k
  induction k with
  | zero =>
    intro y
    refine ⟨Function.update zero 0 y, Function.update_self _ _ _, ?_⟩
    intro n hn
    exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro y
    obtain ⟨x, hxk, hx⟩ := ih (st k (z k) y)
    refine ⟨Function.update x (k+1) y, Function.update_self _ _ _, ?_⟩
    intro n hn
    rcases Nat.lt_or_ge n k with hlt | hge
    · have h1 : n ≠ k + 1 := by omega
      have h2 : n + 1 ≠ k + 1 := by omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hx n hlt
    · have hnk : n = k := by omega
      rw [hnk]
      have h1 : k ≠ k + 1 := by omega
      rw [Function.update_of_ne h1, Function.update_self, hxk, hst]

/-- The levelwise map `f` on compatible families. -/
def liftF {A B : Nat → Type} (a : ∀ n, A (n+1) → A n) (b : ∀ n, B (n+1) → B n)
    (f : ∀ n, A n → B n) (hfa : ∀ n x, f n (a n x) = b n (f (n+1) x))
    (x : OMA.S_mo_223093.Limit A a) : OMA.S_mo_223093.Limit B b :=
  ⟨fun n => f n (x.val n), fun n => by
    show b n (f (n+1) (x.val (n+1))) = f n (x.val n)
    rw [← hfa, x.property n]⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_223093.main := by
  intro A B P H a b f g zero δ st π hgf hfg hfa hst hcomp hsurj hcrit
  have hinj : ∀ x y, π x = π y → x = y := by
    apply hcrit
    intro z
    apply hcomp (fun n u w => δ n u w = z n)
    intro k
    obtain ⟨x, _, hx⟩ := Sol.finite_stage P zero δ st hst z k (zero k)
    exact ⟨x, hx⟩
  refine ⟨fun x => Classical.choose (hsurj (Sol.liftF a b f hfa x)), ?_, ?_, ?_⟩
  · intro x n
    exact congrFun (congrArg Subtype.val (Classical.choose_spec (hsurj (Sol.liftF a b f hfa x)))) n
  · intro x y hxy
    have h1 : Sol.liftF a b f hfa x = Sol.liftF a b f hfa y :=
      (Classical.choose_spec (hsurj (Sol.liftF a b f hfa x))).symm.trans
        ((congrArg π hxy).trans (Classical.choose_spec (hsurj (Sol.liftF a b f hfa y))))
    apply Subtype.ext
    funext n
    have h2 : f n (x.val n) = f n (y.val n) := congrFun (congrArg Subtype.val h1) n
    rw [← hgf n (x.val n), h2, hgf]
  · intro h
    have hc : ∀ n, a n (g (n+1) ((π h).val (n+1))) = g n ((π h).val n) := by
      intro n
      have e : f n (a n (g (n+1) ((π h).val (n+1)))) = (π h).val n := by
        rw [hfa, hfg, (π h).property n]
      rw [← e, hgf]
    refine ⟨⟨fun n => g n ((π h).val n), hc⟩, ?_⟩
    apply hinj
    have e := Classical.choose_spec
      (hsurj (Sol.liftF a b f hfa ⟨fun n => g n ((π h).val n), hc⟩))
    refine e.trans ?_
    apply Subtype.ext
    funext n
    exact hfg n ((π h).val n)
