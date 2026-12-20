import OMAStatements.S_mo_121879
import Mathlib

namespace Sol

open OMA.S_mo_121879

theorem part1 : ∀ p : ℚ × ℚ, M (M (M p)) = p := by
  intro p
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> first | (simp only [M]; ring) | simp [M] | (simp [M]; ring)

theorem part2 : ∀ a b c d : ℚ,
    b = -c → -a-b = -d → d = a-c → -c-d = b-d →
    a*a+b*c = a → a*b+b*d = b → c*a+d*c = c → c*b+d*d = d →
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  intro a b c d h1 h2 h3 h4 h5 h6 h7 h8
  subst h1
  subst h3
  have hc : c * (c - 2 * a + 1) = 0 := by linear_combination h6
  rcases mul_eq_zero.mp hc with hc0 | hc1
  · subst hc0
    have ha : a * (a - 1) = 0 := by linear_combination h5
    rcases mul_eq_zero.mp ha with ha0 | ha1
    · left
      subst ha0
      norm_num
    · right
      have ha' : a = 1 := by linarith
      subst ha'
      norm_num
  · exfalso
    have hc' : c = 2 * a - 1 := by linarith
    subst hc'
    nlinarith [sq_nonneg (2 * a - 1)]

theorem line_M {F V : Type} [Field F] [AddCommGroup V] [Module F V] (z : F)
    (hz : z ^ 2 + z + 1 = 0) (p : V × V) (hp : line z p) : line z (M p) := by
  obtain ⟨x, y⟩ := p
  have hy : y = -(z • x) := hp
  subst hy
  have hzz : z * z = -z - 1 := by linear_combination hz
  show x - -(z • x) = -(z • -(-(z • x)))
  rw [neg_neg, smul_smul, hzz, sub_smul, neg_smul, one_smul]
  abel

theorem line_T {F V : Type} [Field F] [AddCommGroup V] [Module F V] (z : F)
    (T : V →ₗ[F] V) (p : V × V) (hp : line z p) : line z (T p.1, T p.2) := by
  have hp' : p.2 = -(z • p.1) := hp
  show T p.2 = -(z • T p.1)
  rw [hp', map_neg, map_smul]

theorem line_add {F V : Type} [Field F] [AddCommGroup V] [Module F V] (z : F)
    (p q : V × V) (hp : line z p) (hq : line z q) : line z (p + q) := by
  have hp' : p.2 = -(z • p.1) := hp
  have hq' : q.2 = -(z • q.1) := hq
  show p.2 + q.2 = -(z • (p.1 + q.1))
  rw [hp', hq', smul_add, neg_add]

theorem line_smul {F V : Type} [Field F] [AddCommGroup V] [Module F V] (z r : F)
    (p : V × V) (hp : line z p) : line z (r • p) := by
  have hp' : p.2 = -(z • p.1) := hp
  show r • p.2 = -(z • (r • p.1))
  rw [hp', smul_neg, smul_comm r z p.1]

theorem line_iter {F V : Type} [Field F] [AddCommGroup V] [Module F V] (z : F)
    (hz : z ^ 2 + z + 1 = 0) (n : ℕ) : ∀ p : V × V, line z p → line z (M^[n] p) := by
  induction n with
  | zero =>
    intro p hp
    rw [Function.iterate_zero_apply]
    exact hp
  | succ k ih =>
    intro p hp
    first
      | exact ih (M p) (line_M z hz p hp)
      | (rw [Function.iterate_succ_apply']; exact line_M z hz _ (ih p hp))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_121879.main := by
  refine ⟨Sol.part1, Sol.part2, ?_⟩
  intro F V _ _ _ _ z hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨(v, -(z • v)), ?_, ?_⟩
    · show -(z • v) = -(z • v)
      rfl
    · intro h
      exact hv (congrArg Prod.fst h)
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨((0 : V), v), ?_⟩
    intro h
    have h' : v = -(z • (0 : V)) := h
    apply hv
    rw [h', smul_zero, neg_zero]
  · intro p q hp hq
    exact Sol.line_add z p q hp hq
  · intro r p hp
    exact Sol.line_smul z r p hp
  · intro T n p hp
    exact Sol.line_iter z hz n _ (Sol.line_T z T p hp)
