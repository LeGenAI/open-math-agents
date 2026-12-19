import OMAStatements.S_mo_173600
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace Sol

open OMA.S_mo_173600 Polynomial Finset

-- Part 1: the quasi-free model `Λ(x, y)`

theorem p1a (k : Type) [Field k] (a b : Polynomial k × Polynomial k) :
    qf1Diff k (qf1Mul k a b) =
      ((qf1Diff k a).1 * b.1 + a.1 * (qf1Diff k b).1, 0) := by
  show ((Polynomial.X : Polynomial k) ^ 2 * (a.1 * b.2 + b.1 * a.2), (0 : Polynomial k)) =
    ((Polynomial.X : Polynomial k) ^ 2 * a.2 * b.1 +
      a.1 * ((Polynomial.X : Polynomial k) ^ 2 * b.2), 0)
  congr 1
  ring

theorem p1b (k : Type) [Field k] (q : Polynomial k) :
    (qf1Diff k (0, q)).1 = 0 → q = 0 := by
  intro h
  change (Polynomial.X : Polynomial k) ^ 2 * q = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 X_ne_zero)

theorem p1c (k : Type) [Field k] (p : Polynomial k) :
    (∃ q : Polynomial k, (qf1Diff k (0, q)).1 = p) ↔ p.eval 0 = 0 ∧ p.coeff 1 = 0 := by
  show (∃ q : Polynomial k, (Polynomial.X : Polynomial k) ^ 2 * q = p) ↔
    p.eval 0 = 0 ∧ p.coeff 1 = 0
  rw [← coeff_zero_eq_eval_zero]
  constructor
  · rintro ⟨q, rfl⟩
    have h : (Polynomial.X : Polynomial k) ^ 2 ∣ Polynomial.X ^ 2 * q := dvd_mul_right _ _
    rw [X_pow_dvd_iff] at h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
  · rintro ⟨h0, h1⟩
    have h : (Polynomial.X : Polynomial k) ^ 2 ∣ p := by
      rw [X_pow_dvd_iff]
      intro d hd
      interval_cases d
      · exact h0
      · exact h1
    obtain ⟨q, hq⟩ := h
    exact ⟨q, hq.symm⟩

-- Part 2(a): fewer than three generators cannot span `k³`

theorem fin_not_surj {k : Type} [Field k] {s m : ℕ} (hs : s < m)
    (L : (Fin s → k) →ₗ[k] (Fin m → k)) : ¬ Function.Surjective L := by
  intro hL
  have h := LinearMap.finrank_le_finrank_of_surjective hL
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  omega

noncomputable def span3 {k : Type} [Field k] {s : ℕ} (a b c : Fin s → k) :
    (Fin s → k) →ₗ[k] (Fin 3 → k) where
  toFun lam := ![∑ i, lam i * a i, ∑ i, lam i * b i, ∑ i, lam i * c i]
  map_add' x y := by
    ext j
    fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext j
    fin_cases j <;> simp [Finset.mul_sum, mul_assoc]

theorem p2a (k : Type) [Field k] {s : ℕ} (hs : s < 3) (a b c : Fin s → k) :
    ∃ t0 t1 t2 : k, ∀ lam : Fin s → k,
      ¬ ((∑ i : Fin s, lam i * a i) = t0 ∧
         (∑ i : Fin s, lam i * b i) = t1 ∧
         (∑ i : Fin s, lam i * c i) = t2) := by
  by_contra hcon
  push_neg at hcon
  apply fin_not_surj hs (span3 a b c)
  intro t
  obtain ⟨lam, h0, h1, h2⟩ := hcon (t 0) (t 1) (t 2)
  refine ⟨lam, ?_⟩
  funext j
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

-- Part 2(b): the weight-3 syzygy map has a nonzero kernel when `s ≥ 3`

noncomputable def syzL {k : Type} [Field k] {s : ℕ} (a b c : Fin s → k) :
    (Fin s → k × k) →ₗ[k] (Fin 4 → k) where
  toFun α := ![∑ i, (α i).1 * a i, ∑ i, ((α i).1 * b i + (α i).2 * a i),
    ∑ i, ((α i).1 * c i + (α i).2 * b i), ∑ i, (α i).2 * c i]
  map_add' x y := by
    ext j
    fin_cases j <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' r x := by
    ext j
    fin_cases j <;> simp [Finset.mul_sum, mul_add, mul_assoc]

theorem syzL_eq {k : Type} [Field k] {s : ℕ} (a b c : Fin s → k) (α : Fin s → k × k) :
    syzL a b c α = syzygyMap a b c α := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem p2b (k : Type) [Field k] {s : ℕ} (hs : 3 ≤ s) (a b c : Fin s → k) :
    ∃ α : Fin s → k × k, α ≠ 0 ∧ syzygyMap a b c α = 0 := by
  have hdim : Module.finrank k (Fin 4 → k) < Module.finrank k (Fin s → k × k) := by
    rw [Module.finrank_fin_fun k, Module.finrank_pi_fintype k]
    simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.reduceAdd]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := syzL a b c) hdim
  obtain ⟨α, hα, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨α, hne, ?_⟩
  rw [← syzL_eq]
  exact LinearMap.mem_ker.mp hα

-- Part 3: `2 ^ n` beats every polynomial bound

theorem p3 (C d : ℕ) : ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have h2 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    h.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 := h2.const_mul (2 * (C : ℝ))
  rw [mul_zero] at h3
  obtain ⟨n, hn⟩ :=
    (h3.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  have hn' : 2 * (C : ℝ) * (((n + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (n + 1)) < 1 := hn
  rw [← mul_div_assoc, div_lt_one (by positivity), pow_succ] at hn'
  have hR : (C : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d < (2 : ℝ) ^ n := by linarith
  refine ⟨n, ?_⟩
  exact_mod_cast hR

-- Part 4: Koszul exactness for a regular pair

theorem p4 (R : Type) [CommRing R] (f g : R) (h : IsRegularPair f g) :
    (∀ z : R, koszulD2 f g z = 0 → z = 0) ∧
    (∀ p : R × R, koszulD1 f g p = 0 ↔ ∃ z : R, koszulD2 f g z = p) := by
  obtain ⟨hf, hfg⟩ := h
  refine ⟨fun z hz => hf z ?_, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · have h2 := congrArg Prod.snd hz
    simpa [koszulD2] using h2
  · have hp' : f * p.1 + g * p.2 = 0 := hp
    obtain ⟨z, h1, h2⟩ := hfg p.1 (-p.2) (by linear_combination hp')
    refine ⟨-z, Prod.ext ?_ ?_⟩
    · show -g * -z = p.1
      linear_combination -h1
    · show f * -z = p.2
      linear_combination h2
  · rintro ⟨z, rfl⟩
    show f * (-g * z) + g * (f * z) = 0
    ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  exact ⟨Sol.p1a, Sol.p1b, Sol.p1c, Sol.p2a, Sol.p2b, Sol.p3, Sol.p4⟩
