import OMAStatements.S_mo_273939

namespace DedekindPsiProof

open OMA.S_mo_273939
open ArithmeticFunction

theorem mem_factors {n p : ℕ} :
    p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]

theorem cast_factor {p e : ℕ} (hp : 0 < p) (he : e ≠ 0) :
    ((p ^ (e - 1) * (p + 1) : ℕ) : ℚ) =
      ((p ^ e : ℕ) : ℚ) * (1 + (p : ℚ)⁻¹) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases e with
  | zero => exact (he rfl).elim
  | succ k =>
    change ((p ^ k * (p + 1) : ℕ) : ℚ) =
      ((p ^ (k + 1) : ℕ) : ℚ) * (1 + (p : ℚ)⁻¹)
    rw [pow_succ p k, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      mul_assoc, mul_add (p : ℚ), mul_one, mul_inv_cancel₀ hp']

theorem psi_cast (n : ℕ) (hn : n ≠ 0) :
    (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  have hprod : (n : ℚ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) := by
    have h := congrArg (fun m : ℕ => (m : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
    simpa only [Nat.cast_prod] using h
  rw [dedekindPsi, if_neg hn, Nat.cast_prod, hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  exact cast_factor (Nat.pos_of_mem_primeFactors hp) (mem_factors.mp hp)

theorem split_sum (p k : ℕ) :
    (∑ j ∈ Finset.range (k + 1 + 1), p ^ j) =
      (∑ j ∈ Finset.range k, p ^ j) + p ^ k * (p + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ p k,
    mul_add, mul_one, add_assoc, add_comm (p ^ k) (p ^ k * p)]

theorem prefix_eq_zero (p k : ℕ) :
    (∑ j ∈ Finset.range k, p ^ j) = 0 ↔ k = 0 := by
  cases k with
  | zero => exact ⟨fun _ => rfl, fun _ => Finset.sum_range_zero _⟩
  | succ k =>
    change (∑ j ∈ Finset.range (k + 1), p ^ j) = 0 ↔ k + 1 = 0
    rw [Finset.sum_range_succ', pow_zero]
    omega

theorem compare_factor (p e : ℕ) (he : e ≠ 0) :
    p ^ (e - 1) * (p + 1) ≤ (∑ j ∈ Finset.range (e + 1), p ^ j) ∧
    (p ^ (e - 1) * (p + 1) = (∑ j ∈ Finset.range (e + 1), p ^ j) ↔ e ≤ 1) := by
  cases e with
  | zero => exact (he rfl).elim
  | succ k =>
    change p ^ k * (p + 1) ≤ (∑ j ∈ Finset.range (k + 1 + 1), p ^ j) ∧
      (p ^ k * (p + 1) = (∑ j ∈ Finset.range (k + 1 + 1), p ^ j) ↔ k + 1 ≤ 1)
    rw [split_sum]
    refine ⟨by omega, ?_⟩
    constructor
    · intro h
      have hk := (prefix_eq_zero p k).mp (by omega)
      omega
    · intro hk
      have hz := (prefix_eq_zero p k).mpr (by omega)
      rw [hz, zero_add]

theorem product_eq_iff {s : Finset ℕ} {f g : ℕ → ℕ}
    (hpos : ∀ p ∈ s, 0 < f p) (hle : ∀ p ∈ s, f p ≤ g p) :
    ((∏ p ∈ s, f p) = ∏ p ∈ s, g p) ↔ ∀ p ∈ s, f p = g p := by
  constructor
  · intro h p hp
    by_contra hne
    have hlt := lt_of_le_of_ne (hle p hp) hne
    exact ne_of_lt (Finset.prod_lt_prod hpos hle ⟨p, hp, hlt⟩) h
  · exact Finset.prod_congr rfl

theorem psi_compare (n : ℕ) (hn : n ≠ 0) :
    dedekindPsi n ≤ sigma 1 n ∧ (dedekindPsi n = sigma 1 n ↔ Squarefree n) := by
  let f (p : ℕ) := p ^ (n.factorization p - 1) * (p + 1)
  let g (p : ℕ) := ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j
  have hpos : ∀ p ∈ n.primeFactors, 0 < f p := by
    intro p hp
    exact Nat.mul_pos (Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)) (Nat.succ_pos p)
  have hcomp : ∀ p ∈ n.primeFactors, f p ≤ g p ∧ (f p = g p ↔ n.factorization p ≤ 1) :=
    fun p hp => compare_factor p (n.factorization p) (mem_factors.mp hp)
  have hle : ∀ p ∈ n.primeFactors, f p ≤ g p := fun p hp => (hcomp p hp).1
  rw [dedekindPsi, if_neg hn, sigma_one_apply, Nat.sum_divisors hn,
    Nat.squarefree_iff_factorization_le_one hn]
  refine ⟨Finset.prod_le_prod (fun p _ => Nat.zero_le (f p)) hle, ?_⟩
  refine (product_eq_iff hpos hle).trans ?_
  constructor
  · intro h p
    by_cases he : n.factorization p = 0
    · omega
    · have hp := mem_factors.mpr he
      exact (hcomp p hp).2.mp (h p hp)
  · intro h p hp
    exact (hcomp p hp).2.mpr (h p)

theorem main_proof :
    (∀ n : ℕ, n ≠ 0 →
      (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹)) ∧
    (∀ n : ℕ, dedekindPsi n ≤ sigma 1 n) ∧
    (∀ n : ℕ, n ≠ 0 → (dedekindPsi n = sigma 1 n ↔ Squarefree n)) := by
  refine ⟨psi_cast, ?_, fun n hn => (psi_compare n hn).2⟩
  intro n
  by_cases hn : n = 0
  · rw [dedekindPsi, if_pos hn]
    exact Nat.zero_le _
  · exact (psi_compare n hn).1

end DedekindPsiProof

theorem OMA.solution : type_of% @OMA.S_mo_273939.main := DedekindPsiProof.main_proof
