import OMAStatements.S_mo_355091
import Mathlib

namespace Sol

open NumberField

/-! Finiteness of the nonzero primes of bounded norm. -/

theorem finite_primes (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Set.Finite {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n} := by
  apply (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).subset
  intro P hP
  rw [Set.mem_ofPred_eq] at hP ⊢
  exact hP.2.2

noncomputable def T (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (finite_primes K n).toFinset

theorem mem_T (K : Type) [Field K] [NumberField K] (n : ℕ) (P : Ideal (𝓞 K)) :
    P ∈ T K n ↔ (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n) := by
  unfold T
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-! The finsum is a finite sum over `T K n`. -/

theorem finsum_eq (K : Type) [Field K] [NumberField K] (n : ℕ) (f : Ideal (𝓞 K) → ℝ)
    {dec : ∀ P : Ideal (𝓞 K), Decidable (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n)} :
    (∑ᶠ P : Ideal (𝓞 K), @ite ℝ (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n) (dec P) (f P) 0) =
      ∑ P ∈ T K n, f P := by
  rw [finsum_eq_sum_of_support_subset (s := T K n)]
  · apply Finset.sum_congr rfl
    intro P hP
    exact if_pos ((mem_T K n P).1 hP)
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, mem_T]
    by_contra h
    exact hP (if_neg h)

/-! Distinct primes above `p` : the product of their norms divides `p ^ d`. -/

theorem prod_absNorm_dvd (K : Type) [Field K] [NumberField K] (p : ℕ)
    (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ ((p : ℕ) : 𝓞 K) ∈ P) :
    ∏ P ∈ S, Ideal.absNorm P ∣ p ^ Module.finrank ℚ K := by
  have hdvd : ∏ P ∈ S, P ∣ Ideal.span {((p : ℕ) : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      have hP' := hS P (Finset.mem_coe.1 hP)
      have hQ' := hS Q (Finset.mem_coe.1 hQ)
      have hPm : P.IsMaximal := hP'.1.isMaximal hP'.2.1
      have hQm : Q.IsMaximal := hQ'.1.isMaximal hQ'.2.1
      exact Ideal.isCoprime_iff_sup_eq.2 (hPm.coprime_of_ne hQm hPQ)
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hS P hP).2.2
  have h2 := map_dvd Ideal.absNorm hdvd
  rwa [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h2

theorem sum_log_absNorm_le (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : 0 < p)
    (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ ∧ ((p : ℕ) : 𝓞 K) ∈ P) :
    ∑ P ∈ S, Real.log (Ideal.absNorm P : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
  have hne : ∀ P ∈ S, (Ideal.absNorm P : ℝ) ≠ 0 := fun P hP => by
    have : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (hS P hP).2.1
    exact_mod_cast this
  rw [← Real.log_prod hne, ← Real.log_pow]
  have hpos : (0 : ℝ) < ∏ P ∈ S, (Ideal.absNorm P : ℝ) :=
    Finset.prod_pos fun P hP => lt_of_le_of_ne (Nat.cast_nonneg _) (hne P hP).symm
  apply Real.log_le_log hpos
  have h := Nat.le_of_dvd (pow_pos hp _) (prod_absNorm_dvd K p S hS)
  exact_mod_cast h

/-! The norm of a nonzero prime is a power of its smallest prime factor. -/

theorem minFac_facts (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K))
    (hP : P.IsPrime) (hne : P ≠ ⊥) :
    (((Ideal.absNorm P).minFac : ℕ) : 𝓞 K) ∈ P ∧ (Ideal.absNorm P).minFac.Prime ∧
      (Ideal.absNorm P).minFac ≤ Ideal.absNorm P := by
  haveI : P.IsMaximal := hP.isMaximal hne
  obtain ⟨p, m, hm, hpP, hpp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hmin : (Ideal.absNorm P).minFac = p := by
    rw [hN]
    exact hpp.pow_minFac hm.ne'
  refine ⟨?_, ?_, Nat.minFac_le ?_⟩
  · rw [hmin]
    exact hpP
  · rw [hmin]
    exact hpp
  · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)

theorem fiber_facts (K : Type) [Field K] [NumberField K] (n p : ℕ) (P : Ideal (𝓞 K))
    (hP : P ∈ T K n) (hp : (Ideal.absNorm P).minFac = p) :
    P.IsPrime ∧ P ≠ ⊥ ∧ ((p : ℕ) : 𝓞 K) ∈ P ∧ p ≤ Ideal.absNorm P ∧ p ≤ n ∧ p.Prime := by
  obtain ⟨h1, h2, h3⟩ := (mem_T K n P).1 hP
  obtain ⟨h4, h5, h6⟩ := minFac_facts K P h1 h2
  rw [hp] at h4 h5 h6
  exact ⟨h1, h2, h4, h6, h6.trans h3, h5⟩

theorem maps_to (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∀ P ∈ T K n, (Ideal.absNorm P).minFac ∈ Nat.primesLE n := by
  intro P hP
  obtain ⟨-, -, -, -, h5, h6⟩ := fiber_facts K n _ P hP rfl
  exact Nat.mem_primesLE.2 ⟨h5, h6⟩

/-! Abel summation with a linear bound on the summatory function. -/

theorem abel_bound (a : ℕ → ℝ) (C : ℝ) (ha : ∀ k, 0 ≤ a k)
    (hA : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k ≤ C * m) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k / k ≤ C * (harmonic n : ℝ) := by
  have key : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range (m + 1), a k / k ≤
      (∑ k ∈ Finset.range (m + 1), a k) / m + C * ((harmonic m : ℝ) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 : (harmonic 1 : ℝ) = 1 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, harmonic_succ]
        simp
      rw [h1]
      simp [Finset.sum_range_succ]
      linarith [ha 0]
    | succ m hm ih =>
      rw [Finset.sum_range_succ (fun k => a k / k), Finset.sum_range_succ a, harmonic_succ]
      push_cast
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hA' := hA m
      have h1 : (∑ k ∈ Finset.range (m + 1), a k) / m ≤
          (∑ k ∈ Finset.range (m + 1), a k) / ((m : ℝ) + 1) + C / ((m : ℝ) + 1) := by
        rw [← add_div, div_le_div_iff₀ hm0 (by linarith)]
        nlinarith [hA']
      have e1 : ((∑ k ∈ Finset.range (m + 1), a k) + a (m + 1)) / ((m : ℝ) + 1) =
          (∑ k ∈ Finset.range (m + 1), a k) / ((m : ℝ) + 1) + a (m + 1) / ((m : ℝ) + 1) :=
        add_div _ _ _
      have e2 : C * ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹ - 1) =
          C * ((harmonic m : ℝ) - 1) + C / ((m : ℝ) + 1) := by ring
      rw [e1, e2]
      linarith
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
  · have h := key n hn
    have hAn := hA n
    have hle : (∑ k ∈ Finset.range (n + 1), a k) / n ≤ C := by
      rw [div_le_iff₀ (by exact_mod_cast hn)]
      exact hAn
    have e : C * (harmonic n : ℝ) = C * ((harmonic n : ℝ) - 1) + C := by ring
    rw [e]
    linarith

/-! Mertens-type bound for the primes. -/

theorem mertens (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log 4 * (1 + Real.log n) := by
  have h := abel_bound (fun k => if k.Prime then Real.log k else 0) (Real.log 4) ?_ ?_ n
  · calc ∑ p ∈ Nat.primesLE n, Real.log p / p
        = ∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log k else 0) / k := by
          rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> simp
      _ ≤ Real.log 4 * (harmonic n : ℝ) := h
      _ ≤ Real.log 4 * (1 + Real.log n) := by
          have h4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) h4
  · intro k
    split_ifs
    · exact Real.log_natCast_nonneg k
    · exact le_refl 0
  · intro m
    have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
      Finset.sum_filter] at h
    exact h

/-! The two prime-ideal sums. -/

theorem part2 (K : Type) [Field K] [NumberField K] (n : ℕ)
    {dec : ∀ P : Ideal (𝓞 K), Decidable (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n)} :
    (∑ᶠ P : Ideal (𝓞 K), @ite ℝ (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n) (dec P)
      (Real.log (Ideal.absNorm P : ℝ)) 0) ≤
      (Module.finrank ℚ K : ℝ) * (n : ℝ) * Real.log 4 := by
  rw [finsum_eq K n (fun P => Real.log (Ideal.absNorm P : ℝ))]
  rw [← Finset.sum_fiberwise_of_maps_to (maps_to K n)]
  calc _ ≤ ∑ p ∈ Nat.primesLE n, (Module.finrank ℚ K : ℝ) * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        apply sum_log_absNorm_le K p (Nat.mem_primesLE.1 hp).2.pos
        intro P hP
        rw [Finset.mem_filter] at hP
        obtain ⟨h1, h2, h3, -⟩ := fiber_facts K n p P hP.1 hP.2
        exact ⟨h1, h2, h3⟩
    _ = (Module.finrank ℚ K : ℝ) * Chebyshev.theta n := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 * n) := by
        apply mul_le_mul_of_nonneg_left
        · exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
        · exact Nat.cast_nonneg _
    _ = (Module.finrank ℚ K : ℝ) * (n : ℝ) * Real.log 4 := by ring

theorem part3 (K : Type) [Field K] [NumberField K] (n : ℕ)
    {dec : ∀ P : Ideal (𝓞 K), Decidable (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n)} :
    (∑ᶠ P : Ideal (𝓞 K), @ite ℝ (P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n) (dec P)
      (Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ)) 0) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 4 * (1 + Real.log (n : ℝ)) := by
  rw [finsum_eq K n (fun P => Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ))]
  rw [← Finset.sum_fiberwise_of_maps_to (maps_to K n)]
  calc _ ≤ ∑ p ∈ Nat.primesLE n, (Module.finrank ℚ K : ℝ) * (Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos
        calc _ ≤ ∑ P ∈ T K n with (Ideal.absNorm P).minFac = p,
                Real.log (Ideal.absNorm P : ℝ) / p := by
              apply Finset.sum_le_sum
              intro P hP
              rw [Finset.mem_filter] at hP
              obtain ⟨-, -, -, h4, -⟩ := fiber_facts K n p P hP.1 hP.2
              apply div_le_div_of_nonneg_left
              · exact Real.log_natCast_nonneg _
              · exact hp0
              · exact_mod_cast h4
          _ = (∑ P ∈ T K n with (Ideal.absNorm P).minFac = p,
                Real.log (Ideal.absNorm P : ℝ)) / p := by
              rw [Finset.sum_div]
          _ ≤ ((Module.finrank ℚ K : ℝ) * Real.log p) / p := by
              apply div_le_div_of_nonneg_right _ hp0.le
              apply sum_log_absNorm_le K p (Nat.mem_primesLE.1 hp).2.pos
              intro P hP
              rw [Finset.mem_filter] at hP
              obtain ⟨h1, h2, h3, -⟩ := fiber_facts K n p P hP.1 hP.2
              exact ⟨h1, h2, h3⟩
          _ = (Module.finrank ℚ K : ℝ) * (Real.log p / p) := by ring
    _ = (Module.finrank ℚ K : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
        rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 * (1 + Real.log n)) := by
        apply mul_le_mul_of_nonneg_left (mertens n)
        exact Nat.cast_nonneg _
    _ = (Module.finrank ℚ K : ℝ) * Real.log 4 * (1 + Real.log (n : ℝ)) := by ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_355091.main := by
  intro K _ _
  dsimp only
  exact ⟨fun n => Sol.finite_primes K n, fun n => Sol.part2 K n, fun n _ => Sol.part3 K n⟩
