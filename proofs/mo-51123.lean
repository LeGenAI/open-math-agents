import OMAStatements.S_mo_51123
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Sol

open OMA.S_mo_51123
open Filter Topology

-- Pochhammer symbols

theorem poch_succ (z : ℂ) (n : ℕ) : pochhammer z (n + 1) = pochhammer z n * (z + n) := rfl

theorem poch_prod (z : ℂ) : ∀ n : ℕ, pochhammer z n = ∏ j ∈ Finset.range n, (z + j)
  | 0 => by rw [Finset.prod_range_zero]; rfl
  | n + 1 => by rw [poch_succ, Finset.prod_range_succ, poch_prod z n]

theorem poch_ne_zero {z : ℂ} (h : ∀ m : ℕ, z + m ≠ 0) : ∀ n : ℕ, pochhammer z n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => by rw [poch_succ]; exact mul_ne_zero (poch_ne_zero h n) (h n)

theorem poch_eq_zero {z : ℂ} {m : ℕ} (h : z + m = 0) {n : ℕ} (hn : m < n) :
    pochhammer z n = 0 := by
  rw [poch_prod]; exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) h

theorem poch_shift (z : ℂ) : ∀ n : ℕ, pochhammer (z + 1) n * z = pochhammer z n * (z + n)
  | 0 => by simp [pochhammer]
  | n + 1 => by
    have ih := poch_shift z n
    rw [poch_succ, poch_succ]
    push_cast
    linear_combination (z + 1 + n) * ih

theorem cpow_prod_fin {N : ℂ} (hN : N ≠ 0) :
    ∀ (m : ℕ) (f : Fin m → ℂ), ∏ i, N ^ f i = N ^ (∑ i, f i)
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Complex.cpow_add _ _ hN, cpow_prod_fin hN m]

-- Field identities with abstract variables

theorem alg_gamma {PA PB GA GB NA NB f Ns m1 F0 F1 : ℂ} (hA : PA * GA = NA * F1)
    (hB : PB * GB = NB * F0) (hNs : Ns * NA = NB) (hpow : F1 = F0 * f)
    (hden : PB * (m1 * f) ≠ 0) (hGA : GA ≠ 0) :
    PA / (PB * (m1 * f)) * (m1 * Ns) = GB / GA := by
  rw [div_mul_eq_mul_div, div_eq_div_iff hden hGA]
  linear_combination (m1 * Ns) * hA + (m1 * Ns * NA) * hpow + (m1 * F0 * f) * hNs - (m1 * f) * hB

theorem alg_rec {PA PB A P m1 f : ℂ} (hPB : PB ≠ 0) (hP : P ≠ 0) (hm : m1 ≠ 0) (hf : f ≠ 0) :
    PA * A / (PB * P * (m1 * f)) * (m1 * P) = PA / (PB * f) * A := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hPB hP) (mul_ne_zero hm hf)) (mul_ne_zero hPB hf)]
  ring

theorem alg_R6 {Tk E t D Bk B f A : ℂ} (hR1 : t * (B * f) = A) (hR2 : Tk * (Bk * f) = A)
    (hR3 : Bk * D = B * E) (hBf : B * f ≠ 0) : Tk * E = t * D := by
  have h0 : (Tk * E - t * D) * (B * f) = 0 := by
    linear_combination (-(Tk * f)) * hR3 + D * hR2 - D * hR1
  rcases mul_eq_zero.mp h0 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hBf

theorem alg_R7 {c D Tk P F E t : ℂ} (hR4 : F * E = P) (hR6 : Tk * E = t * D) (hD : D ≠ 0) :
    c / D * Tk * P = c * F * t := by
  have hDinv : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  linear_combination (-(c * D⁻¹ * Tk)) * hR4 + (c * D⁻¹ * F) * hR6 + (c * F * t) * hDinv

theorem alg_final {W P t t1 E s x m A : ℂ} (hP : P ≠ 0) (hsum : W * P = t * E)
    (hQ : E = (x - s) * P - A) (hR5 : t1 * (m * P) = t * A) : W = (x - s) * t - m * t1 := by
  apply mul_right_cancel₀ hP
  linear_combination hsum + t * hQ + hR5

-- Basic facts on the terms

variable {p : ℕ}

theorem pB_ne {b : Fin (p - 1) → ℂ} (hb : NonPole b) (n : ℕ) :
    (∏ j, pochhammer (b j) n) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => poch_ne_zero (hb j) n)

theorem fact_ne (n : ℕ) : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

theorem hyp_mul (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ} (hb : NonPole b) (n : ℕ) :
    hypTerm a b n * ((∏ j, pochhammer (b j) n) * ((Nat.factorial n : ℕ) : ℂ)) =
      ∏ i, pochhammer (a i) n :=
  div_mul_cancel₀ _ (mul_ne_zero (pB_ne hb n) (fact_ne n))

theorem hyp_rec (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ} (hb : NonPole b) (n : ℕ) :
    hypTerm a b (n + 1) * (((n + 1 : ℕ) : ℂ) * ∏ j, ((n : ℂ) + b j)) =
      hypTerm a b n * ∏ i, ((n : ℂ) + a i) := by
  have hPa : ∏ i, pochhammer (a i) (n + 1) =
      (∏ i, pochhammer (a i) n) * ∏ i, ((n : ℂ) + a i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [poch_succ, add_comm (a i)])
  have hPb : ∏ j, pochhammer (b j) (n + 1) =
      (∏ j, pochhammer (b j) n) * ∏ j, ((n : ℂ) + b j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => by rw [poch_succ, add_comm (b j)])
  have hfac : ((Nat.factorial (n + 1) : ℕ) : ℂ) =
      ((n + 1 : ℕ) : ℂ) * ((Nat.factorial n : ℕ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hP : ∏ j, ((n : ℂ) + b j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by rw [add_comm]; exact hb j n)
  unfold hypTerm
  rw [hPa, hPb, hfac]
  exact alg_rec (pB_ne hb n) hP (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (fact_ne n)

theorem nonPole_shift {b : Fin (p - 1) → ℂ} (hb : NonPole b) (k : Fin (p - 1)) :
    NonPole (shiftTail k b) := by
  intro j n
  by_cases h : k ≤ j
  · simp only [shiftTail, if_pos h]
    intro h0
    apply hb j (n + 1)
    push_cast
    linear_combination h0
  · simp only [shiftTail, if_neg h]
    exact hb j n

theorem excess_shift (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (k : Fin (p - 1)) :
    excess a (shiftTail k b) = excess a b + ((p - 1 - k.val : ℕ) : ℂ) := by
  have h1 : ∀ j, shiftTail k b j = b j + (if k ≤ j then (1 : ℂ) else 0) := by
    intro j
    by_cases h : k ≤ j
    · simp only [shiftTail, if_pos h]
    · simp only [shiftTail, if_neg h, add_zero]
  have h2 : (∑ j : Fin (p - 1), (if k ≤ j then (1 : ℂ) else 0)) = ((p - 1 - k.val : ℕ) : ℂ) := by
    rw [Finset.sum_boole, Finset.filter_le_eq_Ici, Fin.card_Ici]
  unfold excess
  simp only [h1, Finset.sum_add_distrib, h2]
  ring

theorem shift_nat (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (k : Fin (p - 1)) :
    ∃ d : ℕ, 1 ≤ d ∧ excess a (shiftTail k b) = excess a b + (d : ℂ) :=
  ⟨p - 1 - k.val, by have := k.isLt; omega, excess_shift a b k⟩

theorem re_shift (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (k : Fin (p - 1)) :
    (excess a b).re + 1 ≤ (excess a (shiftTail k b)).re := by
  obtain ⟨d, hd, hes⟩ := shift_nat a b k
  rw [hes, Complex.add_re, Complex.natCast_re]
  have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  linarith

theorem D_ne {b : Fin (p - 1) → ℂ} (hb : NonPole b) (k : Fin (p - 1)) :
    (∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
  by_cases h : k ≤ j
  · rw [if_pos h]; simpa using hb j 0
  · rw [if_neg h]; exact one_ne_zero

-- Size of the terms

theorem hyp_bound (hp : 1 ≤ p) (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ} (hb : NonPole b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖hypTerm a b (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (excess a b).re) ≤ C := by
  by_cases hA : ∃ i, ∃ m : ℕ, a i + (m : ℂ) = 0
  · obtain ⟨i, m, him⟩ := hA
    refine ⟨0, le_rfl, Filter.eventually_atTop.mpr ⟨m, fun n hn => ?_⟩⟩
    have hz : ∏ j, pochhammer (a j) (n + 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (poch_eq_zero him (by omega))
    have h0 : hypTerm a b (n + 1) = 0 := by
      unfold hypTerm
      rw [hz, zero_div]
    simp only [h0, norm_zero, zero_mul, le_refl]
  · push_neg at hA
    have hGa : ∀ i, Complex.Gamma (a i) ≠ 0 := fun i =>
      Complex.Gamma_ne_zero (fun m h => hA i m (by rw [h]; ring))
    obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n : ℕ =>
        (∏ j, Complex.GammaSeq (b j) n) / ∏ i, Complex.GammaSeq (a i) n) atTop (𝓝 L) :=
      ⟨_, (tendsto_finsetProd _ (fun j _ => Complex.GammaSeq_tendsto_Gamma (b j))).div
        (tendsto_finsetProd _ (fun i _ => Complex.GammaSeq_tendsto_Gamma (a i)))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => hGa i))⟩
    refine ⟨‖L‖ + 1, by positivity, ?_⟩
    filter_upwards [hL.norm.eventually (eventually_le_nhds (lt_add_one ‖L‖)),
      eventually_ge_atTop 1] with n h1 hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := fact_ne n
    have hPa : ∀ i, pochhammer (a i) (n + 1) * Complex.GammaSeq (a i) n =
        (n : ℂ) ^ (a i) * ((Nat.factorial n : ℕ) : ℂ) := by
      intro i
      rw [Complex.GammaSeq, ← poch_prod, mul_div_assoc']
      exact mul_div_cancel_left₀ _ (poch_ne_zero (hA i) _)
    have hPb : ∀ j, pochhammer (b j) (n + 1) * Complex.GammaSeq (b j) n =
        (n : ℂ) ^ (b j) * ((Nat.factorial n : ℕ) : ℂ) := by
      intro j
      rw [Complex.GammaSeq, ← poch_prod, mul_div_assoc']
      exact mul_div_cancel_left₀ _ (poch_ne_zero (hb j) _)
    have hA' : (∏ i, pochhammer (a i) (n + 1)) * (∏ i, Complex.GammaSeq (a i) n) =
        (n : ℂ) ^ (∑ i, a i) * ((Nat.factorial n : ℕ) : ℂ) ^ p := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => hPa i),
        Finset.prod_mul_distrib, cpow_prod_fin hn0, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hB' : (∏ j, pochhammer (b j) (n + 1)) * (∏ j, Complex.GammaSeq (b j) n) =
        (n : ℂ) ^ (∑ j, b j) * ((Nat.factorial n : ℕ) : ℂ) ^ (p - 1) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun j _ => hPb j),
        Finset.prod_mul_distrib, cpow_prod_fin hn0, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hNs : (n : ℂ) ^ (excess a b) * (n : ℂ) ^ (∑ i, a i) = (n : ℂ) ^ (∑ j, b j) := by
      rw [← Complex.cpow_add _ _ hn0, excess, sub_add_cancel]
    have hpow : ((Nat.factorial n : ℕ) : ℂ) ^ p =
        ((Nat.factorial n : ℕ) : ℂ) ^ (p - 1) * ((Nat.factorial n : ℕ) : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    have hGA : (∏ i, Complex.GammaSeq (a i) n) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
      intro h0
      have h2 := hPa i
      rw [h0, mul_zero] at h2
      have h3 : (n : ℂ) ^ (a i) ≠ 0 := fun h4 => hn0 ((Complex.cpow_eq_zero_iff _ _).mp h4).1
      exact mul_ne_zero h3 hf h2.symm
    have hfac : ((Nat.factorial (n + 1) : ℕ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) * ((Nat.factorial n : ℕ) : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hid : hypTerm a b (n + 1) * (((n + 1 : ℕ) : ℂ) * (n : ℂ) ^ (excess a b)) =
        (∏ j, Complex.GammaSeq (b j) n) / ∏ i, Complex.GammaSeq (a i) n := by
      unfold hypTerm
      rw [hfac]
      exact alg_gamma hA' hB' hNs hpow
        (mul_ne_zero (pB_ne hb (n + 1)) (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hf))
        hGA
    have hnorm : ‖hypTerm a b (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (excess a b).re) =
        ‖(∏ j, Complex.GammaSeq (b j) n) / ∏ i, Complex.GammaSeq (a i) n‖ := by
      rw [← hid, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos (by omega)]
    rw [hnorm]
    exact h1

theorem hyp_summable_lim (hp : 1 ≤ p) (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (hs : 0 < (excess a b).re) :
    Summable (hypTerm a b) ∧ Tendsto (fun n : ℕ => (n : ℂ) * hypTerm a b n) atTop (𝓝 0) := by
  obtain ⟨C, hC, hev⟩ := hyp_bound hp a hb
  have hD1 : ∀ᶠ n : ℕ in atTop,
      ‖hypTerm a b (n + 1)‖ ≤ C * ((n : ℝ) ^ (1 + (excess a b).re))⁻¹ := by
    filter_upwards [hev, eventually_ge_atTop 1] with n h hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpw : (n : ℝ) ^ (1 + (excess a b).re) = (n : ℝ) * (n : ℝ) ^ (excess a b).re := by
      rw [Real.rpow_add hnpos, Real.rpow_one]
    have hpos : 0 < (n : ℝ) * (n : ℝ) ^ (excess a b).re :=
      mul_pos hnpos (Real.rpow_pos_of_pos hnpos _)
    rw [hpw, ← div_eq_mul_inv, le_div_iff₀ hpos]
    refine le_trans ?_ h
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnpos.le _)
    push_cast
    linarith
  have hD2 : ∀ᶠ n : ℕ in atTop,
      ‖((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)‖ ≤ C * (n : ℝ) ^ (-(excess a b).re) := by
    filter_upwards [hev, eventually_ge_atTop 1] with n h hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < (n : ℝ) ^ (excess a b).re := Real.rpow_pos_of_pos hnpos _
    rw [norm_mul, Complex.norm_natCast, Real.rpow_neg hnpos.le, ← div_eq_mul_inv,
      le_div_iff₀ hpos]
    calc ((n + 1 : ℕ) : ℝ) * ‖hypTerm a b (n + 1)‖ * (n : ℝ) ^ (excess a b).re
        = ‖hypTerm a b (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ (excess a b).re) := by ring
      _ ≤ C := h
  refine ⟨?_, ?_⟩
  · have hg : Summable (fun n : ℕ => C * ((n : ℝ) ^ (1 + (excess a b).re))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left C
    exact (summable_nat_add_iff 1).mp (Summable.of_norm_bounded_eventually_nat hg hD1)
  · have h0 : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(excess a b).re)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul C
      rw [mul_zero] at this
      exact this
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)) atTop (𝓝 0) :=
      squeeze_zero_norm' hD2 h0
    exact (tendsto_add_atTop_iff_nat 1).mp h1

theorem telescope (t : ℕ → ℂ)
    (hg : Summable (fun n : ℕ => (n : ℂ) * t n - ((n + 1 : ℕ) : ℂ) * t (n + 1)))
    (hlim : Tendsto (fun n : ℕ => (n : ℂ) * t n) atTop (𝓝 0)) :
    ∑' n : ℕ, ((n : ℂ) * t n - ((n + 1 : ℕ) : ℂ) * t (n + 1)) = 0 := by
  have hs := hg.hasSum.tendsto_sum_nat
  have hc : Tendsto (fun _ : ℕ => ((0 : ℕ) : ℂ) * t 0) atTop (𝓝 (((0 : ℕ) : ℂ) * t 0)) :=
    tendsto_const_nhds
  have h3 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
      ((i : ℂ) * t i - ((i + 1 : ℕ) : ℂ) * t (i + 1))) atTop (𝓝 (((0 : ℕ) : ℂ) * t 0 - 0)) :=
    (hc.sub hlim).congr (fun N => (Finset.sum_range_sub' (fun i => (i : ℂ) * t i) N).symm)
  have h4 := tendsto_nhds_unique hs h3
  rw [h4]
  simp

-- Newton expansion

theorem newton : ∀ (q : ℕ) (b : Fin q → ℂ) (Q : Polynomial ℂ), (Q = 0 ∨ Q.natDegree < q) →
    ∀ x : ℂ, Q.eval x = ∑ k : Fin q, (newtonCoeffs (List.ofFn b) Q).getD k.val 0 *
      ∏ j : Fin q, (if j < k then x + b j else 1)
  | 0, b, Q, hQ, x => by
    rcases hQ with h | h
    · subst h; simp
    · exact absurd h (Nat.not_lt_zero _)
  | q + 1, b, Q, hQ, x => by
    have hcons : newtonCoeffs (List.ofFn b) Q = Q.eval (-b 0) ::
        newtonCoeffs (List.ofFn (fun i : Fin q => b i.succ))
          ((Q - Polynomial.C (Q.eval (-b 0))) /ₘ (Polynomial.X + Polynomial.C (b 0))) := by
      rw [List.ofFn_succ]; rfl
    generalize hc : Q.eval (-b 0) = c at hcons
    generalize hQ1 : (Q - Polynomial.C c) /ₘ (Polynomial.X + Polynomial.C (b 0)) = Q₁ at hcons
    have hXb : (Polynomial.X + Polynomial.C (b 0) : Polynomial ℂ) =
        Polynomial.X - Polynomial.C (-b 0) := by
      rw [map_neg, sub_neg_eq_add]
    have hdiv : (Polynomial.X + Polynomial.C (b 0)) * Q₁ = Q - Polynomial.C c := by
      rw [← hQ1, hXb]
      apply Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, hc, sub_self]
    have hdeg : Q₁ = 0 ∨ Q₁.natDegree < q := by
      by_cases h1 : Q₁ = 0
      · exact Or.inl h1
      · right
        have hQd : Q.natDegree < q + 1 := by
          rcases hQ with h | h
          · rw [h, Polynomial.natDegree_zero]; omega
          · exact h
        have hd : ((Polynomial.X + Polynomial.C (b 0)) * Q₁).natDegree = 1 + Q₁.natDegree := by
          rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero _) h1,
            Polynomial.natDegree_X_add_C]
        rw [hdiv, Polynomial.natDegree_sub_C] at hd
        omega
    have heval : Q.eval x = c + (x + b 0) * Q₁.eval x := by
      have h2 := congrArg (Polynomial.eval x) hdiv
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_C] at h2
      linear_combination -h2
    have h0 : ∏ j : Fin (q + 1), (if j < (0 : Fin (q + 1)) then x + b j else 1) = 1 :=
      Finset.prod_eq_one (fun j _ => if_neg (Fin.not_lt_zero j))
    have hs : ∀ k : Fin q, ∏ j : Fin (q + 1), (if j < k.succ then x + b j else 1) =
        (x + b 0) * ∏ j : Fin q, (if j < k then x + b j.succ else 1) := by
      intro k
      rw [Fin.prod_univ_succ, if_pos (Fin.succ_pos k)]
      simp only [Fin.succ_lt_succ_iff]
    rw [heval, hcons, newton q (fun i => b i.succ) Q₁ hdeg x, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, h0, mul_one, Fin.val_succ,
      List.getD_cons_succ, hs, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)

theorem monic_sub_deg {M A : Polynomial ℂ} {d : ℕ} (hd : 1 ≤ d) (hM : M.Monic) (hA : A.Monic)
    (hMd : M.natDegree = d) (hAd : A.natDegree = d) (hn : M.nextCoeff = A.nextCoeff) :
    M - A = 0 ∨ (M - A).natDegree < d - 1 := by
  have e1 := Polynomial.nextCoeff_of_natDegree_pos (show 0 < M.natDegree by omega)
  have e2 := Polynomial.nextCoeff_of_natDegree_pos (show 0 < A.natDegree by omega)
  have f1 := hM.coeff_natDegree
  have f2 := hA.coeff_natDegree
  rw [hMd] at e1 f1
  rw [hAd] at e2 f2
  have hc : ∀ N, d - 1 ≤ N → (M - A).coeff N = 0 := by
    intro N hN
    rw [Polynomial.coeff_sub]
    rcases Nat.lt_or_ge d N with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := M) (n := N) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := A) (n := N) (by omega), sub_zero]
    · rcases Nat.lt_or_ge N d with h' | h'
      · have hN' : N = d - 1 := by omega
        rw [hN', ← e1, ← e2, hn, sub_self]
      · have hN' : N = d := by omega
        rw [hN', f1, f2, sub_self]
  by_cases h0 : M - A = 0
  · exact Or.inl h0
  · right
    by_contra hlt
    push_neg at hlt
    have h5 := hc _ hlt
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at h5
    exact h0 h5

theorem excessPoly_deg (hp : 1 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) :
    excessPoly a b = 0 ∨ (excessPoly a b).natDegree < p - 1 := by
  have hm1 : (∏ j : Fin (p - 1), (Polynomial.X + Polynomial.C (b j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C (b j))
  have hM : ((Polynomial.X - Polynomial.C (excess a b)) *
      ∏ j : Fin (p - 1), (Polynomial.X + Polynomial.C (b j))).Monic :=
    (Polynomial.monic_X_sub_C _).mul hm1
  have hA : (∏ i : Fin p, (Polynomial.X + Polynomial.C (a i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (a i))
  have hMd : ((Polynomial.X - Polynomial.C (excess a b)) *
      ∏ j : Fin (p - 1), (Polynomial.X + Polynomial.C (b j))).natDegree = p := by
    rw [(Polynomial.monic_X_sub_C _).natDegree_mul hm1, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C (b j))]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hAd : (∏ i : Fin p, (Polynomial.X + Polynomial.C (a i))).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (a i))]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hMn : ((Polynomial.X - Polynomial.C (excess a b)) *
      ∏ j : Fin (p - 1), (Polynomial.X + Polynomial.C (b j))).nextCoeff = ∑ i, a i := by
    rw [(Polynomial.monic_X_sub_C _).nextCoeff_mul hm1, Polynomial.nextCoeff_X_sub_C,
      Polynomial.Monic.nextCoeff_prod _ _ (fun j _ => Polynomial.monic_X_add_C (b j))]
    simp only [Polynomial.nextCoeff_X_add_C]
    unfold excess
    ring
  have hAn : (∏ i : Fin p, (Polynomial.X + Polynomial.C (a i))).nextCoeff = ∑ i, a i := by
    rw [Polynomial.Monic.nextCoeff_prod _ _ (fun i _ => Polynomial.monic_X_add_C (a i))]
    simp only [Polynomial.nextCoeff_X_add_C]
  have h := monic_sub_deg hp hM hA hMd hAd (hMn.trans hAn.symm)
  exact h

-- The one-step identity, term by term

theorem term_identity (hp : 2 ≤ p) (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (n : ℕ) :
    ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
        hypTerm a (shiftTail k b) n =
      ((n : ℂ) - excess a b) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1) := by
  have hP : (∏ j : Fin (p - 1), ((n : ℂ) + b j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by rw [add_comm]; exact hb j n)
  have hQ : (excessPoly a b).eval (n : ℂ) =
      ((n : ℂ) - excess a b) * (∏ j : Fin (p - 1), ((n : ℂ) + b j)) -
        ∏ i : Fin p, ((n : ℂ) + a i) := by
    simp only [excessPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add]
  have hN := newton (p - 1) b (excessPoly a b) (excessPoly_deg (by omega) a b) (n : ℂ)
  have hR7 : ∀ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
        hypTerm a (shiftTail k b) n * (∏ j : Fin (p - 1), ((n : ℂ) + b j)) =
      stepCoeff a b k * (∏ j : Fin (p - 1), if j < k then (n : ℂ) + b j else 1) *
        hypTerm a b n := by
    intro k
    have hR3 : (∏ j, pochhammer (shiftTail k b j) n) *
        (∏ j : Fin (p - 1), if k ≤ j then b j else 1) =
        (∏ j, pochhammer (b j) n) * ∏ j : Fin (p - 1), if k ≤ j then (n : ℂ) + b j else 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases h : k ≤ j
      · simp only [shiftTail, if_pos h]
        rw [poch_shift, add_comm (b j)]
      · simp only [shiftTail, if_neg h]
    have hR4 : (∏ j : Fin (p - 1), if j < k then (n : ℂ) + b j else 1) *
        (∏ j : Fin (p - 1), if k ≤ j then (n : ℂ) + b j else 1) =
        ∏ j : Fin (p - 1), ((n : ℂ) + b j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases h : j < k
      · rw [if_pos h, if_neg (not_le.mpr h), mul_one]
      · rw [if_neg h, if_pos (not_lt.mp h), one_mul]
    exact alg_R7 hR4 (alg_R6 (hyp_mul a hb n) (hyp_mul a (nonPole_shift hb k) n) hR3
      (mul_ne_zero (pB_ne hb n) (fact_ne n))) (D_ne hb k)
  have hsum : (∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
      hypTerm a (shiftTail k b) n) * (∏ j : Fin (p - 1), ((n : ℂ) + b j)) =
      hypTerm a b n * (excessPoly a b).eval (n : ℂ) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun k _ => hR7 k), hN, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by unfold stepCoeff; ring)
  exact alg_final hP hsum hQ (hyp_rec a hb n)

-- Item 4: the one-step identity for the sums

theorem part4 (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b)
    (hs : 0 < (excess a b).re) : pFq1 a b = analyticContinuation 1 a b := by
  have hs0 : excess a b ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  obtain ⟨ht, hlim⟩ := hyp_summable_lim (by omega) a hb hs
  have hT : ∀ k : Fin (p - 1), Summable (hypTerm a (shiftTail k b)) := fun k =>
    (hyp_summable_lim (by omega) a (nonPole_shift hb k) (by linarith [re_shift a b k])).1
  have hW : Summable (fun n : ℕ => ∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
        hypTerm a (shiftTail k b) n) :=
    summable_sum (fun k _ => (hT k).mul_left _)
  have hg : Summable (fun n : ℕ =>
      (n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)) :=
    (hW.add (ht.mul_left (excess a b))).congr (fun n => by rw [term_identity hp a hb n]; ring)
  have htele := telescope (hypTerm a b) hg hlim
  have hX : ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
      pFq1 a (shiftTail k b) = -(excess a b) * pFq1 a b := by
    calc _ = ∑ k : Fin (p - 1), ∑' n : ℕ,
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
            hypTerm a (shiftTail k b) n :=
          Finset.sum_congr rfl (fun k _ => ((hT k).tsum_mul_left _).symm)
      _ = ∑' n : ℕ, ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
            hypTerm a (shiftTail k b) n :=
          (Summable.tsum_finsetSum (fun k _ => (hT k).mul_left _)).symm
      _ = ∑' n : ℕ, (((n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)) -
            excess a b * hypTerm a b n) :=
          tsum_congr (fun n => by rw [term_identity hp a hb n]; ring)
      _ = -(excess a b) * pFq1 a b := by
          rw [hg.tsum_sub (ht.mul_left _), htele, ht.tsum_mul_left]
          unfold pFq1
          ring
  have h1 : analyticContinuation 1 a b = -(1 / excess a b) *
      ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
        pFq1 a (shiftTail k b) := rfl
  rw [h1, hX]
  linear_combination (-(pFq1 a b)) * (inv_mul_cancel₀ hs0)

-- Item 5

theorem part5a (hp : 2 ≤ p) (a : Fin p → ℂ) : ∀ (m : ℕ) (b : Fin (p - 1) → ℂ), NonPole b →
    0 < (excess a b).re → analyticContinuation m a b = pFq1 a b
  | 0, _, _, _ => rfl
  | m + 1, b, hb, hs => by
    have h1 : analyticContinuation (m + 1) a b = -(1 / excess a b) *
        ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
          analyticContinuation m a (shiftTail k b) := rfl
    have h2 : analyticContinuation 1 a b = -(1 / excess a b) *
        ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
          pFq1 a (shiftTail k b) := rfl
    rw [h1, part4 hp a b hb hs, h2]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [part5a hp a m (shiftTail k b) (nonPole_shift hb k) (by linarith [re_shift a b k])]

theorem part5b (hp : 2 ≤ p) (a : Fin p → ℂ) : ∀ (m : ℕ) (b : Fin (p - 1) → ℂ),
    ValidDomain (m + 1) a b → -(m : ℝ) < (excess a b).re →
    analyticContinuation (m + 1) a b = analyticContinuation m a b
  | 0, b, hv, hs => by
    obtain ⟨hb, _, _⟩ := hv
    have hs' : 0 < (excess a b).re := by simpa using hs
    exact (part4 hp a b hb hs').symm
  | m + 1, b, hv, hs => by
    have h1 : analyticContinuation (m + 1 + 1) a b = -(1 / excess a b) *
        ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
          analyticContinuation (m + 1) a (shiftTail k b) := rfl
    have h2 : analyticContinuation (m + 1) a b = -(1 / excess a b) *
        ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
          analyticContinuation m a (shiftTail k b) := rfl
    rw [h1, h2]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    obtain ⟨hb, _, hne⟩ := hv
    have hs' : -((m : ℝ) + 1) < (excess a b).re := by exact_mod_cast hs
    obtain ⟨d, hd1, hes⟩ := shift_nat a b k
    have hre' : (excess a (shiftTail k b)).re = (excess a b).re + d := by
      rw [hes, Complex.add_re, Complex.natCast_re]
    have hd1' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
    have hv' : ValidDomain (m + 1) a (shiftTail k b) := by
      refine ⟨nonPole_shift hb k, ?_, ?_⟩
      · rw [hre']
        push_cast
        linarith
      · intro r _
        rw [hes]
        rcases Nat.lt_or_ge (d + r) (m + 1 + 1) with h | h
        · intro h0
          apply hne (d + r) h
          push_cast
          linear_combination h0
        · intro h0
          have h3 := congrArg Complex.re h0
          rw [Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.natCast_re,
            Complex.zero_re] at h3
          have h4 : ((m + 1 + 1 : ℕ) : ℝ) ≤ ((d + r : ℕ) : ℝ) := Nat.cast_le.mpr h
          push_cast at h4
          linarith
    have hm' : -((m : ℕ) : ℝ) < (excess a (shiftTail k b)).re := by
      rw [hre']
      linarith
    rw [part5b hp a m (shiftTail k b) hv' hm']

-- Item 1

theorem ev_zero_iff (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) :
    Evaluable a 0 b ↔ NonPole b ∧ Summable (hypTerm a b) := Iff.rfl

theorem ev_succ_iff (a : Fin p → ℂ) (m : ℕ) (b : Fin (p - 1) → ℂ) :
    Evaluable a (m + 1) b ↔ (NonPole b ∧ excess a b ≠ 0 ∧ ∀ k : Fin (p - 1),
      (∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) ≠ 0 ∧
      Evaluable a m (shiftTail k b)) := Iff.rfl

theorem eval_aux (hp : 2 ≤ p) (a : Fin p → ℂ) : ∀ (j : ℕ) (b : Fin (p - 1) → ℂ), NonPole b →
    (∀ n : ℕ, excess a b + (n : ℂ) ≠ 0) → -(j : ℝ) < (excess a b).re → Evaluable a j b
  | 0, b, hb, _, hs =>
    (ev_zero_iff a b).mpr ⟨hb, (hyp_summable_lim (by omega) a hb (by simpa using hs)).1⟩
  | j + 1, b, hb, hn, hs => by
    refine (ev_succ_iff a j b).mpr ⟨hb, by simpa using hn 0, fun k => ⟨D_ne hb k, ?_⟩⟩
    obtain ⟨d, hd1, hes⟩ := shift_nat a b k
    have hre' : (excess a (shiftTail k b)).re = (excess a b).re + d := by
      rw [hes, Complex.add_re, Complex.natCast_re]
    have hd1' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
    have hs' : -((j : ℝ) + 1) < (excess a b).re := by exact_mod_cast hs
    refine eval_aux hp a j (shiftTail k b) (nonPole_shift hb k) (fun n => ?_)
      (by rw [hre']; linarith)
    rw [hes]
    have h5 := hn (d + n)
    push_cast at h5
    intro h0
    apply h5
    linear_combination h0

theorem part1 (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b)
    (hn : ∀ n : ℕ, excess a b + (n : ℂ) ≠ 0) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → Evaluable a j b := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have hs0 : excess a b ≠ 0 := by simpa using hn 0
    refine ⟨1, fun j hj => ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (ev_succ_iff a j' b).mpr ⟨hb, hs0, fun k => absurd k.isLt (by omega)⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt (-(excess a b).re)
    refine ⟨m, fun j hj => ?_⟩
    have hj' : -(j : ℝ) < (excess a b).re := by
      have : (m : ℝ) ≤ j := Nat.cast_le.mpr hj
      linarith
    exact eval_aux hp a j b hb hn hj'

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_51123.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a b hb hn
    exact Sol.part1 a b hb hn
  · intro p hp a b hb hs
    exact (Sol.hyp_summable_lim (by omega) a hb hs).1
  · intro p a b k
    exact ⟨Sol.excess_shift a b k, by have := k.isLt; omega⟩
  · intro p hp a b hb hs
    exact Sol.part4 hp a b hb hs
  · intro p hp m a b
    exact ⟨Sol.part5a hp a m b, Sol.part5b hp a m b⟩
  · intro m a b
    exact ⟨Sol.part5a (p := 4) (by norm_num) a m b, Sol.part5b (p := 4) (by norm_num) a m b⟩
