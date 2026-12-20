import OMAStatements.S_mo_312514
import Mathlib

open Polynomial

namespace Sol

variable {K : Type} [Field K]

theorem simple_root {P : K[X]} {r : K} (h0 : P.eval r = 0) (h1 : (derivative P).eval r ≠ 0) :
    ∃ U : K[X], P = (X - C r) * U ∧ U.eval r ≠ 0 := by
  have hm : (X - C r) * (P /ₘ (X - C r)) = P := mul_divByMonic_eq_iff_isRoot.2 h0
  refine ⟨P /ₘ (X - C r), hm.symm, fun hU => h1 ?_⟩
  rw [← hm, derivative_mul]
  simp [hU]

theorem order_one {H : K[X]} {r : K} (h : (derivative H).eval r ≠ 0) :
    OMA.S_mo_312514.orderAt H r 1 := by
  obtain ⟨U, hU, hUr⟩ := simple_root (P := H - C (H.eval r)) (r := r)
    (by rw [eval_sub, eval_C, sub_self]) (by rw [derivative_sub, derivative_C, sub_zero]; exact h)
  exact ⟨U, by rw [hU, pow_one], hUr⟩

theorem geom_factor (r : K) (m : ℕ) :
    (X - C r) * (∑ i ∈ Finset.range m, (X : K[X]) ^ i * C r ^ (m - 1 - i)) = X ^ m - C (r ^ m) := by
  rw [mul_comm (X - C r), geom_sum₂_mul, C_pow]

theorem geom_eval (r : K) (m : ℕ) :
    (∑ i ∈ Finset.range m, (X : K[X]) ^ i * C r ^ (m - 1 - i)).eval r = (m : K) * r ^ (m - 1) := by
  rw [eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_X, eval_C]
  exact geom_sum₂_self r m

theorem branch_eval (n : ℕ) (b r : K) :
    (OMA.S_mo_312514.branchPoly n b).eval r = (r ^ n + b) ^ n := by
  unfold OMA.S_mo_312514.branchPoly
  rw [eval_pow, eval_add, eval_pow, eval_X, eval_C]

theorem branch_deriv (n : ℕ) (b : K) :
    derivative (OMA.S_mo_312514.branchPoly n b) =
      C (n : K) * (X ^ n + C b) ^ (n - 1) * (C (n : K) * X ^ (n - 1)) := by
  unfold OMA.S_mo_312514.branchPoly
  rw [derivative_pow, derivative_add, derivative_X_pow, derivative_C, add_zero]

theorem branch_deriv_ne [CharZero K] {n : ℕ} (hn : n ≠ 0) {b r : K} (hr0 : r ≠ 0)
    (hrb : r ^ n + b ≠ 0) : (derivative (OMA.S_mo_312514.branchPoly n b)).eval r ≠ 0 := by
  rw [branch_deriv]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  exact mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero _ hrb)) (mul_ne_zero hn0 (pow_ne_zero _ hr0))

theorem coord_ne_zero {a d : K} (hd1 : d ≠ 1) (hda : d ≠ a) :
    OMA.S_mo_312514.coord a d ≠ 0 := by
  unfold OMA.S_mo_312514.coord
  exact div_ne_zero (sub_ne_zero.2 hda) (sub_ne_zero.2 hd1)

theorem coord_solve {a d x : K} (ha1 : a ≠ 1) (hd1 : d ≠ 1)
    (h : OMA.S_mo_312514.coord a d * (x - 1) = x - a) : x = d := by
  unfold OMA.S_mo_312514.coord at h
  have hd' : d - 1 ≠ 0 := sub_ne_zero.2 hd1
  have h' : (d - a) * (x - 1) = (x - a) * (d - 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff hd'] at h
    exact h
  have ha' : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
  have h2 : (x - d) * (1 - a) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linear_combination h3
  · exact absurd h3 ha'

theorem clause1 [CharZero K] [DecidableEq K] {n : ℕ} (hn : 5 ≤ n) {a b d : K}
    (ha : a ^ n = 1) (hd : d ^ n = 1) (ha1 : a ≠ 1) (hd1 : d ≠ 1) (hda : d ≠ a)
    (hb : b ^ n = OMA.S_mo_312514.coord a d) (r : K) :
    ∃ e, OMA.S_mo_312514.orderAt (OMA.S_mo_312514.branchPoly n b) r e ∧
      (e = 1 ∨ (e = n ∧ ((OMA.S_mo_312514.branchPoly n b).eval r = 0 ∨
        (OMA.S_mo_312514.branchPoly n b).eval r = OMA.S_mo_312514.coord a d))) ∧
      ∀ x y : K, x ^ n + y ^ n = 1 →
        (OMA.S_mo_312514.branchPoly n b).eval r * (x - 1) = x - a →
        e / Nat.gcd e (if y = 0 then n else 1) = 1 := by
  have hn' : n ≠ 0 := by omega
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn'
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply coord_ne_zero hd1 hda
    rw [← hb]
    exact zero_pow hn'
  have hy : ∀ x y : K, x ^ n + y ^ n = 1 → x ^ n = 1 → y = 0 := by
    intro x y h1 h2
    have h3 : y ^ n = 0 := by
      rw [h2] at h1
      linear_combination h1
    exact (pow_eq_zero_iff hn').1 h3
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨n, ⟨∑ i ∈ Finset.range n, (X ^ n + C b) ^ i * C b ^ (n - 1 - i), ?_, ?_⟩,
      Or.inr ⟨rfl, Or.inr ?_⟩, ?_⟩
    · have key := geom_sum₂_mul (X ^ n + C b : K[X]) (C b) n
      rw [add_sub_cancel_right] at key
      rw [branch_eval, zero_pow hn', zero_add, C_0, sub_zero, C_pow]
      unfold OMA.S_mo_312514.branchPoly
      rw [← key]
      exact mul_comm _ _
    · rw [eval_finsetSum]
      simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_pow hn', zero_add]
      rw [geom_sum₂_self]
      exact mul_ne_zero hn0 (pow_ne_zero _ hb0)
    · rw [branch_eval, zero_pow hn', zero_add, hb]
    · intro x y h1 h2
      rw [branch_eval, zero_pow hn', zero_add, hb] at h2
      have hx : x = d := coord_solve ha1 hd1 h2
      have hy0 : y = 0 := hy x y h1 (by rw [hx]; exact hd)
      rw [if_pos hy0, Nat.gcd_self, Nat.div_self (show 0 < n by omega)]
  · by_cases hrb : r ^ n + b = 0
    · have hbr : b = -(r ^ n) := by linear_combination hrb
      have hX : (X ^ n + C b : K[X]) =
          (X - C r) * (∑ i ∈ Finset.range n, (X : K[X]) ^ i * C r ^ (n - 1 - i)) := by
        rw [geom_factor, hbr, map_neg, sub_eq_add_neg]
      refine ⟨n, ⟨(∑ i ∈ Finset.range n, (X : K[X]) ^ i * C r ^ (n - 1 - i)) ^ n, ?_, ?_⟩,
        Or.inr ⟨rfl, Or.inl ?_⟩, ?_⟩
      · rw [branch_eval, hrb, zero_pow hn', C_0, sub_zero]
        unfold OMA.S_mo_312514.branchPoly
        rw [hX, mul_pow]
      · rw [eval_pow, geom_eval]
        exact pow_ne_zero _ (mul_ne_zero hn0 (pow_ne_zero _ hr0))
      · rw [branch_eval, hrb, zero_pow hn']
      · intro x y h1 h2
        rw [branch_eval, hrb, zero_pow hn', zero_mul] at h2
        have hx : x = a := by linear_combination -h2
        have hy0 : y = 0 := hy x y h1 (by rw [hx]; exact ha)
        rw [if_pos hy0, Nat.gcd_self, Nat.div_self (show 0 < n by omega)]
    · refine ⟨1, order_one (branch_deriv_ne hn' hr0 hrb), Or.inl rfl, ?_⟩
      intro x y _ _
      simp

theorem clause2 {n : ℕ} (hn : 5 ≤ n) {a b : K} (ha1 : a ≠ 1) (s t : K)
    (hst : s ≠ 0 ∨ t ≠ 0) :
    ((s ^ n + b * t ^ n) ^ n ≠ 0 ∨ t ^ (n * n) ≠ 0) ∧
    (∀ x y : K, x ^ n + y ^ n = 1 →
      (s ^ n + b * t ^ n) ^ n * (x - 1) = t ^ (n * n) * (x - a) →
      (t = 0 ↔ x = 1 ∧ y = 0)) := by
  have hn' : n ≠ 0 := by omega
  have hnn : n * n ≠ 0 := mul_ne_zero hn' hn'
  constructor
  · by_cases ht : t = 0
    · left
      rcases hst with hs | hs
      · rw [ht, zero_pow hn', mul_zero, add_zero]
        exact pow_ne_zero _ (pow_ne_zero _ hs)
      · exact absurd ht hs
    · right
      exact pow_ne_zero _ ht
  · intro x y h1 h2
    constructor
    · intro ht
      have hs : s ≠ 0 := by
        rcases hst with hs | hs
        · exact hs
        · exact absurd ht hs
      rw [ht, zero_pow hn', mul_zero, add_zero, zero_pow hnn, zero_mul] at h2
      have hx : x = 1 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (pow_ne_zero _ (pow_ne_zero _ hs))
        · linear_combination h
      refine ⟨hx, ?_⟩
      have h3 : y ^ n = 0 := by
        rw [hx, one_pow] at h1
        linear_combination h1
      exact (pow_eq_zero_iff hn').1 h3
    · rintro ⟨hx, _⟩
      rw [hx, sub_self, mul_zero] at h2
      have h3 : t ^ (n * n) = 0 := by
        rcases mul_eq_zero.1 h2.symm with h | h
        · exact h
        · exact absurd (sub_eq_zero.1 h).symm ha1
      exact (pow_eq_zero_iff hnn).1 h3

theorem clause3 {n : ℕ} (hn : n ≠ 0) (b : K) :
    ((1 + C b * X ^ n : K[X]) ^ n).eval 0 ≠ 0 := by
  rw [eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, zero_pow hn, mul_zero,
    add_zero, one_pow]
  exact one_ne_zero

theorem clause4 {n : ℕ} (hn : n ≠ 0) : (n * n) / Nat.gcd (n * n) n = n := by
  rw [Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

theorem deriv_P (H : K[X]) (a : K) (n : ℕ) :
    derivative ((H - 1) ^ n - (H - C a) ^ n) =
      C (n : K) * (H - 1) ^ (n - 1) * derivative H -
        C (n : K) * (H - C a) ^ (n - 1) * derivative H := by
  simp only [derivative_sub, derivative_pow, derivative_one, derivative_C, sub_zero]

theorem clause5 [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 5 ≤ n) {a d c b : K}
    (hc : c ^ n = 1) (ha1 : a ≠ 1) (hd1 : d ≠ 1) (hc1 : c ≠ 1) (hca : c ≠ a) (hcd : c ≠ d)
    (hb : b ^ n = OMA.S_mo_312514.coord a d) :
    ∃ (r : K) (U : K[X]), (OMA.S_mo_312514.branchPoly n b - 1) ^ n -
      (OMA.S_mo_312514.branchPoly n b - C a) ^ n = (X - C r) * U ∧ U.eval r ≠ 0 := by
  have hn' : n ≠ 0 := by omega
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn'
  have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (OMA.S_mo_312514.coord a c)
    (Nat.pos_of_ne_zero hn')
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (w - b) (Nat.pos_of_ne_zero hn')
  have hHr : (OMA.S_mo_312514.branchPoly n b).eval r = OMA.S_mo_312514.coord a c := by
    rw [branch_eval, hr, sub_add_cancel, hw]
  have hu : (c - 1) * (c - 1)⁻¹ = 1 := mul_inv_cancel₀ hc'
  have hrel : OMA.S_mo_312514.coord a c - a = c * (OMA.S_mo_312514.coord a c - 1) := by
    unfold OMA.S_mo_312514.coord
    rw [div_eq_mul_inv]
    linear_combination (-(c - a)) * hu
  have hh1 : OMA.S_mo_312514.coord a c - 1 ≠ 0 := by
    have e : OMA.S_mo_312514.coord a c - 1 = (1 - a) * (c - 1)⁻¹ := by
      unfold OMA.S_mo_312514.coord
      rw [div_eq_mul_inv]
      linear_combination hu
    rw [e]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm ha1)) (inv_ne_zero hc')
  have hh0 : OMA.S_mo_312514.coord a c ≠ 0 := coord_ne_zero hc1 hca
  have hrb : r ^ n + b ≠ 0 := by
    intro h0
    apply hh0
    rw [← hHr, branch_eval, h0, zero_pow hn']
  have hr0 : r ≠ 0 := by
    rintro rfl
    have e1 : OMA.S_mo_312514.coord a d = OMA.S_mo_312514.coord a c := by
      rw [← hb, ← hHr, branch_eval, zero_pow hn', zero_add]
    apply hcd
    apply coord_solve ha1 hd1
    rw [e1]
    unfold OMA.S_mo_312514.coord
    exact div_mul_cancel₀ (c - a) hc'
  have hD : (derivative (OMA.S_mo_312514.branchPoly n b)).eval r ≠ 0 :=
    branch_deriv_ne hn' hr0 hrb
  have hcn1 : 1 - c ^ (n - 1) ≠ 0 := by
    intro h0
    apply hc1
    have h1 : c ^ (n - 1) = 1 := (sub_eq_zero.1 h0).symm
    calc c = c ^ (n - 1) * c := by rw [h1, one_mul]
      _ = c ^ n := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      _ = 1 := hc
  have hP0 : ((OMA.S_mo_312514.branchPoly n b - 1) ^ n -
      (OMA.S_mo_312514.branchPoly n b - C a) ^ n).eval r = 0 := by
    rw [eval_sub, eval_pow, eval_pow, eval_sub, eval_sub, eval_one, eval_C, hHr, hrel, mul_pow,
      hc, one_mul, sub_self]
  have hP1 : (derivative ((OMA.S_mo_312514.branchPoly n b - 1) ^ n -
      (OMA.S_mo_312514.branchPoly n b - C a) ^ n)).eval r ≠ 0 := by
    rw [deriv_P]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_one]
    rw [hHr, hrel, mul_pow]
    intro h0
    have h2 : (n : K) * (OMA.S_mo_312514.coord a c - 1) ^ (n - 1) *
        (derivative (OMA.S_mo_312514.branchPoly n b)).eval r * (1 - c ^ (n - 1)) = 0 := by
      linear_combination h0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero _ hh1)) hD) hcn1 h2
  obtain ⟨U, hU, hUr⟩ := simple_root hP0 hP1
  exact ⟨r, U, hU, hUr⟩

theorem partA [CharZero K] {n : ℕ} (hn : 5 ≤ n) {η : K} (hη : η ^ n = 1) :
    ∃ Q : K[X], (X - C η) * Q = X ^ n - 1 ∧ Q.eval η ≠ 0 := by
  refine ⟨∑ i ∈ Finset.range n, (X : K[X]) ^ i * C η ^ (n - 1 - i), ?_, ?_⟩
  · rw [geom_factor, hη, C_1]
  · rw [geom_eval]
    have hη0 : η ≠ 0 := by
      rintro rfl
      rw [zero_pow (show n ≠ 0 by omega)] at hη
      exact zero_ne_one hη
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hη0)

theorem partB [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 5 ≤ n) :
    ∃ a d c b : K, a ^ n = 1 ∧ d ^ n = 1 ∧ c ^ n = 1 ∧
      a ≠ 1 ∧ d ≠ 1 ∧ c ≠ 1 ∧ d ≠ a ∧ c ≠ a ∧ c ≠ d ∧ b ^ n = OMA.S_mo_312514.coord a d := by
  haveI : NeZero (n : K) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hpow : ∀ k : ℕ, (ζ ^ k) ^ n = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne : ∀ i j : ℕ, i < n → j < n → i ≠ j → ζ ^ i ≠ ζ ^ j :=
    fun i j hi hj hij h => hij (hζ.pow_inj hi hj h)
  have h1 : ∀ i : ℕ, 0 < i → i < n → ζ ^ i ≠ 1 := fun i hi0 hi h => by
    apply hne i 0 hi (by omega) (by omega)
    rw [pow_zero]
    exact h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (OMA.S_mo_312514.coord (ζ ^ 1) (ζ ^ 2))
    (show 0 < n by omega)
  exact ⟨ζ ^ 1, ζ ^ 2, ζ ^ 3, b, hpow 1, hpow 2, hpow 3,
    h1 1 (by omega) (by omega), h1 2 (by omega) (by omega), h1 3 (by omega) (by omega),
    hne 2 1 (by omega) (by omega) (by omega), hne 3 1 (by omega) (by omega) (by omega),
    hne 3 2 (by omega) (by omega) (by omega), hb⟩

theorem partC [CharZero K] [IsAlgClosed K] [DecidableEq K] {n : ℕ} (hn : 5 ≤ n)
    {a d c b : K} (ha : a ^ n = 1) (hd : d ^ n = 1) (hc : c ^ n = 1)
    (ha1 : a ≠ 1) (hd1 : d ≠ 1) (hc1 : c ≠ 1) (hda : d ≠ a) (hca : c ≠ a) (hcd : c ≠ d)
    (hb : b ^ n = OMA.S_mo_312514.coord a d) : OMA.S_mo_312514.parshin n a b d := by
  have hn' : n ≠ 0 := by omega
  exact ⟨fun r => clause1 hn ha hd ha1 hd1 hda hb r,
    fun s t hst => clause2 hn ha1 s t hst, clause3 hn' b, clause4 hn',
    clause5 hn hc ha1 hd1 hc1 hca hcd hb⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_312514.main := by
  intro K _ _ _ _ n hn
  refine ⟨fun η hη => Sol.partA hn hη, Sol.partB hn, ?_⟩
  intro a d c b ha hd hc ha1 hd1 hc1 hda hca hcd hb
  exact Sol.partC hn ha hd hc ha1 hd1 hc1 hda hca hcd hb
