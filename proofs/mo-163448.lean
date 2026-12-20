import OMAStatements.S_mo_163448
import Mathlib

open Polynomial Finset

namespace Sol

open OMA.S_mo_163448

theorem ap_add {d : ℕ} (f g : AddMonoid.End (Lattice d)) (y : Lattice d) (i : Fin d) :
    (f + g) y i = f y i + g y i := rfl

theorem ap_sub {d : ℕ} (f g : AddMonoid.End (Lattice d)) (y : Lattice d) (i : Fin d) :
    (f - g) y i = f y i - g y i := rfl

theorem ap_neg {d : ℕ} (f : AddMonoid.End (Lattice d)) (y : Lattice d) (i : Fin d) :
    (-f) y i = -(f y i) := rfl

theorem ap_mul {d : ℕ} (f g : AddMonoid.End (Lattice d)) (y : Lattice d) :
    (f * g) y = f (g y) := rfl

theorem ap_one {d : ℕ} (y : Lattice d) (i : Fin d) :
    (1 : AddMonoid.End (Lattice d)) y i = y i := rfl

theorem ap_natCast {d : ℕ} (k : ℕ) (y : Lattice d) (i : Fin d) :
    (k : AddMonoid.End (Lattice d)) y i = (k : ℤ) * y i := rfl

theorem ap_intCast {d : ℕ} (k : ℤ) (y : Lattice d) (i : Fin d) :
    (k : AddMonoid.End (Lattice d)) y i = k * y i := rfl

/-- Descent: a property that always passes to a `c`-th part, `|c| ≥ 2`, holds only at `0`. -/
theorem descent {d : ℕ} (P : Lattice d → Prop) (c : ℤ) (hc : 2 ≤ c.natAbs)
    (h : ∀ x, P x → ∃ y, P y ∧ ∀ i, x i = c * y i) : ∀ x, P x → x = 0 := by
  have key : ∀ j : ℕ, ∀ x, P x → ∃ y : Lattice d, ∀ i, x i = c ^ j * y i := by
    intro j
    induction j with
    | zero => intro x _; exact ⟨x, fun i => by simp⟩
    | succ j ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := h x hx
      obtain ⟨z, hz⟩ := ih y hy
      exact ⟨z, fun i => by rw [hxy i, hz i]; ring⟩
  intro x hx
  funext i
  obtain ⟨y, hy⟩ := key (x i).natAbs x hx
  have hdvd : c ^ (x i).natAbs ∣ x i := ⟨y i, hy i⟩
  show x i = 0
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  rw [Int.natAbs_pow]
  calc (x i).natAbs < 2 ^ (x i).natAbs := Nat.lt_two_pow_self
    _ ≤ c.natAbs ^ (x i).natAbs := Nat.pow_le_pow_left hc _

/-- `T ≡ 1 (mod n)` gives `T = 1 + n A` with `A` additive. -/
theorem exists_A {d : ℕ} (T : AddMonoid.End (Lattice d)) (n : ℤ) (hn : n ≠ 0)
    (hT : level T n) :
    ∃ A : AddMonoid.End (Lattice d), ∀ y i, T y i = y i + n * A y i := by
  have hdvd : ∀ (y : Lattice d) (i : Fin d), n ∣ T y i - y i := by
    intro y i
    obtain ⟨z, hz⟩ := hT y
    exact ⟨z i, hz i⟩
  refine ⟨AddMonoidHom.mk' (fun y i => (T y i - y i) / n) ?_, ?_⟩
  · intro a b
    funext i
    simp only [map_add, Pi.add_apply]
    rw [show T a i + T b i - (a i + b i) = (T a i - a i) + (T b i - b i) by ring]
    exact Int.add_ediv_of_dvd_left (hdvd a i)
  · intro y i
    show T y i = y i + n * ((T y i - y i) / n)
    rw [Int.mul_ediv_cancel' (hdvd y i)]
    ring

/-- Expansion of `∑_{i<N} (1 + n X)^i` to second order in `n`. -/
theorem poly_aux (n : ℤ) : ∀ N : ℕ, ∃ Q R : ℤ[X],
    (1 + (n : ℤ[X]) * X) ^ N = 1 + (N : ℤ[X]) * (n : ℤ[X]) * X + (n : ℤ[X]) ^ 2 * Q ∧
    ∑ i ∈ range N, (1 + (n : ℤ[X]) * X) ^ i =
      (N : ℤ[X]) + (n : ℤ[X]) * (((∑ i ∈ range N, i : ℕ) : ℤ[X]) * X + (n : ℤ[X]) * R) := by
  intro N
  induction N with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨Q, R, hQ, hR⟩ := ih
    refine ⟨(N : ℤ[X]) * X ^ 2 + Q * (1 + (n : ℤ[X]) * X), R + Q, ?_, ?_⟩
    · rw [pow_succ, hQ]
      push_cast
      ring
    · rw [Finset.sum_range_succ, hR, hQ]
      simp only [Finset.sum_range_succ]
      push_cast
      ring

/-- Level-`n` structure is stable under powers. -/
theorem level_pow {d : ℕ} (T : AddMonoid.End (Lattice d)) (n : ℤ) (hT : level T n) :
    ∀ j : ℕ, level (T ^ j) n := by
  unfold level at hT ⊢
  intro j
  induction j with
  | zero =>
    intro x
    exact ⟨0, fun i => by rw [pow_zero, ap_one]; simp⟩
  | succ j ih =>
    intro x
    obtain ⟨y1, hy1⟩ := ih (T x)
    obtain ⟨y2, hy2⟩ := hT x
    refine ⟨y1 + y2, fun i => ?_⟩
    rw [pow_succ, ap_mul, Pi.add_apply, mul_add, ← hy1 i, ← hy2 i]
    ring

/-- The kernel of `∑_{i<p} T^i` is trivial when `T = 1 + n A`, `n ≥ 3`, `p` prime. -/
theorem core {d : ℕ} (A S : AddMonoid.End (Lattice d)) (n : ℤ) (hn : 3 ≤ n) (p : ℕ)
    (hp : p.Prime) (R : ℤ[X])
    (hS : S = aeval A ((p : ℤ[X]) + (n : ℤ[X]) *
      (((∑ i ∈ range p, i : ℕ) : ℤ[X]) * X + (n : ℤ[X]) * R))) :
    ∀ x : Lattice d, S x = 0 → x = 0 := by
  intro x hx
  have hcl : ∀ (q : ℤ[X]) (y : Lattice d), S y = 0 → S (aeval A q y) = 0 := by
    intro q y hy
    have hc : S * aeval A q = aeval A q * S := by
      rw [hS]
      exact ((Commute.all _ q).map (aeval A)).eq
    have h2 : (S * aeval A q) y = (aeval A q * S) y := by rw [hc]
    rw [ap_mul, ap_mul, hy, map_zero] at h2
    exact h2
  have hlin : ∀ y : Lattice d, S y = 0 → ∀ i, (p : ℤ) * y i +
      n * (((∑ i ∈ range p, i : ℕ) : ℤ) * A y i + n * aeval A R y i) = 0 := by
    intro y hy i
    have h := congrFun hy i
    rw [hS] at h
    simp only [map_add, map_mul, map_natCast, map_intCast, aeval_X, ap_add, ap_mul,
      ap_natCast, ap_intCast, Pi.zero_apply] at h
    exact h
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hpn : (p : ℤ) ∣ n
  · obtain ⟨n', rfl⟩ := hpn
    have hn'pos : 0 < n' := by
      by_contra hneg
      push_neg at hneg
      have : (p : ℤ) * n' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    rcases (show n' = 1 ∨ 2 ≤ n' by omega) with h1 | h2
    · subst h1
      have hp3 : 3 ≤ p := by
        have : (3 : ℤ) ≤ p := by linarith
        exact_mod_cast this
      obtain ⟨b, hb⟩ := hp.odd_of_ne_two (by omega)
      have hs : (∑ i ∈ range p, i) = p * b := by
        have h2 := Finset.sum_range_id_mul_two p
        have h3 : p * (p - 1) = p * b * 2 := by
          rw [hb, Nat.add_sub_cancel]
          ring
        exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (h2.trans h3)
      have hcp : 2 ≤ (p : ℤ).natAbs := by
        have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ p by positivity)
        omega
      refine descent (fun y => S y = 0) (p : ℤ) hcp ?_ x hx
      intro y hy
      refine ⟨aeval A (-((b : ℤ[X]) * X + R)) y, hcl _ y hy, fun i => ?_⟩
      have h := hlin y hy i
      rw [hs] at h
      push_cast at h
      simp only [map_neg, map_add, map_mul, map_natCast, aeval_X, ap_neg, ap_add, ap_mul,
        ap_natCast]
      have h2 : (p : ℤ) * (y i + p * ((b : ℤ) * A y i + aeval A R y i)) = 0 := by
        linear_combination h
      have h3 := (mul_eq_zero.mp h2).resolve_left hp0
      linear_combination h3
    · have hcn : 2 ≤ n'.natAbs := by
        have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ n' by omega)
        omega
      refine descent (fun y => S y = 0) n' hcn ?_ x hx
      intro y hy
      refine ⟨aeval A (-(((∑ i ∈ range p, i : ℕ) : ℤ[X]) * X +
        (((p : ℤ) * n' : ℤ) : ℤ[X]) * R)) y, hcl _ y hy, fun i => ?_⟩
      have h := hlin y hy i
      simp only [map_neg, map_add, map_mul, map_natCast, map_intCast, aeval_X, ap_neg, ap_add,
        ap_mul, ap_natCast, ap_intCast]
      have h2 : (p : ℤ) * (y i + n' * (((∑ i ∈ range p, i : ℕ) : ℤ) * A y i +
          ((p : ℤ) * n') * aeval A R y i)) = 0 := by
        linear_combination h
      have h3 := (mul_eq_zero.mp h2).resolve_left hp0
      linear_combination h3
  · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨u, v, huv⟩ := (hpZ.coprime_iff_not_dvd).mpr hpn
    have hcn : 2 ≤ n.natAbs := by
      have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ n by omega)
      omega
    refine descent (fun y => S y = 0) n hcn ?_ x hx
    intro y hy
    refine ⟨aeval A ((v : ℤ[X]) - (u : ℤ[X]) * (((∑ i ∈ range p, i : ℕ) : ℤ[X]) * X +
      (n : ℤ[X]) * R)) y, hcl _ y hy, fun i => ?_⟩
    have h := hlin y hy i
    simp only [map_sub, map_add, map_mul, map_natCast, map_intCast, aeval_X, ap_sub, ap_add,
      ap_mul, ap_natCast, ap_intCast]
    linear_combination u * h - y i * huv

/-- A nilpotent-kernel-free operator has injective powers. -/
theorem pow_inj {d : ℕ} (S : AddMonoid.End (Lattice d)) (hS : ∀ y, S y = 0 → y = 0) :
    ∀ k : ℕ, ∀ y, (S ^ k) y = 0 → y = 0 := by
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [pow_zero] at hy
    exact hy
  | succ k ih =>
    intro y hy
    rw [pow_succ, ap_mul] at hy
    exact hS y (ih _ hy)

/-- Prime step: `(T^p - 1)^m = 0` implies `(T - 1)^m = 0`. -/
theorem prime_step {d : ℕ} (T : AddMonoid.End (Lattice d)) (n : ℤ) (hn : 3 ≤ n)
    (hT : level T n) (p : ℕ) (hp : p.Prime) (m : ℕ) (h : (T ^ p - 1) ^ m = 0) :
    (T - 1) ^ m = 0 := by
  obtain ⟨A, hA⟩ := exists_A T n (by omega) hT
  obtain ⟨Q, R, -, hR⟩ := poly_aux n p
  have hTA : T = aeval A (1 + (n : ℤ[X]) * X) := by
    refine DFunLike.ext _ _ fun y => funext fun i => ?_
    simp only [map_add, map_one, map_mul, map_intCast, aeval_X, ap_add, ap_one, ap_mul,
      ap_intCast]
    exact hA y i
  have hSA : (∑ i ∈ range p, T ^ i) = aeval A ((p : ℤ[X]) + (n : ℤ[X]) *
      (((∑ i ∈ range p, i : ℕ) : ℤ[X]) * X + (n : ℤ[X]) * R)) := by
    rw [← hR, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow, ← hTA]
  have hinj := core A _ n hn p hp R hSA
  have hc : Commute (T - 1) (∑ i ∈ range p, T ^ i) :=
    (mul_geom_sum T p).trans (geom_sum_mul T p).symm
  have e : (∑ i ∈ range p, T ^ i) ^ m * (T - 1) ^ m = 0 := by
    rw [← (hc.pow_pow m m).eq, ← hc.mul_pow, mul_geom_sum, h]
  refine DFunLike.ext _ _ fun y => ?_
  have e2 : ((∑ i ∈ range p, T ^ i) ^ m * (T - 1) ^ m) y = 0 := by
    rw [e]
    rfl
  rw [ap_mul] at e2
  rw [pow_inj _ hinj m _ e2]
  rfl

theorem main_aux (d m : ℕ) (n : ℤ) (hn : 3 ≤ n) :
    ∀ k : ℕ, 0 < k → ∀ T : AddMonoid.End (Lattice d), level T n →
      (T ^ k - 1) ^ m = 0 → (T - 1) ^ m = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk T hT hTk
    by_cases h1 : k = 1
    · subst h1
      simpa using hTk
    · have hp : k.minFac.Prime := Nat.minFac_prime h1
      obtain ⟨k', hk'⟩ := Nat.minFac_dvd k
      have hp2 := hp.two_le
      have hk'pos : 0 < k' := by
        rcases Nat.eq_zero_or_pos k' with h | h
        · rw [h, mul_zero] at hk'
          omega
        · exact h
      have hlt : k' < k := by
        calc k' < 2 * k' := by omega
          _ ≤ k.minFac * k' := Nat.mul_le_mul hp2 (le_refl k')
          _ = k := hk'.symm
      have hU : level (T ^ k') n := level_pow T n hT k'
      have hUp : ((T ^ k') ^ k.minFac - 1) ^ m = 0 := by
        rw [← pow_mul, Nat.mul_comm k' k.minFac, ← hk']
        exact hTk
      exact ih k' hlt hk'pos T hT (prime_step (T ^ k') n hn hU k.minFac hp m hUp)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_163448.main := by
  intro d k m n T hn hk hT h
  exact Sol.main_aux d m n hn k hk T hT h
