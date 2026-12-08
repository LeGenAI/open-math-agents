import OMAStatements.S_mo_431022

namespace LeGenAI431022

open OMA.S_mo_431022

/-- In a C*-algebra, `star d * d = 0` forces `d = 0`. -/
lemma eq_zero_of_star_mul_self {A : Type*} [CStarAlgebra A] (d : A) (h : star d * d = 0) :
    d = 0 := by
  have h1 := CStarRing.norm_star_mul_self (x := d)
  rw [h, norm_zero] at h1
  exact norm_eq_zero.mp (mul_self_eq_zero.mp h1.symm)

/-- If `a = x* x` satisfies `a ^ (2m) = a ^ m` with `m ≥ 1`, then `a` is idempotent: its spectrum
is nonnegative and consists of roots of `t ^ m (t ^ m - 1)`, hence lies in `{0, 1}`. -/
lemma idem_of_pow {A : Type*} [CStarAlgebra A] (x : A) {m : ℕ} (hm : 1 ≤ m)
    (h : (star x * x) ^ (2 * m) = (star x * x) ^ m) :
    (star x * x) * (star x * x) = star x * x := by
  have hsa : IsSelfAdjoint (star x * x) := IsSelfAdjoint.star_mul_self x
  have h1 : cfc (fun t : ℝ => t ^ (2 * m)) (star x * x) = cfc (fun t : ℝ => t ^ m) (star x * x) := by
    rw [cfc_pow_id (R := ℝ) (a := star x * x) (n := 2 * m) (ha := hsa),
      cfc_pow_id (R := ℝ) (a := star x * x) (n := m) (ha := hsa), h]
  have heq := eqOn_of_cfc_eq_cfc h1 (ha := hsa)
  have hcong : cfc (fun t : ℝ => t ^ 2) (star x * x) = cfc (fun t : ℝ => t) (star x * x) := by
    apply cfc_congr
    intro t ht
    have h0 : 0 ≤ t := spectrum_star_mul_self_nonneg t ht
    have ht' : t ^ (2 * m) = t ^ m := heq ht
    have hfac : t ^ m * (t ^ m - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, ← two_mul, ht', sub_self]
    rcases mul_eq_zero.mp hfac with h2 | h2
    · have h3 : t = 0 := (pow_eq_zero_iff (by omega)).mp h2
      simp [h3]
    · have h3 : t ^ m = 1 := by linarith
      have h4 : t = 1 := (pow_eq_one_iff_of_nonneg h0 (by omega)).mp h3
      simp [h4]
  rw [cfc_pow_id (R := ℝ) (a := star x * x) (n := 2) (ha := hsa),
    cfc_id' (R := ℝ) (a := star x * x) (ha := hsa)] at hcong
  rw [← sq, hcong]

/-- If `x* x` is idempotent then `x x* x = x`. -/
lemma partial_isometry {A : Type*} [CStarAlgebra A] (x : A)
    (hp : (star x * x) * (star x * x) = star x * x) : x * star x * x = x := by
  have hd : star (x - x * (star x * x)) * (x - x * (star x * x)) = 0 := by
    have e : star (x - x * (star x * x)) * (x - x * (star x * x)) =
        star x * x - (star x * x) * (star x * x) - (star x * x) * (star x * x) +
          (star x * x) * (star x * x) * (star x * x) := by
      simp only [star_sub, star_mul, star_star]
      noncomm_ring
    rw [e, hp, hp]
    abel
  have h0 := sub_eq_zero.mp (eq_zero_of_star_mul_self _ hd)
  rw [mul_assoc]
  exact h0.symm

/-- For idempotents `p, q` with `pqpq = pq`: `(qp - qpq)(pq - qpq) = 0`. -/
lemma key {R : Type*} [Ring R] (p q : R) (hp : p * p = p) (hq : q * q = q)
    (h : p * q * p * q = p * q) :
    (q * p - q * p * q) * (p * q - q * p * q) = 0 := by
  have e : (q * p - q * p * q) * (p * q - q * p * q) =
      q * (p * p) * q - q * (p * q * p * q) - q * (p * q * p * q) +
        q * (p * (q * q) * p * q) := by
    noncomm_ring
  rw [e, hp, hq, h]
  noncomm_ring

theorem main_proof : ∀ (A : Type) [CStarAlgebra A] (S : Set A),
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (∀ a ∈ S, star a ∈ S) →
    (∀ a ∈ S, ∃ m : ℕ, 1 ≤ m ∧ a ^ (2 * m) = a ^ m) →
    (∀ x ∈ S, x * star x * x = x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x * star x * (y * star y) = y * star y * (x * star x)) := by
  intro A _ S hmul hstar hpow
  have part1 : ∀ x ∈ S, x * star x * x = x := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := hpow (star x * x) (hmul _ (hstar x hx) _ hx)
    exact partial_isometry x (idem_of_pow x hm hxm)
  refine ⟨part1, ?_⟩
  intro x hx y hy
  have hpS : x * star x ∈ S := hmul x hx _ (hstar x hx)
  have hqS : y * star y ∈ S := hmul y hy _ (hstar y hy)
  have hp : x * star x * (x * star x) = x * star x := by
    rw [← mul_assoc, part1 x hx]
  have hq : y * star y * (y * star y) = y * star y := by
    rw [← mul_assoc, part1 y hy]
  have sp : star (x * star x) = x * star x := by rw [star_mul, star_star]
  have sq : star (y * star y) = y * star y := by rw [star_mul, star_star]
  set p := x * star x with hp_def
  set q := y * star y with hq_def
  have hz := part1 (p * q) (hmul p hpS q hqS)
  have hstar_pq : star (p * q) = q * p := by rw [star_mul, sp, sq]
  rw [hstar_pq] at hz
  have h : p * q * p * q = p * q := by
    have e : p * q * (q * p) * (p * q) = p * (q * q) * (p * p) * q := by noncomm_ring
    rw [e, hq, hp] at hz
    exact hz
  have hse : star (p * q - q * p * q) = q * p - q * p * q := by
    simp only [star_sub, star_mul, sp, sq, mul_assoc]
  have hpq : p * q = q * p * q := by
    have h0 := eq_zero_of_star_mul_self (p * q - q * p * q) (by rw [hse]; exact key p q hp hq h)
    exact sub_eq_zero.mp h0
  have hqp : q * p = q * p * q := by
    have h1 : star (p * q) = star (q * p * q) := by rw [← hpq]
    rw [hstar_pq] at h1
    rw [h1]
    simp only [star_mul, sp, sq, mul_assoc]
    rw [hq]
  rw [hpq, ← hqp]

end LeGenAI431022

theorem OMA.solution : type_of% @OMA.S_mo_431022.main := LeGenAI431022.main_proof
