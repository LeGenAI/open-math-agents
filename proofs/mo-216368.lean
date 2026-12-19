import OMAStatements.S_mo_216368
import Mathlib

open Matrix

namespace Sol

open OMA.S_mo_216368

-- Part 1: the Lorentz cone

section Lorentz

/-- The Minkowski bilinear form. -/
def bil (n : ℕ) (x y : Fin (n + 1) → ℝ) : ℝ :=
  x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ

theorem Q_comb {n : ℕ} (a b : ℝ) (x y : Fin (n + 1) → ℝ) :
    minkowskiForm n (a • x + b • y) =
      a ^ 2 * minkowskiForm n x + 2 * a * b * bil n x y + b ^ 2 * minkowskiForm n y := by
  have h : ∀ i : Fin n, (a * x i.succ + b * y i.succ) ^ 2 =
      a ^ 2 * x i.succ ^ 2 + 2 * a * b * (x i.succ * y i.succ) + b ^ 2 * y i.succ ^ 2 :=
    fun i => by ring
  simp only [minkowskiForm, bil, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem Q_smul {n : ℕ} (a : ℝ) (x : Fin (n + 1) → ℝ) :
    minkowskiForm n (a • x) = a ^ 2 * minkowskiForm n x := by
  simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

theorem Q_add {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    minkowskiForm n (x + y) = minkowskiForm n x + 2 * bil n x y + minkowskiForm n y := by
  have h := Q_comb (1 : ℝ) 1 x y
  rw [one_smul, one_smul] at h
  rw [h]
  ring

theorem Q_neg {n : ℕ} (x : Fin (n + 1) → ℝ) : minkowskiForm n (-x) = minkowskiForm n x := by
  simp only [minkowskiForm, Pi.neg_apply, neg_sq]

theorem bil_neg {n : ℕ} (x y : Fin (n + 1) → ℝ) : bil n (-x) y = -bil n x y := by
  simp only [bil, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem bil_single {n : ℕ} (x : Fin (n + 1) → ℝ) : bil n x (Pi.single 0 1) = x 0 := by
  simp [bil, Pi.single_apply]

theorem Q_single {n : ℕ} : minkowskiForm n (Pi.single 0 1) = 1 := by
  simp [minkowskiForm, Pi.single_apply]

theorem Q_shift {n : ℕ} (z : Fin (n + 1) → ℝ) (c : ℝ) :
    minkowskiForm n (z + c • Pi.single 0 1) = (z 0 + c) ^ 2 - ∑ i : Fin n, z i.succ ^ 2 := by
  simp [minkowskiForm, Pi.single_apply]

theorem Q_nonpos_of_zero {n : ℕ} (z : Fin (n + 1) → ℝ) (h : z 0 = 0) :
    minkowskiForm n z ≤ 0 := by
  have hS : 0 ≤ ∑ i : Fin n, z i.succ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  unfold minkowskiForm
  rw [h, zero_pow two_ne_zero, zero_sub, neg_nonpos]
  exact hS

theorem cone_single {n : ℕ} : IsLorentzCone n (Pi.single 0 1) :=
  ⟨by simp, by rw [Q_single]; exact one_pos⟩

theorem cone_smul_iff {n : ℕ} {a : ℝ} (ha : 0 < a) (y : Fin (n + 1) → ℝ) :
    IsLorentzCone n (a • y) ↔ IsLorentzCone n y := by
  unfold IsLorentzCone
  rw [Q_smul, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left ha,
    mul_pos_iff_of_pos_left (pow_pos ha 2)]

theorem bil_pos {n : ℕ} (x y : Fin (n + 1) → ℝ) (hx0 : 0 < x 0)
    (hQx : 0 ≤ minkowskiForm n x) (hy : IsLorentzCone n y) : 0 < bil n x y := by
  obtain ⟨hy0, hQy⟩ := hy
  unfold minkowskiForm at hQx hQy
  unfold bil
  have hcs : (∑ i : Fin n, x i.succ * y i.succ) ^ 2 ≤
      (∑ i : Fin n, x i.succ ^ 2) * ∑ i : Fin n, y i.succ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hY : 0 ≤ ∑ i : Fin n, y i.succ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h1 : (∑ i : Fin n, x i.succ ^ 2) * ∑ i : Fin n, y i.succ ^ 2 ≤
      x 0 ^ 2 * ∑ i : Fin n, y i.succ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have h2 : x 0 ^ 2 * ∑ i : Fin n, y i.succ ^ 2 < x 0 ^ 2 * y 0 ^ 2 :=
    mul_lt_mul_of_pos_left (by linarith) (pow_pos hx0 2)
  have h3 : (∑ i : Fin n, x i.succ * y i.succ) ^ 2 < (x 0 * y 0) ^ 2 := by
    rw [mul_pow]; linarith
  have h4 : 0 ≤ x 0 * y 0 := (mul_pos hx0 hy0).le
  have h5 := (abs_lt.1 (abs_lt_of_sq_lt_sq h3 h4)).2
  linarith

theorem cone_add_null {n : ℕ} (x : Fin (n + 1) → ℝ) (hx0 : 0 < x 0)
    (hQx : minkowskiForm n x = 0) (y : Fin (n + 1) → ℝ) (hy : IsLorentzCone n y) :
    IsLorentzCone n (x + y) := by
  have hy0 := hy.1
  have hQy := hy.2
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply]; linarith
  · rw [Q_add, hQx]
    have := bil_pos x y hx0 hQx.ge hy
    linarith

theorem boundary_Q {n : ℕ} (z : Fin (n + 1) → ℝ)
    (h1 : ∀ y, IsLorentzCone n y → IsLorentzCone n (z + y)) (h2 : ¬ IsLorentzCone n z) :
    minkowskiForm n z = 0 := by
  have hC : ∀ c : ℝ, 0 < c → IsLorentzCone n (c • (Pi.single 0 1 : Fin (n + 1) → ℝ)) := by
    intro c hc
    rw [cone_smul_iff hc]
    exact cone_single
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i : Fin n, z i.succ ^ 2 := ⟨_, rfl⟩
  have hS : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hQ : minkowskiForm n z = z 0 ^ 2 - S := by rw [hSdef]; rfl
  have hz0 : 0 ≤ z 0 := by
    by_contra h
    push_neg at h
    have h3 := (h1 _ (hC (-z 0) (by linarith))).1
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h3
    linarith
  have hnn : 0 ≤ minkowskiForm n z := by
    by_contra h
    push_neg at h
    have hr2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
    have hr0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
    have hzr : z 0 < Real.sqrt S := lt_of_pow_lt_pow_left₀ 2 hr0 (by rw [hr2]; linarith)
    have h3 := (h1 _ (hC (Real.sqrt S - z 0) (by linarith))).2
    rw [Q_shift, ← hSdef] at h3
    have e : z 0 + (Real.sqrt S - z 0) = Real.sqrt S := by ring
    rw [e, hr2] at h3
    linarith
  rcases hnn.lt_or_eq with h | h
  · exfalso
    apply h2
    refine ⟨?_, h⟩
    rcases hz0.lt_or_eq with h' | h'
    · exact h'
    · have := Q_nonpos_of_zero z h'.symm
      linarith
  · exact h.symm

theorem null_preserved {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) (x : Fin (n + 1) → ℝ)
    (hx0 : 0 < x 0) (hQx : minkowskiForm n x = 0) : minkowskiForm n (T x) = 0 := by
  apply boundary_Q
  · intro y hy
    have hy' : IsLorentzCone n (T.symm y) := by
      rw [hT, LinearEquiv.apply_symm_apply]
      exact hy
    have h := (hT _).1 (cone_add_null x hx0 hQx _ hy')
    rwa [map_add, LinearEquiv.apply_symm_apply] at h
  · intro h
    have h' := ((hT x).2 h).2
    rw [hQx] at h'
    exact lt_irrefl _ h'

theorem Q_T_formula {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hnull : ∀ x : Fin (n + 1) → ℝ, 0 < x 0 → minkowskiForm n x = 0 →
      minkowskiForm n (T x) = 0) (x : Fin (n + 1) → ℝ) :
    minkowskiForm n (T x) = minkowskiForm n x * minkowskiForm n (T (Pi.single 0 1)) := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i : Fin n, x i.succ ^ 2 := ⟨_, rfl⟩
  have hS : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hQx : minkowskiForm n x = x 0 ^ 2 - S := by rw [hSdef]; rfl
  rcases hS.lt_or_eq with hSpos | hS0
  · obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt S := ⟨_, rfl⟩
    have hr : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.2 hSpos
    have hr2 : r ^ 2 = S := by rw [hrdef]; exact Real.sq_sqrt hS
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1) → ℝ, p = Fin.cons 1 (fun i => x i.succ / r) :=
      ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℝ, m = Fin.cons 1 (fun i => -(x i.succ / r)) :=
      ⟨_, rfl⟩
    have hp0 : p 0 = 1 := by rw [hp, Fin.cons_zero]
    have hm0 : m 0 = 1 := by rw [hm, Fin.cons_zero]
    have hps : ∀ i : Fin n, p i.succ = x i.succ / r := by intro i; rw [hp, Fin.cons_succ]
    have hms : ∀ i : Fin n, m i.succ = -(x i.succ / r) := by intro i; rw [hm, Fin.cons_succ]
    have hsum : ∑ i : Fin n, (x i.succ / r) ^ 2 = 1 := by
      simp only [div_pow]
      rw [← Finset.sum_div, ← hSdef, ← hr2, div_self (pow_ne_zero 2 hr.ne')]
    have hpQ : minkowskiForm n p = 0 := by
      unfold minkowskiForm
      simp only [hp0, hps, hsum, one_pow, sub_self]
    have hmQ : minkowskiForm n m = 0 := by
      unfold minkowskiForm
      simp only [hm0, hms, neg_sq, hsum, one_pow, sub_self]
    have hTp := hnull p (by rw [hp0]; exact one_pos) hpQ
    have hTm := hnull m (by rw [hm0]; exact one_pos) hmQ
    have hdiv : ∀ i : Fin n, x i.succ / r * r = x i.succ := fun i => div_mul_cancel₀ _ hr.ne'
    have hx : x = ((x 0 + r) / 2) • p + ((x 0 - r) / 2) • m := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, hm0]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hps, hms]
        linear_combination (-1 : ℝ) * hdiv i
    have he : (Pi.single 0 1 : Fin (n + 1) → ℝ) = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • m := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, hm0, Pi.single_eq_same]
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hps, hms,
          Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        ring
    have e1 : minkowskiForm n (T x) =
        2 * ((x 0 + r) / 2) * ((x 0 - r) / 2) * bil n (T p) (T m) := by
      have h : T x = ((x 0 + r) / 2) • T p + ((x 0 - r) / 2) • T m := by
        conv_lhs => rw [hx]
        rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul]
      rw [h, Q_comb, hTp, hTm]
      ring
    have e2 : minkowskiForm n (T (Pi.single 0 1)) =
        2 * (1 / 2) * (1 / 2) * bil n (T p) (T m) := by
      rw [he, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, Q_comb, hTp, hTm]
      ring
    rw [e1, e2, hQx, ← hr2]
    ring
  · have hzero : ∀ i : Fin n, x i.succ = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i.succ))).1
        (by rw [← hSdef]; exact hS0.symm) i (Finset.mem_univ _)
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have hx : x = x 0 • (Pi.single 0 1 : Fin (n + 1) → ℝ) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i),
          mul_zero, hzero]
    have h : T x = x 0 • T (Pi.single 0 1) := by
      conv_lhs => rw [hx]
      rw [LinearEquiv.map_smul]
    rw [h, Q_smul, hQx, ← hS0]
    ring

theorem cone_or_neg {n : ℕ} (z : Fin (n + 1) → ℝ) (hz : 0 < minkowskiForm n z) :
    IsLorentzCone n z ∨ IsLorentzCone n (-z) := by
  rcases lt_trichotomy (z 0) 0 with h | h | h
  · right
    refine ⟨?_, ?_⟩
    · rw [Pi.neg_apply]; linarith
    · rw [Q_neg]; exact hz
  · exfalso
    have := Q_nonpos_of_zero z h
    linarith
  · left
    exact ⟨h, hz⟩

theorem lorentz_cone_iff {n : ℕ} (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hL : IsOrthochronousLorentz n L) (x : Fin (n + 1) → ℝ) :
    IsLorentzCone n x ↔ IsLorentzCone n (L x) := by
  obtain ⟨hQ, h0⟩ := hL
  have hB : ∀ x y, bil n (L x) (L y) = bil n x y := by
    intro x y
    have h := hQ (x + y)
    rw [map_add, Q_add, Q_add, hQ x, hQ y] at h
    linarith
  have hLe : IsLorentzCone n (L (Pi.single 0 1)) :=
    ⟨h0, by rw [hQ, Q_single]; exact one_pos⟩
  have key : ∀ z, 0 < minkowskiForm n z → 0 < bil n z (L (Pi.single 0 1)) →
      IsLorentzCone n z := by
    intro z hz hzw
    rcases cone_or_neg z hz with h | h
    · exact h
    · exfalso
      have := bil_pos (-z) _ h.1 h.2.le hLe
      rw [bil_neg] at this
      linarith
  have fwd : ∀ y, IsLorentzCone n y → IsLorentzCone n (L y) := by
    intro y hy
    apply key
    · rw [hQ]; exact hy.2
    · rw [hB, bil_single]; exact hy.1
  constructor
  · exact fwd x
  · intro hLx
    have hQx : 0 < minkowskiForm n x := by rw [← hQ]; exact hLx.2
    rcases cone_or_neg x hQx with h | h
    · exact h
    · exfalso
      have h2 := (fwd _ h).1
      rw [map_neg, Pi.neg_apply] at h2
      have h3 := hLx.1
      linarith

theorem lorentz_forward (n : ℕ) (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) :
    ∃! p : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
      0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧ ∀ x, T x = p.1 • p.2 x := by
  have hform := Q_T_formula T (fun x h1 h2 => null_preserved T hT x h1 h2)
  have hCe : IsLorentzCone n (T (Pi.single 0 1)) := (hT _).1 cone_single
  obtain ⟨c, hcdef⟩ : ∃ c, c = minkowskiForm n (T (Pi.single 0 1)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact hCe.2
  obtain ⟨l, hldef⟩ : ∃ l, l = Real.sqrt c := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hldef]; exact Real.sqrt_pos.2 hc
  have hl2 : l ^ 2 = c := by rw [hldef]; exact Real.sq_sqrt hc.le
  obtain ⟨L, hL⟩ : ∃ L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
      ∀ x, L x = l⁻¹ • T x :=
    ⟨T.trans (LinearEquiv.smulOfNeZero ℝ (Fin (n + 1) → ℝ) l⁻¹ (inv_ne_zero hl.ne')),
      fun x => by simp⟩
  refine ⟨(l, L), ⟨hl, ⟨fun x => ?_, ?_⟩, fun x => ?_⟩, ?_⟩
  · show minkowskiForm n (L x) = minkowskiForm n x
    rw [hL, Q_smul, hform, ← hcdef, inv_pow, hl2, mul_comm (minkowskiForm n x) c,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · show 0 < L (Pi.single 0 1) 0
    rw [hL, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hl) hCe.1
  · show T x = l • L x
    rw [hL, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  · rintro ⟨a, L'⟩ ⟨ha, ⟨hL'Q, _⟩, hTa⟩
    have ha1 : 0 < a := ha
    have hL'Q1 : ∀ x, minkowskiForm n (L' x) = minkowskiForm n x := hL'Q
    have hTa1 : ∀ x, T x = a • L' x := hTa
    have h1 : c = a ^ 2 := by
      rw [hcdef, hTa1, Q_smul, hL'Q1, Q_single, mul_one]
    have ha' : a = l := by
      have h2 : a ^ 2 = l ^ 2 := by rw [hl2, h1]
      exact (sq_eq_sq₀ ha1.le hl.le).1 h2
    refine Prod.ext ha' (LinearEquiv.ext fun x => ?_)
    show L' x = L x
    rw [hL, hTa1, ha', smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

theorem lorentz_backward (n : ℕ) (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (h : ∃! p : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
      0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧ ∀ x, T x = p.1 • p.2 x) :
    ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x) := by
  obtain ⟨⟨a, L⟩, ⟨ha, hL, hT⟩, -⟩ := h
  have ha1 : 0 < a := ha
  have hL1 : IsOrthochronousLorentz n L := hL
  have hT1 : ∀ x, T x = a • L x := hT
  intro x
  rw [hT1 x, cone_smul_iff ha1]
  exact lorentz_cone_iff L hL1 x

end Lorentz

-- Generic Hermitian positive definite matrices over a star ring

section Generic

variable {R : Type*} [Ring R] [StarRing R]

/-- Hermitian positive definiteness with respect to a real-part map `re`. -/
def HPD (re : R →+ ℝ) {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : Prop :=
  X.IsHermitian ∧ ∀ v : Fin n → R, v ≠ 0 → 0 < re (star v ⬝ᵥ X *ᵥ v)

theorem hpd_conj (re : R →+ ℝ) {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (B : Matrix (Fin n) (Fin n) R) (hB : Function.Injective B.mulVec) (hX : HPD re X) :
    HPD re (Bᴴ * X * B) := by
  refine ⟨isHermitian_conjTranspose_mul_mul B hX.1, fun v hv => ?_⟩
  have h1 : B *ᵥ v ≠ 0 := fun h => hv (hB (by rw [h, mulVec_zero]))
  have h2 := hX.2 _ h1
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using h2

theorem hpd_unit_iff (re : R →+ ℝ) {n : ℕ} (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (X : Matrix (Fin n) (Fin n) R) : HPD re X ↔ HPD re (g.1 * X * g.1ᴴ) := by
  have key : ∀ (h : (Matrix (Fin n) (Fin n) R)ˣ) (Y : Matrix (Fin n) (Fin n) R),
      HPD re Y → HPD re (h.1 * Y * h.1ᴴ) := by
    intro h Y hY
    have hu : IsUnit (h.1ᴴ) := by
      rw [← star_eq_conjTranspose]
      exact h.isUnit.star
    have h3 := hpd_conj re (h.1ᴴ) (mulVec_injective_of_isUnit hu) hY
    rwa [conjTranspose_conjTranspose] at h3
  refine ⟨key g X, fun hX => ?_⟩
  have h4 := key g⁻¹ _ hX
  have h1 : (g⁻¹).1 * g.1 = 1 := g.inv_mul
  have h2 : g.1ᴴ * (g⁻¹).1ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have e : (g⁻¹).1 * (g.1 * X * g.1ᴴ) * (g⁻¹).1ᴴ = X := by
    calc (g⁻¹).1 * (g.1 * X * g.1ᴴ) * (g⁻¹).1ᴴ
        = ((g⁻¹).1 * g.1) * X * (g.1ᴴ * (g⁻¹).1ᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at h4

theorem re_star_mul_nonneg (re : R →+ ℝ) (hp : ∀ a : R, a ≠ 0 → 0 < re (star a * a))
    (a : R) : 0 ≤ re (star a * a) := by
  by_cases h : a = 0
  · simp [h]
  · exact (hp a h).le

theorem hpd_one (re : R →+ ℝ) (hp : ∀ a : R, a ≠ 0 → 0 < re (star a * a)) {n : ℕ} :
    HPD re (1 : Matrix (Fin n) (Fin n) R) := by
  refine ⟨isHermitian_one, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  rw [one_mulVec, dotProduct, map_sum]
  exact Finset.sum_pos' (fun j _ => re_star_mul_nonneg re hp (v j))
    ⟨i, Finset.mem_univ _, hp _ hi⟩

theorem isHermitian_vecMulVec_star {n : ℕ} (u : Fin n → R) :
    (vecMulVec u (star u)).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp only [conjTranspose_apply, vecMulVec_apply, Pi.star_apply, star_mul, star_star]

theorem hpd_one_add (re : R →+ ℝ) (hp : ∀ a : R, a ≠ 0 → 0 < re (star a * a)) {n : ℕ}
    (u : Fin n → R) : HPD re (1 + vecMulVec u (star u)) := by
  refine ⟨isHermitian_one.add (isHermitian_vecMulVec_star u), fun v hv => ?_⟩
  rw [add_mulVec, dotProduct_add, map_add]
  have h1 := (hpd_one re hp).2 v hv
  have h2 : star v ⬝ᵥ vecMulVec u (star u) *ᵥ v = star (star u ⬝ᵥ v) * (star u ⬝ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, ← star_dotProduct]
  rw [h2]
  have h3 := re_star_mul_nonneg re hp (star u ⬝ᵥ v)
  linarith

theorem fix_of_hpd (re : R →+ ℝ) (hp : ∀ a : R, a ≠ 0 → 0 < re (star a * a)) {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R)
    (F : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R)
    (hF : ∀ X Y, F (X + Y) = F X + F Y) (H : ∀ X, HPD re X → g * X * gᴴ = F X)
    (u : Fin n → R) (k l : Fin n) :
    (g *ᵥ u) k * star ((g *ᵥ u) l) = F (vecMulVec u (star u)) k l := by
  have h0 := H 1 (hpd_one re hp)
  have h1 := H _ (hpd_one_add re hp u)
  rw [hF, Matrix.mul_add, Matrix.add_mul, h0] at h1
  have h2 := add_left_cancel h1
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec] at h2
  rw [← h2]
  rfl

theorem scalar_of_fix {n : ℕ} (hz : ∀ a : R, a * star a = 0 → a = 0)
    (hc : ∀ a : R, star a * a = a * star a) (g : Matrix (Fin n) (Fin n) R)
    (hfix : ∀ u : Fin n → R, (∀ i, u i = 0 ∨ u i = 1) →
      ∀ k l, (g *ᵥ u) k * star ((g *ᵥ u) l) = u k * star (u l)) :
    ∃ c : R, c * star c = 1 ∧ g = c • (1 : Matrix (Fin n) (Fin n) R) := by
  classical
  have hcol : ∀ i k, (g *ᵥ Pi.single i 1) k = g k i := by
    intro i k
    rw [mulVec_single_one]
    rfl
  have hs : ∀ i : Fin n, ∀ j, (Pi.single i (1 : R) : Fin n → R) j = 0 ∨
      (Pi.single i (1 : R) : Fin n → R) j = 1 := by
    intro i j
    by_cases h : j = i
    · right; rw [h, Pi.single_eq_same]
    · left; rw [Pi.single_eq_of_ne h]
  have hoff : ∀ i k, k ≠ i → g k i = 0 := by
    intro i k hki
    have h := hfix _ (hs i) k k
    rw [hcol, Pi.single_eq_of_ne hki, zero_mul] at h
    exact hz _ h
  have hdiag : ∀ i, g i i * star (g i i) = 1 := by
    intro i
    have h := hfix _ (hs i) i i
    rw [hcol, Pi.single_eq_same, star_one, one_mul] at h
    exact h
  have heq : ∀ i j, g i i = g j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨u, hu_def⟩ : ∃ u : Fin n → R, u = Pi.single i 1 + Pi.single j 1 := ⟨_, rfl⟩
    have hui : u i = 1 := by
      rw [hu_def, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero]
    have huj : u j = 1 := by
      rw [hu_def, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same, zero_add]
    have hu : ∀ k, u k = 0 ∨ u k = 1 := by
      intro k
      by_cases hk : k = i
      · right; rw [hk, hui]
      by_cases hk' : k = j
      · right; rw [hk', huj]
      left
      rw [hu_def, Pi.add_apply, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk', add_zero]
    have hgu : ∀ k, (g *ᵥ u) k = g k i + g k j := by
      intro k
      rw [hu_def, mulVec_add, Pi.add_apply, hcol, hcol]
    have h := hfix u hu i j
    rw [hgu, hgu, hui, huj, star_one, mul_one, hoff j i hij, add_zero,
      hoff i j (Ne.symm hij), zero_add] at h
    calc g i i = g i i * (star (g j j) * g j j) := by rw [hc, hdiag, mul_one]
      _ = g i i * star (g j j) * g j j := (mul_assoc _ _ _).symm
      _ = g j j := by rw [h, one_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, by rw [star_one, mul_one], ?_⟩
    ext i j
    exact i.elim0
  · refine ⟨g ⟨0, hn⟩ ⟨0, hn⟩, hdiag _, ?_⟩
    ext k l
    rw [Matrix.smul_apply, one_apply, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, mul_one]
      exact heq k _
    · rw [if_neg hkl, mul_zero]
      exact hoff l k hkl

end Generic

-- Part 2: real symmetric matrices

theorem posDef_iff_hpd {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X.PosDef ↔ HPD (AddMonoidHom.id ℝ) X := by
  rw [posDef_iff_dotProduct_mulVec]
  exact ⟨fun h => ⟨h.1, fun v hv => h.2 hv⟩, fun h => ⟨h.1, fun v hv => h.2 v hv⟩⟩

theorem hpR : ∀ a : ℝ, a ≠ 0 → 0 < (AddMonoidHom.id ℝ) (star a * a) := by
  intro a ha
  rw [AddMonoidHom.id_apply, star_trivial]
  exact mul_self_pos.2 ha

theorem hzR : ∀ a : ℝ, a * star a = 0 → a = 0 := by
  intro a h
  rw [star_trivial] at h
  exact mul_self_eq_zero.1 h

theorem hcR : ∀ a : ℝ, star a * a = a * star a := fun a => by rw [star_trivial]

theorem real_a (n : ℕ) : ∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ),
    X.PosDef ↔ (g.1 * X * g.1ᵀ).PosDef := by
  intro g X
  rw [posDef_iff_hpd, posDef_iff_hpd, ← conjTranspose_eq_transpose_of_trivial]
  exact hpd_unit_iff _ g X

theorem real_b (n : ℕ) : ∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ),
    (∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X * g.1ᵀ = X) ↔ g = 1 ∨ g = -1 := by
  intro g
  constructor
  · intro H
    have H' : ∀ X, HPD (AddMonoidHom.id ℝ) X → g.1 * X * g.1ᴴ = id X := by
      intro X hX
      rw [conjTranspose_eq_transpose_of_trivial]
      exact H X ((posDef_iff_hpd X).2 hX)
    obtain ⟨c, hc1, hcg⟩ := scalar_of_fix hzR hcR g.1
      (fun u _ k l => fix_of_hpd (AddMonoidHom.id ℝ) hpR g.1 id (fun _ _ => rfl) H' u k l)
    rw [star_trivial] at hc1
    rcases mul_self_eq_one_iff.1 hc1 with h | h
    · left
      apply Units.ext
      rw [hcg, h, one_smul, Units.val_one]
    · right
      apply Units.ext
      rw [hcg, h, Units.val_neg, Units.val_one, neg_one_smul]
  · rintro (rfl | rfl) X _
    · simp
    · simp

-- Part 3: complex Hermitian matrices

theorem hpC : ∀ a : ℂ, a ≠ 0 → 0 < Complex.reAddGroupHom (star a * a) := by
  intro a ha
  have e : star a * a = (Complex.normSq a : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj a
  show 0 < (star a * a).re
  rw [e, Complex.ofReal_re]
  exact Complex.normSq_pos.2 ha

theorem hzC : ∀ a : ℂ, a * star a = 0 → a = 0 := by
  intro a h
  have e : a * star a = (Complex.normSq a : ℂ) := Complex.mul_conj a
  rw [e] at h
  exact Complex.normSq_eq_zero.1 (by exact_mod_cast h)

theorem hcC : ∀ a : ℂ, star a * a = a * star a := fun a => mul_comm _ _

theorem complex_a (n : ℕ) : ∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ),
    IsHermPosDefC X ↔ IsHermPosDefC (g.1 * X * g.1ᴴ) :=
  fun g X => hpd_unit_iff Complex.reAddGroupHom g X

theorem complex_b (n : ℕ) : ∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ),
    (∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = X) ↔
      ∃ u : ℂ, Complex.normSq u = 1 ∧ g.1 = u • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro g
  constructor
  · intro H
    have H' : ∀ X, HPD Complex.reAddGroupHom X → g.1 * X * g.1ᴴ = id X := fun X hX => H X hX
    obtain ⟨c, hc1, hcg⟩ := scalar_of_fix hzC hcC g.1
      (fun u _ k l => fix_of_hpd Complex.reAddGroupHom hpC g.1 id (fun _ _ => rfl) H' u k l)
    refine ⟨c, ?_, hcg⟩
    have e : c * star c = (Complex.normSq c : ℂ) := Complex.mul_conj c
    rw [e] at hc1
    exact_mod_cast hc1
  · rintro ⟨u, hu, hg⟩ X _
    have hsu : star u * u = 1 := by
      have e : u * star u = (Complex.normSq u : ℂ) := Complex.mul_conj u
      rw [mul_comm, e, hu, Complex.ofReal_one]
    rw [hg, conjTranspose_smul, conjTranspose_one, smul_mul_assoc, Matrix.one_mul,
      mul_smul_comm, Matrix.mul_one, smul_smul, hsu, one_smul]

theorem hpdC_transpose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : IsHermPosDefC X) :
    IsHermPosDefC Xᵀ := by
  refine ⟨hX.1.transpose, fun v hv => ?_⟩
  have hv' : star v ≠ 0 := by
    intro h
    apply hv
    rw [← star_star v, h, star_zero]
  have h := hX.2 (star v) hv'
  rw [star_star] at h
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  exact h

theorem complex_c (n : ℕ) :
    ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X ↔ IsHermPosDefC Xᵀ := by
  intro X
  refine ⟨hpdC_transpose X, fun h => ?_⟩
  have h' := hpdC_transpose _ h
  rwa [transpose_transpose] at h'

theorem complex_d (n : ℕ) : 2 ≤ n → ¬ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
    ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = Xᵀ := by
  rintro hn ⟨g, H⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have H' : ∀ X, HPD Complex.reAddGroupHom X → g.1 * X * g.1ᴴ = transpose X :=
    fun X hX => H X hX
  have hfix := fix_of_hpd Complex.reAddGroupHom hpC g.1 transpose
    (fun X Y => transpose_add X Y) H'
  obtain ⟨c, hc1, hcg⟩ := scalar_of_fix hzC hcC g.1 (fun u hu k l => by
    rw [hfix u k l, transpose_apply, vecMulVec_apply, Pi.star_apply]
    rcases hu k with h1 | h1 <;> rcases hu l with h2 | h2 <;> simp [h1, h2])
  have hgu : ∀ (v : Fin (m + 2) → ℂ) k, (g.1 *ᵥ v) k = c * v k := by
    intro v k
    rw [hcg, smul_mulVec, one_mulVec]
    rfl
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have h := hfix (Pi.single 0 1 + Pi.single 1 Complex.I) 0 1
  have hu0 : (Pi.single 0 1 + Pi.single 1 Complex.I : Fin (m + 2) → ℂ) 0 = 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero]
  have hu1 : (Pi.single 0 1 + Pi.single 1 Complex.I : Fin (m + 2) → ℂ) 1 = Complex.I := by
    rw [Pi.add_apply, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, zero_add]
  rw [hgu, hgu, transpose_apply, vecMulVec_apply, Pi.star_apply, hu0, hu1, mul_one, star_one,
    mul_one, star_mul, mul_left_comm, hc1, mul_one] at h
  have hsI : star Complex.I = -Complex.I := Complex.conj_I
  rw [hsI] at h
  have h2 := congrArg Complex.im h
  norm_num at h2

-- Part 4: quaternionic Hermitian matrices

/-- The real part of a quaternion, as an additive map. -/
def reH : Quaternion ℝ →+ ℝ where
  toFun a := a.re
  map_zero' := rfl
  map_add' _ _ := rfl

theorem hpH : ∀ a : Quaternion ℝ, a ≠ 0 → 0 < reH (star a * a) := by
  intro a ha
  show 0 < (star a * a).re
  rw [Quaternion.star_mul_self, Quaternion.re_coe]
  exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.2 ha))

theorem hzH : ∀ a : Quaternion ℝ, a * star a = 0 → a = 0 := by
  intro a h
  rw [Quaternion.self_mul_star] at h
  have h' := congrArg QuaternionAlgebra.re h
  rw [Quaternion.re_coe, Quaternion.re_zero] at h'
  exact Quaternion.normSq_eq_zero.1 h'

theorem hcH : ∀ a : Quaternion ℝ, star a * a = a * star a := fun a => by
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star]

theorem quat_central (c : Quaternion ℝ) (h : ∀ q : Quaternion ℝ, c * q = q * c)
    (hc : c * star c = 1) : c = 1 ∨ c = -1 := by
  obtain ⟨qi, hi0, hi1, hi2, hi3⟩ : ∃ q : Quaternion ℝ,
      q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0 :=
    ⟨QuaternionAlgebra.mk 0 1 0 0, rfl, rfl, rfl, rfl⟩
  obtain ⟨qj, hj0, hj1, hj2, hj3⟩ : ∃ q : Quaternion ℝ,
      q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 :=
    ⟨QuaternionAlgebra.mk 0 0 1 0, rfl, rfl, rfl, rfl⟩
  have e1 := congrArg QuaternionAlgebra.imJ (h qi)
  have e2 := congrArg QuaternionAlgebra.imK (h qi)
  have e3 := congrArg QuaternionAlgebra.imK (h qj)
  have e4 := congrArg QuaternionAlgebra.re hc
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_one,
    hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3,
    mul_zero, mul_one, zero_mul, one_mul, sub_zero, add_zero, zero_add, zero_sub] at e1 e2 e3 e4
  have hK : c.imK = 0 := by linarith
  have hJ' : c.imJ = 0 := by linarith
  have hI' : c.imI = 0 := by linarith
  rw [hI', hJ', hK] at e4
  have hre : c.re * c.re = 1 := by linarith
  rcases mul_self_eq_one_iff.1 hre with h1 | h1
  · left
    ext <;> simp [h1, hI', hJ', hK, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one]
  · right
    ext <;> simp [h1, hI', hJ', hK, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one]

theorem quat_a (n : ℕ) : ∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ)
    (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)),
    IsHermPosDefH X ↔ IsHermPosDefH (g.1 * X * g.1ᴴ) :=
  fun g X => hpd_unit_iff reH g X

theorem quat_b (n : ℕ) : 2 ≤ n → ∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ),
    (∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ), IsHermPosDefH X → g.1 * X * g.1ᴴ = X) ↔
      g = 1 ∨ g = -1 := by
  intro hn g
  constructor
  · intro H
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have H' : ∀ X, HPD reH X → g.1 * X * g.1ᴴ = id X := fun X hX => H X hX
    have hfix := fix_of_hpd reH hpH g.1 id (fun _ _ => rfl) H'
    obtain ⟨c, hc1, hcg⟩ := scalar_of_fix hzH hcH g.1 (fun u _ k l => hfix u k l)
    have hgu : ∀ (v : Fin (m + 2) → Quaternion ℝ) k, (g.1 *ᵥ v) k = c * v k := by
      intro v k
      rw [hcg, smul_mulVec, one_mulVec]
      rfl
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hsc : star c * c = 1 := by rw [hcH, hc1]
    have hcq : ∀ q : Quaternion ℝ, c * q = q * c := by
      intro q
      have h := hfix (Pi.single 0 1 + Pi.single 1 q) 1 0
      have hu0 : (Pi.single 0 1 + Pi.single 1 q : Fin (m + 2) → Quaternion ℝ) 0 = 1 := by
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, add_zero]
      have hu1 : (Pi.single 0 1 + Pi.single 1 q : Fin (m + 2) → Quaternion ℝ) 1 = q := by
        rw [Pi.add_apply, Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, zero_add]
      rw [hgu, hgu, id_eq, vecMulVec_apply, Pi.star_apply, hu0, hu1, mul_one, star_one,
        mul_one] at h
      calc c * q = c * q * (star c * c) := by rw [hsc, mul_one]
        _ = c * q * star c * c := (mul_assoc _ _ _).symm
        _ = q * c := by rw [h]
    rcases quat_central c hcq hc1 with hc | hc
    · left
      apply Units.ext
      rw [hcg, hc, one_smul, Units.val_one]
    · right
      apply Units.ext
      rw [hcg, hc, Units.val_neg, Units.val_one, neg_one_smul]
  · rintro (rfl | rfl) X _
    · simp
    · simp

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_216368.main := by
  exact ⟨fun n T => ⟨Sol.lorentz_forward n T, Sol.lorentz_backward n T⟩,
    fun n => ⟨Sol.real_a n, Sol.real_b n⟩,
    fun n => ⟨Sol.complex_a n, Sol.complex_b n, Sol.complex_c n, Sol.complex_d n⟩,
    fun n => ⟨Sol.quat_a n, Sol.quat_b n⟩⟩
