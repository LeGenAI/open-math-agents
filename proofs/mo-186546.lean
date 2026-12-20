import OMAStatements.S_mo_186546
import Mathlib

namespace Sol

open OMA.S_mo_186546

/-! Finite sums -/

theorem natSum_eq (n : ℕ) (g : ℕ → ℤ) : natSum n g = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih, Finset.sum_range_succ]

theorem intRangeSum_eq (B : ℕ) (g : ℤ → ℤ) :
    intRangeSum B g = ∑ x ∈ Finset.Icc (-(B:ℤ)) B, g x := by
  rw [intRangeSum, natSum_eq]
  refine Finset.sum_nbij' (fun j : ℕ => (j:ℤ) - B) (fun x : ℤ => (x + B).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    omega
  · intro j _
    rfl

theorem intRangeSum_zero (B : ℕ) : intRangeSum B (fun _ => 0) = 0 := by
  simp [intRangeSum, natSum_eq]

theorem intRangeSum_one (g : ℤ → ℤ) : intRangeSum 1 g = g (-1) + g 0 + g 1 := by
  simp [intRangeSum, natSum_eq, Finset.sum_range_succ]

theorem intRangeSum_two (g : ℤ → ℤ) :
    intRangeSum 2 g = g (-2) + g (-1) + g 0 + g 1 + g 2 := by
  simp [intRangeSum, natSum_eq, Finset.sum_range_succ]

theorem linComb_eq (r : ℕ) (c : Fin r → ℤ) (fs : Fin r → QSeries) (n : ℕ) :
    linComb r c fs n = ∑ i : Fin r, c i * fs i n := by
  simp only [linComb]
  rw [natSum_eq, Finset.sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [i.isLt]

theorem countPred_add (n k : ℕ) (P : ℕ → Bool) :
    countPred (n + k) P = countPred n P + countPred k (fun j => P (n + j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [countPred]
    rw [ih]
    simp only [Nat.add_assoc]

/-! The characters -/

theorem chi4_mod (n : ℕ) : chi4 n = chi4 (n % 4) := by
  unfold chi4
  rw [Nat.mod_mod]

theorem chi3_mod (n : ℕ) : chi3 n = chi3 (n % 3) := by
  unfold chi3
  rw [Nat.mod_mod]

theorem chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  rw [chi4_mod (m * n), chi4_mod m, chi4_mod n, Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize m % 4 = x at *
  generalize n % 4 = y at *
  interval_cases x <;> interval_cases y <;> decide

theorem chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  rw [chi3_mod (m * n), chi3_mod m, chi3_mod n, Nat.mul_mod]
  have hm : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hn : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize m % 3 = x at *
  generalize n % 3 = y at *
  interval_cases x <;> interval_cases y <;> decide

theorem chi4_range (n : ℕ) : chi4 n = -1 ∨ chi4 n = 0 ∨ chi4 n = 1 := by
  rw [chi4_mod]
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = x at *
  interval_cases x <;> decide

theorem chi3_range (n : ℕ) : chi3 n = -1 ∨ chi3 n = 0 ∨ chi3 n = 1 := by
  rw [chi3_mod]
  have h : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize n % 3 = x at *
  interval_cases x <;> decide

theorem chi4_eq_neg_one (n : ℕ) (h : chi4 n = -1) : n % 4 = 3 := by
  rw [chi4_mod] at h
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h0 | h0 | h0 | h0 <;> rw [h0] at h <;>
    first | exact h0 | exact absurd h (by decide)

theorem chi3_eq_neg_one (n : ℕ) (h : chi3 n = -1) : n % 3 = 2 := by
  rw [chi3_mod] at h
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h0 | h0 | h0 <;> rw [h0] at h <;>
    first | exact h0 | exact absurd h (by decide)

theorem gauss_ne (a b : ℤ) (n : ℕ) (hn : n % 4 = 3) : ¬ (a * a + b * b = (n:ℤ)) := by
  intro h
  have key : ∀ x y : ZMod 4, x * x + y * y ≠ 3 := by decide
  apply key (a : ZMod 4) (b : ZMod 4)
  have h2 : ((a * a + b * b : ℤ) : ZMod 4) = ((n : ℤ) : ZMod 4) := by rw [h]
  push_cast at h2
  rw [h2, ← ZMod.natCast_mod, hn]
  simp

theorem eis_ne (a b : ℤ) (n : ℕ) (hn : n % 3 = 2) :
    ¬ (a * a + a * b + b * b = (n:ℤ)) := by
  intro h
  have key : ∀ x y : ZMod 3, x * x + x * y + y * y ≠ 2 := by decide
  apply key (a : ZMod 3) (b : ZMod 3)
  have h2 : ((a * a + a * b + b * b : ℤ) : ZMod 3) = ((n : ℤ) : ZMod 3) := by rw [h]
  push_cast at h2
  rw [h2, ← ZMod.natCast_mod, hn]
  simp

/-! Gaussian and Eisenstein powers inside `ℂ` -/

noncomputable def om : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem om_re : om.re = 1 / 2 := rfl

theorem om_im : om.im = Real.sqrt 3 / 2 := rfl

theorem om_sq : om ^ 2 = om - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, om_re, om_im]
    linear_combination (-1 / 4 : ℝ) * h3
  · rw [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, om_re, om_im]
    ring

theorem om_cube : om ^ 3 = -1 := by
  linear_combination (om + 1) * om_sq

theorem om6 : om ^ 6 = 1 := by
  linear_combination (om ^ 3 - 1) * om_cube

theorem gaussPow_repr (a b : ℤ) (m : ℕ) :
    ((gaussPow a b m).1 : ℂ) + ((gaussPow a b m).2 : ℂ) * Complex.I
      = ((a:ℂ) + (b:ℂ) * Complex.I) ^ m := by
  induction m with
  | zero => simp [gaussPow]
  | succ m ih =>
    rw [pow_succ, ← ih]
    simp only [gaussPow, gaussMul]
    push_cast
    linear_combination (-((gaussPow a b m).2 : ℂ) * (b:ℂ)) * Complex.I_sq

theorem eisPow_repr (a b : ℤ) (m : ℕ) :
    ((eisPow a b m).1 : ℂ) + ((eisPow a b m).2 : ℂ) * om = ((a:ℂ) + (b:ℂ) * om) ^ m := by
  induction m with
  | zero => simp [eisPow]
  | succ m ih =>
    rw [pow_succ, ← ih]
    simp only [eisPow, eisMul]
    push_cast
    linear_combination (-((eisPow a b m).2 : ℂ) * (b:ℂ)) * om_sq

theorem gauss_re (a b : ℤ) (m : ℕ) :
    ((gaussPow a b m).1 : ℝ) = (((a:ℂ) + (b:ℂ) * Complex.I) ^ m).re := by
  rw [← gaussPow_repr]
  simp

theorem eis_re (a b : ℤ) (m : ℕ) :
    2 * ((eisPow a b m).1 : ℝ) + ((eisPow a b m).2 : ℝ)
      = (2 * ((a:ℂ) + (b:ℂ) * om) ^ m).re := by
  rw [← eisPow_repr]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, om_re, om_im]
  ring

theorem gauss_eq (a b x y : ℤ) (m : ℕ)
    (h : ((a:ℂ) + (b:ℂ) * Complex.I) ^ m = (x:ℂ) + (y:ℂ) * Complex.I) :
    gaussPow a b m = (x, y) := by
  rw [← gaussPow_repr] at h
  have h1 : ((gaussPow a b m).1 : ℝ) = x := by simpa using congrArg Complex.re h
  have h2 : ((gaussPow a b m).2 : ℝ) = y := by simpa using congrArg Complex.im h
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem eis_eq (a b x y : ℤ) (m : ℕ)
    (h : ((a:ℂ) + (b:ℂ) * om) ^ m = (x:ℂ) + (y:ℂ) * om) :
    eisPow a b m = (x, y) := by
  rw [← eisPow_repr] at h
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, om_re, om_im] at hre him
  have e2 : ((eisPow a b m).2 : ℝ) = y := by
    have h3 : (((eisPow a b m).2 : ℝ) - y) * (Real.sqrt 3 / 2) = 0 := by
      linear_combination him
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd (by linarith : Real.sqrt 3 = 0) hs
  have e1 : ((eisPow a b m).1 : ℝ) = x := by
    linear_combination hre - (1 / 2 : ℝ) * e2
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem gauss_unit (a b : ℤ) (h4 : ((a:ℂ) + (b:ℂ) * Complex.I) ^ 4 = 1) (m : ℕ) :
    gaussPow a b (4 * m) = (1, 0) :=
  gauss_eq a b 1 0 (4 * m) (by rw [pow_mul, h4, one_pow]; simp)

theorem gauss_twelve (a b : ℤ) (h4 : ((a:ℂ) + (b:ℂ) * Complex.I) ^ 4 = -4) (m : ℕ) :
    gaussPow a b (12 * m) = ((-64) ^ m, 0) :=
  gauss_eq a b ((-64) ^ m) 0 (12 * m) (by
    rw [show 12 * m = 4 * (3 * m) by ring, pow_mul, h4, pow_mul]
    norm_num)

theorem eis_unit (a b : ℤ) (h6 : ((a:ℂ) + (b:ℂ) * om) ^ 6 = 1) (m : ℕ) :
    eisPow a b (6 * m) = (1, 0) :=
  eis_eq a b 1 0 (6 * m) (by rw [pow_mul, h6, one_pow]; simp)

theorem g10 (m : ℕ) : gaussPow 1 0 (4 * m) = (1, 0) := gauss_unit 1 0 (by norm_num) m

theorem gm10 (m : ℕ) : gaussPow (-1) 0 (4 * m) = (1, 0) := gauss_unit (-1) 0 (by norm_num) m

theorem g01 (m : ℕ) : gaussPow 0 1 (4 * m) = (1, 0) :=
  gauss_unit 0 1 (by push_cast; linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq) m

theorem g0m1 (m : ℕ) : gaussPow 0 (-1) (4 * m) = (1, 0) :=
  gauss_unit 0 (-1) (by push_cast; linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq) m

theorem g11 (m : ℕ) : gaussPow 1 1 (12 * m) = ((-64) ^ m, 0) :=
  gauss_twelve 1 1 (by
    push_cast; linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * Complex.I_sq) m

theorem g1m1 (m : ℕ) : gaussPow 1 (-1) (12 * m) = ((-64) ^ m, 0) :=
  gauss_twelve 1 (-1) (by
    push_cast; linear_combination (Complex.I ^ 2 - 4 * Complex.I + 5) * Complex.I_sq) m

theorem gm11 (m : ℕ) : gaussPow (-1) 1 (12 * m) = ((-64) ^ m, 0) :=
  gauss_twelve (-1) 1 (by
    push_cast; linear_combination (Complex.I ^ 2 - 4 * Complex.I + 5) * Complex.I_sq) m

theorem gm1m1 (m : ℕ) : gaussPow (-1) (-1) (12 * m) = ((-64) ^ m, 0) :=
  gauss_twelve (-1) (-1) (by
    push_cast; linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * Complex.I_sq) m

theorem e10 (m : ℕ) : eisPow 1 0 (6 * m) = (1, 0) := eis_unit 1 0 (by norm_num) m

theorem em10 (m : ℕ) : eisPow (-1) 0 (6 * m) = (1, 0) := eis_unit (-1) 0 (by norm_num) m

theorem e01 (m : ℕ) : eisPow 0 1 (6 * m) = (1, 0) :=
  eis_unit 0 1 (by push_cast; linear_combination om6) m

theorem e0m1 (m : ℕ) : eisPow 0 (-1) (6 * m) = (1, 0) :=
  eis_unit 0 (-1) (by push_cast; linear_combination om6) m

theorem e1m1 (m : ℕ) : eisPow 1 (-1) (6 * m) = (1, 0) :=
  eis_unit 1 (-1) (by
    have e : ((1:ℤ):ℂ) + ((-1:ℤ):ℂ) * om = -(om ^ 2) := by
      push_cast; linear_combination om_sq
    rw [e]; linear_combination (om ^ 6 + 1) * om6) m

theorem em11 (m : ℕ) : eisPow (-1) 1 (6 * m) = (1, 0) :=
  eis_unit (-1) 1 (by
    have e : ((-1:ℤ):ℂ) + ((1:ℤ):ℂ) * om = om ^ 2 := by
      push_cast; linear_combination (-1 : ℂ) * om_sq
    rw [e]; linear_combination (om ^ 6 + 1) * om6) m

/-! Rotation invariance of the box sums -/

theorem box_inv {M : Type*} [AddCommMonoid M] (B : ℕ) (N : ℤ → ℤ → ℤ) (n : ℤ)
    (F : ℤ → ℤ → M) (σ τ : ℤ × ℤ → ℤ × ℤ)
    (h1 : ∀ p, σ (τ p) = p) (h2 : ∀ p, τ (σ p) = p)
    (hN : ∀ p : ℤ × ℤ, N (σ p).1 (σ p).2 = N p.1 p.2)
    (hB : ∀ a b, N a b = n → -(B:ℤ) ≤ a ∧ a ≤ B ∧ -(B:ℤ) ≤ b ∧ b ≤ B) :
    ∑ a ∈ Finset.Icc (-(B:ℤ)) B, ∑ b ∈ Finset.Icc (-(B:ℤ)) B,
        (if N a b = n then F (σ (a, b)).1 (σ (a, b)).2 else 0) =
      ∑ a ∈ Finset.Icc (-(B:ℤ)) B, ∑ b ∈ Finset.Icc (-(B:ℤ)) B,
        (if N a b = n then F a b else 0) := by
  have hτ : ∀ p : ℤ × ℤ, N (τ p).1 (τ p).2 = N p.1 p.2 := by
    intro p
    have h := hN (τ p)
    rw [h1] at h
    exact h.symm
  have key : ∑ p ∈ (Finset.Icc (-(B:ℤ)) B ×ˢ Finset.Icc (-(B:ℤ)) B).filter
        (fun p : ℤ × ℤ => N p.1 p.2 = n), F (σ p).1 (σ p).2
      = ∑ p ∈ (Finset.Icc (-(B:ℤ)) B ×ˢ Finset.Icc (-(B:ℤ)) B).filter
        (fun p : ℤ × ℤ => N p.1 p.2 = n), F p.1 p.2 := by
    refine Finset.sum_nbij' σ τ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have e : N (σ p).1 (σ p).2 = n := (hN p).trans hp.2
      have hb := hB _ _ e
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, e⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have e : N (τ p).1 (τ p).2 = n := (hτ p).trans hp.2
      have hb := hB _ _ e
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, e⟩
    · intro p _
      exact h2 p
    · intro p _
      exact h1 p
    · intro p _
      rfl
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product, Finset.sum_product] at key
  exact key

theorem gauss_bound (n : ℕ) (hn : n ≠ 0) (a b : ℤ) (h : a * a + b * b = (n:ℤ)) :
    -(n:ℤ) ≤ a ∧ a ≤ n ∧ -(n:ℤ) ≤ b ∧ b ≤ n := by
  have hn1 : (1:ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1), sq_nonneg (b - 1), sq_nonneg (b + 1),
      sq_nonneg a, sq_nonneg b]

theorem eis_bound (n : ℕ) (hn : n ≠ 0) (a b : ℤ) (h : a * a + a * b + b * b = (n:ℤ)) :
    -(n:ℤ) ≤ a ∧ a ≤ n ∧ -(n:ℤ) ≤ b ∧ b ≤ n := by
  have hn1 : (1:ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg (a + 2 * b), sq_nonneg (a - 1),
      sq_nonneg (a + 1), sq_nonneg (b - 1), sq_nonneg (b + 1)]

theorem gauss_st (x y : ℤ) : ((-(-x), y) : ℤ × ℤ) = (x, y) := by rw [neg_neg]

theorem gauss_ts (x y : ℤ) : ((x, -(-y)) : ℤ × ℤ) = (x, y) := by rw [neg_neg]

theorem gauss_N (x y : ℤ) : (-y) * (-y) + x * x = x * x + y * y := by ring

theorem eis_st (x y : ℤ) : ((-(-x), x + y + -x) : ℤ × ℤ) = (x, y) := by
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem eis_ts (x y : ℤ) : ((-y + (x + y), -(-y)) : ℤ × ℤ) = (x, y) := by
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem eis_N (x y : ℤ) :
    (-y) * (-y) + (-y) * (x + y) + (x + y) * (x + y) = x * x + x * y + y * y := by ring

theorem ge4 (a b : ℤ) :
    ((-b : ℤ) : ℂ) + (a : ℂ) * Complex.I = Complex.I * ((a:ℂ) + (b:ℂ) * Complex.I) := by
  push_cast
  linear_combination (-(b:ℂ)) * Complex.I_sq

theorem ge3 (a b : ℤ) :
    ((-b : ℤ) : ℂ) + ((a + b : ℤ) : ℂ) * om = om * ((a:ℂ) + (b:ℂ) * om) := by
  push_cast
  linear_combination (-(b:ℂ)) * om_sq

noncomputable def T4 (m n : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc (-(n:ℤ)) n, ∑ b ∈ Finset.Icc (-(n:ℤ)) n,
    if a * a + b * b = (n:ℤ) then ((a:ℂ) + (b:ℂ) * Complex.I) ^ m else 0

noncomputable def T3 (m n : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc (-(n:ℤ)) n, ∑ b ∈ Finset.Icc (-(n:ℤ)) n,
    if a * a + a * b + b * b = (n:ℤ) then 2 * ((a:ℂ) + (b:ℂ) * om) ^ m else 0

theorem T4_rot (m n : ℕ) (hn : n ≠ 0) : T4 m n = Complex.I ^ m * T4 m n := by
  have hb := box_inv n (fun a b => a * a + b * b) (n:ℤ)
    (fun a b => ((a:ℂ) + (b:ℂ) * Complex.I) ^ m)
    (fun p => (-p.2, p.1)) (fun p => (p.2, -p.1))
    (fun p => gauss_st p.1 p.2) (fun p => gauss_ts p.1 p.2) (fun p => gauss_N p.1 p.2)
    (gauss_bound n hn)
  calc T4 m n = ∑ a ∈ Finset.Icc (-(n:ℤ)) n, ∑ b ∈ Finset.Icc (-(n:ℤ)) n,
        (if a * a + b * b = (n:ℤ) then (((-b : ℤ) : ℂ) + (a:ℂ) * Complex.I) ^ m else 0) :=
          hb.symm
    _ = Complex.I ^ m * T4 m n := by
        unfold T4
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs
        · rw [ge4 a b, mul_pow]
        · rw [mul_zero]

theorem T3_rot (m n : ℕ) (hn : n ≠ 0) : T3 m n = om ^ m * T3 m n := by
  have hb := box_inv n (fun a b => a * a + a * b + b * b) (n:ℤ)
    (fun a b => 2 * ((a:ℂ) + (b:ℂ) * om) ^ m)
    (fun p => (-p.2, p.1 + p.2)) (fun p => (p.1 + p.2, -p.1))
    (fun p => eis_st p.1 p.2) (fun p => eis_ts p.1 p.2) (fun p => eis_N p.1 p.2)
    (eis_bound n hn)
  calc T3 m n = ∑ a ∈ Finset.Icc (-(n:ℤ)) n, ∑ b ∈ Finset.Icc (-(n:ℤ)) n,
        (if a * a + a * b + b * b = (n:ℤ) then
          2 * (((-b : ℤ) : ℂ) + ((a + b : ℤ) : ℂ) * om) ^ m else 0) := hb.symm
    _ = om ^ m * T3 m n := by
        unfold T3
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs
        · rw [ge3 a b, mul_pow]
          ring
        · rw [mul_zero]

theorem I_pow_ne_one (m : ℕ) (hm : m % 4 ≠ 0) : Complex.I ^ m ≠ 1 := by
  rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  intro h
  have h3 : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h3 with h' | h' | h'
  · rw [h', pow_one] at h
    have := congrArg Complex.im h
    simp at this
  · rw [h', Complex.I_sq] at h
    have := congrArg Complex.re h
    norm_num at this
  · rw [h', show (3:ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq] at h
    have := congrArg Complex.im h
    simp at this

theorem om_pow_ne_one (m : ℕ) (hm : m % 6 ≠ 0) : om ^ m ≠ 1 := by
  rw [← Nat.div_add_mod m 6, pow_add, pow_mul, om6, one_pow, one_mul]
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.one_re] at hre
  have h5 : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases h5 with h' | h' | h' | h' | h'
  · rw [h', pow_one, om_re] at hre
    norm_num at hre
  · rw [h', om_sq, Complex.sub_re, Complex.one_re, om_re] at hre
    norm_num at hre
  · rw [h', om_cube] at hre
    norm_num at hre
  · rw [h', show om ^ 4 = -om by linear_combination om * om_cube, Complex.neg_re, om_re] at hre
    norm_num at hre
  · rw [h', show om ^ 5 = 1 - om by linear_combination om ^ 2 * om_cube - om_sq,
      Complex.sub_re, Complex.one_re, om_re] at hre
    norm_num at hre

theorem theta4_re (k n : ℕ) (hn : n ≠ 0) : ((theta4 k n : ℤ) : ℝ) = (T4 (k - 1) n).re := by
  simp only [theta4, if_neg hn, intRangeSum_eq, T4, Complex.re_sum]
  push_cast
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  split_ifs
  · exact gauss_re a b (k - 1)
  · simp

theorem theta3_re (k n : ℕ) (hn : n ≠ 0) : ((theta3 k n : ℤ) : ℝ) = (T3 (k - 1) n).re := by
  simp only [theta3, if_neg hn, intRangeSum_eq, T3, Complex.re_sum]
  push_cast
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  split_ifs
  · exact eis_re a b (k - 1)
  · simp

theorem theta4_vanish (k n : ℕ) (hk : (k - 1) % 4 ≠ 0) : theta4 k n = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [theta4]
  have hT : T4 (k - 1) n = 0 := by
    have h := T4_rot (k - 1) n hn
    have hI := I_pow_ne_one (k - 1) hk
    have h0 : (1 - Complex.I ^ (k - 1)) * T4 (k - 1) n = 0 := by
      rw [sub_mul, one_mul, ← h, sub_self]
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact absurd (sub_eq_zero.1 h').symm hI
    · exact h'
  have h := theta4_re k n hn
  rw [hT, Complex.zero_re] at h
  exact_mod_cast h

theorem theta3_vanish (k n : ℕ) (hk : (k - 1) % 6 ≠ 0) : theta3 k n = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [theta3]
  have hT : T3 (k - 1) n = 0 := by
    have h := T3_rot (k - 1) n hn
    have hw := om_pow_ne_one (k - 1) hk
    have h0 : (1 - om ^ (k - 1)) * T3 (k - 1) n = 0 := by
      rw [sub_mul, one_mul, ← h, sub_self]
    rcases mul_eq_zero.1 h0 with h' | h'
    · exact absurd (sub_eq_zero.1 h').symm hw
    · exact h'
  have h := theta3_re k n hn
  rw [hT, Complex.zero_re] at h
  exact_mod_cast h

/-! CM property and small coefficients -/

theorem theta4_cm (k : ℕ) : HasCMBy chi4 (theta4 k) := by
  refine ⟨by simp [theta4], fun n hn => ?_⟩
  have h4 := chi4_eq_neg_one n hn
  have hc : ∀ a b : ℤ, ¬ (a * a + b * b = (n:ℤ)) := fun a b => gauss_ne a b n h4
  simp [theta4, hc, intRangeSum_zero]

theorem theta3_cm (k : ℕ) : HasCMBy chi3 (theta3 k) := by
  refine ⟨by simp [theta3], fun n hn => ?_⟩
  have h3 := chi3_eq_neg_one n hn
  have hc : ∀ a b : ℤ, ¬ (a * a + a * b + b * b = (n:ℤ)) := fun a b => eis_ne a b n h3
  simp [theta3, hc, intRangeSum_zero]

theorem theta4_one (m : ℕ) : theta4 (4 * m + 1) 1 = 4 := by
  norm_num [theta4, intRangeSum_one, g10 m, gm10 m, g01 m, g0m1 m]

theorem theta3_one (m : ℕ) : theta3 (6 * m + 1) 1 = 12 := by
  norm_num [theta3, intRangeSum_one, e10 m, em10 m, e01 m, e0m1 m, e1m1 m, em11 m]

theorem theta4_two (m : ℕ) : theta4 (12 * m + 1) 2 = 4 * (-64) ^ m := by
  norm_num [theta4, intRangeSum_two, g11 m, g1m1 m, gm11 m, gm1m1 m] <;> ring

/-! The twelve conjuncts -/

theorem c1 : ∃ χ4 : QuadChar, χ4.val = chi4 :=
  ⟨⟨chi4, by decide, chi4_mul, chi4_range⟩, rfl⟩

theorem c2 : ∃ χ3 : QuadChar, χ3.val = chi3 :=
  ⟨⟨chi3, by decide, chi3_mul, chi3_range⟩, rfl⟩

theorem c3 : ∀ (χ : QuadChar) (f : QSeries),
    HasCMBy χ.val f ↔ (f 0 = 0 ∧ ∀ n : Nat, χ.val n ≠ 0 → twistOp χ.val f n = f n) := by
  intro χ f
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    rcases χ.val_range n with h1 | h1 | h1
    · simp [twistOp, h1, h n h1]
    · exact absurd h1 hn
    · simp [twistOp, h1]
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    have h1 := h n (by rw [hn]; norm_num)
    simp only [twistOp, hn] at h1
    linarith

theorem c4 : ∀ (χ : QuadChar) (f g : QSeries) (c₁ c₂ : Int),
    HasCMBy χ.val f → HasCMBy χ.val g →
    HasCMBy χ.val (fun n => c₁ * f n + c₂ * g n) := by
  intro χ f g c₁ c₂ hf hg
  obtain ⟨hf0, hf⟩ := hf
  obtain ⟨hg0, hg⟩ := hg
  exact ⟨by simp [hf0, hg0], fun n hn => by simp [hf n hn, hg n hn]⟩

theorem c5 : ∀ k : Nat, HasCMBy chi4 (theta4 k) ∧ HasCMBy chi3 (theta3 k) :=
  fun k => ⟨theta4_cm k, theta3_cm k⟩

theorem c6 : ∀ k n : Nat, (k - 1) % 4 ≠ 0 → theta4 k n = 0 :=
  fun k n hk => theta4_vanish k n hk

theorem c7 : ∀ k n : Nat, (k - 1) % 6 ≠ 0 → theta3 k n = 0 :=
  fun k n hk => theta3_vanish k n hk

theorem c8 : ∀ m : Nat, theta4 (4 * m + 1) 1 = 4 ∧ theta3 (6 * m + 1) 1 = 12 :=
  fun m => ⟨theta4_one m, theta3_one m⟩

theorem c9 : ∀ (m : Nat) (c₁ c₂ : Int),
    (∀ n : Nat, c₁ * theta4 (12 * m + 1) n + c₂ * theta3 (12 * m + 1) n = 0) →
    c₁ = 0 ∧ c₂ = 0 := by
  intro m c₁ c₂ h
  have h1 := h 1
  have h2 := h 2
  have e1 : theta4 (12 * m + 1) 1 = 4 := by
    have := theta4_one (3 * m)
    rwa [show 4 * (3 * m) + 1 = 12 * m + 1 by ring] at this
  have e2 : theta3 (12 * m + 1) 1 = 12 := by
    have := theta3_one (2 * m)
    rwa [show 6 * (2 * m) + 1 = 12 * m + 1 by ring] at this
  have e3 : theta4 (12 * m + 1) 2 = 4 * (-64) ^ m := theta4_two m
  have e4 : theta3 (12 * m + 1) 2 = 0 := (theta3_cm (12 * m + 1)).2 2 (by decide)
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have hp : (4 * (-64 : ℤ) ^ m) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  have hc1 : c₁ = 0 := by
    have h3 : c₁ * (4 * (-64) ^ m) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right hp
  refine ⟨hc1, ?_⟩
  rw [hc1] at h1
  linarith

theorem c10 : ∀ (χ : QuadChar) (d : Nat) (f : QSeries),
    0 < d → χ.val d = 1 → HasCMBy χ.val f → HasCMBy χ.val (oldformShift d f) := by
  intro χ d f hd hχ hf
  obtain ⟨h0, h⟩ := hf
  refine ⟨by simp [oldformShift, h0], fun n hn => ?_⟩
  simp only [oldformShift]
  split_ifs with hdn
  · obtain ⟨q, rfl⟩ := hdn
    rw [Nat.mul_div_cancel_left q hd]
    apply h
    rw [χ.val_mul, hχ, one_mul] at hn
    exact hn
  · rfl

theorem c11 : ∀ (r : Nat) (d : Fin r → Nat) (f : QSeries),
    (∀ i : Fin r, 0 < d i) →
    (∀ i j : Fin r, i.val < j.val → d i < d j) →
    f 0 = 0 → f 1 ≠ 0 →
    ∀ c : Fin r → Int,
      (∀ n : Nat, linComb r c (fun i => oldformShift (d i) f) n = 0) →
      ∀ i : Fin r, c i = 0 := by
  intro r d f hd hmono _ h1 c hc
  have key : ∀ k : ℕ, ∀ i : Fin r, i.val = k → c i = 0 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih i hik
    have h := hc (d i)
    rw [linComb_eq, Finset.sum_eq_single i] at h
    · have e : oldformShift (d i) f (d i) = f 1 := by
        simp only [oldformShift]
        rw [if_pos (dvd_refl _), Nat.div_self (hd i)]
      rw [e] at h
      exact (mul_eq_zero.1 h).resolve_right h1
    · intro j _ hji
      have hne : j.val ≠ i.val := fun hv => hji (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j.val (by omega) j rfl, zero_mul]
      · have hlt' : d i < d j := hmono i j hgt
        have hnd : ¬ d j ∣ d i := Nat.not_dvd_of_pos_of_lt (hd i) hlt'
        have e : oldformShift (d j) f (d i) = 0 := by
          simp only [oldformShift]
          rw [if_neg hnd]
        rw [e, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  intro i
  exact key i.val i rfl

theorem supp4_mod (n : ℕ) : supp4 n = supp4 (n % 4) := by
  unfold supp4
  rw [chi4_mod n]

theorem supp3_mod (n : ℕ) : supp3 n = supp3 (n % 3) := by
  unfold supp3
  rw [chi3_mod n]

theorem supp4_per (t j : ℕ) : supp4 (4 * t + j) = supp4 j := by
  rw [supp4_mod (4 * t + j), supp4_mod j, show (4 * t + j) % 4 = j % 4 by omega]

theorem supp3_per (t j : ℕ) : supp3 (3 * t + j) = supp3 j := by
  rw [supp3_mod (3 * t + j), supp3_mod j, show (3 * t + j) % 3 = j % 3 by omega]

theorem suppBoth_per (t j : ℕ) : suppBoth (12 * t + j) = suppBoth j := by
  unfold suppBoth
  rw [show 12 * t + j = 4 * (3 * t) + j by ring, supp4_per,
    show 4 * (3 * t) + j = 3 * (4 * t) + j by ring, supp3_per]

theorem c12 : ∀ t : Nat,
    countPred (4 * t) supp4 = 3 * t ∧
    countPred (3 * t) supp3 = 2 * t ∧
    countPred (12 * t) suppBoth = 6 * t := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h4, h3, h12⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [show 4 * (t + 1) = 4 * t + 4 by ring, countPred_add, h4,
        show (fun j => supp4 (4 * t + j)) = supp4 from funext (supp4_per t),
        show countPred 4 supp4 = 3 by decide]
      ring
    · rw [show 3 * (t + 1) = 3 * t + 3 by ring, countPred_add, h3,
        show (fun j => supp3 (3 * t + j)) = supp3 from funext (supp3_per t),
        show countPred 3 supp3 = 2 by decide]
      ring
    · rw [show 12 * (t + 1) = 12 * t + 12 by ring, countPred_add, h12,
        show (fun j => suppBoth (12 * t + j)) = suppBoth from funext (suppBoth_per t),
        show countPred 12 suppBoth = 6 by decide]
      ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_186546.main :=
  ⟨Sol.c1, Sol.c2, Sol.c3, Sol.c4, Sol.c5, Sol.c6, Sol.c7, Sol.c8, Sol.c9, Sol.c10, Sol.c11,
    Sol.c12⟩
