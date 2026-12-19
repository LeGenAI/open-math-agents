import OMAStatements.S_mo_185229
import Mathlib

open OMA.S_mo_185229

namespace Sol

theorem ev_pred (a : ℤ) : (2:ℤ) ∣ a * (a - 1) := by
  have h := (Int.even_mul_succ_self (a - 1)).two_dvd
  have e : (a - 1) * (a - 1 + 1) = a * (a - 1) := by ring
  rw [e] at h
  exact h

theorem dvd6 (n : ℤ) : (6:ℤ) ∣ (n - 1) * n * (n + 1) := by
  have h : ∀ x : ZMod 6, (x - 1) * x * (x + 1) = 0 := by decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n - 1) * n * (n + 1)) 6).mp
    (by push_cast; exact h _)
  exact_mod_cast h2

theorem dvd24 (n : ℤ) : (24:ℤ) ∣ (n - 1) * n * (n + 1) * (n + 2) := by
  have h : ∀ x : ZMod 24, (x - 1) * x * (x + 1) * (x + 2) = 0 := by decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n - 1) * n * (n + 1) * (n + 2)) 24).mp
    (by push_cast; exact h _)
  exact_mod_cast h2

theorem dvd4 (n : ℤ) : (4:ℤ) ∣ n * n * (n * n - 5) := by
  have h : ∀ x : ZMod 4, x * x * (x * x - 5) = 0 := by decide
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (n * n * (n * n - 5)) 4).mp
    (by push_cast; exact h _)
  exact_mod_cast h2

theorem part1_aux (a b : ℤ) :
    (a * (a + 1)) / 2 + (b * (b - 1)) / 2 - a * b = ((a - b) * ((a - b) + 1)) / 2 ∧
    (a * (a - 1)) / 2 + (b * (b + 1)) / 2 - a * b = ((a - b) * ((a - b) - 1)) / 2 ∧
    ((a * (a + 1)) / 2 + (b * (b - 1)) / 2 - a * b)
      + ((a * (a - 1)) / 2 + (b * (b + 1)) / 2 - a * b) = (a - b) * (a - b) := by
  have hP : a * (a + 1) / 2 * 2 = a * (a + 1) :=
    Int.ediv_mul_cancel (Int.even_mul_succ_self a).two_dvd
  have hQ : b * (b - 1) / 2 * 2 = b * (b - 1) := Int.ediv_mul_cancel (ev_pred b)
  have hR : (a - b) * ((a - b) + 1) / 2 * 2 = (a - b) * ((a - b) + 1) :=
    Int.ediv_mul_cancel (Int.even_mul_succ_self (a - b)).two_dvd
  have hP' : a * (a - 1) / 2 * 2 = a * (a - 1) := Int.ediv_mul_cancel (ev_pred a)
  have hQ' : b * (b + 1) / 2 * 2 = b * (b + 1) :=
    Int.ediv_mul_cancel (Int.even_mul_succ_self b).two_dvd
  have hR' : (a - b) * ((a - b) - 1) / 2 * 2 = (a - b) * ((a - b) - 1) :=
    Int.ediv_mul_cancel (ev_pred (a - b))
  refine ⟨?_, ?_, ?_⟩
  · have h : 2 * ((a * (a + 1)) / 2 + (b * (b - 1)) / 2 - a * b)
        = 2 * (((a - b) * ((a - b) + 1)) / 2) := by
      linear_combination hP + hQ - hR
    exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h
  · have h : 2 * ((a * (a - 1)) / 2 + (b * (b + 1)) / 2 - a * b)
        = 2 * (((a - b) * ((a - b) - 1)) / 2) := by
      linear_combination hP' + hQ' - hR'
    exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h
  · have h : 2 * (((a * (a + 1)) / 2 + (b * (b - 1)) / 2 - a * b)
        + ((a * (a - 1)) / 2 + (b * (b + 1)) / 2 - a * b)) = 2 * ((a - b) * (a - b)) := by
      linear_combination hP + hQ + hP' + hQ'
    exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) h

theorem U24 (S : SurfaceHRRData) (n : ℤ) :
    24 * universalChi S n =
      12 * chiL S * (chiL S + 1)
      - 12 * n * n * (S.L2 - S.LK)
      + 4 * n * (n * n - 1) * S.LK
      - (n - 1) * n * (n + 1) * (n + 2) * S.K2
      + 6 * n * n * (n * n - 5) * S.chiO := by
  have h1 : chiL S * (chiL S + 1) / 2 * 2 = chiL S * (chiL S + 1) :=
    Int.ediv_mul_cancel (Int.even_mul_succ_self _).two_dvd
  have h2 : (S.L2 - S.LK) / 2 * 2 = S.L2 - S.LK := by
    obtain ⟨m, hm⟩ := S.wu_parity
    rw [hm]
    omega
  have h3 : (n - 1) * n * (n + 1) / 6 * 6 = (n - 1) * n * (n + 1) :=
    Int.ediv_mul_cancel (dvd6 n)
  have h4 : (n - 1) * n * (n + 1) * (n + 2) / 24 * 24 = (n - 1) * n * (n + 1) * (n + 2) :=
    Int.ediv_mul_cancel (dvd24 n)
  have h5 : n * n * (n * n - 5) / 4 * 4 = n * n * (n * n - 5) :=
    Int.ediv_mul_cancel (dvd4 n)
  unfold universalChi
  linear_combination 12 * h1 - 12 * n * n * h2 + 4 * S.LK * h3 - S.K2 * h4 + 6 * S.chiO * h5

theorem chiL_q (S : SurfaceHRRData) :
    ((chiL S : ℤ) : ℚ) = ((S.L2 : ℚ) - S.LK) / 2 + S.chiO := by
  obtain ⟨m, hm⟩ := S.wu_parity
  have h1 : chiL S = m + S.chiO := by
    unfold chiL
    rw [hm]
    omega
  have h2 : ((S.L2 : ℚ) - S.LK) = 2 * m := by exact_mod_cast hm
  rw [h1, h2]
  push_cast
  ring

def Fq (S : SurfaceHRRData) (x : ℚ) : ℚ :=
  (12 * (((S.L2 : ℚ) - S.LK) / 2 + S.chiO) * ((((S.L2 : ℚ) - S.LK) / 2 + S.chiO) + 1)
    - 12 * x * x * ((S.L2 : ℚ) - S.LK) + 4 * x * (x * x - 1) * S.LK
    - (x - 1) * x * (x + 1) * (x + 2) * S.K2 + 6 * x * x * (x * x - 5) * S.chiO) / 24

theorem Uq (S : SurfaceHRRData) (n : ℤ) : ((universalChi S n : ℤ) : ℚ) = Fq S (n : ℚ) := by
  have h := U24 S n
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  rw [chiL_q] at h'
  unfold Fq
  linear_combination h' / 24

theorem sum_const (n : ℕ) : sumNat n (fun _ => (1 : ℚ)) = n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    rw [ih]
    push_cast
    ring

theorem sum_id (n : ℕ) : sumNat n (fun j => (j : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    rw [ih]
    push_cast
    ring

theorem sum_ch2 (A B : ℚ) (r : ℕ) : ∀ n : ℕ, n ≤ r + 1 →
    sumNat n (fun j => ((j : ℚ) * (j : ℚ) * A + 2 * (j : ℚ) * (((r - j : ℕ)) : ℚ) * B) / 2)
      = ((n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 * A
          + 2 * ((r : ℚ) * (n : ℚ) * ((n : ℚ) - 1) / 2
            - (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6) * B) / 2 := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [sumNat]
  | succ n ih =>
    intro hn
    simp only [sumNat]
    rw [ih (by omega), Nat.cast_sub (by omega : n ≤ r)]
    push_cast
    ring

theorem chSym_rk (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).rk = (r : ℚ) + 1 := by
  show sumNat (r + 1) (fun _ => (1 : ℚ)) = _
  rw [sum_const, Nat.cast_add, Nat.cast_one]

theorem chSym_c1L (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).c1L = 0 := rfl

theorem chSym_c1K (S : SurfaceHRRData) (r : ℕ) :
    (chSymOmega S r).c1K = (r : ℚ) * ((r : ℚ) + 1) / 2 := by
  show sumNat (r + 1) (fun j => (j : ℚ)) = _
  rw [sum_id, Nat.cast_add, Nat.cast_one]
  ring

theorem chSym_ch2 (S : SurfaceHRRData) (r : ℕ) :
    (chSymOmega S r).ch2 =
      ((r : ℚ) * ((r : ℚ) + 1) * (2 * (r : ℚ) + 1) / 6
          * ((S.K2 : ℚ) - 2 * (12 * (S.chiO : ℚ) - S.K2))
        + ((r : ℚ) - 1) * (r : ℚ) * ((r : ℚ) + 1) / 3 * (12 * (S.chiO : ℚ) - S.K2)) / 2 := by
  have h : S.c2 = 12 * S.chiO - S.K2 := by linarith [S.noether]
  have hc2 : (S.c2 : ℚ) = 12 * (S.chiO : ℚ) - (S.K2 : ℚ) := by exact_mod_cast h
  show sumNat (r + 1) (fun j => ((j : ℚ) * (j : ℚ) * ((S.K2 : ℚ) - 2 * (S.c2 : ℚ))
    + 2 * (j : ℚ) * (((r - j : ℕ)) : ℚ) * (S.c2 : ℚ)) / 2) = _
  rw [sum_ch2 ((S.K2 : ℚ) - 2 * (S.c2 : ℚ)) (S.c2 : ℚ) r (r + 1) le_rfl, hc2,
    Nat.cast_add, Nat.cast_one]
  ring

theorem jump_neg (S : SurfaceHRRData) (r : ℕ) :
    Fq S ((-(r : ℤ) : ℤ) : ℚ) - Fq S ((-(r : ℤ) - 2 : ℤ) : ℚ) = chiExcep S (-(r : ℤ)) := by
  have h0 : -(r : ℤ) ≤ 0 := by omega
  have ht : (-(-(r : ℤ))).toNat = r := by simp
  rw [chiExcep, if_pos h0, ht]
  simp only [hrrSurface, chMul, chLine, tdSurface, chSym_rk, chSym_c1L, chSym_c1K, chSym_ch2, Fq]
  push_cast
  ring

theorem jump_pos (S : SurfaceHRRData) (s : ℕ) :
    Fq S (((s : ℤ) + 2 : ℤ) : ℚ) - Fq S (((s : ℤ) + 2 - 2 : ℤ) : ℚ)
      = chiExcep S ((s : ℤ) + 2) := by
  have h0 : ¬ ((s : ℤ) + 2 ≤ 0) := by omega
  have h1 : ¬ ((s : ℤ) + 2 = 1) := by omega
  have ht : ((s : ℤ) + 2 - 2).toNat = s := by simp
  rw [chiExcep, if_neg h0, if_neg h1, ht]
  simp only [hrrSurface, chMul, chLine, tdSurface, chSym_rk, chSym_c1L, chSym_c1K, chSym_ch2, Fq]
  push_cast
  ring

theorem U_jump (S : SurfaceHRRData) (k : ℤ) :
    ((universalChi S k - universalChi S (k - 2) : ℤ) : ℚ) = chiExcep S k := by
  rw [Int.cast_sub, Uq, Uq]
  rcases le_or_gt k 0 with hk | hk
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -(r : ℤ) :=
      ⟨(-k).toNat, by have := Int.toNat_of_nonneg (show 0 ≤ -k by omega); omega⟩
    exact jump_neg S r
  · obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · rw [chiExcep, if_neg (show ¬ ((1 : ℤ) ≤ 0) by norm_num),
        if_pos (show (1 : ℤ) = 1 from rfl)]
      simp only [Fq]
      push_cast
      ring
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, k = (s : ℤ) + 2 :=
        ⟨(k - 2).toNat, by have := Int.toNat_of_nonneg (show 0 ≤ k - 2 by omega); omega⟩
      exact jump_pos S s

theorem U_zero (S : SurfaceHRRData) : universalChi S 0 = chiL S * (chiL S + 1) / 2 := by
  have h := U24 S 0
  have h' : 24 * universalChi S 0 = 12 * (chiL S * (chiL S + 1)) := by
    linear_combination h
  have hP : (2:ℤ) ∣ chiL S * (chiL S + 1) := (Int.even_mul_succ_self _).two_dvd
  generalize chiL S * (chiL S + 1) = P at h' hP ⊢
  omega

theorem U_neg_one (S : SurfaceHRRData) :
    universalChi S (-1) = chiL S * (chiL S - 1) / 2 := by
  have h := U24 S (-1)
  have hy : 2 * (chiL S - S.chiO) = S.L2 - S.LK := by
    obtain ⟨m, hm⟩ := S.wu_parity
    unfold chiL
    rw [hm]
    omega
  have h' : 24 * universalChi S (-1) = 12 * (chiL S * (chiL S - 1)) := by
    linear_combination h + 12 * hy
  have hP : (2:ℤ) ∣ chiL S * (chiL S - 1) := ev_pred _
  generalize chiL S * (chiL S - 1) = P at h' hP ⊢
  omega

def theSys (S : SurfaceHRRData) : HilbertTwoSystem S where
  chiHilb := universalChi S
  chi_zero := U_zero S
  chi_neg_one := U_neg_one S
  equiv_jump := U_jump S

theorem per2 (D : ℤ → ℤ) (h0 : D 0 = 0) (h1 : D (-1) = 0) (hj : ∀ k, D k = D (k - 2)) :
    ∀ n, D n = 0 := by
  have key : ∀ m : ℤ, D m = 0 ∧ D (m - 1) = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨h0, ?_⟩
      rw [show (0 : ℤ) - 1 = -1 by norm_num]
      exact h1
    | succ i ih =>
      constructor
      · rw [hj ((i : ℤ) + 1), show (i : ℤ) + 1 - 2 = (i : ℤ) - 1 by ring]
        exact ih.2
      · rw [show (i : ℤ) + 1 - 1 = (i : ℤ) by ring]
        exact ih.1
    | pred i ih =>
      constructor
      · exact ih.2
      · have h := hj (-(i : ℤ))
        rw [show -(i : ℤ) - 2 = -(i : ℤ) - 1 - 1 by ring] at h
        rw [← h]
        exact ih.1
  intro n
  exact (key n).1

theorem uniq (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    H.chiHilb n = universalChi S n := by
  have hj : ∀ k : ℤ, H.chiHilb k - universalChi S k
      = H.chiHilb (k - 2) - universalChi S (k - 2) := by
    intro k
    have h1 := H.equiv_jump k
    have h2 := U_jump S k
    have h3 : H.chiHilb k - H.chiHilb (k - 2) = universalChi S k - universalChi S (k - 2) := by
      exact_mod_cast h1.trans h2.symm
    linarith
  have h0 : H.chiHilb 0 - universalChi S 0 = 0 := by
    rw [H.chi_zero, U_zero, sub_self]
  have h1 : H.chiHilb (-1) - universalChi S (-1) = 0 := by
    rw [H.chi_neg_one, U_neg_one, sub_self]
  have h := per2 (fun k => H.chiHilb k - universalChi S k) h0 h1 hj n
  have h' : H.chiHilb n - universalChi S n = 0 := h
  linarith

theorem U_one (S : SurfaceHRRData) : universalChi S 1 = universalChi S (-1) := by
  have h : ((universalChi S 1 : ℤ) : ℚ) = ((universalChi S (-1) : ℤ) : ℚ) := by
    rw [Uq, Uq]
    simp only [Fq]
    push_cast
    ring
  exact_mod_cast h

theorem dualExists (S : SurfaceHRRData) :
    ∃ T : SurfaceHRRData, T.chiO = S.chiO ∧ T.K2 = S.K2 ∧
      T.L2 = S.K2 - 2 * S.LK + S.L2 ∧ T.LK = S.K2 - S.LK := by
  obtain ⟨m, hm⟩ := S.wu_parity
  exact ⟨{ chiO := S.chiO, K2 := S.K2, c2 := S.c2, noether := S.noether,
           L2 := S.K2 - 2 * S.LK + S.L2, LK := S.K2 - S.LK,
           wu_parity := ⟨m, by linarith⟩ }, rfl, rfl, rfl, rfl⟩

theorem serre (S T : SurfaceHRRData) (h1 : T.chiO = S.chiO) (h2 : T.K2 = S.K2)
    (h3 : T.L2 = S.K2 - 2 * S.LK + S.L2) (h4 : T.LK = S.K2 - S.LK) (n : ℤ) :
    universalChi S n = universalChi T (-n) := by
  have h : ((universalChi S n : ℤ) : ℚ) = ((universalChi T (-n) : ℤ) : ℚ) := by
    rw [Uq, Uq]
    simp only [Fq]
    rw [h1, h2, h3, h4]
    push_cast
    ring
  exact_mod_cast h

theorem p2Exists (d : ℤ) :
    ∃ S : SurfaceHRRData, S.chiO = 1 ∧ S.K2 = 9 ∧ S.L2 = d * d ∧ S.LK = -3 * d := by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self d
  exact ⟨{ chiO := 1, K2 := 9, c2 := 3, noether := by norm_num,
           L2 := d * d, LK := -3 * d,
           wu_parity := ⟨t + d, by linear_combination ht⟩ }, rfl, rfl, rfl, rfl⟩

theorem p2formula (S : SurfaceHRRData) (d : ℤ) (h1 : S.chiO = 1) (h2 : S.K2 = 9)
    (h3 : S.L2 = d * d) (h4 : S.LK = -3 * d) (n : ℤ) :
    8 * universalChi S n =
      (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
  have h : ((8 * universalChi S n : ℤ) : ℚ) =
      (((d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) : ℤ) : ℚ) := by
    push_cast
    rw [Uq]
    simp only [Fq]
    rw [h1, h2, h3, h4]
    push_cast
    ring
  exact_mod_cast h

theorem k3formula (S : SurfaceHRRData) (h1 : S.chiO = 2) (h2 : S.K2 = 0) (h3 : S.LK = 0)
    (n : ℤ) :
    8 * universalChi S n = (S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) := by
  have h : ((8 * universalChi S n : ℤ) : ℚ) =
      (((S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) : ℤ) : ℚ) := by
    push_cast
    rw [Uq]
    simp only [Fq]
    rw [h1, h2, h3]
    push_cast
    ring
  exact_mod_cast h

theorem abformula (S : SurfaceHRRData) (h1 : S.chiO = 0) (h2 : S.K2 = 0) (h3 : S.LK = 0)
    (n : ℤ) :
    8 * universalChi S n = S.L2 * (S.L2 - 4 * n * n + 2) := by
  have h : ((8 * universalChi S n : ℤ) : ℚ) = ((S.L2 * (S.L2 - 4 * n * n + 2) : ℤ) : ℚ) := by
    push_cast
    rw [Uq]
    simp only [Fq]
    rw [h1, h2, h3]
    push_cast
    ring
  exact_mod_cast h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_185229.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b
    exact Sol.part1_aux (a : ℤ) (b : ℤ)
  · intro S
    refine ⟨⟨Sol.theSys S⟩, fun H n => ⟨Sol.uniq S H n, ?_⟩⟩
    rw [Sol.uniq S H n]
    exact Sol.U24 S n
  · intro S
    refine ⟨Sol.dualExists S, fun H => ?_, fun T H HT h1 h2 h3 h4 n => ?_⟩
    · rw [Sol.uniq S H 1, Sol.uniq S H (-1)]
      exact Sol.U_one S
    · rw [Sol.uniq S H n, Sol.uniq T HT (-n)]
      exact Sol.serre S T h1 h2 h3 h4 n
  · intro S H dS n h1 h2
    rw [Sol.uniq S H n]
    have h := Sol.U24 S n
    rw [h1, h2] at h
    linear_combination h
  · intro d
    refine ⟨Sol.p2Exists d, fun S H h1 h2 h3 h4 => ?_⟩
    have hf : ∀ n : ℤ, 8 * H.chiHilb n =
        (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
      intro n
      rw [Sol.uniq S H n]
      exact Sol.p2formula S d h1 h2 h3 h4 n
    refine ⟨hf, ?_, ?_, ?_⟩
    · have h := hf (-d)
      have h' : 8 * H.chiHilb (-d) = 4 * ((d + 1) * (d + 2)) := by
        rw [h]
        ring
      generalize (d + 1) * (d + 2) = P at h' ⊢
      omega
    · have h := hf (-d - 1)
      have h' : 8 * H.chiHilb (-d - 1) = 0 := by
        rw [h]
        ring
      omega
    · have h := hf (-d - 2)
      have h' : 8 * H.chiHilb (-d - 2) = 0 := by
        rw [h]
        ring
      omega
  · intro S H n h1 h2 h3
    dsimp only
    have h8 : 8 * H.chiHilb n = (S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) := by
      rw [Sol.uniq S H n]
      exact Sol.k3formula S h1 h2 h3 n
    refine ⟨h8, ?_⟩
    obtain ⟨m, hm⟩ := S.wu_parity
    have hL : S.L2 = 2 * m := by
      rw [h3] at hm
      linarith
    have hq2 : (S.L2 - 2 * n * n) / 2 = m - n * n := by
      rw [show S.L2 - 2 * n * n = 2 * (m - n * n) by rw [hL]; ring]
      omega
    rw [hq2]
    have h8' : 8 * H.chiHilb n = 4 * ((m - n * n + 3) * (m - n * n + 2)) := by
      rw [h8, hL]
      ring
    generalize (m - n * n + 3) * (m - n * n + 2) = P at h8' ⊢
    omega
  · intro S H n h1 h2 h3
    rw [Sol.uniq S H n]
    exact Sol.abformula S h1 h2 h3 n
