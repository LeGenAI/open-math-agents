import OMAStatements.S_mo_299211
import Mathlib

namespace Sol

open OMA.S_mo_299211

-- Part 1: general graded algebras

theorem add_zero' (A : QGradedAlg) {k : ℕ} (x : A.H k) : A.add x (A.zero k) = x := by
  rw [A.add_comm, A.zero_add]

theorem add_right_neg' (A : QGradedAlg) {k : ℕ} (x : A.H k) : A.add x (A.neg x) = A.zero k := by
  rw [A.add_comm, A.add_left_neg]

theorem add_left_cancel' (A : QGradedAlg) {k : ℕ} {a b c : A.H k}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) (A.add a c) := by rw [h]
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

theorem add_right_cancel' (A : QGradedAlg) {k : ℕ} {a b c : A.H k}
    (h : A.add b a = A.add c a) : b = c := by
  rw [A.add_comm b a, A.add_comm c a] at h
  exact add_left_cancel' A h

theorem eq_neg_of_add' (A : QGradedAlg) {k : ℕ} {u v : A.H k}
    (h : A.add u v = A.zero k) : u = A.neg v := by
  have h1 : A.add (A.add u v) (A.neg v) = A.add (A.zero k) (A.neg v) := by rw [h]
  rw [A.add_assoc, add_right_neg', add_zero', A.zero_add] at h1
  exact h1

theorem cup_zero_left' (A : QGradedAlg) {p q : ℕ} (y : A.H q) :
    A.cup (A.zero p) y = A.zero (p + q) := by
  have h1 : A.cup (A.add (A.zero p) (A.zero p)) y =
      A.add (A.cup (A.zero p) y) (A.cup (A.zero p) y) := A.cup_add_left _ _ _
  rw [A.zero_add] at h1
  have h2 : A.add (A.cup (A.zero p) y) (A.zero (p + q)) =
      A.add (A.cup (A.zero p) y) (A.cup (A.zero p) y) := by
    rw [add_zero']; exact h1
  exact (add_left_cancel' A h2).symm

theorem cast_add' (A : QGradedAlg) {n n' : ℕ} (h : n = n') (u v : A.H n) :
    cast (congrArg A.H h) (A.add u v) =
      A.add (cast (congrArg A.H h) u) (cast (congrArg A.H h) v) := by
  subst h; rfl

theorem cast_zero' (A : QGradedAlg) {n n' : ℕ} (h : n = n') :
    cast (congrArg A.H h) (A.zero n) = A.zero n' := by
  subst h; rfl

theorem zero_heq (A : QGradedAlg) {n n' : ℕ} (h : n = n') : HEq (A.zero n) (A.zero n') := by
  subst h; rfl

theorem hcup (A : QGradedAlg) {n n' q : ℕ} (h : n = n') {x : A.H n} {x' : A.H n'}
    (hx : HEq x x') (y : A.H q) : HEq (A.cup x y) (A.cup x' y) := by
  subst h
  obtain rfl := eq_of_heq hx
  rfl

theorem lp_succ (A : QGradedAlg) (L : A.H 2) (m : ℕ) {k : ℕ} (x : A.H k) :
    lefschetzPow A L (m + 1) x =
      cast (congrArg A.H (by omega : k + 2 * m + 2 = k + 2 * (m + 1)))
        (A.cup (lefschetzPow A L m x) L) := rfl

theorem lp_add (A : QGradedAlg) (L : A.H 2) (m : ℕ) : ∀ {k : ℕ} (x y : A.H k),
    lefschetzPow A L m (A.add x y) = A.add (lefschetzPow A L m x) (lefschetzPow A L m y) := by
  induction m with
  | zero => intro k x y; rfl
  | succ m ih =>
    intro k x y
    rw [lp_succ A L m (A.add x y), lp_succ A L m x, lp_succ A L m y, ih, A.cup_add_left,
      cast_add' A (by omega : k + 2 * m + 2 = k + 2 * (m + 1))]

theorem lp_zero (A : QGradedAlg) (L : A.H 2) (m : ℕ) : ∀ {k : ℕ},
    lefschetzPow A L m (A.zero k) = A.zero (k + 2 * m) := by
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    rw [lp_succ A L m (A.zero k), ih, cup_zero_left',
      cast_zero' A (by omega : k + 2 * m + 2 = k + 2 * (m + 1))]

theorem lp_neg (A : QGradedAlg) (L : A.H 2) (m : ℕ) {k : ℕ} (x : A.H k) :
    lefschetzPow A L m (A.neg x) = A.neg (lefschetzPow A L m x) := by
  apply eq_neg_of_add' A
  rw [← lp_add, A.add_left_neg, lp_zero]

theorem lp_cup_heq (A : QGradedAlg) (L : A.H 2) (m : ℕ) : ∀ {k : ℕ} (a : A.H k),
    HEq (lefschetzPow A L m (A.cup a L)) (lefschetzPow A L (m + 1) a) := by
  induction m with
  | zero =>
    intro k a
    rw [lp_succ A L 0 a]
    exact (cast_heq _ _).symm
  | succ m ih =>
    intro k a
    rw [lp_succ A L m (A.cup a L), lp_succ A L (m + 1) a]
    exact (cast_heq _ _).trans ((hcup A (by omega) (ih a) L).trans (cast_heq _ _).symm)

theorem part1a (A : QGradedAlg) (N : Nat) (L : A.H 2) (hHL : SatisfiesHardLefschetz A N L) :
    ∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
        ∃ b : A.H (k + 2), ∃ a : A.H k,
          IsPrimitive A N L (k + 2) b ∧
          x = A.add b (A.cup a L) ∧
          ∀ b' : A.H (k + 2), ∀ a' : A.H k,
            IsPrimitive A N L (k + 2) b' →
            x = A.add b' (A.cup a' L) →
            b' = b ∧ a' = a := by
  intro k hk x
  obtain ⟨m, rfl⟩ : ∃ m, N = k + 2 + m := ⟨N - (k + 2), by omega⟩
  have hprim : ∀ b : A.H (k + 2), IsPrimitive A (k + 2 + m) L (k + 2) b ↔
      lefschetzPow A L (m + 1) b = A.zero (k + 2 + 2 * (m + 1)) := by
    intro b
    have e1 : k + 2 + m - (k + 2) + 1 = m + 1 := by omega
    unfold IsPrimitive
    rw [e1]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  obtain ⟨hinj, hsurj⟩ := hHL k (by omega)
  have e2 : k + 2 + m - k = m + 1 + 1 := by omega
  rw [e2] at hinj hsurj
  obtain ⟨a, ha⟩ := hsurj (cast (congrArg A.H (by omega : k + 2 + 2 * (m + 1) = k + 2 * (m + 1 + 1)))
    (lefschetzPow A L (m + 1) x))
  have key : ∀ a' : A.H k, lefschetzPow A L (m + 1 + 1) a' = lefschetzPow A L (m + 1 + 1) a ↔
      lefschetzPow A L (m + 1) (A.cup a' L) = lefschetzPow A L (m + 1) x := by
    intro a'
    constructor
    · intro h
      apply eq_of_heq
      refine (lp_cup_heq A L (m + 1) a').trans ?_
      rw [h, ha]
      exact cast_heq _ _
    · intro h
      apply eq_of_heq
      refine (lp_cup_heq A L (m + 1) a').symm.trans ?_
      rw [h, ha]
      exact (cast_heq _ _).symm
  have hprimb : lefschetzPow A L (m + 1) (A.add x (A.neg (A.cup a L))) =
      A.zero (k + 2 + 2 * (m + 1)) := by
    rw [lp_add, lp_neg, (key a).1 rfl, add_right_neg']
  refine ⟨A.add x (A.neg (A.cup a L)), a, (hprim _).2 hprimb, ?_, ?_⟩
  · rw [A.add_assoc, A.add_left_neg, add_zero']
  · intro b' a' hb' hx
    have hb'' := (hprim b').1 hb'
    have h1 : lefschetzPow A L (m + 1) (A.cup a' L) = lefschetzPow A L (m + 1) x := by
      rw [hx, lp_add, hb'', A.zero_add]
    have ha' : a' = a := hinj a' a ((key a').2 h1)
    refine ⟨?_, ha'⟩
    rw [ha'] at hx
    apply add_right_cancel' A (a := A.cup a L)
    rw [← hx, A.add_assoc, A.add_left_neg, add_zero']

theorem part1b (A : QGradedAlg) (N : Nat) (L : A.H 2) (hHL : SatisfiesHardLefschetz A N L) :
    ∀ (Y_H U_H : Nat → Type 0) (zeroU : ∀ k, U_H k)
         (iPull : ∀ k, A.H k → Y_H k)
         (iPush : ∀ k, Y_H k → A.H (k + 2))
         (jPull : ∀ k, A.H k → U_H k),
        (∀ k, k < 2 → ∀ x : A.H k, jPull k x = zeroU k → x = A.zero k) →
        (∀ k (x : A.H (k + 2)), jPull (k + 2) x = zeroU (k + 2) ↔ ∃ y : Y_H k, iPush k y = x) →
        (∀ k (a : A.H k), iPush k (iPull k a) = A.cup a L) →
        (∀ k, k + 2 ≤ N → ∀ y : Y_H k, ∃ a : A.H k, iPull k a = y) →
        ∀ k, k ≤ N → ∀ b : A.H k,
          IsPrimitive A N L k b → jPull k b = zeroU k → b = A.zero k := by
  intro Y_H U_H zeroU iPull iPush jPull h0 hex hproj hWL k hk b hb hj
  by_cases hk2 : k < 2
  · exact h0 k hk2 b hj
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨y, hy⟩ := (hex j b).1 hj
  obtain ⟨a, rfl⟩ := hWL j hk y
  rw [hproj] at hy
  subst hy
  obtain ⟨m, rfl⟩ : ∃ m, N = j + 2 + m := ⟨N - (j + 2), by omega⟩
  obtain ⟨hinj, -⟩ := hHL j (by omega)
  have e2 : j + 2 + m - j = m + 1 + 1 := by omega
  rw [e2] at hinj
  have e1 : j + 2 + m - (j + 2) + 1 = m + 1 := by omega
  have hb2 := hb.2
  rw [e1] at hb2
  have ha : a = A.zero j := by
    apply hinj
    apply eq_of_heq
    refine (lp_cup_heq A L (m + 1) a).symm.trans ?_
    rw [hb2, lp_zero]
    exact zero_heq A (by omega)
  rw [ha, cup_zero_left']

-- Part 2: the explicit quadric

theorem allz (x : Fin 6 → ℚ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0)
    (h4 : x 4 = 0) (h5 : x 5 = 0) : ∀ j, x j = 0 := by
  intro j
  fin_cases j
  exacts [h0, h1, h2, h3, h4, h5]

theorem p2a : ∀ x : Fin 6 → Rat, onQ4 x → ∃ i : Fin 6, q4Grad x i ≠ 0 := by
  intro x hx
  obtain ⟨j, hj⟩ := hx.1
  by_contra hc
  push_neg at hc
  exact hj (allz x (hc 5) (hc 4) (hc 3) (hc 2) (hc 1) (hc 0) j)

theorem p2b : onY ySingPt ∧ ∀ i : Fin 5, yGrad ySingPt i = 0 := by
  refine ⟨⟨⟨⟨0, ?_⟩, ?_⟩, rfl⟩, ?_⟩
  · show (1 : ℚ) ≠ 0
    norm_num
  · show (1 : ℚ) * 0 + 0 * 0 + 0 * 0 = 0
    norm_num
  · intro i
    fin_cases i <;> rfl

theorem p2d : (∀ u : Fin 4 → Rat, onU (affineToU u) ∧ affineToU u 5 = 1 ∧
      uToAffine (affineToU u) = u) ∧
    (∀ x : Fin 6 → Rat, onU x → x 5 = 1 → affineToU (uToAffine x) = x) := by
  refine ⟨fun u => ⟨⟨⟨⟨5, ?_⟩, ?_⟩, ?_⟩, rfl, ?_⟩, fun x hx h5 => ?_⟩
  · show (1 : ℚ) ≠ 0
    norm_num
  · show -(u 0 * u 3 + u 1 * u 2) * 1 + u 0 * u 3 + u 1 * u 2 = 0
    ring
  · show (1 : ℚ) ≠ 0
    norm_num
  · funext j
    fin_cases j
    · show u 0 * (1 : ℚ)⁻¹ = u 0
      simp
    · show u 1 * (1 : ℚ)⁻¹ = u 1
      simp
    · show u 2 * (1 : ℚ)⁻¹ = u 2
      simp
    · show u 3 * (1 : ℚ)⁻¹ = u 3
      simp
  · have hq : x 0 * x 5 + x 1 * x 4 + x 2 * x 3 = 0 := hx.1.2
    funext i
    fin_cases i
    · show -(x 1 * (x 5)⁻¹ * (x 4 * (x 5)⁻¹) + x 2 * (x 5)⁻¹ * (x 3 * (x 5)⁻¹)) = x 0
      rw [h5] at hq ⊢
      simp only [inv_one, mul_one] at hq ⊢
      linarith
    · show x 1 * (x 5)⁻¹ = x 1
      rw [h5]; simp
    · show x 2 * (x 5)⁻¹ = x 2
      rw [h5]; simp
    · show x 3 * (x 5)⁻¹ = x 3
      rw [h5]; simp
    · show x 4 * (x 5)⁻¹ = x 4
      rw [h5]; simp
    · show (1 : ℚ) = x 5
      rw [h5]

theorem p2e : ((∀ x, onP1 x → onY x) ∧
      (∀ x, onP2 x → onY x) ∧
      (∀ x, (onP1 x ∧ onP1Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 3 then t else 0) ∧
      (∀ x, (onP2 x ∧ onP2Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 2 then t else 0) ∧
      (∀ x, ¬ (onP1 x ∧ onP2Dual x)) ∧
      (∀ x, ¬ (onP2 x ∧ onP1Dual x))) := by
  refine ⟨fun x h => ⟨h.1, h.2.2.2⟩, fun x h => ⟨h.1, h.2.2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨⟨⟨⟨j, hj⟩, -⟩, h1, h2, h5⟩, -, h0, -, h4⟩
      refine ⟨x 3, fun h3 => hj (allz x h0 h1 h2 h3 h4 h5 j), ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact h0 | exact h1 | exact h2 | exact h4 | exact h5
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨⟨⟨3, ht⟩, ?_⟩, rfl, rfl, rfl⟩, ⟨⟨3, ht⟩, ?_⟩, rfl, rfl, rfl⟩
      · show (0 : ℚ) * 0 + 0 * 0 + 0 * t = 0
        ring
      · show (0 : ℚ) * 0 + 0 * 0 + 0 * t = 0
        ring
  · intro x
    constructor
    · rintro ⟨⟨⟨⟨j, hj⟩, -⟩, h1, h3, h5⟩, -, h0, -, h4⟩
      refine ⟨x 2, fun h2 => hj (allz x h0 h1 h2 h3 h4 h5 j), ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact h0 | exact h1 | exact h3 | exact h4 | exact h5
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨⟨⟨2, ht⟩, ?_⟩, rfl, rfl, rfl⟩, ⟨⟨2, ht⟩, ?_⟩, rfl, rfl, rfl⟩
      · show (0 : ℚ) * 0 + 0 * 0 + t * 0 = 0
        ring
      · show (0 : ℚ) * 0 + 0 * 0 + t * 0 = 0
        ring
  · rintro x ⟨⟨⟨⟨j, hj⟩, -⟩, h1, h2, h5⟩, -, h0, h3, h4⟩
    exact hj (allz x h0 h1 h2 h3 h4 h5 j)
  · rintro x ⟨⟨⟨⟨j, hj⟩, -⟩, h1, h3, h5⟩, -, h0, h2, h4⟩
    exact hj (allz x h0 h1 h2 h3 h4 h5 j)

-- 2c: irreducibility via the iterated polynomial ring

abbrev R1 : Type := Polynomial ℚ
abbrev R2 : Type := Polynomial R1
abbrev R3 : Type := Polynomial R2
abbrev R4 : Type := Polynomial R3
abbrev R5 : Type := Polynomial R4

theorem sumRange_eq (f : ℕ → ℚ) : ∀ n, sumRange f n = ∑ i ∈ Finset.range (n + 1), f i
  | 0 => by
    show f 0 = _
    simp
  | n + 1 => by
    show sumRange f n + f (n + 1) = _
    rw [Finset.sum_range_succ, sumRange_eq f n]

theorem coeff_mul_range {S : Type} [Semiring S] (p q : Polynomial S) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i) := by
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]

noncomputable def box {S : Type} [Semiring S] (D : ℕ) (F : ℕ → S) : Polynomial S :=
  ∑ i ∈ Finset.range (D + 1), Polynomial.monomial i (F i)

theorem box_coeff {S : Type} [Semiring S] (D : ℕ) (F : ℕ → S) (hF : ∀ n, D < n → F n = 0)
    (n : ℕ) : (box D F).coeff n = F n := by
  unfold box
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : n ∈ Finset.range (D + 1)
  · rw [if_pos h]
  · rw [if_neg h, hF n (by simp only [Finset.mem_range] at h; omega)]

theorem box_eq_zero {S : Type} [Semiring S] (D : ℕ) (F : ℕ → S) (hF : ∀ n, F n = 0) :
    box D F = 0 := by
  unfold box
  apply Finset.sum_eq_zero
  intro i _
  rw [hF i]
  simp

noncomputable def e1 (P : Poly5) (a b c d : ℕ) : R1 := box P.degBound (fun e => P.coeff a b c d e)
noncomputable def e2 (P : Poly5) (a b c : ℕ) : R2 := box P.degBound (fun d => e1 P a b c d)
noncomputable def e3 (P : Poly5) (a b : ℕ) : R3 := box P.degBound (fun c => e2 P a b c)
noncomputable def e4 (P : Poly5) (a : ℕ) : R4 := box P.degBound (fun b => e3 P a b)
noncomputable def e5 (P : Poly5) : R5 := box P.degBound (fun a => e4 P a)

theorem e1_zero (P : Poly5) {a b c d : ℕ} (h : P.degBound < a + b + c + d) : e1 P a b c d = 0 := by
  unfold e1
  apply box_eq_zero
  intro e
  exact P.vanish a b c d e (by omega)

theorem e2_zero (P : Poly5) {a b c : ℕ} (h : P.degBound < a + b + c) : e2 P a b c = 0 := by
  unfold e2
  apply box_eq_zero
  intro d
  exact e1_zero P (by omega)

theorem e3_zero (P : Poly5) {a b : ℕ} (h : P.degBound < a + b) : e3 P a b = 0 := by
  unfold e3
  apply box_eq_zero
  intro c
  exact e2_zero P (by omega)

theorem e4_zero (P : Poly5) {a : ℕ} (h : P.degBound < a) : e4 P a = 0 := by
  unfold e4
  apply box_eq_zero
  intro b
  exact e3_zero P (by omega)

theorem e1_coeff (P : Poly5) (a b c d e : ℕ) : (e1 P a b c d).coeff e = P.coeff a b c d e := by
  unfold e1
  apply box_coeff
  intro n hn
  exact P.vanish a b c d n (by omega)

theorem e2_coeff (P : Poly5) (a b c d : ℕ) : (e2 P a b c).coeff d = e1 P a b c d := by
  unfold e2
  apply box_coeff
  intro n hn
  exact e1_zero P (by omega)

theorem e3_coeff (P : Poly5) (a b c : ℕ) : (e3 P a b).coeff c = e2 P a b c := by
  unfold e3
  apply box_coeff
  intro n hn
  exact e2_zero P (by omega)

theorem e4_coeff (P : Poly5) (a b : ℕ) : (e4 P a).coeff b = e3 P a b := by
  unfold e4
  apply box_coeff
  intro n hn
  exact e3_zero P (by omega)

theorem e5_coeff (P : Poly5) (a : ℕ) : (e5 P).coeff a = e4 P a := by
  unfold e5
  apply box_coeff
  intro n hn
  exact e4_zero P (by omega)

theorem e_coeff (P : Poly5) (a b c d e : ℕ) :
    (((((e5 P).coeff a).coeff b).coeff c).coeff d).coeff e = P.coeff a b c d e := by
  rw [e5_coeff, e4_coeff, e3_coeff, e2_coeff, e1_coeff]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem e_mul_coeff (P Q : Poly5) (a b c d e : ℕ) :
    (((((e5 P * e5 Q).coeff a).coeff b).coeff c).coeff d).coeff e =
      (poly5Mul P Q).coeff a b c d e := by
  simp only [coeff_mul_range, Polynomial.finsetSum_coeff, e_coeff]
  show _ = sumRange _ a
  simp only [sumRange_eq]

noncomputable def x4R3 : R3 := Polynomial.C (Polynomial.C Polynomial.X)
noncomputable def x23R3 : R3 := Polynomial.C Polynomial.X * Polynomial.X
noncomputable def g4 : R4 := Polynomial.C x4R3 * Polynomial.X + Polynomial.C x23R3

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem g_coeff (a b c d e : ℕ) : poly5Y.coeff a b c d e =
    (((((Polynomial.C g4 : R5).coeff a).coeff b).coeff c).coeff d).coeff e := by
  rcases a with _ | a
  · rcases b with _ | _ | b <;> rcases c with _ | _ | c <;> rcases d with _ | _ | d <;>
      rcases e with _ | _ | e <;>
      simp [poly5Y, g4, x4R3, x23R3, Polynomial.coeff_C, Polynomial.coeff_X,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
  · simp [poly5Y, Polynomial.coeff_C]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem deg0 {S : Type} [Semiring S] [NoZeroDivisors S] (p q : Polynomial S) (s : S) (hs : s ≠ 0)
    (h : p * q = Polynomial.C s) :
    ∃ p0 q0 : S, p = Polynomial.C p0 ∧ q = Polynomial.C q0 ∧ p0 * q0 = s := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, Polynomial.C_eq_zero] at h
    exact hs h
  have hq : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, eq_comm, Polynomial.C_eq_zero] at h
    exact hs h
  have hd := Polynomial.natDegree_mul hp hq
  rw [h, Polynomial.natDegree_C] at hd
  have hp' := Polynomial.eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  have hq' := Polynomial.eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  refine ⟨p.coeff 0, q.coeff 0, hp', hq', ?_⟩
  have := congrArg (fun r => Polynomial.coeff r 0) h
  simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero] at this
  exact this

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem keyR (p3 : R3) (q4 : R4) (h : Polynomial.C p3 * q4 = g4) :
    ∃ c : ℚ, p3 = Polynomial.C (Polynomial.C (Polynomial.C c)) := by
  have h1 : p3 * q4.coeff 1 = Polynomial.C (Polynomial.C Polynomial.X) := by
    have := congrArg (fun r => Polynomial.coeff r 1) h
    simpa [g4, x4R3, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      using this
  have h0 : p3 * q4.coeff 0 = Polynomial.C Polynomial.X * Polynomial.X := by
    have := congrArg (fun r => Polynomial.coeff r 0) h
    simpa [g4, x23R3, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      using this
  obtain ⟨p2, α2, hp3, -, h2a⟩ :=
    deg0 p3 (q4.coeff 1) (Polynomial.C Polynomial.X) (by simp) h1
  rw [hp3] at h0
  have h2b : p2 * (q4.coeff 0).coeff 1 = Polynomial.X := by
    have := congrArg (fun r => Polynomial.coeff r 1) h0
    simpa [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X] using this
  obtain ⟨p1, α1, hp2, -, -⟩ := deg0 p2 α2 Polynomial.X Polynomial.X_ne_zero h2a
  rw [hp2] at h2b
  have h1b : p1 * ((q4.coeff 0).coeff 1).coeff 1 = 1 := by
    have := congrArg (fun r => Polynomial.coeff r 1) h2b
    simpa [Polynomial.coeff_C_mul] using this
  have hu : IsUnit p1 := ⟨⟨p1, _, h1b, by rw [mul_comm]; exact h1b⟩, rfl⟩
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
  obtain ⟨c, hc⟩ : ∃ c, p1 = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hd⟩
  exact ⟨c, by rw [hp3, hp2, hc]⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem keyR2 (p4 : R4) (q3 : R3) (h : p4 * Polynomial.C q3 = g4) :
    ∃ c : ℚ, q3 = Polynomial.C (Polynomial.C (Polynomial.C c)) := by
  have h1 : p4.coeff 1 * q3 = Polynomial.C (Polynomial.C Polynomial.X) := by
    have := congrArg (fun r => Polynomial.coeff r 1) h
    simpa [g4, x4R3, Polynomial.coeff_mul_C, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      using this
  have h0 : p4.coeff 0 * q3 = Polynomial.C Polynomial.X * Polynomial.X := by
    have := congrArg (fun r => Polynomial.coeff r 0) h
    simpa [g4, x23R3, Polynomial.coeff_mul_C, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      using this
  obtain ⟨α2, q2, -, hq3, h2a⟩ :=
    deg0 (p4.coeff 1) q3 (Polynomial.C Polynomial.X) (by simp) h1
  rw [hq3] at h0
  have h2b : (p4.coeff 0).coeff 1 * q2 = Polynomial.X := by
    have := congrArg (fun r => Polynomial.coeff r 1) h0
    simpa [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X] using this
  obtain ⟨α1, q1, -, hq2, -⟩ := deg0 α2 q2 Polynomial.X Polynomial.X_ne_zero h2a
  rw [hq2] at h2b
  have h1b : ((p4.coeff 0).coeff 1).coeff 1 * q1 = 1 := by
    have := congrArg (fun r => Polynomial.coeff r 1) h2b
    simpa [Polynomial.coeff_mul_C] using this
  have hu : IsUnit q1 := ⟨⟨q1, _, by rw [mul_comm]; exact h1b, h1b⟩, rfl⟩
  have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
  obtain ⟨c, hc⟩ : ∃ c, q1 = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hd⟩
  exact ⟨c, by rw [hq3, hq2, hc]⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem factor5 (p q : R5) (h : p * q = Polynomial.C g4) :
    (∃ c : ℚ, p = Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C c))))) ∨
    (∃ c : ℚ, q = Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C c))))) := by
  have hg : g4 ≠ 0 := by
    intro h0
    have := congrArg (fun r => Polynomial.coeff r 1) h0
    simp [g4, x4R3, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at this
  obtain ⟨p4, q4, rfl, rfl, h4⟩ := deg0 p q g4 hg h
  have hp4 : p4 ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h4
    exact hg h4.symm
  have hq4 : q4 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h4
    exact hg h4.symm
  have hd := Polynomial.natDegree_mul hp4 hq4
  rw [h4] at hd
  have hg1 : g4.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  by_cases hp0 : p4.natDegree = 0
  · left
    have e := Polynomial.eq_C_of_natDegree_eq_zero hp0
    rw [e] at h4
    obtain ⟨c, hc⟩ := keyR _ _ h4
    exact ⟨c, by rw [e, hc]⟩
  · right
    have hq0 : q4.natDegree = 0 := by omega
    have e := Polynomial.eq_C_of_natDegree_eq_zero hq0
    rw [e] at h4
    obtain ⟨c, hc⟩ := keyR2 _ _ h4
    exact ⟨c, by rw [e, hc]⟩

theorem const_coeff (c : ℚ) (a b c' d e : ℕ) (h : 0 < a + b + c' + d + e) :
    (((((Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C c)))) : R5).coeff
      a).coeff b).coeff c').coeff d).coeff e = 0 := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c' with _ | c' <;>
    rcases d with _ | d <;> rcases e with _ | e <;>
    first | omega | simp [Polynomial.coeff_C]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem p2c : ∀ P Q : Poly5, poly5Eq (poly5Mul P Q) poly5Y → IsConstPoly5 P ∨ IsConstPoly5 Q := by
  intro P Q h
  have hPQ : e5 P * e5 Q = Polynomial.C g4 := by
    ext a b c d e
    rw [e_mul_coeff, h a b c d e, g_coeff]
  rcases factor5 _ _ hPQ with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    intro a b c' d e hpos
    rw [← e_coeff P, hc]
    exact const_coeff c a b c' d e hpos
  · right
    intro a b c' d e hpos
    rw [← e_coeff Q, hc]
    exact const_coeff c a b c' d e hpos

-- 2f: the cohomology algebra of Q_4

abbrev V : Type := Fin 6 → ℚ

def vec6 (a b c d e f : ℚ) : V := ![a, b, c, d, e, f]

theorem vec6_0 (a b c d e f : ℚ) : vec6 a b c d e f 0 = a := rfl
theorem vec6_1 (a b c d e f : ℚ) : vec6 a b c d e f 1 = b := rfl
theorem vec6_2 (a b c d e f : ℚ) : vec6 a b c d e f 2 = c := rfl
theorem vec6_3 (a b c d e f : ℚ) : vec6 a b c d e f 3 = d := rfl
theorem vec6_4 (a b c d e f : ℚ) : vec6 a b c d e f 4 = e := rfl
theorem vec6_5 (a b c d e f : ℚ) : vec6 a b c d e f 5 = f := rfl

theorem V_ext {v w : V} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3)
    (h4 : v 4 = w 4) (h5 : v 5 = w 5) : v = w := by
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

def dg : Fin 6 → ℕ := ![0, 2, 4, 4, 6, 8]

theorem dg_cases (i : Fin 6) : dg i = 0 ∨ dg i = 2 ∨ dg i = 4 ∨ dg i = 6 ∨ dg i = 8 := by
  fin_cases i <;> first | decide | simp [dg]

theorem dg_le (i : Fin 6) : dg i ≤ 8 := by
  rcases dg_cases i with h | h | h | h | h <;> omega

def Homog (k : ℕ) (v : V) : Prop := ∀ i, dg i ≠ k → v i = 0

def mu (x y : V) : V :=
  vec6 (x 0 * y 0) (x 0 * y 1 + x 1 * y 0) (x 0 * y 2 + x 2 * y 0 + x 1 * y 1)
    (x 0 * y 3 + x 3 * y 0 + x 1 * y 1)
    (x 0 * y 4 + x 4 * y 0 + x 1 * y 2 + x 2 * y 1 + x 1 * y 3 + x 3 * y 1)
    (x 0 * y 5 + x 5 * y 0 + x 1 * y 4 + x 4 * y 1 + x 2 * y 2 + x 3 * y 3)

theorem unitEq (a b : Unit) : a = b := rfl

theorem q9 (n : ℕ) : q4CohomType (n + 9) = Unit := by
  first
  | rfl
  | (unfold q4CohomType; split <;> first | rfl | omega)

def toB : (k : ℕ) → q4CohomType k → V
  | 0, x => vec6 (x : ℚ) 0 0 0 0 0
  | 1, _ => 0
  | 2, x => vec6 0 (x : ℚ) 0 0 0 0
  | 3, _ => 0
  | 4, x => vec6 0 0 (Prod.fst (x : ℚ × ℚ)) (Prod.snd (x : ℚ × ℚ)) 0 0
  | 5, _ => 0
  | 6, x => vec6 0 0 0 0 (x : ℚ) 0
  | 7, _ => 0
  | 8, x => vec6 0 0 0 0 0 (x : ℚ)
  | _ + 9, _ => 0

def fromB : (k : ℕ) → V → q4CohomType k
  | 0, v => (v 0 : ℚ)
  | 1, _ => ()
  | 2, v => (v 1 : ℚ)
  | 3, _ => ()
  | 4, v => ((v 2, v 3) : ℚ × ℚ)
  | 5, _ => ()
  | 6, v => (v 4 : ℚ)
  | 7, _ => ()
  | 8, v => (v 5 : ℚ)
  | n + 9, _ => cast (q9 n).symm ()

theorem from_to : ∀ (k : ℕ) (x : q4CohomType k), fromB k (toB k x) = x
  | 0, _ => rfl
  | 1, x => unitEq _ x
  | 2, _ => rfl
  | 3, x => unitEq _ x
  | 4, _ => rfl
  | 5, x => unitEq _ x
  | 6, _ => rfl
  | 7, x => unitEq _ x
  | 8, _ => rfl
  | n + 9, x => by
    have h : ∀ a b : q4CohomType (n + 9), a = b := by
      rw [q9 n]
      exact unitEq
    exact h _ _

theorem homog_toB : ∀ (k : ℕ) (x : q4CohomType k), Homog k (toB k x)
  | 0, _ => fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi
  | 1, _ => fun _ _ => rfl
  | 2, _ => fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi
  | 3, _ => fun _ _ => rfl
  | 4, _ => fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi
  | 5, _ => fun _ _ => rfl
  | 6, _ => fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi
  | 7, _ => fun _ _ => rfl
  | 8, _ => fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi
  | _ + 9, _ => fun _ _ => rfl

theorem odd_ne (k : ℕ) (hk : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 8) (i : Fin 6) : dg i ≠ k := by
  rcases dg_cases i with h | h | h | h | h <;> omega

theorem to_from : ∀ (k : ℕ) (v : V), Homog k v → toB k (fromB k v) = v
  | 0, v, hv => by funext i; fin_cases i <;> first | rfl | exact (hv _ (by decide)).symm
  | 1, v, hv => by funext i; exact (hv i (odd_ne 1 (by omega) i)).symm
  | 2, v, hv => by funext i; fin_cases i <;> first | rfl | exact (hv _ (by decide)).symm
  | 3, v, hv => by funext i; exact (hv i (odd_ne 3 (by omega) i)).symm
  | 4, v, hv => by funext i; fin_cases i <;> first | rfl | exact (hv _ (by decide)).symm
  | 5, v, hv => by funext i; exact (hv i (odd_ne 5 (by omega) i)).symm
  | 6, v, hv => by funext i; fin_cases i <;> first | rfl | exact (hv _ (by decide)).symm
  | 7, v, hv => by funext i; exact (hv i (odd_ne 7 (by omega) i)).symm
  | 8, v, hv => by funext i; fin_cases i <;> first | rfl | exact (hv _ (by decide)).symm
  | n + 9, v, hv => by funext i; exact (hv i (by have := dg_le i; omega)).symm

theorem homog_add {k : ℕ} {v w : V} (hv : Homog k v) (hw : Homog k w) : Homog k (v + w) :=
  fun i hi => by simp [hv i hi, hw i hi]

theorem homog_neg {k : ℕ} {v : V} (hv : Homog k v) : Homog k (-v) :=
  fun i hi => by simp [hv i hi]

theorem homog_smul {k : ℕ} (c : ℚ) {v : V} (hv : Homog k v) : Homog k (c • v) :=
  fun i hi => by simp [hv i hi]

theorem homog_mul {p q : ℕ} {x y : V} (hx : Homog p x) (hy : Homog q y) :
    Homog (p + q) (mu x y) := by
  have tz : ∀ j l : Fin 6, ∀ d : ℕ, dg j + dg l = d → d ≠ p + q → x j * y l = 0 := by
    intro j l d hjl hd
    by_cases hj : dg j = p
    · rw [hy l (by omega), mul_zero]
    · rw [hx j hj, zero_mul]
  intro i hi
  fin_cases i
  · show x 0 * y 0 = 0
    exact tz 0 0 0 rfl hi
  · show x 0 * y 1 + x 1 * y 0 = 0
    linarith [tz 0 1 2 rfl hi, tz 1 0 2 rfl hi]
  · show x 0 * y 2 + x 2 * y 0 + x 1 * y 1 = 0
    linarith [tz 0 2 4 rfl hi, tz 2 0 4 rfl hi, tz 1 1 4 rfl hi]
  · show x 0 * y 3 + x 3 * y 0 + x 1 * y 1 = 0
    linarith [tz 0 3 4 rfl hi, tz 3 0 4 rfl hi, tz 1 1 4 rfl hi]
  · show x 0 * y 4 + x 4 * y 0 + x 1 * y 2 + x 2 * y 1 + x 1 * y 3 + x 3 * y 1 = 0
    linarith [tz 0 4 6 rfl hi, tz 4 0 6 rfl hi, tz 1 2 6 rfl hi, tz 2 1 6 rfl hi,
      tz 1 3 6 rfl hi, tz 3 1 6 rfl hi]
  · show x 0 * y 5 + x 5 * y 0 + x 1 * y 4 + x 4 * y 1 + x 2 * y 2 + x 3 * y 3 = 0
    linarith [tz 0 5 8 rfl hi, tz 5 0 8 rfl hi, tz 1 4 8 rfl hi, tz 4 1 8 rfl hi,
      tz 2 2 8 rfl hi, tz 3 3 8 rfl hi]

def e0 : V := vec6 1 0 0 0 0 0

theorem homog_e0 : Homog 0 e0 := fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi

theorem mu_add_left (x y z : V) : mu (x + y) z = mu x z + mu y z := by
  apply V_ext <;>
    simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply] <;> ring

theorem mu_add_right (x y z : V) : mu x (y + z) = mu x y + mu x z := by
  apply V_ext <;>
    simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply] <;> ring

theorem mu_smul_left (c : ℚ) (x y : V) : mu (c • x) y = c • mu x y := by
  apply V_ext <;>
    simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.smul_apply,
      smul_eq_mul] <;> ring

theorem mu_smul_right (c : ℚ) (x y : V) : mu x (c • y) = c • mu x y := by
  apply V_ext <;>
    simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.smul_apply,
      smul_eq_mul] <;> ring

theorem mu_one_left (x : V) : mu e0 x = x := by
  apply V_ext <;> simp only [mu, e0, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring

theorem mu_one_right (x : V) : mu x e0 = x := by
  apply V_ext <;> simp only [mu, e0, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring

theorem mu_assoc (x y z : V) : mu (mu x y) z = mu x (mu y z) := by
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring

def zeroQ (k : ℕ) : q4CohomType k := fromB k 0
def addQ {k : ℕ} (x y : q4CohomType k) : q4CohomType k := fromB k (toB k x + toB k y)
def negQ {k : ℕ} (x : q4CohomType k) : q4CohomType k := fromB k (-toB k x)
def smulQ {k : ℕ} (c : ℚ) (x : q4CohomType k) : q4CohomType k := fromB k (c • toB k x)
def oneQ : q4CohomType 0 := fromB 0 e0
def cupQ {p q : ℕ} (x : q4CohomType p) (y : q4CohomType q) : q4CohomType (p + q) :=
  fromB (p + q) (mu (toB p x) (toB q y))

theorem to_inj {k : ℕ} {x y : q4CohomType k} (h : toB k x = toB k y) : x = y := by
  have := congrArg (fromB k) h
  rwa [from_to, from_to] at this

theorem to_zero (k : ℕ) : toB k (zeroQ k) = 0 := to_from k 0 (fun _ _ => rfl)

theorem to_add {k : ℕ} (x y : q4CohomType k) : toB k (addQ x y) = toB k x + toB k y :=
  to_from k _ (homog_add (homog_toB k x) (homog_toB k y))

theorem to_neg {k : ℕ} (x : q4CohomType k) : toB k (negQ x) = -toB k x :=
  to_from k _ (homog_neg (homog_toB k x))

theorem to_smul {k : ℕ} (c : ℚ) (x : q4CohomType k) : toB k (smulQ c x) = c • toB k x :=
  to_from k _ (homog_smul c (homog_toB k x))

theorem to_one : toB 0 oneQ = e0 := to_from 0 e0 homog_e0

theorem to_cup {p q : ℕ} (x : q4CohomType p) (y : q4CohomType q) :
    toB (p + q) (cupQ x y) = mu (toB p x) (toB q y) :=
  to_from (p + q) _ (homog_mul (homog_toB p x) (homog_toB q y))

theorem to_cast {n m : ℕ} (h : n = m) (e : q4CohomType n = q4CohomType m) (x : q4CohomType n) :
    toB m (cast e x) = toB n x := by
  subst h
  rfl

theorem addQ_assoc {k : ℕ} (x y z : q4CohomType k) : addQ (addQ x y) z = addQ x (addQ y z) :=
  to_inj (by simp only [to_add]; exact add_assoc _ _ _)

theorem zeroQ_add {k : ℕ} (x : q4CohomType k) : addQ (zeroQ k) x = x :=
  to_inj (by simp only [to_add, to_zero, zero_add])

theorem addQ_comm {k : ℕ} (x y : q4CohomType k) : addQ x y = addQ y x :=
  to_inj (by simp only [to_add]; exact add_comm _ _)

theorem addQ_left_neg {k : ℕ} (x : q4CohomType k) : addQ (negQ x) x = zeroQ k :=
  to_inj (by simp only [to_add, to_neg, to_zero, neg_add_cancel])

theorem smulQ_add {k : ℕ} (c : ℚ) (x y : q4CohomType k) :
    smulQ c (addQ x y) = addQ (smulQ c x) (smulQ c y) :=
  to_inj (by simp only [to_smul, to_add, smul_add])

theorem addQ_smul {k : ℕ} (c d : ℚ) (x : q4CohomType k) :
    smulQ (c + d) x = addQ (smulQ c x) (smulQ d x) :=
  to_inj (by simp only [to_smul, to_add, add_smul])

theorem smulQ_mul {k : ℕ} (c d : ℚ) (x : q4CohomType k) :
    smulQ (c * d) x = smulQ c (smulQ d x) :=
  to_inj (by simp only [to_smul, mul_smul])

theorem oneQ_smul {k : ℕ} (x : q4CohomType k) : smulQ 1 x = x :=
  to_inj (by simp only [to_smul, one_smul])

theorem cupQ_add_left {p q : ℕ} (x y : q4CohomType p) (z : q4CohomType q) :
    cupQ (addQ x y) z = addQ (cupQ x z) (cupQ y z) :=
  to_inj (by simp only [to_cup, to_add, mu_add_left])

theorem cupQ_add_right {p q : ℕ} (x : q4CohomType p) (y z : q4CohomType q) :
    cupQ x (addQ y z) = addQ (cupQ x y) (cupQ x z) :=
  to_inj (by simp only [to_cup, to_add, mu_add_right])

theorem cupQ_smul_left {p q : ℕ} (c : ℚ) (x : q4CohomType p) (y : q4CohomType q) :
    cupQ (smulQ c x) y = smulQ c (cupQ x y) :=
  to_inj (by simp only [to_cup, to_smul, mu_smul_left])

theorem cupQ_smul_right {p q : ℕ} (c : ℚ) (x : q4CohomType p) (y : q4CohomType q) :
    cupQ x (smulQ c y) = smulQ c (cupQ x y) :=
  to_inj (by simp only [to_cup, to_smul, mu_smul_right])

theorem cupQ_one_left {q : ℕ} (x : q4CohomType q) :
    cast (congrArg q4CohomType (Nat.zero_add q)) (cupQ oneQ x) = x :=
  to_inj (by rw [to_cast (Nat.zero_add q), to_cup, to_one, mu_one_left])

theorem cupQ_one_right {p : ℕ} (x : q4CohomType p) : cupQ x oneQ = x := by
  apply to_inj
  have h := to_cup x oneQ
  rw [to_one, mu_one_right] at h
  exact h

theorem cupQ_assoc {p q r : ℕ} (x : q4CohomType p) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc p q r)) (cupQ (cupQ x y) z) =
      cupQ x (cupQ y z) :=
  to_inj (by rw [to_cast (Nat.add_assoc p q r)]; simp only [to_cup, mu_assoc])

def Q4A : QGradedAlg where
  H := q4CohomType
  zero := zeroQ
  add := addQ
  neg := negQ
  smul := smulQ
  one := oneQ
  cup := cupQ
  add_assoc := addQ_assoc
  zero_add := zeroQ_add
  add_comm := addQ_comm
  add_left_neg := addQ_left_neg
  smul_add := smulQ_add
  add_smul := addQ_smul
  smul_mul := smulQ_mul
  one_smul := oneQ_smul
  cup_add_left := cupQ_add_left
  cup_add_right := cupQ_add_right
  cup_smul_left := cupQ_smul_left
  cup_smul_right := cupQ_smul_right
  cup_one_left := cupQ_one_left
  cup_one_right := cupQ_one_right
  cup_assoc := cupQ_assoc


theorem to_add' {k : ℕ} (x y : Q4A.H k) : toB k (Q4A.add x y) = toB k x + toB k y :=
  to_add (k := k) x y

theorem to_neg' {k : ℕ} (x : Q4A.H k) : toB k (Q4A.neg x) = -toB k x :=
  to_neg (k := k) x

theorem to_smul' {k : ℕ} (c : ℚ) (x : Q4A.H k) : toB k (Q4A.smul c x) = c • toB k x :=
  to_smul (k := k) c x

theorem to_zero' (k : ℕ) : toB k (Q4A.zero k) = 0 := to_zero k

theorem to_cup' {p q : ℕ} (x : Q4A.H p) (y : Q4A.H q) :
    toB (p + q) (Q4A.cup x y) = mu (toB p x) (toB q y) :=
  to_cup (p := p) (q := q) x y

theorem to_inj' {k : ℕ} {x y : Q4A.H k} (h : toB k x = toB k y) : x = y :=
  to_inj (k := k) h

theorem to_castQ {n m : ℕ} (h : n = m) (x : Q4A.H n) :
    toB m (@cast (Q4A.H n) (Q4A.H m) (congrArg Q4A.H h) x) = toB n x := by
  subst h
  rfl

def Lq : Q4A.H 2 := (1 : ℚ)
def P1q : Q4A.H 4 := ((1 : ℚ), (0 : ℚ))
def P2q : Q4A.H 4 := ((0 : ℚ), (1 : ℚ))
def ellq : Q4A.H 6 := (1 : ℚ)
def ptq : Q4A.H 8 := (1 : ℚ)

theorem vL : toB 2 Lq = vec6 0 1 0 0 0 0 := rfl
theorem vP1 : toB 4 P1q = vec6 0 0 1 0 0 0 := rfl
theorem vP2 : toB 4 P2q = vec6 0 0 0 1 0 0 := rfl
theorem vell : toB 6 ellq = vec6 0 0 0 0 1 0 := rfl
theorem vpt : toB 8 ptq = vec6 0 0 0 0 0 1 := rfl

def lam (v : V) : V := mu v (vec6 0 1 0 0 0 0)

theorem lam_def (v : V) : lam v = mu v (vec6 0 1 0 0 0 0) := rfl

theorem lam_eq (v : V) : lam v = vec6 0 (v 0) (v 1) (v 1) (v 2 + v 3) (v 4) := by
  rw [lam_def]
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring

def lamPow : ℕ → V → V
  | 0, v => v
  | m + 1, v => lam (lamPow m v)

theorem lamPow2 (v : V) : lamPow 2 v = lam (lam v) := rfl
theorem lamPow4 (v : V) : lamPow 4 v = lam (lam (lam (lam v))) := rfl

theorem lp_to (m : ℕ) : ∀ {k : ℕ} (x : Q4A.H k),
    toB (k + 2 * m) (lefschetzPow Q4A Lq m x) = lamPow m (toB k x) := by
  induction m with
  | zero => intro k x; rfl
  | succ m ih =>
    intro k x
    rw [lp_succ Q4A Lq m x, to_castQ, to_cup', vL, ih]
    all_goals rfl

theorem lam4 (v : V) : lamPow 4 v = vec6 0 0 0 0 0 (2 * v 0) := by
  rw [lamPow4]
  simp only [lam_eq, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
  apply V_ext <;> simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring

theorem lam2 (v : V) : lamPow 2 v = vec6 0 0 (v 0) (v 0) (2 * v 1) (v 2 + v 3) := by
  rw [lamPow2]
  simp only [lam_eq, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
  apply V_ext <;> simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> ring

theorem key0 (x : Q4A.H 0) :
    toB 8 (lefschetzPow Q4A Lq 4 x) = vec6 0 0 0 0 0 (2 * toB 0 x 0) :=
  (lp_to 4 x).trans (lam4 (toB 0 x))

theorem key2 (x : Q4A.H 2) :
    toB 6 (lefschetzPow Q4A Lq 2 x) =
      vec6 0 0 (toB 2 x 0) (toB 2 x 0) (2 * toB 2 x 1) (toB 2 x 2 + toB 2 x 3) :=
  (lp_to 2 x).trans (lam2 (toB 2 x))

theorem hl0 : (∀ x y : Q4A.H 0,
      lefschetzPow Q4A Lq 4 x = lefschetzPow Q4A Lq 4 y → x = y) ∧
    (∀ z : Q4A.H (0 + 2 * 4), ∃ x : Q4A.H 0, lefschetzPow Q4A Lq 4 x = z) := by
  constructor
  · intro x y h
    have h1 : toB 8 (lefschetzPow Q4A Lq 4 x) 5 = toB 8 (lefschetzPow Q4A Lq 4 y) 5 := by
      rw [h]
    rw [key0, key0, vec6_5, vec6_5] at h1
    have h3 : toB 0 x 0 = toB 0 y 0 := by linarith
    exact to_inj' (k := 0) (V_ext h3 rfl rfl rfl rfl rfl)
  · intro z
    refine ⟨fromB 0 (vec6 (toB 8 z 5 / 2) 0 0 0 0 0), ?_⟩
    apply to_inj' (k := 8)
    refine (key0 _).trans ?_
    apply V_ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · show 2 * (toB 8 z 5 / 2) = toB 8 z 5
      ring

theorem hl2 : (∀ x y : Q4A.H 2,
      lefschetzPow Q4A Lq 2 x = lefschetzPow Q4A Lq 2 y → x = y) ∧
    (∀ z : Q4A.H (2 + 2 * 2), ∃ x : Q4A.H 2, lefschetzPow Q4A Lq 2 x = z) := by
  constructor
  · intro x y h
    have h1 : toB 6 (lefschetzPow Q4A Lq 2 x) 4 = toB 6 (lefschetzPow Q4A Lq 2 y) 4 := by
      rw [h]
    rw [key2, key2, vec6_4, vec6_4] at h1
    have h3 : toB 2 x 1 = toB 2 y 1 := by linarith
    exact to_inj' (k := 2) (V_ext rfl h3 rfl rfl rfl rfl)
  · intro z
    refine ⟨fromB 2 (vec6 0 (toB 6 z 4 / 2) 0 0 0 0), ?_⟩
    apply to_inj' (k := 6)
    refine (key2 _).trans ?_
    apply V_ext
    · rfl
    · rfl
    · rfl
    · rfl
    · show 2 * (toB 6 z 4 / 2) = toB 6 z 4
      ring
    · show (0 : ℚ) + 0 = 0
      ring

theorem hlQ : SatisfiesHardLefschetz Q4A 4 Lq := by
  intro k hk
  match k, hk with
  | 0, _ => exact hl0
  | 1, _ => exact ⟨fun x y _ => unitEq x y, fun _ => ⟨(), unitEq _ _⟩⟩
  | 2, _ => exact hl2
  | 3, _ => exact ⟨fun x y _ => unitEq x y, fun _ => ⟨(), unitEq _ _⟩⟩
  | 4, _ => exact ⟨fun x y h => h, fun z => ⟨z, rfl⟩⟩
  | n + 5, h => exact absurd h (by omega)

def dualvec (i : Fin 6) : V :=
  vec6 (if i = 5 then 1 else 0) (if i = 4 then 1 else 0) (if i = 2 then 1 else 0)
    (if i = 3 then 1 else 0) (if i = 1 then 1 else 0) (if i = 0 then 1 else 0)

theorem dualvec_homog (i : Fin 6) : Homog (8 - dg i) (dualvec i) := by
  intro l hl
  fin_cases i <;> fin_cases l <;> first | rfl | exact absurd rfl hl

theorem pair5 (v : V) (i : Fin 6) : mu v (dualvec i) 5 = v i := by
  fin_cases i
  · show v 0 * 1 + v 5 * 0 + v 1 * 0 + v 4 * 0 + v 2 * 0 + v 3 * 0 = v 0
    ring
  · show v 0 * 0 + v 5 * 0 + v 1 * 1 + v 4 * 0 + v 2 * 0 + v 3 * 0 = v 1
    ring
  · show v 0 * 0 + v 5 * 0 + v 1 * 0 + v 4 * 0 + v 2 * 1 + v 3 * 0 = v 2
    ring
  · show v 0 * 0 + v 5 * 0 + v 1 * 0 + v 4 * 0 + v 2 * 0 + v 3 * 1 = v 3
    ring
  · show v 0 * 0 + v 5 * 0 + v 1 * 0 + v 4 * 1 + v 2 * 0 + v 3 * 0 = v 4
    ring
  · show v 0 * 0 + v 5 * 1 + v 1 * 0 + v 4 * 0 + v 2 * 0 + v 3 * 0 = v 5
    ring

theorem top_cup {k j : ℕ} (h : k + j = 2 * 4) (x : Q4A.H k) (y : Q4A.H j) :
    toB (2 * 4) (@cast (Q4A.H (k + j)) (Q4A.H (2 * 4)) (congrArg Q4A.H h) (Q4A.cup x y)) 5 =
      mu (toB k x) (toB j y) 5 := by
  rw [to_castQ h, to_cup']

theorem pdQ : SatisfiesPoincareDuality Q4A 4 := by
  refine ⟨?_, fun z => toB (2 * 4) z 5, ?_, ?_, ?_⟩
  · intro k hk x
    apply to_inj' (k := k)
    rw [to_zero']
    funext i
    exact homog_toB k x i (by have := dg_le i; omega)
  · intro x y
    show toB (2 * 4) (Q4A.add x y) 5 = toB (2 * 4) x 5 + toB (2 * 4) y 5
    rw [to_add', Pi.add_apply]
  · intro c x
    show toB (2 * 4) (Q4A.smul c x) 5 = c * toB (2 * 4) x 5
    rw [to_smul', Pi.smul_apply, smul_eq_mul]
  · intro k hk x H
    apply to_inj' (k := k)
    rw [to_zero']
    funext i
    show toB k x i = 0
    by_cases hi : dg i = k
    · have hy := H (fromB (2 * 4 - k) (dualvec i))
      have e1 : toB (2 * 4 - k) (fromB (2 * 4 - k) (dualvec i)) = dualvec i := by
        apply to_from
        have h := dualvec_homog i
        rw [hi] at h
        exact h
      have hc := top_cup (k := k) (j := 2 * 4 - k) (by omega) x (fromB (2 * 4 - k) (dualvec i))
      rw [e1, pair5] at hc
      exact hc.symm.trans hy
    · exact homog_toB k x i hi

theorem rpt : ptq ≠ Q4A.zero 8 := by
  intro h
  have h1 : toB 8 ptq 5 = toB 8 (Q4A.zero 8) 5 := by rw [h]
  rw [to_zero', vpt, vec6_5, Pi.zero_apply] at h1
  exact one_ne_zero h1

theorem rLL : Q4A.cup Lq Lq = Q4A.add P1q P2q := by
  apply to_inj' (k := 4)
  refine (to_cup' Lq Lq).trans ?_
  rw [to_add', vL, vP1, vP2]
  apply V_ext <;>
    simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply] <;> norm_num

theorem rP1P1 : Q4A.cup P1q P1q = ptq := by
  apply to_inj' (k := 8)
  refine (to_cup' P1q P1q).trans ?_
  rw [vP1, vpt]
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem rP2P2 : Q4A.cup P2q P2q = ptq := by
  apply to_inj' (k := 8)
  refine (to_cup' P2q P2q).trans ?_
  rw [vP2, vpt]
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem rP1P2 : Q4A.cup P1q P2q = Q4A.zero 8 := by
  apply to_inj' (k := 8)
  refine (to_cup' P1q P2q).trans ?_
  rw [to_zero', vP1, vP2]
  apply V_ext <;>
    simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.zero_apply] <;> norm_num

theorem rP1L : Q4A.cup P1q Lq = ellq := by
  apply to_inj' (k := 6)
  refine (to_cup' P1q Lq).trans ?_
  rw [vP1, vL, vell]
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem rP2L : Q4A.cup P2q Lq = ellq := by
  apply to_inj' (k := 6)
  refine (to_cup' P2q Lq).trans ?_
  rw [vP2, vL, vell]
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem rellL : Q4A.cup ellq Lq = ptq := by
  apply to_inj' (k := 8)
  refine (to_cup' ellq Lq).trans ?_
  rw [vell, vL, vpt]
  apply V_ext <;> simp only [mu, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem bne : Q4A.add P1q (Q4A.neg P2q) ≠ Q4A.zero 4 := by
  intro h
  have h1 : toB 4 (Q4A.add P1q (Q4A.neg P2q)) 2 = toB 4 (Q4A.zero 4) 2 := by rw [h]
  rw [to_add', to_neg', to_zero', vP1, vP2] at h1
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, vec6_2] at h1
  norm_num at h1

theorem bprim : IsPrimitive Q4A 4 Lq 4 (Q4A.add P1q (Q4A.neg P2q)) := by
  refine ⟨le_refl 4, ?_⟩
  apply to_inj' (k := 4 + 2 * (4 - 4 + 1))
  refine (lp_to (4 - 4 + 1) (Q4A.add P1q (Q4A.neg P2q))).trans ?_
  rw [to_zero', to_add', to_neg', vP1, vP2]
  show lam (vec6 0 0 1 0 0 0 + -vec6 0 0 0 1 0 0) = 0
  rw [lam_eq]
  apply V_ext <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply] <;> norm_num

theorem p2f : ∃ (A : QGradedAlg) (L : A.H 2) (P1 P2 : A.H 4) (ell : A.H 6) (pt : A.H 8),
        A.H = q4CohomType ∧
        pt ≠ A.zero 8 ∧
        A.cup L L = A.add P1 P2 ∧
        A.cup P1 P1 = pt ∧
        A.cup P2 P2 = pt ∧
        A.cup P1 P2 = A.zero 8 ∧
        A.cup P1 L = ell ∧
        A.cup P2 L = ell ∧
        A.cup ell L = pt ∧
        SatisfiesHardLefschetz A 4 L ∧
        SatisfiesPoincareDuality A 4 ∧
        ∃ (iPush4 : Rat × Rat → A.H 4) (jPull4 : A.H 4 → Unit),
          iPush4 (1, 0) = P1 ∧
          iPush4 (0, 1) = P2 ∧
          (∀ x : A.H 4, jPull4 x = () ↔ ∃ y : Rat × Rat, iPush4 y = x) ∧
          let b := A.add P1 (A.neg P2)
          b ≠ A.zero 4 ∧ IsPrimitive A 4 L 4 b ∧ jPull4 b = () := by
  refine ⟨Q4A, Lq, P1q, P2q, ellq, ptq, rfl, rpt, rLL, rP1P1, rP2P2, rP1P2, rP1L, rP2L, rellL,
    hlQ, pdQ, fun y => y, fun _ => (), rfl, rfl, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩, ?_⟩
  intro b
  exact ⟨bne, bprim, rfl⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_299211.main :=
  ⟨fun A N L hHL => ⟨Sol.part1a A N L hHL, Sol.part1b A N L hHL⟩,
    Sol.p2a, Sol.p2b, Sol.p2c, Sol.p2d, Sol.p2e, Sol.p2f⟩
