import OMAStatements.S_mo_387116
import Mathlib

namespace Sol

open OMA.S_mo_387116

/-- A rigid target: every homotopy has equal endpoints, so the generated relation is equality. -/
theorem rigid {M H : Type} (ev0 ev1 : H → M) (hr : ∀ h : H, ev0 h = ev1 h) (f g : M) :
    A1Homotopy ev0 ev1 f g ↔ f = g := by
  constructor
  · intro hfg
    induction hfg with
    | refl => rfl
    | step h => exact hr h
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hfg
    rw [hfg]
    exact A1Homotopy.refl g

/-- A finite sum whose terms vanish away from one index `j`. -/
theorem finSum_single {A : Type} (Rg : RingData A) (h0 : ∀ x : A, Rg.add Rg.zero x = x)
    (h1 : ∀ x : A, Rg.add x Rg.zero = x) (j : ℕ) (f : ℕ → A) :
    ∀ n : ℕ, (∀ k, k < n → k ≠ j → f k = Rg.zero) →
      finSum Rg n f = if j < n then f j else Rg.zero := by
  intro n
  induction n with
  | zero =>
    intro _
    show Rg.zero = _
    rw [if_neg (Nat.not_lt_zero j)]
  | succ n ih =>
    intro hf
    have ih' := ih (fun k hk hkj => hf k (by omega) hkj)
    show Rg.add (finSum Rg n f) (f n) = _
    rw [ih']
    by_cases hjn : j < n
    · rw [if_pos hjn, if_pos (by omega : j < n + 1), hf n (by omega) (by omega), h1]
    · rw [if_neg hjn]
      by_cases hj : j = n
      · rw [if_pos (by omega : j < n + 1), h0, hj]
      · rw [if_neg (by omega : ¬ j < n + 1), hf n (by omega) (fun h => hj h.symm), h0]

/-- The coefficient of a product at the sum of the top degrees. -/
theorem coeff_top {A : Type} (Rg : RingData A) (h0 : ∀ x : A, Rg.add Rg.zero x = x)
    (h1 : ∀ x : A, Rg.add x Rg.zero = x) (h2 : ∀ x : A, Rg.mul Rg.zero x = Rg.zero)
    (h3 : ∀ x : A, Rg.mul x Rg.zero = Rg.zero) (p q : ℕ → A) (d e : ℕ)
    (hp : ∀ k, d < k → p k = Rg.zero) (hq : ∀ k, e < k → q k = Rg.zero) :
    polyMul Rg p q (d + e) = Rg.mul (p d) (q e) := by
  have key := finSum_single Rg h0 h1 d (fun k => Rg.mul (p k) (q (d + e - k))) (d + e + 1)
    (fun k hk hkd => by
      show Rg.mul (p k) (q (d + e - k)) = Rg.zero
      rcases Nat.lt_or_gt_of_ne hkd with h | h
      · rw [hq (d + e - k) (by omega), h3]
      · rw [hp k h, h2])
  rw [if_pos (show d < d + e + 1 by omega)] at key
  show finSum Rg (d + e + 1) (fun k => Rg.mul (p k) (q (d + e - k))) = _
  rw [key]
  show Rg.mul (p d) (q (d + e - d)) = _
  rw [Nat.add_sub_cancel_left]

/-- The coefficient of a product at the sum of the bottom degrees. -/
theorem coeff_bot {A : Type} (Rg : RingData A) (h0 : ∀ x : A, Rg.add Rg.zero x = x)
    (h1 : ∀ x : A, Rg.add x Rg.zero = x) (h2 : ∀ x : A, Rg.mul Rg.zero x = Rg.zero)
    (h3 : ∀ x : A, Rg.mul x Rg.zero = Rg.zero) (p q : ℕ → A) (a b : ℕ)
    (hp : ∀ k, k < a → p k = Rg.zero) (hq : ∀ k, k < b → q k = Rg.zero) :
    polyMul Rg p q (a + b) = Rg.mul (p a) (q b) := by
  have key := finSum_single Rg h0 h1 a (fun k => Rg.mul (p k) (q (a + b - k))) (a + b + 1)
    (fun k hk hka => by
      show Rg.mul (p k) (q (a + b - k)) = Rg.zero
      rcases Nat.lt_or_gt_of_ne hka with h | h
      · rw [hp k h, h2]
      · rw [hq (a + b - k) (by omega), h3])
  rw [if_pos (show a < a + b + 1 by omega)] at key
  show finSum Rg (a + b + 1) (fun k => Rg.mul (p k) (q (a + b - k))) = _
  rw [key]
  show Rg.mul (p a) (q (a + b - a)) = _
  rw [Nat.add_sub_cancel_left]

/-- A largest index with a nonzero value. -/
theorem exists_top {A : Type} (z : A) (p : ℕ → A) (N : ℕ) (hN : ∀ k, N < k → p k = z)
    (k0 : ℕ) (hk0 : p k0 ≠ z) : ∃ d, p d ≠ z ∧ k0 ≤ d ∧ ∀ k, d < k → p k = z := by
  classical
  have hk0N : k0 ≤ N := by
    by_contra h
    exact hk0 (hN k0 (by omega))
  refine ⟨Nat.findGreatest (fun k => p k ≠ z) N,
    Nat.findGreatest_spec (P := fun k => p k ≠ z) hk0N hk0,
    Nat.le_findGreatest (P := fun k => p k ≠ z) hk0N hk0, ?_⟩
  intro k hk
  by_cases hkN : k ≤ N
  · by_contra hne
    exact Nat.findGreatest_is_greatest (P := fun k => p k ≠ z) hk hkN hne
  · exact hN k (by omega)

/-- A smallest index with a nonzero value. -/
theorem exists_bot {A : Type} (z : A) (p : ℕ → A) (k0 : ℕ) (hk0 : p k0 ≠ z) :
    ∃ a, p a ≠ z ∧ a ≤ k0 ∧ ∀ k, k < a → p k = z := by
  classical
  have hex : ∃ k, p k ≠ z := ⟨k0, hk0⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex hk0, ?_⟩
  intro k hk
  by_contra hne
  exact Nat.find_min hex hk hne

/-- Units of `A[t]` over a domain (weak hypotheses) are constant. -/
theorem unit_const {A : Type} (RA : RingData A) (hD : OMA.S_mo_387116.IsDomain RA) (dp dq : ℕ)
    (p q : ℕ → A) (hp : HasDegLe RA dp p) (hq : HasDegLe RA dq q)
    (hpq : polyMul RA p q = polyMono RA 0) :
    (∀ k : ℕ, 1 ≤ k → p k = RA.zero) ∧ eval1 RA dp p = p 0 := by
  unfold OMA.S_mo_387116.IsDomain at hD
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hD
  have hconst : ∀ k : ℕ, 1 ≤ k → p k = RA.zero := by
    intro k hk
    by_contra hne
    obtain ⟨d, hd, hkd, hdtop⟩ := exists_top RA.zero p dp hp k hne
    have hq0 : q 0 ≠ RA.zero := by
      intro hq0
      have hc0 := congrFun hpq 0
      have e0 : polyMul RA p q 0 = RA.mul (p 0) (q 0) := by
        show RA.add RA.zero (RA.mul (p 0) (q 0)) = _
        rw [h0]
      have e1 : polyMono RA 0 0 = RA.one := if_pos rfl
      rw [e0, hq0, h3, e1] at hc0
      exact h4 hc0.symm
    obtain ⟨e, he, -, hetop⟩ := exists_top RA.zero q dq hq 0 hq0
    have hc := coeff_top RA h0 h1 h2 h3 p q d e hdtop hetop
    rw [hpq] at hc
    have hz : polyMono RA 0 (d + e) = RA.zero := by
      show (if d + e = 0 then RA.one else RA.zero) = RA.zero
      rw [if_neg (by omega)]
    rcases h5 _ _ (hc.symm.trans hz) with h | h
    · exact hd h
    · exact he h
  refine ⟨hconst, ?_⟩
  show finSum RA (dp + 1) p = p 0
  rw [finSum_single RA h0 h1 0 p (dp + 1) (fun k _ hk => hconst k (by omega))]
  rw [if_pos (by omega)]

theorem u_0 : nonRedUnit 0 = (1, 0) := by
  first | rfl | decide | simp [nonRedUnit]
theorem u_1 : nonRedUnit 1 = (0, 1) := by
  first | rfl | decide | simp [nonRedUnit]
theorem ui_1 : nonRedUnitInv 1 = (0, -1) := by
  first | rfl | decide | simp [nonRedUnitInv]

theorem u_ge2 (k : ℕ) (hk : 2 ≤ k) : nonRedUnit k = (0, 0) := by
  show (if k = 0 then ((1 : ℤ), (0 : ℤ)) else if k = 1 then ((0 : ℤ), (1 : ℤ))
    else ((0 : ℤ), (0 : ℤ))) = ((0 : ℤ), (0 : ℤ))
  rw [if_neg (by omega), if_neg (by omega)]

theorem ui_ge2 (k : ℕ) (hk : 2 ≤ k) : nonRedUnitInv k = (0, 0) := by
  show (if k = 0 then ((1 : ℤ), (0 : ℤ)) else if k = 1 then ((0 : ℤ), (-1 : ℤ))
    else ((0 : ℤ), (0 : ℤ))) = ((0 : ℤ), (0 : ℤ))
  rw [if_neg (by omega), if_neg (by omega)]

theorem dual_h0 : ∀ x : ℤ × ℤ, dualIntRing.add dualIntRing.zero x = x := by
  intro x
  show ((0 : ℤ) + x.1, (0 : ℤ) + x.2) = x
  simp

theorem dual_h1 : ∀ x : ℤ × ℤ, dualIntRing.add x dualIntRing.zero = x := by
  intro x
  show (x.1 + (0 : ℤ), x.2 + (0 : ℤ)) = x
  simp

theorem dual_unit :
    polyMul dualIntRing nonRedUnit nonRedUnitInv = polyMono dualIntRing 0 := by
  funext n
  rcases n with _ | _ | n
  · first
      | decide
      | rfl
      | simp [polyMul, finSum, dualIntRing, dualAdd, dualMul, nonRedUnit, nonRedUnitInv,
          polyMono]
  · first
      | decide
      | rfl
      | simp [polyMul, finSum, dualIntRing, dualAdd, dualMul, nonRedUnit, nonRedUnitInv,
          polyMono]
  · have key := finSum_single dualIntRing dual_h0 dual_h1 (n + 2 + 1)
      (fun k => dualMul (nonRedUnit k) (nonRedUnitInv (n + 2 - k))) (n + 2 + 1)
      (fun k _ _ => by
        show dualMul (nonRedUnit k) (nonRedUnitInv (n + 2 - k)) = ((0 : ℤ), (0 : ℤ))
        by_cases hk0 : k = 0
        · subst hk0
          rw [u_0, ui_ge2 (n + 2 - 0) (by omega)]
          simp [dualMul]
        · by_cases hk1 : k = 1
          · subst hk1
            rw [u_1]
            by_cases hn : n = 0
            · have hn1 : n + 2 - 1 = 1 := by omega
              rw [hn1, ui_1]
              simp [dualMul]
            · rw [ui_ge2 (n + 2 - 1) (by omega)]
              simp [dualMul]
          · rw [u_ge2 k (by omega)]
            simp [dualMul])
    rw [if_neg (show ¬ (n + 2 + 1 < n + 2 + 1) by omega)] at key
    refine key.trans ?_
    show ((0 : ℤ), (0 : ℤ)) = (if n + 2 = 0 then ((1 : ℤ), (0 : ℤ)) else ((0 : ℤ), (0 : ℤ)))
    rw [if_neg (show ¬ (n + 2 = 0) by omega)]

theorem dual_eval : eval1 dualIntRing 1 nonRedUnit ≠ nonRedUnit 0 := by
  first
    | decide
    | simp [eval1, finSum, dualIntRing, dualAdd, nonRedUnit]

/-- Over `ℤ`, a factor of a monomial is a signed monomial. -/
theorem signed_mono (m dp dq : ℕ) (p q : ℕ → ℤ) (hp : HasDegLe intRing dp p)
    (hq : HasDegLe intRing dq q) (hpq : polyMul intRing p q = polyMono intRing m) :
    ∃ (k : ℕ) (c : ℤ), (c = 1 ∨ c = -1) ∧ ∀ j : ℕ, p j = if j = k then c else 0 := by
  have h0 : ∀ x : ℤ, intRing.add intRing.zero x = x := fun x => Int.zero_add x
  have h1 : ∀ x : ℤ, intRing.add x intRing.zero = x := fun x => Int.add_zero x
  have h2 : ∀ x : ℤ, intRing.mul intRing.zero x = intRing.zero := fun x => Int.zero_mul x
  have h3 : ∀ x : ℤ, intRing.mul x intRing.zero = intRing.zero := fun x => Int.mul_zero x
  have hpm : polyMono intRing m m = 1 := if_pos rfl
  have hmono : ∀ n, n ≠ m → polyMono intRing m n = 0 := fun n hn => if_neg hn
  -- p and q are not identically zero
  have hpne : ∃ k0, p k0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hm := congrFun hpq m
    have hs := finSum_single intRing h0 h1 (m + 1)
      (fun k => intRing.mul (p k) (q (m - k))) (m + 1)
      (fun k _ _ => by
        show p k * q (m - k) = 0
        rw [hall k, zero_mul])
    rw [if_neg (by omega)] at hs
    have : polyMul intRing p q m = 0 := hs
    rw [hm, hpm] at this
    exact one_ne_zero this
  have hqne : ∃ k0, q k0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hm := congrFun hpq m
    have hs := finSum_single intRing h0 h1 (m + 1)
      (fun k => intRing.mul (p k) (q (m - k))) (m + 1)
      (fun k _ _ => by
        show p k * q (m - k) = 0
        rw [hall (m - k), mul_zero])
    rw [if_neg (by omega)] at hs
    have : polyMul intRing p q m = 0 := hs
    rw [hm, hpm] at this
    exact one_ne_zero this
  obtain ⟨k0, hk0⟩ := hpne
  obtain ⟨l0, hl0⟩ := hqne
  obtain ⟨d, hd, -, hdtop⟩ := exists_top (0 : ℤ) p dp hp k0 hk0
  obtain ⟨e, he, -, hetop⟩ := exists_top (0 : ℤ) q dq hq l0 hl0
  obtain ⟨a, ha, -, habot⟩ := exists_bot (0 : ℤ) p k0 hk0
  obtain ⟨b, hb, -, hbbot⟩ := exists_bot (0 : ℤ) q l0 hl0
  have hct : polyMul intRing p q (d + e) = p d * q e :=
    coeff_top intRing h0 h1 h2 h3 p q d e hdtop hetop
  have hcb : polyMul intRing p q (a + b) = p a * q b :=
    coeff_bot intRing h0 h1 h2 h3 p q a b habot hbbot
  rw [hpq] at hct hcb
  have hde : d + e = m := by
    by_contra hne
    rw [hmono _ hne] at hct
    exact mul_ne_zero hd he hct.symm
  have hab : a + b = m := by
    by_contra hne
    rw [hmono _ hne] at hcb
    exact mul_ne_zero ha hb hcb.symm
  have had : a ≤ d := by
    by_contra h
    exact ha (hdtop a (by omega))
  have hbe : b ≤ e := by
    by_contra h
    exact hb (hetop b (by omega))
  have hda : d = a := by omega
  have hunit : p a * q b = 1 := by
    rw [← hcb, hab, hpm]
  refine ⟨a, p a, Int.eq_one_or_neg_one_of_mul_eq_one hunit, ?_⟩
  intro j
  by_cases hja : j = a
  · rw [if_pos hja, hja]
  · rw [if_neg hja]
    rcases Nat.lt_or_gt_of_ne hja with h | h
    · exact habot j h
    · exact hdtop j (by omega)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro M H ev0 ev1 hr f g
    exact Sol.rigid ev0 ev1 hr f g
  · intro M H n ev0 ev1 hr f g
    exact Sol.rigid (fun (hs : Fin n → H) (i : Fin n) => ev0 (hs i))
      (fun (hs : Fin n → H) (i : Fin n) => ev1 (hs i))
      (fun hs => funext fun i => hr (hs i)) f g
  · intro f g
    exact ⟨fun t => (1 - t) * f + t * g, by simp, by simp⟩
  · intro A RA hD dp dq p q hp hq hpq
    exact Sol.unit_const RA hD dp dq p q hp hq hpq
  · exact ⟨Sol.dual_unit, Sol.dual_eval⟩
  · intro m dp dq p q hp hq hpq
    exact Sol.signed_mono m dp dq p q hp hq hpq
