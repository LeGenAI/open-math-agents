import OMAStatements.S_mo_356181
import Mathlib

open OMA.S_mo_356181

namespace Sol

-- Part 1: local rings via units

theorem part1 (R : Type) [Ring R] (J : R → Prop) (hJ : IsTwoSidedIdeal J) (h1 : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
  constructor
  · rintro ⟨-, -, hL, hR⟩ r hr
    have hs : ∃ s : R, s * r = 1 := by
      by_contra hne
      apply hr
      refine hL (fun x => ∃ s : R, x = s * r) ⟨⟨0, (zero_mul r).symm⟩, ?_, ?_, ?_⟩ ?_ r
        ⟨1, (one_mul r).symm⟩
      · rintro x y ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨s + t, (add_mul s t r).symm⟩
      · rintro x ⟨s, rfl⟩
        exact ⟨-s, (neg_mul s r).symm⟩
      · rintro t x ⟨s, rfl⟩
        exact ⟨t * s, (mul_assoc t s r).symm⟩
      · rintro ⟨s, hs⟩
        exact hne ⟨s, hs.symm⟩
    have ht : ∃ t : R, r * t = 1 := by
      by_contra hne
      apply hr
      refine hR (fun x => ∃ t : R, x = r * t) ⟨⟨0, (mul_zero r).symm⟩, ?_, ?_, ?_⟩ ?_ r
        ⟨1, (mul_one r).symm⟩
      · rintro x y ⟨s, rfl⟩ ⟨t, rfl⟩
        exact ⟨s + t, (mul_add r s t).symm⟩
      · rintro x ⟨s, rfl⟩
        exact ⟨-s, (mul_neg r s).symm⟩
      · rintro t x ⟨s, rfl⟩
        exact ⟨s * t, mul_assoc r s t⟩
      · rintro ⟨s, hs⟩
        exact hne ⟨s, hs.symm⟩
    obtain ⟨s, hs⟩ := hs
    obtain ⟨t, ht⟩ := ht
    have hst : s = t := by
      calc s = s * (r * t) := by rw [ht, mul_one]
        _ = s * r * t := (mul_assoc s r t).symm
        _ = t := by rw [hs, one_mul]
    refine ⟨s, ?_, hs⟩
    rw [hst]
    exact ht
  · intro hU
    refine ⟨hJ, h1, ?_, ?_⟩
    · intro I hI hI1 x hx
      by_contra hJx
      obtain ⟨s, -, hs⟩ := hU x hJx
      obtain ⟨-, -, -, hmul⟩ := hI
      apply hI1
      rw [← hs]
      exact hmul s x hx
    · intro I hI hI1 x hx
      by_contra hJx
      obtain ⟨s, hs, -⟩ := hU x hJx
      obtain ⟨-, -, -, hmul⟩ := hI
      apply hI1
      rw [← hs]
      exact hmul s x hx

-- Part 2: commutative case

theorem part2 (A : Type) [CommRing A] (J S : A → Prop) (f : A → A)
    (h : IsLeftQuotIso J S f) : IsBimoduleQuotIso J S f := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5⟩, h1, h2, ?_, h4, h5⟩
  intro r x
  rw [mul_comm x r, h3, mul_comm]

-- Part 3: skew dual numbers over ℂ twisted by conjugation

structure Sk where
  a : ℂ
  b : ℂ

theorem Sk.ext {x y : Sk} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

namespace Sk

instance zeroI : Zero Sk := ⟨⟨0, 0⟩⟩
instance oneI : One Sk := ⟨⟨1, 0⟩⟩
instance addI : Add Sk := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance negI : Neg Sk := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance mulI : Mul Sk := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * starRingEnd ℂ y.a⟩⟩

instance instACG : AddCommGroup Sk :=
  { zeroI, addI, negI with
    add_assoc := fun x y z => Sk.ext (add_assoc x.a y.a z.a) (add_assoc x.b y.b z.b)
    zero_add := fun x => Sk.ext (zero_add x.a) (zero_add x.b)
    add_zero := fun x => Sk.ext (add_zero x.a) (add_zero x.b)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun x => Sk.ext (neg_add_cancel x.a) (neg_add_cancel x.b)
    add_comm := fun x y => Sk.ext (add_comm x.a y.a) (add_comm x.b y.b) }

instance instRing : Ring Sk :=
  { instACG, mulI, oneI with
    mul_assoc := fun x y z => Sk.ext (mul_assoc x.a y.a z.a) (by
      show x.a * y.a * z.b + (x.a * y.b + x.b * starRingEnd ℂ y.a) * starRingEnd ℂ z.a
        = x.a * (y.a * z.b + y.b * starRingEnd ℂ z.a) + x.b * starRingEnd ℂ (y.a * z.a)
      rw [map_mul]
      ring)
    one_mul := fun x => Sk.ext (one_mul x.a) (by
      show 1 * x.b + 0 * starRingEnd ℂ x.a = x.b
      ring)
    mul_one := fun x => Sk.ext (mul_one x.a) (by
      show x.a * 0 + x.b * starRingEnd ℂ 1 = x.b
      rw [map_one]
      ring)
    zero_mul := fun x => Sk.ext (zero_mul x.a) (by
      show 0 * x.b + 0 * starRingEnd ℂ x.a = 0
      ring)
    mul_zero := fun x => Sk.ext (mul_zero x.a) (by
      show x.a * 0 + x.b * starRingEnd ℂ 0 = 0
      rw [map_zero]
      ring)
    left_distrib := fun x y z => Sk.ext (mul_add x.a y.a z.a) (by
      show x.a * (y.b + z.b) + x.b * starRingEnd ℂ (y.a + z.a)
        = (x.a * y.b + x.b * starRingEnd ℂ y.a) + (x.a * z.b + x.b * starRingEnd ℂ z.a)
      rw [map_add]
      ring)
    right_distrib := fun x y z => Sk.ext (add_mul x.a y.a z.a) (by
      show (x.a + y.a) * z.b + (x.b + y.b) * starRingEnd ℂ z.a
        = (x.a * z.b + x.b * starRingEnd ℂ z.a) + (y.a * z.b + y.b * starRingEnd ℂ z.a)
      ring) }

theorem J_two : IsTwoSidedIdeal (fun x : Sk => x.a = 0) := by
  refine ⟨⟨rfl, fun x y (hx : x.a = 0) (hy : y.a = 0) => ?_, fun x (hx : x.a = 0) => ?_,
    fun r x (hx : x.a = 0) => ?_⟩, ⟨rfl, fun x y (hx : x.a = 0) (hy : y.a = 0) => ?_,
    fun x (hx : x.a = 0) => ?_, fun r x (hx : x.a = 0) => ?_⟩⟩
  · show x.a + y.a = 0
    rw [hx, hy, add_zero]
  · show -x.a = 0
    rw [hx, neg_zero]
  · show r.a * x.a = 0
    rw [hx, mul_zero]
  · show x.a + y.a = 0
    rw [hx, hy, add_zero]
  · show -x.a = 0
    rw [hx, neg_zero]
  · show x.a * r.a = 0
    rw [hx, zero_mul]

theorem J_not1 : ¬ (1 : Sk).a = 0 := by
  show ¬ (1 : ℂ) = 0
  exact one_ne_zero

theorem units' (r : Sk) (hr : ¬ r.a = 0) : ∃ s : Sk, r * s = 1 ∧ s * r = 1 := by
  have h1 : r.a * r.a⁻¹ = 1 := mul_inv_cancel₀ hr
  have h1' : r.a⁻¹ * r.a = 1 := inv_mul_cancel₀ hr
  have h2 : starRingEnd ℂ r.a⁻¹ * starRingEnd ℂ r.a = 1 := by
    rw [← map_mul, h1', map_one]
  refine ⟨⟨r.a⁻¹, -(r.a⁻¹ * r.b * starRingEnd ℂ r.a⁻¹)⟩, ?_, ?_⟩
  · apply Sk.ext
    · show r.a * r.a⁻¹ = 1
      exact h1
    · show r.a * -(r.a⁻¹ * r.b * starRingEnd ℂ r.a⁻¹) + r.b * starRingEnd ℂ r.a⁻¹ = 0
      linear_combination (-(r.b * starRingEnd ℂ r.a⁻¹)) * h1
  · apply Sk.ext
    · show r.a⁻¹ * r.a = 1
      exact h1'
    · show r.a⁻¹ * r.b + -(r.a⁻¹ * r.b * starRingEnd ℂ r.a⁻¹) * starRingEnd ℂ r.a = 0
      linear_combination (-(r.a⁻¹ * r.b)) * h2

theorem ne01 : (⟨0, 1⟩ : Sk) ≠ 0 := fun h =>
  one_ne_zero (congrArg Sk.b h : (1 : ℂ) = 0)

theorem min_left (I : Sk → Prop) (hI : IsLeftIdeal I) (hne : ∃ x, I x ∧ x ≠ 0) (s : Sk)
    (hs : s.a = 0) : I s := by
  obtain ⟨-, -, -, hmul⟩ := hI
  obtain ⟨x, hIx, hx0⟩ := hne
  by_cases ha : x.a = 0
  · have hb : x.b ≠ 0 := fun hb => hx0 (Sk.ext ha hb)
    have hinv : x.b⁻¹ * x.b = 1 := inv_mul_cancel₀ hb
    have e : (⟨s.b * x.b⁻¹, 0⟩ : Sk) * x = s := by
      apply Sk.ext
      · show s.b * x.b⁻¹ * x.a = s.a
        rw [ha, hs, mul_zero]
      · show s.b * x.b⁻¹ * x.b + 0 * starRingEnd ℂ x.a = s.b
        linear_combination s.b * hinv
    rw [← e]
    exact hmul _ x hIx
  · have hσ : starRingEnd ℂ x.a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha
    have hinv : (starRingEnd ℂ x.a)⁻¹ * starRingEnd ℂ x.a = 1 := inv_mul_cancel₀ hσ
    have e : (⟨0, s.b * (starRingEnd ℂ x.a)⁻¹⟩ : Sk) * x = s := by
      apply Sk.ext
      · show 0 * x.a = s.a
        rw [hs, zero_mul]
      · show 0 * x.b + s.b * (starRingEnd ℂ x.a)⁻¹ * starRingEnd ℂ x.a = s.b
        linear_combination s.b * hinv
    rw [← e]
    exact hmul _ x hIx

theorem min_right (I : Sk → Prop) (hI : IsRightIdeal I) (hne : ∃ x, I x ∧ x ≠ 0) (s : Sk)
    (hs : s.a = 0) : I s := by
  obtain ⟨-, -, -, hmul⟩ := hI
  obtain ⟨x, hIx, hx0⟩ := hne
  by_cases ha : x.a = 0
  · have hb : x.b ≠ 0 := fun hb => hx0 (Sk.ext ha hb)
    have hinv : x.b * x.b⁻¹ = 1 := mul_inv_cancel₀ hb
    have e : x * (⟨starRingEnd ℂ (s.b * x.b⁻¹), 0⟩ : Sk) = s := by
      apply Sk.ext
      · show x.a * starRingEnd ℂ (s.b * x.b⁻¹) = s.a
        rw [ha, hs, zero_mul]
      · show x.a * 0 + x.b * starRingEnd ℂ (starRingEnd ℂ (s.b * x.b⁻¹)) = s.b
        rw [starRingEnd_self_apply]
        linear_combination s.b * hinv
    rw [← e]
    exact hmul _ x hIx
  · have hinv : x.a * x.a⁻¹ = 1 := mul_inv_cancel₀ ha
    have e : x * (⟨0, s.b * x.a⁻¹⟩ : Sk) = s := by
      apply Sk.ext
      · show x.a * 0 = s.a
        rw [hs, mul_zero]
      · show x.a * (s.b * x.a⁻¹) + x.b * starRingEnd ℂ 0 = s.b
        rw [map_zero]
        linear_combination s.b * hinv
    rw [← e]
    exact hmul _ x hIx

theorem fL_iso : IsLeftQuotIso (fun x : Sk => x.a = 0) (fun x : Sk => x.a = 0)
    (fun x : Sk => (⟨0, x.a⟩ : Sk)) := by
  refine ⟨fun x => rfl, fun x y => ?_, fun r x => ?_, fun x => ?_,
    fun s (hs : s.a = 0) => ?_⟩
  · apply Sk.ext
    · show (0 : ℂ) = 0 + 0
      rw [add_zero]
    · show x.a + y.a = x.a + y.a
      rfl
  · apply Sk.ext
    · show (0 : ℂ) = r.a * 0
      rw [mul_zero]
    · show r.a * x.a = r.a * x.a + r.b * starRingEnd ℂ 0
      rw [map_zero, mul_zero, add_zero]
  · constructor
    · intro h
      exact (congrArg Sk.b h : x.a = 0)
    · intro h
      have h' : x.a = 0 := h
      apply Sk.ext
      · rfl
      · exact h'
  · refine ⟨⟨s.b, 0⟩, ?_⟩
    apply Sk.ext
    · show (0 : ℂ) = s.a
      rw [hs]
    · rfl

theorem fR_iso : IsRightQuotIso (fun x : Sk => x.a = 0) (fun x : Sk => x.a = 0)
    (fun x : Sk => (⟨0, starRingEnd ℂ x.a⟩ : Sk)) := by
  refine ⟨fun x => rfl, fun x y => ?_, fun r x => ?_, fun x => ?_,
    fun s (hs : s.a = 0) => ?_⟩
  · apply Sk.ext
    · show (0 : ℂ) = 0 + 0
      rw [add_zero]
    · show starRingEnd ℂ (x.a + y.a) = starRingEnd ℂ x.a + starRingEnd ℂ y.a
      rw [map_add]
  · apply Sk.ext
    · show (0 : ℂ) = 0 * r.a
      rw [zero_mul]
    · show starRingEnd ℂ (x.a * r.a) = 0 * r.b + starRingEnd ℂ x.a * starRingEnd ℂ r.a
      rw [map_mul, zero_mul, zero_add]
  · constructor
    · intro h
      have h' : starRingEnd ℂ x.a = 0 := congrArg Sk.b h
      exact (map_eq_zero (starRingEnd ℂ)).mp h'
    · intro h
      have h' : x.a = 0 := h
      apply Sk.ext
      · rfl
      · show starRingEnd ℂ x.a = 0
        rw [h', map_zero]
  · refine ⟨⟨starRingEnd ℂ s.b, 0⟩, ?_⟩
    apply Sk.ext
    · show (0 : ℂ) = s.a
      rw [hs]
    · show starRingEnd ℂ (starRingEnd ℂ s.b) = s.b
      exact starRingEnd_self_apply s.b

theorem not_bi : ¬ ∃ f : Sk → Sk,
    IsBimoduleQuotIso (fun x : Sk => x.a = 0) (fun x : Sk => x.a = 0) f := by
  rintro ⟨f, ⟨hS, -, hL, hker, -⟩, ⟨-, -, hR, -, -⟩⟩
  have hma : (f 1).a = 0 := hS 1
  have hcomm : ∀ c : Sk, c * f 1 = f 1 * c := by
    intro c
    calc c * f 1 = f (c * 1) := (hL c 1).symm
      _ = f (1 * c) := by rw [mul_one, one_mul]
      _ = f 1 * c := hR c 1
  have hI : Complex.I * (f 1).b + (0 : ℂ) * starRingEnd ℂ (f 1).a
      = (f 1).a * 0 + (f 1).b * starRingEnd ℂ Complex.I :=
    congrArg Sk.b (hcomm ⟨Complex.I, 0⟩)
  rw [Complex.conj_I] at hI
  have h2 : (2 * Complex.I) * (f 1).b = 0 := by linear_combination hI
  have hb : (f 1).b = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact h3
  have h1 : (1 : ℂ) = 0 := (hker 1).mp (Sk.ext hma hb)
  exact one_ne_zero h1

end Sk

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ J hJ h1
    exact Sol.part1 R J hJ h1
  · intro A _ J S f h
    exact Sol.part2 A J S f h
  · refine ⟨Sol.Sk, Sol.Sk.instRing, fun x => x.a = 0, ?_, ?_, ?_, ?_, Sol.Sk.not_bi⟩
    · exact (Sol.part1 Sol.Sk (fun x : Sol.Sk => x.a = 0) Sol.Sk.J_two Sol.Sk.J_not1).mpr
        Sol.Sk.units'
    · exact ⟨Sol.Sk.J_two, ⟨⟨0, 1⟩, rfl, Sol.Sk.ne01⟩, Sol.Sk.min_left, Sol.Sk.min_right⟩
    · exact ⟨fun x => ⟨0, x.a⟩, Sol.Sk.fL_iso⟩
    · exact ⟨fun x => ⟨0, starRingEnd ℂ x.a⟩, Sol.Sk.fR_iso⟩
