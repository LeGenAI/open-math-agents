import OMAStatements.S_mo_248276

namespace PowerEquationProof

open OMA.S_mo_248276

private theorem odd_exponent_sum {p x y : ℤ} {a b : ℕ}
    (hp : Odd p) (hx : Odd x) (hy : Odd y)
    (heq : p ^ a * x * y - x - y = p ^ b) : Odd (a + b) := by
  have hfactor : (p ^ a * x - 1) * (p ^ a * y - 1) = p ^ (a + b) + 1 := by
    calc
      (p ^ a * x - 1) * (p ^ a * y - 1) =
          p ^ a * (p ^ a * x * y - x - y) + 1 := by ring
      _ = _ := by rw [heq, pow_add]
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, hk⟩
  obtain ⟨u, hu⟩ := (hp.pow (n := a)).mul hx
  obtain ⟨v, hv⟩ := (hp.pow (n := a)).mul hy
  obtain ⟨w, hw⟩ := hp.pow (n := k)
  rw [hk, pow_add, hu, hv, hw] at hfactor
  have hfour : (4 : ℤ) * (u * v - w * w - w) = 2 := by
    linear_combination hfactor
  omega

private theorem exponent_le {p x y : ℤ} {a b : ℕ}
    (hp : 3 ≤ p) (hA : 3 ≤ p ^ a) (hb : 0 < b)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxySum : x + y ≤ x * y + 1)
    (heq : p ^ a * x * y - x - y = p ^ b) : a ≤ b := by
  have hxy : 1 ≤ x * y := by nlinarith only [hx, hy, hxySum]
  have hscaled : 0 ≤ (p ^ a - 1) * (x * y - 1) :=
    mul_nonneg (by omega) (sub_nonneg.mpr hxy)
  have hlower : p ^ a ≤ p ^ b + 2 := by
    nlinarith only [hxySum, hscaled, heq]
  by_contra h
  have hsucc : b + 1 ≤ a := by omega
  have hpOne : 1 ≤ p := by omega
  have hnext : p ^ b * p ≤ p ^ a := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hpOne hsucc
  have hpPower : 3 ≤ p ^ b := hp.trans (le_self_pow₀ hpOne (by omega))
  have hmul : 0 ≤ (p ^ b - 3) * (p - 1) :=
    mul_nonneg (sub_nonneg.mpr hpPower) (sub_nonneg.mpr hpOne)
  have hgap : p ^ b + 2 < p ^ a := by nlinarith only [hmul, hp, hnext]
  omega

private theorem quotient_lower_bound {A C x y : ℤ}
    (hA : 3 ≤ A) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxOdd : Odd x) (hyOdd : Odd y) (hCOdd : Odd C)
    (hxySum : x + y ≤ x * y + 1) (hsum : x + y = A * (x * y - C)) :
    2 * A - 3 ≤ C := by
  have hpos : 0 < x * y - C := by
    by_contra h
    have hprod : A * (x * y - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    rw [← hsum] at hprod
    omega
  have heven : Even (x * y - C) := (hxOdd.mul hyOdd).sub_odd hCOdd
  have htwo : 2 ≤ x * y - C := (Int.two_le_iff_pos_of_even heven).mpr hpos
  have hscaled : 0 ≤ (A - 1) * (x * y - C - 2) :=
    mul_nonneg (by omega) (sub_nonneg.mpr htwo)
  nlinarith only [hxySum, hscaled, hsum]

theorem main_proof : ∀ (p a b x y : ℕ), p.Prime → p ≠ 2 → 0 < a → 0 < b → 0 < x → 0 < y →
    Odd x → Odd y → Nat.Coprime p x → Nat.Coprime p y → Nat.Coprime x y →
    (p : ℤ) ^ a * x * y - x - y = (p : ℤ) ^ b →
    Odd (a + b) ∧ a ≤ b ∧ ((p ^ a : ℕ) : ℤ) ∣ (x + y : ℤ) ∧ 2 * a ≤ b ∧ (5 ≤ p → 2 * a + 1 ≤ b) := by
  intro p a b x y hp hpTwo ha hb hx hy hxOdd hyOdd _hpx _hpy _hxy heq
  have hpOddNat : Odd p := hp.odd_of_ne_two hpTwo
  have hpThreeNat : 3 ≤ p := (Nat.Prime.odd_iff hp).mp hpOddNat
  have hpOdd : Odd (p : ℤ) := hpOddNat.natCast
  have hxOddInt : Odd (x : ℤ) := hxOdd.natCast
  have hyOddInt : Odd (y : ℤ) := hyOdd.natCast
  have hpThree : (3 : ℤ) ≤ p := by exact_mod_cast hpThreeNat
  have hxOne : (1 : ℤ) ≤ x := by
    have hxNat : 1 ≤ x := by omega
    exact_mod_cast hxNat
  have hyOne : (1 : ℤ) ≤ y := by
    have hyNat : 1 ≤ y := by omega
    exact_mod_cast hyNat
  have hpGt : (1 : ℤ) < p := by omega
  have hpLePower : (p : ℤ) ≤ (p : ℤ) ^ a := le_self_pow₀ hpGt.le (by omega)
  have hA : (3 : ℤ) ≤ (p : ℤ) ^ a := hpThree.trans hpLePower
  have hxySum : (x : ℤ) + y ≤ (x : ℤ) * y + 1 := by
    have hprod : 0 ≤ ((x : ℤ) - 1) * ((y : ℤ) - 1) :=
      mul_nonneg (sub_nonneg.mpr hxOne) (sub_nonneg.mpr hyOne)
    nlinarith only [hprod]
  have hab : a ≤ b := exponent_le hpThree hA hb hxOne hyOne hxySum heq
  have hsplit : a + (b - a) = b := by omega
  have hpower : (p : ℤ) ^ b = (p : ℤ) ^ a * (p : ℤ) ^ (b - a) := by
    calc
      (p : ℤ) ^ b = (p : ℤ) ^ (a + (b - a)) := by rw [hsplit]
      _ = _ := pow_add _ _ _
  have hsum : (x : ℤ) + y = (p : ℤ) ^ a * ((x : ℤ) * y - (p : ℤ) ^ (b - a)) := by
    rw [mul_sub, ← hpower]
    linear_combination -heq
  have hC : 2 * (p : ℤ) ^ a - 3 ≤ (p : ℤ) ^ (b - a) :=
    quotient_lower_bound hA hxOne hyOne hxOddInt hyOddInt hpOdd.pow hxySum hsum
  refine ⟨odd_exponent_sum hpOdd hxOddInt hyOddInt heq, hab, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow]
    exact ⟨(x : ℤ) * y - (p : ℤ) ^ (b - a), hsum⟩
  · have hpowers : (p : ℤ) ^ a ≤ (p : ℤ) ^ (b - a) := by omega
    have hexp : a ≤ b - a := (pow_le_pow_iff_right₀ hpGt).mp hpowers
    omega
  · intro hpFive
    have hpFiveInt : (5 : ℤ) ≤ p := by exact_mod_cast hpFive
    have hAFive : (5 : ℤ) ≤ (p : ℤ) ^ a := hpFiveInt.trans hpLePower
    have hpowers : (p : ℤ) ^ a < (p : ℤ) ^ (b - a) := by omega
    have hexp : a < b - a := (pow_lt_pow_iff_right₀ hpGt).mp hpowers
    omega

end PowerEquationProof

theorem OMA.solution : type_of% @OMA.S_mo_248276.main := PowerEquationProof.main_proof
