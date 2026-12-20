import OMAStatements.S_mo_296894
import Mathlib.Tactic

namespace Sol

theorem eval_nonneg (Q : OMA.S_mo_296894.BinQuadForm) (hQ : Q.IsPosDef) (x y : Int) :
    0 ≤ Q.eval x y := by
  obtain ⟨hA, hd⟩ := hQ
  have hd' : Q.B * Q.B - 4 * Q.A * Q.C < 0 := hd
  have h4 : 4 * Q.A * Q.eval x y
      = (2 * Q.A * x + Q.B * y) ^ 2 + (4 * Q.A * Q.C - Q.B * Q.B) * y ^ 2 := by
    simp only [OMA.S_mo_296894.BinQuadForm.eval]
    ring
  have h5 : 0 ≤ (2 * Q.A * x + Q.B * y) ^ 2 := sq_nonneg _
  have h6 : 0 ≤ (4 * Q.A * Q.C - Q.B * Q.B) * y ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  by_contra hneg
  push_neg at hneg
  have h7 : 4 * Q.A * Q.eval x y < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  linarith

theorem exists_reduced (Q : OMA.S_mo_296894.BinQuadForm) (hQ : Q.IsPosDef) :
    ∃ p q r s : Int, p * s - q * r = 1 ∧
      (∀ p' q' r' s' : Int, p' * s' - q' * r' = 1 → Q.eval p r ≤ Q.eval p' r') ∧
      (∀ q' s' : Int, p * s' - q' * r = 1 → Q.eval q s ≤ Q.eval q' s') := by
  classical
  have hnn := eval_nonneg Q hQ
  have h1 : ∃ n : Nat, ∃ p q r s : Int, p * s - q * r = 1 ∧ Q.eval p r = (n : Int) :=
    ⟨(Q.eval 1 0).toNat, 1, 0, 0, 1, by norm_num, (Int.toNat_of_nonneg (hnn 1 0)).symm⟩
  obtain ⟨p, q0, r, s0, hdet0, hval⟩ := Nat.find_spec h1
  have h2 : ∃ m : Nat, ∃ q s : Int, p * s - q * r = 1 ∧ Q.eval q s = (m : Int) :=
    ⟨(Q.eval q0 s0).toNat, q0, s0, hdet0, (Int.toNat_of_nonneg (hnn q0 s0)).symm⟩
  obtain ⟨q, s, hdet, hval2⟩ := Nat.find_spec h2
  refine ⟨p, q, r, s, hdet, ?_, ?_⟩
  · intro p' q' r' s' hdet'
    have hle : Nat.find h1 ≤ (Q.eval p' r').toNat :=
      Nat.find_min' h1 ⟨p', q', r', s', hdet', (Int.toNat_of_nonneg (hnn p' r')).symm⟩
    have hc := Int.toNat_of_nonneg (hnn p' r')
    omega
  · intro q' s' hdet'
    have hle : Nat.find h2 ≤ (Q.eval q' s').toNat :=
      Nat.find_min' h2 ⟨q', s', hdet', (Int.toNat_of_nonneg (hnn q' s')).symm⟩
    have hc := Int.toNat_of_nonneg (hnn q' s')
    omega

theorem final_arith (a e c l : Int) (hl : l % 4 = 3) (hl0 : 0 < l) (ha0 : 0 ≤ a)
    (hac : a ≤ c) (he1 : -a ≤ e) (he2 : e ≤ a) (hd : e * e - 4 * a * c = -4 * l)
    (ha1 : a ≠ 1) (h2 : a = 2 → e % 2 = 0 → c % 2 = 0 → False) :
    3 ≤ a ∧ 3 * c ≤ l + 1 := by
  by_cases hsmall : a ≤ 3
  · interval_cases a
    · exfalso
      have he : e = 0 := by omega
      subst he
      omega
    · exact absurd rfl ha1
    · exfalso
      interval_cases e
      all_goals first
        | omega
        | exact h2 rfl (by omega) (by omega)
    · refine ⟨le_refl _, ?_⟩
      interval_cases e <;> omega
  · push_neg at hsmall
    refine ⟨by omega, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr he2) (by linarith : (0:Int) ≤ a + e),
      mul_le_mul_of_nonneg_left hac ha0,
      mul_nonneg (by linarith : (0:Int) ≤ 3 * a - 12) (by linarith : (0:Int) ≤ c)]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_296894.main := by
  intro l hl hl0 Q hpd hprim hnot hdisc
  obtain ⟨p, q, r, s, hdet, hmin1, hmin2⟩ := Sol.exists_reduced Q hpd
  have hd' : Q.B * Q.B - 4 * Q.A * Q.C = -4 * l := hdisc
  have hac : Q.eval p r ≤ Q.eval q s := hmin1 q (-p) s (-r) (by linear_combination hdet)
  have hplus : Q.eval q s ≤ Q.eval (q + p) (s + r) :=
    hmin2 (q + p) (s + r) (by linear_combination hdet)
  have hminus : Q.eval q s ≤ Q.eval (q - p) (s - r) :=
    hmin2 (q - p) (s - r) (by linear_combination hdet)
  have hI1 : Q.eval (q + p) (s + r) = Q.eval q s + Q.eval p r
      + (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) := by
    simp only [OMA.S_mo_296894.BinQuadForm.eval]
    ring
  have hI2 : Q.eval (q - p) (s - r) = Q.eval q s + Q.eval p r
      - (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) := by
    simp only [OMA.S_mo_296894.BinQuadForm.eval]
    ring
  have hkey : (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
      * (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
      - 4 * Q.eval p r * Q.eval q s = (p * s - q * r) ^ 2 * (Q.B * Q.B - 4 * Q.A * Q.C) := by
    simp only [OMA.S_mo_296894.BinQuadForm.eval]
    ring
  rw [hdet, hd'] at hkey
  have hI3 : (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
      * (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
      - 4 * Q.eval p r * Q.eval q s = -4 * l := by
    linear_combination hkey
  have ha1 : Q.eval p r ≠ 1 := fun h => hnot ⟨p, r, h⟩
  have h2 : Q.eval p r = 2
      → (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) % 2 = 0
      → Q.eval q s % 2 = 0 → False := by
    intro ha he hc
    have da : (2:Int) ∣ Q.eval p r := ⟨1, by omega⟩
    have de : (2:Int) ∣ (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) :=
      Int.dvd_of_emod_eq_zero he
    have dc : (2:Int) ∣ Q.eval q s := Int.dvd_of_emod_eq_zero hc
    have kA : Q.A * (p * s - q * r) ^ 2 = Q.eval p r * s * s
        - (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) * s * r
        + Q.eval q s * r * r := by
      simp only [OMA.S_mo_296894.BinQuadForm.eval]
      ring
    have kC : Q.C * (p * s - q * r) ^ 2 = Q.eval p r * q * q
        - (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) * q * p
        + Q.eval q s * p * p := by
      simp only [OMA.S_mo_296894.BinQuadForm.eval]
      ring
    have kB : Q.B * (p * s - q * r) ^ 2
        = 2 * (-(Q.eval p r * q * s) - Q.eval q s * p * r)
        + (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) * (p * s + q * r) := by
      simp only [OMA.S_mo_296894.BinQuadForm.eval]
      ring
    rw [hdet, one_pow, mul_one] at kA kC kB
    have dA : (2:Int) ∣ Q.A := by
      rw [kA]
      exact dvd_add (dvd_sub ((da.mul_right _).mul_right _) ((de.mul_right _).mul_right _))
        ((dc.mul_right _).mul_right _)
    have dC : (2:Int) ∣ Q.C := by
      rw [kC]
      exact dvd_add (dvd_sub ((da.mul_right _).mul_right _) ((de.mul_right _).mul_right _))
        ((dc.mul_right _).mul_right _)
    have dB : (2:Int) ∣ Q.B := by
      rw [kB]
      exact dvd_add (dvd_mul_right 2 _) (de.mul_right _)
    have h22 := hprim 2 dA dB dC
    omega
  have hnn := Sol.eval_nonneg Q hpd p r
  obtain ⟨h3, h4⟩ := Sol.final_arith (Q.eval p r)
    (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s) (Q.eval q s) l hl hl0 hnn hac
    (by linarith) (by linarith) hI3 ha1 h2
  exact ⟨p, q, r, s, hdet, h3, hac, h4⟩
