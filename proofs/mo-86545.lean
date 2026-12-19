import OMAStatements.S_mo_86545
import Mathlib

namespace Sol

open OMA.S_mo_86545

section Part1

variable {K : Type*} [Field K]

theorem qBr_inv (q w : K) : qBr q⁻¹ w⁻¹ = qBr q w := by
  unfold qBr
  rw [inv_inv, inv_inv, ← neg_sub w w⁻¹, ← neg_sub q q⁻¹, neg_div_neg_eq]

theorem qBr_inv_arg (q w : K) : qBr q w⁻¹ = -qBr q w := by
  unfold qBr
  rw [inv_inv]
  ring

theorem qInt_inv (q : K) (n : ℤ) : qInt q⁻¹ n = qInt q n := by
  unfold qInt
  rw [inv_zpow]
  exact qBr_inv q (q ^ n)

theorem qFact_inv (q : K) (n : ℕ) : qFact q⁻¹ n = qFact q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qFact, ih, qInt_inv]

theorem qBinom_inv (q : K) (n k : ℕ) : qBinom q⁻¹ n k = qBinom q n k := by
  unfold qBinom
  simp only [qFact_inv]

theorem qid (q w : K) (j k : ℤ) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hw : w ≠ 0) :
    qInt q j * qBr q (q ^ j * w) + qInt q k * qBr q (q ^ (-k) * w) =
      qInt q (j + k) * qBr q (q ^ (j - k) * w) := by
  unfold qInt qBr
  rw [zpow_neg, zpow_add₀ hq, zpow_sub₀ hq]
  have ha : q ^ j ≠ 0 := zpow_ne_zero j hq
  have hb : q ^ k ≠ 0 := zpow_ne_zero k hq
  generalize q ^ j = a at ha ⊢
  generalize q ^ k = b at hb ⊢
  generalize q - q⁻¹ = d at hd ⊢
  field_simp
  ring

theorem qInt_two (q : K) (hd : q - q⁻¹ ≠ 0) : qInt q 2 = q + q⁻¹ := by
  unfold qInt qBr
  rw [zpow_two, div_eq_iff hd]
  ring

theorem serre_core (q c : K) (e2 e1 e0 : ℤ) (h2 : e2 = e0 + 1 + 1) (h1 : e1 = e0 + 1)
    (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) :
    qBr q (q ^ e2 * c) - qInt q 2 * qBr q (q ^ e1 * c) + qBr q (q ^ e0 * c) = 0 := by
  subst h2 h1
  rw [qInt_two q hd]
  unfold qBr
  simp only [zpow_add_one₀ hq]
  generalize q ^ e0 = t
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  linear_combination ((t⁻¹ * c⁻¹ - t * c) / (q - q⁻¹)) * hqq

end Part1

section Serre

variable {K : Type*} [Field K]

theorem A1z (q X0 Y0 Z0 : K) (F1 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (a y z : ℤ) :
    gtA1 q X0 Y0 Z0 F1 a y (z - 1 - 1) - qInt q 2 * gtA1 q X0 Y0 Z0 F1 a y (z - 1) +
      gtA1 q X0 Y0 Z0 F1 a y z = 0 := by
  have h := serre_core q (X0 / Z0) (a - (z - 1 - 1) + 1) (a - (z - 1) + 1) (a - z + 1)
    (by ring) (by ring) hq hd
  unfold gtA1
  linear_combination (F1 a / qBr q (q ^ (a - y) * (X0 / Y0))) * h

theorem A2z (q X0 Y0 Z0 : K) (F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (x b z : ℤ) :
    gtA2 q X0 Y0 Z0 F2 x b (z - 1 - 1) - qInt q 2 * gtA2 q X0 Y0 Z0 F2 x b (z - 1) +
      gtA2 q X0 Y0 Z0 F2 x b z = 0 := by
  have h := serre_core q (Y0 / Z0) (b - (z - 1 - 1) + 1) (b - (z - 1) + 1) (b - z + 1)
    (by ring) (by ring) hq hd
  unfold gtA2
  linear_combination (F2 b / qBr q (q ^ (b - x) * (Y0 / X0))) * h

theorem R1 (q X0 Y0 Z0 : K) (F1 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (a y z : ℤ) :
    gtA1 q X0 Y0 Z0 F1 a y z * gtA1 q X0 Y0 Z0 F1 (a - 1) y z -
      qInt q 2 * (gtA1 q X0 Y0 Z0 F1 a y z * gtA1 q X0 Y0 Z0 F1 (a - 1) y (z - 1)) +
      gtA1 q X0 Y0 Z0 F1 a y (z - 1) * gtA1 q X0 Y0 Z0 F1 (a - 1) y (z - 1) = 0 := by
  have h := serre_core q (X0 / Z0) (a - (z - 1) + 1) (a - z + 1) (a - 1 - z + 1)
    (by ring) (by ring) hq hd
  unfold gtA1
  rw [show a - 1 - (z - 1) + 1 = a - z + 1 by ring]
  linear_combination (qBr q (q ^ (a - z + 1) * (X0 / Z0)) * F1 a * F1 (a - 1) /
    (qBr q (q ^ (a - y) * (X0 / Y0)) * qBr q (q ^ (a - 1 - y) * (X0 / Y0)))) * h

theorem R2 (q X0 Y0 Z0 : K) (F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (x b z : ℤ) :
    gtA2 q X0 Y0 Z0 F2 x b z * gtA2 q X0 Y0 Z0 F2 x (b - 1) z -
      qInt q 2 * (gtA2 q X0 Y0 Z0 F2 x b z * gtA2 q X0 Y0 Z0 F2 x (b - 1) (z - 1)) +
      gtA2 q X0 Y0 Z0 F2 x b (z - 1) * gtA2 q X0 Y0 Z0 F2 x (b - 1) (z - 1) = 0 := by
  have h := serre_core q (Y0 / Z0) (b - (z - 1) + 1) (b - z + 1) (b - 1 - z + 1)
    (by ring) (by ring) hq hd
  unfold gtA2
  rw [show b - 1 - (z - 1) + 1 = b - z + 1 by ring]
  linear_combination (qBr q (q ^ (b - z + 1) * (Y0 / Z0)) * F2 b * F2 (b - 1) /
    (qBr q (q ^ (b - x) * (Y0 / X0)) * qBr q (q ^ (b - 1 - x) * (Y0 / X0)))) * h

theorem cross_core (q R S : K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0) :
    qBr q (q * R) * (qBr q (R * S) * qBr q S - qInt q 2 * (qBr q (R * S) * qBr q (q * S)) +
        qBr q (q * (R * S)) * qBr q (q * S)) +
      qBr q (q⁻¹ * R) * (qBr q (R * S) * qBr q S - qInt q 2 * (qBr q (q * (R * S)) * qBr q S) +
        qBr q (q * (R * S)) * qBr q (q * S)) = 0 := by
  rw [qInt_two q hd]
  unfold qBr
  generalize q - q⁻¹ = d at hd ⊢
  field_simp
  ring

theorem cross_core2 (q R S F G : K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0)
    (hm : qBr q (q⁻¹ * R) ≠ 0) (hp : qBr q (q * R) ≠ 0) :
    (qBr q (R * S) * F / qBr q (q⁻¹ * R) * (qBr q S * G / -qBr q R) +
        qBr q S * G / -qBr q (q * R) * (qBr q (R * S) * F / qBr q R)) -
      qInt q 2 * (qBr q (R * S) * F / qBr q (q⁻¹ * R) * (qBr q (q * S) * G / -qBr q R) +
        qBr q S * G / -qBr q (q * R) * (qBr q (q * (R * S)) * F / qBr q R)) +
      (qBr q (q * (R * S)) * F / qBr q (q⁻¹ * R) * (qBr q (q * S) * G / -qBr q R) +
        qBr q (q * S) * G / -qBr q (q * R) * (qBr q (q * (R * S)) * F / qBr q R)) = 0 := by
  have K0 := cross_core q R S hq hd hR hS
  have h2 : (qBr q (R * S) * qBr q S - qInt q 2 * (qBr q (R * S) * qBr q (q * S)) +
        qBr q (q * (R * S)) * qBr q (q * S)) / qBr q (q⁻¹ * R) +
      (qBr q (R * S) * qBr q S - qInt q 2 * (qBr q (q * (R * S)) * qBr q S) +
        qBr q (q * (R * S)) * qBr q (q * S)) / qBr q (q * R) = 0 := by
    rw [div_add_div _ _ hm hp, div_eq_zero_iff]
    left
    linear_combination K0
  linear_combination (-(F * G) / qBr q R) * h2

theorem R3 (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hZ0 : Z0 ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) :
    (gtA1 q X0 Y0 Z0 F1 (x - 1) y z * gtA2 q X0 Y0 Z0 F2 (x - 1) (y - 1) z +
        gtA2 q X0 Y0 Z0 F2 x (y - 1) z * gtA1 q X0 Y0 Z0 F1 (x - 1) (y - 1) z) -
      qInt q 2 * (gtA1 q X0 Y0 Z0 F1 (x - 1) y z * gtA2 q X0 Y0 Z0 F2 (x - 1) (y - 1) (z - 1) +
        gtA2 q X0 Y0 Z0 F2 x (y - 1) z * gtA1 q X0 Y0 Z0 F1 (x - 1) (y - 1) (z - 1)) +
      (gtA1 q X0 Y0 Z0 F1 (x - 1) y (z - 1) * gtA2 q X0 Y0 Z0 F2 (x - 1) (y - 1) (z - 1) +
        gtA2 q X0 Y0 Z0 F2 x (y - 1) (z - 1) * gtA1 q X0 Y0 Z0 F1 (x - 1) (y - 1) (z - 1)) =
      0 := by
  have e1 : q ^ (x - 1 - z + 1) * (X0 / Z0) =
      q ^ (x - y) * (X0 / Y0) * (q ^ (y - z) * (Y0 / Z0)) := by
    rw [mul_mul_mul_comm, div_mul_div_cancel₀ hY0, ← zpow_add₀ hq,
      show x - y + (y - z) = x - 1 - z + 1 by ring]
  have e2 : q ^ (x - 1 - (z - 1) + 1) * (X0 / Z0) = q * (q ^ (x - 1 - z + 1) * (X0 / Z0)) := by
    rw [show x - 1 - (z - 1) + 1 = (x - 1 - z + 1) + 1 by ring, zpow_add_one₀ hq (x - 1 - z + 1)]
    ring
  have e3 : q ^ (y - 1 - z + 1) * (Y0 / Z0) = q ^ (y - z) * (Y0 / Z0) := by
    rw [show y - 1 - z + 1 = y - z by ring]
  have e4 : q ^ (y - 1 - (z - 1) + 1) * (Y0 / Z0) = q * (q ^ (y - z) * (Y0 / Z0)) := by
    rw [show y - 1 - (z - 1) + 1 = (y - z) + 1 by ring, zpow_add_one₀ hq (y - z)]
    ring
  have e5 : q ^ (x - 1 - y) * (X0 / Y0) = q⁻¹ * (q ^ (x - y) * (X0 / Y0)) := by
    rw [show x - 1 - y = -1 + (x - y) by ring, zpow_add₀ hq, zpow_neg_one, mul_assoc]
  have e6 : q ^ (y - 1 - (x - 1)) * (Y0 / X0) = (q ^ (x - y) * (X0 / Y0))⁻¹ := by
    rw [mul_inv, inv_div, ← zpow_neg, show -(x - y) = y - 1 - (x - 1) by ring]
  have e7 : q ^ (y - 1 - x) * (Y0 / X0) = (q * (q ^ (x - y) * (X0 / Y0)))⁻¹ := by
    rw [mul_inv, mul_inv, inv_div, ← zpow_neg, ← zpow_neg_one q, ← mul_assoc, ← zpow_add₀ hq,
      show (-1 : ℤ) + -(x - y) = y - 1 - x by ring]
  have e8 : q ^ (x - 1 - (y - 1)) * (X0 / Y0) = q ^ (x - y) * (X0 / Y0) := by
    rw [show x - 1 - (y - 1) = x - y by ring]
  have hR : q ^ (x - y) * (X0 / Y0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX0 hY0)
  have hS : q ^ (y - z) * (Y0 / Z0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hY0 hZ0)
  have hm : qBr q (q⁻¹ * (q ^ (x - y) * (X0 / Y0))) ≠ 0 := by
    rw [← e5]
    exact hW _
  have hp : qBr q (q * (q ^ (x - y) * (X0 / Y0))) ≠ 0 := by
    rw [← mul_assoc, ← zpow_one_add₀ hq]
    exact hW _
  unfold gtA1 gtA2
  rw [e2, e4, e1, e3, e5, e6, e7, e8, qBr_inv_arg, qBr_inv_arg]
  linear_combination cross_core2 q (q ^ (x - y) * (X0 / Y0)) (q ^ (y - z) * (Y0 / Z0))
    (F1 (x - 1)) (F2 (y - 1)) hq hd hR hS hm hp

theorem serre1 (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (v : GTVec K) (p : GTPat) :
    E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p -
        qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p +
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) p = 0 := by
  obtain ⟨x, y, z⟩ := p
  have h1 := A1z q X0 Y0 Z0 F1 hq hd (x - 1) y z
  have h2 := A2z q X0 Y0 Z0 F2 hq hd x (y - 1) z
  simp only [E1Op, E2Op]
  linear_combination v (x - 1, y, z - 1 - 1) * h1 + v (x, y - 1, z - 1 - 1) * h2

theorem serre2 (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hZ0 : Z0 ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (v : GTVec K) (p : GTPat) :
    E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p -
        qInt q 2 * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p +
      E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) p = 0 := by
  obtain ⟨x, y, z⟩ := p
  have h1 := R1 q X0 Y0 Z0 F1 hq hd (x - 1) y z
  have h2 := R2 q X0 Y0 Z0 F2 hq hd x (y - 1) z
  have h3 := R3 q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hZ0 hW x y z
  simp only [E1Op, E2Op]
  linear_combination v (x - 1 - 1, y, z - 1) * h1 + v (x, y - 1 - 1, z - 1) * h2 +
    v (x - 1, y - 1, z - 1) * h3

theorem braid_core (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hZ0 : Z0 ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (v : GTVec K) (p : GTPat) :
    E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) p =
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) p := by
  obtain ⟨x, y, z⟩ := p
  have h2 := serre2 q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hZ0 hW v (x, y, z - 1)
  have h1 := serre1 q X0 Y0 Z0 F1 F2 hq hd (E2Op q X0 Y0 Z0 F1 F2 v) (x, y, z)
  have e1 : E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v))) (x, y, z) =
      E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z - 1) := rfl
  have e2 : E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) (x, y, z) =
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) (x, y, z - 1) := rfl
  have e3 : E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) (x, y, z) =
      E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) (x, y, z - 1) := rfl
  rw [e1, e2] at h1
  rw [e3]
  linear_combination h2 - h1

theorem braid (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hZ0 : Z0 ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (v : GTVec K) (p : GTPat) :
    lusztigB1 q X0 Y0 Z0 F1 F2 1 2 1 v p = lusztigB2 q X0 Y0 Z0 F1 F2 1 2 1 v p := by
  have hB1 : lusztigB1 q X0 Y0 Z0 F1 F2 1 2 1 v p = (qFact q 1)⁻¹ * ((qFact q 2)⁻¹ *
      ((qFact q 1)⁻¹ * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) p)) := by
    simp only [lusztigB1, E1Div, E2Div, opPow, E1Op, E2Op]
    ring
  have hB2 : lusztigB2 q X0 Y0 Z0 F1 F2 1 2 1 v p = (qFact q 1)⁻¹ * ((qFact q 2)⁻¹ *
      ((qFact q 1)⁻¹ * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) p)) := by
    simp only [lusztigB2, E1Div, E2Div, opPow, E1Op, E2Op]
    ring
  rw [hB1, hB2, braid_core q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hZ0 hW v p]

end Serre

section Part3

variable {K : Type*} [Field K]

def W (q X0 Y0 : K) (m : ℤ) : K := qBr q (q ^ m * (X0 / Y0))

def Pr (q X0 Y0 : K) (s : ℤ) (n : ℕ) : K := prodNat (fun t => W q X0 Y0 (s + (t : ℤ))) n

def U (q X0 Z0 : K) (F1 : ℤ → K) (x z : ℤ) (r : ℕ) : K :=
  qBr q (q ^ (x - z + (r : ℤ) + 1) * (X0 / Z0)) * F1 (x + (r : ℤ))

def V (q Y0 Z0 : K) (F2 : ℤ → K) (y z : ℤ) (s : ℕ) : K :=
  qBr q (q ^ (y - z + (s : ℤ) + 1) * (Y0 / Z0)) * F2 (y + (s : ℤ))

theorem W_ne (q X0 Y0 : K) (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (m : ℤ) :
    W q X0 Y0 m ≠ 0 := hW m

theorem Pr_succ (q X0 Y0 : K) (s : ℤ) (n : ℕ) :
    Pr q X0 Y0 s (n + 1) = Pr q X0 Y0 s n * W q X0 Y0 (s + (n : ℤ)) := rfl

theorem Pr_cons (q X0 Y0 : K) (s : ℤ) (n : ℕ) :
    Pr q X0 Y0 s (n + 1) = W q X0 Y0 s * Pr q X0 Y0 (s + 1) n := by
  induction n with
  | zero =>
    show 1 * W q X0 Y0 (s + ((0 : ℕ) : ℤ)) = W q X0 Y0 s * 1
    simp
  | succ n ih =>
    rw [Pr_succ q X0 Y0 s (n + 1), ih, Pr_succ q X0 Y0 (s + 1) n,
      show s + ((n + 1 : ℕ) : ℤ) = s + 1 + (n : ℤ) by push_cast; ring, mul_assoc]

theorem Pr_ne (q X0 Y0 : K) (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (s : ℤ) (n : ℕ) :
    Pr q X0 Y0 s n ≠ 0 := by
  induction n with
  | zero =>
    show (1 : K) ≠ 0
    exact one_ne_zero
  | succ n ih =>
    rw [Pr_succ]
    exact mul_ne_zero ih (W_ne q X0 Y0 hW _)

theorem qFact_ne (q : K) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0) (n : ℕ) :
    qFact q n ≠ 0 := by
  induction n with
  | zero =>
    show (1 : K) ≠ 0
    exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (hI (n + 1) (by omega))

theorem qFact_succ' (q : K) (n : ℕ) : qFact q (n + 1) = qFact q n * qInt q ((n : ℤ) + 1) := rfl

theorem qInt_ne (q : K) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0) (n : ℕ) :
    qInt q ((n : ℤ) + 1) ≠ 0 := hI (n + 1) (by omega)

theorem D_eq (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (x y z : ℤ) (j k : ℕ) :
    gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k =
      (-1 : K) ^ k / (qFact q j * qFact q k) *
        (W q X0 Y0 (x - y + (j : ℤ) - (k : ℤ)) / Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1)) *
        prodNat (U q X0 Z0 F1 x z) j * prodNat (V q Y0 Z0 F2 y z) k := rfl

theorem A1_eq (q X0 Y0 Z0 : K) (F1 : ℤ → K) (x y z : ℤ) (j k : ℕ) :
    gtA1 q X0 Y0 Z0 F1 (x + (j : ℤ)) (y + (k : ℤ)) z =
      U q X0 Z0 F1 x z j / W q X0 Y0 (x - y + (j : ℤ) - (k : ℤ)) := by
  unfold gtA1 U W
  rw [show x + (j : ℤ) - z + 1 = x - z + (j : ℤ) + 1 by ring,
    show x + (j : ℤ) - (y + (k : ℤ)) = x - y + (j : ℤ) - (k : ℤ) by ring]

theorem A2_eq (q X0 Y0 Z0 : K) (F2 : ℤ → K) (x y z : ℤ) (j k : ℕ) :
    gtA2 q X0 Y0 Z0 F2 (x + (j : ℤ)) (y + (k : ℤ)) z =
      V q Y0 Z0 F2 y z k / -W q X0 Y0 (x - y + (j : ℤ) - (k : ℤ)) := by
  unfold gtA2 V W
  rw [show y + (k : ℤ) - z + 1 = y - z + (k : ℤ) + 1 by ring,
    show y + (k : ℤ) - (x + (j : ℤ)) = -(x - y + (j : ℤ) - (k : ℤ)) by ring,
    zpow_neg, ← inv_div X0 Y0, ← mul_inv, qBr_inv_arg]

theorem PI3 (q X0 Y0 : K) (x y : ℤ) (j k : ℕ) :
    Pr q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (j + 1 + (k + 1) + 1) =
      W q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) * Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1) *
        W q X0 Y0 (x - y - (k : ℤ) + ((j + k + 1 : ℕ) : ℤ)) := by
  rw [show j + 1 + (k + 1) + 1 = j + k + 1 + 1 + 1 by omega,
    Pr_succ q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (j + k + 1 + 1),
    Pr_cons q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (j + k + 1),
    show x - y - ((k + 1 : ℕ) : ℤ) + 1 = x - y - (k : ℤ) by push_cast; ring,
    show x - y - ((k + 1 : ℕ) : ℤ) + ((j + k + 1 + 1 : ℕ) : ℤ) =
      x - y - (k : ℤ) + ((j + k + 1 : ℕ) : ℤ) by push_cast; ring]

theorem PI2 (q X0 Y0 : K) (x y : ℤ) (j k : ℕ) :
    Pr q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (j + (k + 1) + 1) =
      W q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) * Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1) := by
  rw [show j + (k + 1) + 1 = j + k + 1 + 1 by omega,
    Pr_cons q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (j + k + 1),
    show x - y - ((k + 1 : ℕ) : ℤ) + 1 = x - y - (k : ℤ) by push_cast; ring]

theorem PI1 (q X0 Y0 : K) (x y : ℤ) (j k : ℕ) :
    Pr q X0 Y0 (x - y - (k : ℤ)) (j + 1 + k + 1) =
      Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1) *
        W q X0 Y0 (x - y - (k : ℤ) + ((j + k + 1 : ℕ) : ℤ)) := by
  rw [show j + 1 + k + 1 = j + k + 1 + 1 by omega,
    Pr_succ q X0 Y0 (x - y - (k : ℤ)) (j + k + 1)]

theorem PIk (q X0 Y0 : K) (x y : ℤ) (k : ℕ) :
    Pr q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (0 + (k + 1) + 1) =
      W q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) * Pr q X0 Y0 (x - y - (k : ℤ)) (0 + k + 1) := by
  rw [show 0 + (k + 1) + 1 = 0 + k + 1 + 1 by omega,
    Pr_cons q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) (0 + k + 1),
    show x - y - ((k + 1 : ℕ) : ℤ) + 1 = x - y - (k : ℤ) by push_cast; ring]

theorem PIj (q X0 Y0 : K) (x y : ℤ) (j : ℕ) :
    Pr q X0 Y0 (x - y - ((0 : ℕ) : ℤ)) (j + 1 + 0 + 1) =
      Pr q X0 Y0 (x - y - ((0 : ℕ) : ℤ)) (j + 0 + 1) *
        W q X0 Y0 (x - y + ((j + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) := by
  rw [show j + 1 + 0 + 1 = j + 0 + 1 + 1 by omega,
    Pr_succ q X0 Y0 (x - y - ((0 : ℕ) : ℤ)) (j + 0 + 1),
    show x - y - ((0 : ℕ) : ℤ) + ((j + 0 + 1 : ℕ) : ℤ) =
      x - y + ((j + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by push_cast; ring]

theorem Dc (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (x y z : ℤ) (j k : ℕ) :
    gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) (k + 1) =
      (-1 : K) ^ k * -1 / (qFact q j * qInt q ((j : ℤ) + 1) * (qFact q k * qInt q ((k : ℤ) + 1))) *
        (W q X0 Y0 (x - y + ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) /
          (W q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) * Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1) *
            W q X0 Y0 (x - y - (k : ℤ) + ((j + k + 1 : ℕ) : ℤ)))) *
        (prodNat (U q X0 Z0 F1 x z) j * U q X0 Z0 F1 x z j) *
        (prodNat (V q Y0 Z0 F2 y z) k * V q Y0 Z0 F2 y z k) := by
  rw [D_eq, PI3, pow_succ]
  rfl

theorem Dd (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (x y z : ℤ) (j k : ℕ) :
    gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j (k + 1) =
      (-1 : K) ^ k * -1 / (qFact q j * (qFact q k * qInt q ((k : ℤ) + 1))) *
        (W q X0 Y0 (x - y + (j : ℤ) - ((k + 1 : ℕ) : ℤ)) /
          (W q X0 Y0 (x - y - ((k + 1 : ℕ) : ℤ)) * Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1))) *
        prodNat (U q X0 Z0 F1 x z) j *
        (prodNat (V q Y0 Z0 F2 y z) k * V q Y0 Z0 F2 y z k) := by
  rw [D_eq, PI2, pow_succ]
  rfl

theorem De (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (x y z : ℤ) (j k : ℕ) :
    gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) k =
      (-1 : K) ^ k / (qFact q j * qInt q ((j : ℤ) + 1) * qFact q k) *
        (W q X0 Y0 (x - y + ((j + 1 : ℕ) : ℤ) - (k : ℤ)) /
          (Pr q X0 Y0 (x - y - (k : ℤ)) (j + k + 1) *
            W q X0 Y0 (x - y - (k : ℤ) + ((j + k + 1 : ℕ) : ℤ)))) *
        (prodNat (U q X0 Z0 F1 x z) j * U q X0 Z0 F1 x z j) *
        prodNat (V q Y0 Z0 F2 y z) k := by
  rw [D_eq, PI1]
  rfl

theorem rec_core (Ijk Ij Ik fj fk N A B C G H P1 P2 f1 f2 sg : K)
    (hid : Ij * C + Ik * A = Ijk * N) (hfj : fj ≠ 0) (hfk : fk ≠ 0) (hIj : Ij ≠ 0)
    (hIk : Ik ≠ 0) (hIjk : Ijk ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hG : G ≠ 0)
    (hH : H ≠ 0) :
    f1 / G * (sg * -1 / (fj * (fk * Ik)) * (G / (A * B)) * P1 * (P2 * f2)) +
        f2 / -H * (sg / (fj * Ij * fk) * (H / (B * C)) * (P1 * f1) * P2) =
      Ijk * (sg * -1 / (fj * Ij * (fk * Ik)) * (N / (A * B * C)) * (P1 * f1) * (P2 * f2)) := by
  have hN : N = (Ij * C + Ik * A) / Ijk := by
    rw [eq_div_iff hIjk]
    linear_combination -hid
  subst hN
  field_simp
  ring

theorem rec_core_k (sg q0 fk Ik M A B u0 P2 P2' f2 : K) (hP : P2' = P2 * f2) (hq0 : q0 ≠ 0)
    (hfk : fk ≠ 0) (hIk : Ik ≠ 0) (hM : M ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    f2 / -M * (sg / (q0 * fk) * (M / B) * u0 * P2) =
      Ik * (sg * -1 / (q0 * (fk * Ik)) * (A / (A * B)) * u0 * P2') := by
  subst hP
  field_simp

theorem rec_core_j (sg fj q0 Ij Wj B C P1 P1' f1 v0 : K) (hP : P1' = P1 * f1) (hfj : fj ≠ 0)
    (hq0 : q0 ≠ 0) (hIj : Ij ≠ 0) (hWj : Wj ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    f1 / Wj * (sg / (fj * q0) * (Wj / B) * P1 * v0) =
      Ij * (sg / (fj * Ij * q0) * (C / (B * C)) * P1' * v0) := by
  subst hP
  field_simp

theorem qidW (q X0 Y0 : K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0)
    (m J K' e1 e2 e3 : ℤ) (h1 : e1 = m + J) (h2 : e2 = m - K') (h3 : e3 = m + J - K') :
    qInt q J * W q X0 Y0 e1 + qInt q K' * W q X0 Y0 e2 = qInt q (J + K') * W q X0 Y0 e3 := by
  subst h1 h2 h3
  have hw : q ^ m * (X0 / Y0) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX0 hY0)
  have h := qid q (q ^ m * (X0 / Y0)) J K' hq hd hw
  unfold W
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq,
    ← zpow_add₀ hq] at h
  rw [show m + J - K' = J - K' + m by ring, show m + J = J + m by ring,
    show m - K' = -K' + m by ring]
  exact h

theorem rec_gen (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (j k : ℕ) :
    U q X0 Z0 F1 x z j / W q X0 Y0 (x - y + (j : ℤ) - ((k + 1 : ℕ) : ℤ)) *
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j (k + 1) +
      V q Y0 Z0 F2 y z k / -W q X0 Y0 (x - y + ((j + 1 : ℕ) : ℤ) - (k : ℤ)) *
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) k =
      qInt q ((j : ℤ) + 1 + ((k : ℤ) + 1)) *
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) (k + 1) := by
  rw [Dd q X0 Y0 Z0 F1 F2 x y z j k, De q X0 Y0 Z0 F1 F2 x y z j k,
    Dc q X0 Y0 Z0 F1 F2 x y z j k]
  refine rec_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (qFact_ne q hI j) (qFact_ne q hI k)
    (qInt_ne q hI j) (qInt_ne q hI k) ?_ (W_ne q X0 Y0 hW _) (Pr_ne q X0 Y0 hW _ _)
    (W_ne q X0 Y0 hW _) (W_ne q X0 Y0 hW _) (W_ne q X0 Y0 hW _)
  · exact qidW q X0 Y0 hq hd hX0 hY0 (x - y) ((j : ℤ) + 1) ((k : ℤ) + 1) _ _ _
      (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  · rw [show (j : ℤ) + 1 + ((k : ℤ) + 1) = ((j + k + 2 : ℕ) : ℤ) by push_cast; ring]
    exact hI (j + k + 2) (by omega)

theorem rec_k (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K)
    (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (k : ℕ) :
    V q Y0 Z0 F2 y z k / -W q X0 Y0 (x - y + ((0 : ℕ) : ℤ) - (k : ℤ)) *
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 k =
      qInt q ((k : ℤ) + 1) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 (k + 1) := by
  rw [D_eq q X0 Y0 Z0 F1 F2 x y z 0 k, D_eq q X0 Y0 Z0 F1 F2 x y z 0 (k + 1), PIk q X0 Y0 x y k,
    show x - y + ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = x - y - ((k + 1 : ℕ) : ℤ) by simp,
    pow_succ, qFact_succ' q k]
  refine rec_core_k _ _ _ _ _ _ _ _ _ _ _ ?_ (qFact_ne q hI 0) (qFact_ne q hI k) (qInt_ne q hI k)
    (W_ne q X0 Y0 hW _) (W_ne q X0 Y0 hW _) (Pr_ne q X0 Y0 hW _ _)
  rfl

theorem rec_j (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K)
    (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (j : ℕ) :
    U q X0 Z0 F1 x z j / W q X0 Y0 (x - y + (j : ℤ) - ((0 : ℕ) : ℤ)) *
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j 0 =
      qInt q ((j : ℤ) + 1) * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z (j + 1) 0 := by
  rw [D_eq q X0 Y0 Z0 F1 F2 x y z j 0, D_eq q X0 Y0 Z0 F1 F2 x y z (j + 1) 0, PIj q X0 Y0 x y j,
    qFact_succ' q j]
  refine rec_core_j _ _ _ _ _ _ _ _ _ _ _ ?_ (qFact_ne q hI j) (qFact_ne q hI 0) (qInt_ne q hI j)
    (W_ne q X0 Y0 hW _) (Pr_ne q X0 Y0 hW _ _) (W_ne q X0 Y0 hW _)
  rfl

theorem step (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (n : ℕ) (v : GTVec K) (a c w : ℤ) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) (n + 1) v (a, c, w) =
      gtA1 q X0 Y0 Z0 F1 (a - 1) c w * opPow (E2Op q X0 Y0 Z0 F1 F2) n v (a - 1, c, w) +
        gtA2 q X0 Y0 Z0 F2 a (c - 1) w * opPow (E2Op q X0 Y0 Z0 F1 F2) n v (a, c - 1, w) := rfl

theorem supp (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (x y z : ℤ) :
    ∀ (n : ℕ) (a c w : ℤ), opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a, c, w) ≠ 0 →
      w = z ∧ x ≤ a ∧ y ≤ c ∧ a - x + (c - y) = (n : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro a c w h
    have h0 : opPow (E2Op q X0 Y0 Z0 F1 F2) 0 (gtBasis (x, y, z)) (a, c, w) =
        if (a, c, w) = (x, y, z) then 1 else 0 := rfl
    by_cases he : (a, c, w) = (x, y, z)
    · simp only [Prod.mk.injEq] at he
      omega
    · rw [h0, if_neg he] at h
      exact absurd rfl h
  | succ n ih =>
    intro a c w h
    rw [step] at h
    by_cases h1 : opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a - 1, c, w) = 0
    · have h2 : opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a, c - 1, w) ≠ 0 := by
        intro h2
        apply h
        rw [h1, h2]
        ring
      have := ih a (c - 1) w h2
      omega
    · have := ih (a - 1) c w h1
      omega

theorem supp_zero (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (x y z : ℤ) (n : ℕ) (a c w : ℤ)
    (h : ¬(w = z ∧ x ≤ a ∧ y ≤ c ∧ a - x + (c - y) = (n : ℤ))) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (gtBasis (x, y, z)) (a, c, w) = 0 := by
  by_contra h'
  exact h (supp q X0 Y0 Z0 F1 F2 x y z n a c w h')

theorem D00 (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) :
    gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z 0 0 = 1 := by
  rw [D_eq]
  have h0 : W q X0 Y0 (x - y - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) ≠ 0 := W_ne q X0 Y0 hW _
  rw [show Pr q X0 Y0 (x - y - ((0 : ℕ) : ℤ)) (0 + 0 + 1) =
      1 * W q X0 Y0 (x - y - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) from rfl,
    show x - y + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = x - y - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) by ring]
  have h1 : W q X0 Y0 (x - y) ≠ 0 := W_ne q X0 Y0 hW _
  simp [h0, h1, qFact, prodNat]

theorem E2pow_val (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) :
    ∀ b j k : ℕ, j + k = b →
      opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) (x + (j : ℤ), y + (k : ℤ), z) =
        qFact q b * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k := by
  intro b
  induction b with
  | zero =>
    intro j k hjk
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩
    rw [D00 q X0 Y0 Z0 F1 F2 hW x y z]
    show gtBasis (x, y, z) (x + ((0 : ℕ) : ℤ), y + ((0 : ℕ) : ℤ), z) = qFact q 0 * 1
    simp [gtBasis, qFact]
  | succ b ih =>
    intro j k hjk
    by_cases hj : j = 0
    · subst hj
      obtain rfl : k = b + 1 := by omega
      rw [step, show y + ((b + 1 : ℕ) : ℤ) - 1 = y + (b : ℤ) by push_cast; ring,
        ih 0 b (by omega),
        supp_zero q X0 Y0 Z0 F1 F2 x y z b (x + ((0 : ℕ) : ℤ) - 1) (y + ((b + 1 : ℕ) : ℤ)) z
          (by omega),
        A2_eq, qFact_succ']
      linear_combination qFact q b * rec_k q X0 Y0 Z0 F1 F2 hI hW x y z b
    by_cases hk : k = 0
    · subst hk
      obtain rfl : j = b + 1 := by omega
      rw [step, show x + ((b + 1 : ℕ) : ℤ) - 1 = x + (b : ℤ) by push_cast; ring,
        ih b 0 (by omega),
        supp_zero q X0 Y0 Z0 F1 F2 x y z b (x + ((b + 1 : ℕ) : ℤ)) (y + ((0 : ℕ) : ℤ) - 1) z
          (by omega),
        A1_eq, qFact_succ']
      linear_combination qFact q b * rec_j q X0 Y0 Z0 F1 F2 hI hW x y z b
    obtain ⟨j1, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k1, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [step, show x + ((j1 + 1 : ℕ) : ℤ) - 1 = x + (j1 : ℤ) by push_cast; ring,
      show y + ((k1 + 1 : ℕ) : ℤ) - 1 = y + (k1 : ℤ) by push_cast; ring,
      ih j1 (k1 + 1) (by omega), ih (j1 + 1) k1 (by omega), A1_eq, A2_eq, qFact_succ',
      show (b : ℤ) + 1 = (j1 : ℤ) + 1 + ((k1 : ℤ) + 1) by omega]
    linear_combination qFact q b * rec_gen q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z j1 k1

theorem E2Div_val (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (b j k : ℕ) (h : j + k = b) :
    E2Div q X0 Y0 Z0 F1 F2 b (gtBasis (x, y, z)) (x + (j : ℤ), y + (k : ℤ), z) =
      gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k := by
  show (qFact q b)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z))
    (x + (j : ℤ), y + (k : ℤ), z) = _
  rw [E2pow_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z b j k h,
    inv_mul_cancel_left₀ (qFact_ne q hI b)]

end Part3

section Part4

variable {K : Type*} [Field K]

theorem E1pow_apply (n : ℕ) (v : GTVec K) (a c w : ℤ) :
    opPow E1Op n v (a, c, w) = v (a, c, w - (n : ℤ)) := by
  induction n generalizing w with
  | zero =>
    show v (a, c, w) = v (a, c, w - ((0 : ℕ) : ℤ))
    simp
  | succ n ih =>
    show opPow E1Op n v (a, c, w - 1) = v (a, c, w - ((n + 1 : ℕ) : ℤ))
    rw [ih, show w - 1 - (n : ℤ) = w - ((n + 1 : ℕ) : ℤ) by push_cast; ring]

theorem E1Div_basis (q : K) (x y z : ℤ) (c : ℕ) :
    E1Div q c (gtBasis (x, y, z)) = (qFact q c)⁻¹ • (gtBasis (x, y, z + (c : ℤ)) : GTVec K) := by
  funext p
  obtain ⟨a', c', w'⟩ := p
  rw [Pi.smul_apply, smul_eq_mul]
  show (qFact q c)⁻¹ * opPow E1Op c (gtBasis (x, y, z)) (a', c', w') = _
  rw [E1pow_apply]
  simp only [gtBasis]
  have hiff : ((a', c', w' - (c : ℤ)) = (x, y, z)) ↔ ((a', c', w') = (x, y, z + (c : ℤ))) := by
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩
  by_cases h : (a', c', w') = (x, y, z + (c : ℤ))
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

theorem opPow_add (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (n : ℕ) (u w : GTVec K) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (u + w) =
      opPow (E2Op q X0 Y0 Z0 F1 F2) n u + opPow (E2Op q X0 Y0 Z0 F1 F2) n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n (u + w)) =
      E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n u) +
        E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n w)
    rw [ih]
    funext p
    simp only [E2Op, Pi.add_apply]
    ring

theorem opPow_smul (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (n : ℕ) (s : K) (u : GTVec K) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (s • u) = s • opPow (E2Op q X0 Y0 Z0 F1 F2) n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n (s • u)) =
      s • E2Op q X0 Y0 Z0 F1 F2 (opPow (E2Op q X0 Y0 Z0 F1 F2) n u)
    rw [ih]
    funext p
    simp only [E2Op, Pi.smul_apply, smul_eq_mul]
    ring

noncomputable def E2powL (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (n : ℕ) : GTVec K →ₗ[K] GTVec K where
  toFun := opPow (E2Op q X0 Y0 Z0 F1 F2) n
  map_add' := opPow_add q X0 Y0 Z0 F1 F2 n
  map_smul' := opPow_smul q X0 Y0 Z0 F1 F2 n

theorem E2pow_sum_apply (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (n : ℕ) (s : Finset ℕ)
    (f : ℕ → GTVec K) (p : GTPat) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) n (∑ i ∈ s, f i) p =
      ∑ i ∈ s, opPow (E2Op q X0 Y0 Z0 F1 F2) n (f i) p := by
  have h : opPow (E2Op q X0 Y0 Z0 F1 F2) n (∑ i ∈ s, f i) =
      ∑ i ∈ s, opPow (E2Op q X0 Y0 Z0 F1 F2) n (f i) :=
    map_sum (E2powL q X0 Y0 Z0 F1 F2 n) f s
  rw [h, Finset.sum_apply]

theorem sumNat_eq (f : ℕ → K) (n : ℕ) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem B1_val (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (a b c j k : ℕ) (h : j + k = b) :
    lusztigB1 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
        (x + (j : ℤ), y + (k : ℤ), z + ((a + c : ℕ) : ℤ)) =
      (qFact q a * qFact q c)⁻¹ * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y (z + (c : ℤ)) j k := by
  show (qFact q a)⁻¹ * opPow E1Op a (E2Div q X0 Y0 Z0 F1 F2 b (E1Div q c (gtBasis (x, y, z))))
    (x + (j : ℤ), y + (k : ℤ), z + ((a + c : ℕ) : ℤ)) = _
  rw [E1pow_apply, E1Div_basis q x y z c,
    show z + ((a + c : ℕ) : ℤ) - (a : ℤ) = z + (c : ℤ) by push_cast; ring]
  show (qFact q a)⁻¹ * ((qFact q b)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) b
    ((qFact q c)⁻¹ • (gtBasis (x, y, z + (c : ℤ)) : GTVec K))
      (x + (j : ℤ), y + (k : ℤ), z + (c : ℤ))) = _
  rw [opPow_smul, Pi.smul_apply, smul_eq_mul,
    E2pow_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y (z + (c : ℤ)) b j k h]
  have e : (qFact q b)⁻¹ * qFact q b = 1 := inv_mul_cancel₀ (qFact_ne q hI b)
  linear_combination ((qFact q a)⁻¹ * (qFact q c)⁻¹ *
    gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y (z + (c : ℤ)) j k) * e

theorem H_expand (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (b c : ℕ) :
    E1Div q b (E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z))) =
      ∑ j1 ∈ Finset.range (c + 1),
        ((qFact q b)⁻¹ * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1)) •
          (gtBasis (x + (j1 : ℤ), y + ((c - j1 : ℕ) : ℤ), z + (b : ℤ)) : GTVec K) := by
  funext p
  obtain ⟨a', c', w'⟩ := p
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  show (qFact q b)⁻¹ * opPow E1Op b (E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z))) (a', c', w') = _
  rw [E1pow_apply]
  by_cases hp : ∃ j0 : ℕ, j0 ≤ c ∧ a' = x + (j0 : ℤ) ∧ c' = y + ((c - j0 : ℕ) : ℤ) ∧
      w' = z + (b : ℤ)
  · obtain ⟨j0, hj0, rfl, rfl, rfl⟩ := hp
    rw [add_sub_cancel_right z (b : ℤ),
      E2Div_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z c j0 (c - j0) (by omega)]
    rw [Finset.sum_eq_single j0]
    · simp [gtBasis]
    · intro j1 _ hne
      simp only [gtBasis]
      rw [if_neg, mul_zero]
      intro h
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      omega
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · have hns : ¬(w' - (b : ℤ) = z ∧ x ≤ a' ∧ y ≤ c' ∧ a' - x + (c' - y) = (c : ℤ)) := by
      rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, (j0 : ℤ) = a' - x :=
        ⟨(a' - x).toNat, Int.toNat_of_nonneg (by omega)⟩
      exact hp ⟨j0, by omega, by omega, by omega, by omega⟩
    have h0 : E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z)) (a', c', w' - (b : ℤ)) = 0 := by
      show (qFact q c)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) c (gtBasis (x, y, z))
        (a', c', w' - (b : ℤ)) = 0
      rw [supp_zero q X0 Y0 Z0 F1 F2 x y z c a' c' (w' - (b : ℤ)) hns, mul_zero]
    rw [h0, mul_zero, eq_comm]
    apply Finset.sum_eq_zero
    intro j1 hj1
    rw [Finset.mem_range] at hj1
    simp only [gtBasis]
    rw [if_neg, mul_zero]
    intro h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    exact hp ⟨j1, by omega, h.1, h.2.1, h.2.2⟩

theorem B2_val (q X0 Y0 Z0 : K) (F1 F2 : ℤ → K) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (hX0 : X0 ≠ 0) (hY0 : Y0 ≠ 0) (hI : ∀ n : ℕ, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hW : ∀ t : ℤ, qBr q (q ^ t * (X0 / Y0)) ≠ 0) (x y z : ℤ) (a b c J K' : ℕ)
    (h : J + K' = a + c) :
    lusztigB2 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z)) (x + (J : ℤ), y + (K' : ℤ), z + (b : ℤ)) =
      (qFact q b)⁻¹ *
        sumNat (fun j1 =>
          if j1 ≤ J ∧ c - j1 ≤ K' then
            gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
              gtE2DivCoeff q X0 Y0 Z0 F1 F2 (x + (j1 : ℤ)) (y + ((c - j1 : ℕ) : ℤ)) (z + (b : ℤ))
                (J - j1) (K' - (c - j1))
          else 0) (c + 1) := by
  show (qFact q a)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) a
    (E1Div q b (E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z))))
      (x + (J : ℤ), y + (K' : ℤ), z + (b : ℤ)) = _
  rw [H_expand q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z b c, E2pow_sum_apply, sumNat_eq,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j1 hj1
  rw [Finset.mem_range] at hj1
  rw [opPow_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with hc
  · obtain ⟨hc1, hc2⟩ := hc
    rw [show x + (J : ℤ) = x + (j1 : ℤ) + ((J - j1 : ℕ) : ℤ) by omega,
      show y + (K' : ℤ) = y + ((c - j1 : ℕ) : ℤ) + ((K' - (c - j1) : ℕ) : ℤ) by omega,
      E2pow_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW (x + (j1 : ℤ)) (y + ((c - j1 : ℕ) : ℤ))
        (z + (b : ℤ)) a (J - j1) (K' - (c - j1)) (by omega)]
    have e : (qFact q a)⁻¹ * qFact q a = 1 := inv_mul_cancel₀ (qFact_ne q hI a)
    linear_combination ((qFact q b)⁻¹ * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
      gtE2DivCoeff q X0 Y0 Z0 F1 F2 (x + (j1 : ℤ)) (y + ((c - j1 : ℕ) : ℤ)) (z + (b : ℤ))
        (J - j1) (K' - (c - j1))) * e
  · rw [supp_zero q X0 Y0 Z0 F1 F2 (x + (j1 : ℤ)) (y + ((c - j1 : ℕ) : ℤ)) (z + (b : ℤ)) a
      (x + (J : ℤ)) (y + (K' : ℤ)) (z + (b : ℤ)) (by omega)]
    ring

end Part4

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_86545.main := by
  intro K _ q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hZ0 hI hW
  refine ⟨⟨fun w => Sol.qBr_inv q w, fun n => Sol.qInt_inv q n, fun n => Sol.qFact_inv q n,
    fun n k => Sol.qBinom_inv q n k, fun w j k hw => Sol.qid q w j k hq hd hw⟩,
    fun v p => ⟨Sol.serre1 q X0 Y0 Z0 F1 F2 hq hd v p,
      Sol.serre2 q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hZ0 hW v p⟩, ?_, ?_,
    fun v p => Sol.braid q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hZ0 hW v p⟩
  · exact fun x y z b j k h => Sol.E2Div_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z b j k h
  · exact ⟨fun x y z a b c j k h => Sol.B1_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z a b c j k h,
      fun x y z a b c J K' h => Sol.B2_val q X0 Y0 Z0 F1 F2 hq hd hX0 hY0 hI hW x y z a b c J K' h⟩
