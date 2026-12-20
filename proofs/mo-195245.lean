import OMAStatements.S_mo_195245
import Mathlib

namespace Sol

theorem part1 {S : Type} (O : OMA.S_mo_195245.OrientedManifoldMonoid S) (M N : S) :
    O.UnorientedEquiv (O.csum (O.rev M) (O.rev N)) (O.csum M N) ∧
    O.UnorientedEquiv (O.csum (O.rev M) N) (O.csum M (O.rev N)) := by
  unfold OMA.S_mo_195245.OrientedManifoldMonoid.UnorientedEquiv
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · rw [O.rev_csum]
  · rw [O.rev_csum, O.rev_rev]

theorem part2 {S : Type} (O : OMA.S_mo_195245.OrientedManifoldMonoid S) (sig : S → ℤ)
    (hadd : ∀ x y, sig (O.csum x y) = sig x + sig y) (hrev : ∀ x, sig (O.rev x) = -sig x) :
    (∀ M, sig M ≠ 0 → O.IsChiral M) ∧
    (∀ M N, sig M ≠ 0 → sig N ≠ 0 →
      ¬ O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N))) := by
  constructor
  · intro M hM
    unfold OMA.S_mo_195245.OrientedManifoldMonoid.IsChiral
    intro h
    have h1 := hrev M
    rw [h] at h1
    omega
  · intro M N hM hN h
    unfold OMA.S_mo_195245.OrientedManifoldMonoid.UnorientedEquiv at h
    rcases h with h | h
    · have h1 := congrArg sig h
      simp only [hadd, hrev] at h1
      omega
    · have h1 := congrArg sig h
      simp only [O.rev_csum, O.rev_rev, hadd, hrev] at h1
      omega

theorem part3 {S : Type} (O : OMA.S_mo_195245.OrientedManifoldMonoid S)
    (hc : ∀ a b c, O.csum a b = O.csum a c → b = c) :
    ∀ M N, O.IsChiral M → O.IsChiral N →
      ¬ O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N)) := by
  intro M N hM hN h
  unfold OMA.S_mo_195245.OrientedManifoldMonoid.IsChiral at hM hN
  unfold OMA.S_mo_195245.OrientedManifoldMonoid.UnorientedEquiv at h
  rcases h with h | h
  · exact hN (hc M _ _ h).symm
  · rw [O.rev_csum, O.rev_rev, O.csum_comm M N, O.csum_comm (O.rev M) N] at h
    exact hM (hc N _ _ h).symm

def cs (x y : Fin 4) : Fin 4 := if x = 0 then y else if y = 0 then x else 3

def rv (x : Fin 4) : Fin 4 := if x = 1 then 2 else if x = 2 then 1 else x

def O4 : OMA.S_mo_195245.OrientedManifoldMonoid (Fin 4) where
  csum := cs
  sphere := 0
  rev := rv
  csum_assoc := by decide
  csum_comm := by decide
  sphere_csum := by decide
  rev_rev := by decide
  rev_sphere := by decide
  rev_csum := by decide

theorem part4 : ∃ (S : Type) (O : OMA.S_mo_195245.OrientedManifoldMonoid S) (M N : S),
    O.IsChiral M ∧ O.IsChiral N ∧
      O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N)) := by
  refine ⟨Fin 4, O4, 1, 1, ?_, ?_, ?_⟩
  · show rv 1 ≠ 1
    decide
  · show rv 1 ≠ 1
    decide
  · show cs 1 1 = cs 1 (rv 1) ∨ cs 1 1 = rv (cs 1 (rv 1))
    decide

theorem lens_gen (p : ℕ) (q : ℤ) (hp : 3 ≤ p) (hg : Nat.gcd p q.natAbs = 1) :
    OMA.S_mo_195245.LensOrientedEquiv p q (-q) ↔ (q * q + 1) % (p : ℤ) = 0 := by
  unfold OMA.S_mo_195245.LensOrientedEquiv
  have e : q * -q - 1 = -(q * q + 1) := by ring
  constructor
  · rintro (h | h)
    · exfalso
      have h1 : (p : ℤ) ∣ q - -q := Int.dvd_of_emod_eq_zero h
      have e2 : q - -q = 2 * q := by ring
      rw [e2] at h1
      have h3 : p ∣ 2 * q.natAbs := by
        have h4 := Int.natCast_dvd.mp h1
        rw [Int.natAbs_mul] at h4
        exact h4
      have h5 : p ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hg h3
      have h6 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
      omega
    · have h1 : (p : ℤ) ∣ q * -q - 1 := Int.dvd_of_emod_eq_zero h
      rw [e, Int.dvd_neg] at h1
      exact Int.emod_eq_zero_of_dvd h1
  · intro h
    right
    have h1 : (p : ℤ) ∣ q * q + 1 := Int.dvd_of_emod_eq_zero h
    rw [e]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr h1)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_195245.main := by
  refine ⟨?_, ?_, ?_, Sol.part4, ?_⟩
  · intro S O M N
    exact Sol.part1 O M N
  · intro S O sig hadd hrev
    exact Sol.part2 O sig hadd hrev
  · intro S O hc
    exact Sol.part3 O hc
  · refine ⟨fun p q hp hg => Sol.lens_gen p q hp hg, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (unfold OMA.S_mo_195245.LensOrientedEquiv; decide)
