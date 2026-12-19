import OMAStatements.S_mo_217540
import Mathlib

namespace Sol

open OMA.S_mo_217540

/-- One localization step: if `A` is a localization of `R` at `q` and `p ≤ q`, then any
localization of `A` at the step denominators of `p` is a localization of `R` at `p`. -/
theorem key {R : Type} [CommRing R] (A : CommAlgCat.{0} R) (T : Type) [CommRing T]
    [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    (p q : PrimeSpectrum R) (hpq : p ≤ q) (hA : IsLocalization.AtPrime A q.asIdeal)
    (hT : IsLocalization (stepDenominators A p) T) :
    IsLocalization.AtPrime T p.asIdeal := by
  have hle : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal p q).mpr hpq
  have hd : Disjoint (q.asIdeal.primeCompl : Set R) (p.asIdeal : Set R) := by
    rw [Set.disjoint_left]
    intro x hx hxp
    exact hx (hle hxp)
  haveI hP : (p.asIdeal.map (algebraMap R A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A p.asIdeal p.isPrime hd
  have hcomap : (p.asIdeal.map (algebraMap R A)).comap (algebraMap R A) = p.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hd
  have hS : stepDenominators A p = (p.asIdeal.map (algebraMap R A)).primeCompl := by
    unfold stepDenominators
    apply le_antisymm
    · rw [Submonoid.closure_le]
      intro x hx
      exact hx
    · intro x hx
      exact Submonoid.subset_closure hx
  haveI hT' : IsLocalization.AtPrime T (p.asIdeal.map (algebraMap R A)) := by
    unfold IsLocalization.AtPrime
    rw [← hS]
    exact hT
  have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    q.asIdeal.primeCompl T (p.asIdeal.map (algebraMap R A))
  have h2 : IsLocalization ((p.asIdeal.map (algebraMap R A)).comap
      (algebraMap R A)).primeCompl T := h1
  have hM : ((p.asIdeal.map (algebraMap R A)).comap (algebraMap R A)).primeCompl =
      p.asIdeal.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  rw [hM] at h2
  exact h2

/-- Along a chain, the iterated localization is a localization at the smallest prime. -/
theorem isLoc_iter {R : Type} [CommRing R] :
    ∀ (qs : List (PrimeSpectrum R)) (p : PrimeSpectrum R),
      (p :: qs).Pairwise (· ≤ ·) →
        IsLocalization.AtPrime (iteratedLocalization p qs) p.asIdeal
  | [], p, _ => by
    exact (Localization.isLocalization : IsLocalization p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal))
  | q :: qs, p, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have hpq : p ≤ q := h1 q List.mem_cons_self
    have IH := isLoc_iter qs q h2
    letI algRT : Algebra R (Localization (stepDenominators (iteratedLocalization q qs) p)) :=
      ((algebraMap (iteratedLocalization q qs)
        (Localization (stepDenominators (iteratedLocalization q qs) p))).comp
        (algebraMap R (iteratedLocalization q qs))).toAlgebra
    have := @key R _ (iteratedLocalization q qs)
      (Localization (stepDenominators (iteratedLocalization q qs) p)) _ algRT inferInstance
      (IsScalarTower.of_algebraMap_eq (fun _ => rfl)) p q hpq IH
      Localization.isLocalization
    exact this

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs h
  haveI := Sol.isLoc_iter qs p h
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩
