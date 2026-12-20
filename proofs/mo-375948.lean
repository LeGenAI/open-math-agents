import OMAStatements.S_mo_375948
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Derivative

open OMA.S_mo_375948

namespace Sol

/-- The monic polynomial `X^m + ∑_{i<m} c_i X^i`. -/
noncomputable def monicPoly {A : Type*} [CommRing A] (m : ℕ) (c : Fin m → A) : Polynomial A :=
  Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem monicPoly_monic {A : Type*} [CommRing A] (m : ℕ) (c : Fin m → A) :
    (monicPoly m c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c)

theorem monicPoly_natDegree_le {A : Type*} [CommRing A] (m : ℕ) (c : Fin m → A) :
    (monicPoly m c).natDegree ≤ m :=
  Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le m)
    (Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt c)))

theorem monicPoly_coeff_self {A : Type*} [CommRing A] (m : ℕ) (c : Fin m → A) :
    (monicPoly m c).coeff m = 1 := by
  unfold monicPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
    Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.degree_sum_fin_lt c), add_zero]

theorem monicPoly_coeff_lt {A : Type*} [CommRing A] (m : ℕ) (c : Fin m → A) (i : Fin m) :
    (monicPoly m c).coeff i = c i := by
  unfold monicPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt i.2), zero_add,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    exact hj (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem monicPoly_natDegree {A : Type*} [CommRing A] [Nontrivial A] (m : ℕ) (c : Fin m → A) :
    (monicPoly m c).natDegree = m := by
  apply le_antisymm (monicPoly_natDegree_le m c)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [monicPoly_coeff_self]
  exact one_ne_zero

theorem monicPoly_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (m : ℕ)
    (c : Fin m → A) : (monicPoly m c).map f = monicPoly m (fun i => f (c i)) := by
  simp only [monicPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]

theorem eq_monicPoly_of_le {A : Type*} [CommRing A] (p : Polynomial A) (m : ℕ)
    (h1 : p.natDegree ≤ m) (h2 : p.coeff m = 1) :
    p = monicPoly m (fun i => p.coeff i) := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' p (show p.natDegree < m + 1 by omega)
  rw [Finset.sum_range_succ_comm, h2, Polynomial.C_1, one_mul] at h
  simp_rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

theorem eq_monicPoly_of_monic {A : Type*} [CommRing A] (p : Polynomial A) (hp : p.Monic) :
    p = monicPoly p.natDegree (fun i => p.coeff i) :=
  eq_monicPoly_of_le p p.natDegree le_rfl hp.coeff_natDegree

theorem monicPoly_eq_of_monic {A : Type*} [CommRing A] (p : Polynomial A) (hp : p.Monic)
    (m : ℕ) (hm : p.natDegree = m) : monicPoly m (fun i => p.coeff i) = p := by
  subst hm
  exact (eq_monicPoly_of_monic p hp).symm

theorem univ_eq (R : Type) [CommRing R] (n : ℕ) :
    univSpecPoly R n = monicPoly n (fun i => MvPolynomial.X i) := rfl

theorem left_eq (R : Type) [CommRing R] (a b : ℕ) :
    leftFactorPoly R a b = monicPoly a (fun i => MvPolynomial.X (Sum.inl i)) := rfl

theorem right_eq (R : Type) [CommRing R] (a b : ℕ) :
    rightFactorPoly R a b = monicPoly b (fun j => MvPolynomial.X (Sum.inr j)) := rfl

theorem univ_monic (R : Type) [CommRing R] (n : ℕ) : (univSpecPoly R n).Monic := by
  rw [univ_eq]
  exact monicPoly_monic n _

theorem left_monic (R : Type) [CommRing R] (a b : ℕ) : (leftFactorPoly R a b).Monic := by
  rw [left_eq]
  exact monicPoly_monic a _

theorem right_monic (R : Type) [CommRing R] (a b : ℕ) : (rightFactorPoly R a b).Monic := by
  rw [right_eq]
  exact monicPoly_monic b _

theorem univ_coeff (R : Type) [CommRing R] (n : ℕ) (i : Fin n) :
    (univSpecPoly R n).coeff i = MvPolynomial.X i := by
  rw [univ_eq, monicPoly_coeff_lt]

theorem left_coeff (R : Type) [CommRing R] (a b : ℕ) (i : Fin a) :
    (leftFactorPoly R a b).coeff i = MvPolynomial.X (Sum.inl i) := by
  rw [left_eq, monicPoly_coeff_lt]

theorem right_coeff (R : Type) [CommRing R] (a b : ℕ) (j : Fin b) :
    (rightFactorPoly R a b).coeff j = MvPolynomial.X (Sum.inr j) := by
  rw [right_eq, monicPoly_coeff_lt]

theorem left_natDegree_le (R : Type) [CommRing R] (a b : ℕ) :
    (leftFactorPoly R a b).natDegree ≤ a := by
  rw [left_eq]
  exact monicPoly_natDegree_le a _

theorem right_natDegree_le (R : Type) [CommRing R] (a b : ℕ) :
    (rightFactorPoly R a b).natDegree ≤ b := by
  rw [right_eq]
  exact monicPoly_natDegree_le b _

theorem left_coeff_self (R : Type) [CommRing R] (a b : ℕ) :
    (leftFactorPoly R a b).coeff a = 1 := by
  rw [left_eq]
  exact monicPoly_coeff_self a _

theorem right_coeff_self (R : Type) [CommRing R] (a b : ℕ) :
    (rightFactorPoly R a b).coeff b = 1 := by
  rw [right_eq]
  exact monicPoly_coeff_self b _

theorem prod_natDegree_le (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (leftFactorPoly R a b * rightFactorPoly R a b).natDegree ≤ n := by
  subst h
  exact Polynomial.natDegree_mul_le_of_le (left_natDegree_le R a b) (right_natDegree_le R a b)

theorem prod_coeff (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (leftFactorPoly R a b * rightFactorPoly R a b).coeff n = 1 := by
  subst h
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (left_natDegree_le R a b)
    (right_natDegree_le R a b), left_coeff_self, right_coeff_self, one_mul]

theorem factor_X (R : Type) [CommRing R] (a b : ℕ) (i : Fin (a + b)) :
    factorRingHom R a b (MvPolynomial.X i) =
      (leftFactorPoly R a b * rightFactorPoly R a b).coeff i :=
  MvPolynomial.aeval_X
    (fun k : Fin (a + b) => (leftFactorPoly R a b * rightFactorPoly R a b).coeff k.1) i

theorem factor_C (R : Type) [CommRing R] (a b : ℕ) (r : R) :
    factorRingHom R a b (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C
    (fun k : Fin (a + b) => (leftFactorPoly R a b * rightFactorPoly R a b).coeff k.1) r

theorem univ_map_eq {R : Type} [CommRing R] {B : Type*} [CommRing B] (n : ℕ)
    (F : MvPolynomial (Fin n) R →+* B) (P : Polynomial B) (h1 : P.natDegree ≤ n)
    (h2 : P.coeff n = 1) (hF : ∀ i : Fin n, F (MvPolynomial.X i) = P.coeff i) :
    (univSpecPoly R n).map F = P := by
  rw [univ_eq, monicPoly_map]
  refine Eq.trans ?_ (eq_monicPoly_of_le P n h1 h2).symm
  congr 1
  funext i
  exact hF i

theorem hom_eq_of_map {R : Type} [CommRing R] {B : Type*} [CommRing B] {n : ℕ}
    (G1 G2 : MvPolynomial (Fin n) R →+* B)
    (hC : ∀ r : R, G1 (MvPolynomial.C r) = G2 (MvPolynomial.C r))
    (h : (univSpecPoly R n).map G1 = (univSpecPoly R n).map G2) : G1 = G2 := by
  apply MvPolynomial.ringHom_ext hC
  intro i
  have h' := congrArg (fun P => P.coeff (i : ℕ)) h
  simp only [Polynomial.coeff_map, univ_coeff] at h'
  exact h'

theorem key_eq (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (univSpecPoly R n).map (factorRingHomEq R h) =
      leftFactorPoly R a b * rightFactorPoly R a b := by
  refine univ_map_eq n _ _ (prod_natDegree_le R h) (prod_coeff R h) ?_
  intro i
  show factorRingHom R a b (MvPolynomial.rename (Fin.cast h.symm) (MvPolynomial.X i)) = _
  rw [MvPolynomial.rename_X]
  exact factor_X R a b _

theorem key_base (R : Type) [CommRing R] (a b : ℕ) :
    (univSpecPoly R (a + b)).map (factorRingHom R a b) =
      leftFactorPoly R a b * rightFactorPoly R a b :=
  univ_map_eq (a + b) _ _ (prod_natDegree_le R rfl) (prod_coeff R rfl) (factor_X R a b)

theorem factorEq_C (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) (r : R) :
    factorRingHomEq R h (MvPolynomial.C r) = MvPolynomial.C r := by
  show factorRingHom R a b (MvPolynomial.rename (Fin.cast h.symm) (MvPolynomial.C r)) = _
  rw [MvPolynomial.rename_C]
  exact factor_C R a b r

theorem integral_of_map {R : Type} [CommRing R] {a b n : ℕ}
    (F : MvPolynomial (Fin n) R →+* MvPolynomial (Fin a ⊕ Fin b) R)
    (hC : ∀ r : R, F (MvPolynomial.C r) = MvPolynomial.C r)
    (hmap : (univSpecPoly R n).map F = leftFactorPoly R a b * rightFactorPoly R a b) :
    F.IsIntegral := by
  letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin a ⊕ Fin b) R) := F.toAlgebra
  have hmap' : (univSpecPoly R n).map
      (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin a ⊕ Fin b) R)) =
        leftFactorPoly R a b * rightFactorPoly R a b := hmap
  have hX : ∀ j : Fin a ⊕ Fin b, IsIntegral (MvPolynomial (Fin n) R)
      (MvPolynomial.X j : MvPolynomial (Fin a ⊕ Fin b) R) := by
    intro j
    cases j with
    | inl i =>
      have hi := Polynomial.isIntegral_coeff_of_dvd (univSpecPoly R n) (leftFactorPoly R a b)
        (univ_monic R n) (left_monic R a b) (Dvd.intro _ hmap'.symm) i.1
      rwa [left_coeff] at hi
    | inr j =>
      have hj := Polynomial.isIntegral_coeff_of_dvd (univSpecPoly R n) (rightFactorPoly R a b)
        (univ_monic R n) (right_monic R a b) (Dvd.intro_left _ hmap'.symm) j.1
      rwa [right_coeff] at hj
  show ∀ x : MvPolynomial (Fin a ⊕ Fin b) R, IsIntegral (MvPolynomial (Fin n) R) x
  intro x
  induction x using MvPolynomial.induction_on with
  | C r =>
    rw [← hC r]
    exact isIntegral_algebraMap
  | add p q hp hq => exact hp.add hq
  | mul_X p j hp => exact hp.mul (hX j)

theorem base_isIntegral (R : Type) [CommRing R] (a b : ℕ) :
    (factorRingHom R a b).IsIntegral :=
  integral_of_map _ (factor_C R a b) (key_base R a b)

theorem eq_isIntegral (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    (factorRingHomEq R h).IsIntegral :=
  integral_of_map _ (factorEq_C R h) (key_eq R h)

theorem reducible_closed (R : Type) [CommRing R] (n : ℕ) : IsClosed (reducibleLocus R n) := by
  haveI : Finite { a : ℕ // 1 ≤ a ∧ a < n } :=
    Finite.of_injective (fun x : { a : ℕ // 1 ≤ a ∧ a < n } => (⟨x.1, x.2.2⟩ : Fin n))
      (fun x y hxy => Subtype.ext (congrArg Fin.val hxy))
  unfold reducibleLocus
  refine isClosed_iUnion_of_finite (fun a => ?_)
  rw [← Set.image_univ]
  exact PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (eq_isIntegral R _) _ isClosed_univ

theorem map_left_eval {R K : Type} [CommRing R] [CommRing K] (φ₀ : R →+* K) {a b : ℕ}
    (u : Fin a → K) (v : Fin b → K) :
    (leftFactorPoly R a b).map (MvPolynomial.eval₂Hom φ₀ (Sum.elim u v)) = monicPoly a u := by
  rw [left_eq, monicPoly_map]
  simp only [MvPolynomial.eval₂Hom_X', Sum.elim_inl]

theorem map_right_eval {R K : Type} [CommRing R] [CommRing K] (φ₀ : R →+* K) {a b : ℕ}
    (u : Fin a → K) (v : Fin b → K) :
    (rightFactorPoly R a b).map (MvPolynomial.eval₂Hom φ₀ (Sum.elim u v)) = monicPoly b v := by
  rw [right_eq, monicPoly_map]
  simp only [MvPolynomial.eval₂Hom_X', Sum.elim_inr]

theorem exists_psi {R K : Type} [CommRing R] [CommRing K] {n : ℕ}
    (φ : MvPolynomial (Fin n) R →+* K) (a b : ℕ) (f g : Polynomial K) (hf : f.Monic)
    (hg : g.Monic) (hfa : f.natDegree = a) (hgb : g.natDegree = b) :
    ∃ ψ : MvPolynomial (Fin a ⊕ Fin b) R →+* K,
      (∀ r : R, ψ (MvPolynomial.C r) = φ (MvPolynomial.C r)) ∧
      (leftFactorPoly R a b).map ψ = f ∧ (rightFactorPoly R a b).map ψ = g := by
  refine ⟨MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
    (Sum.elim (fun i : Fin a => f.coeff i) (fun j : Fin b => g.coeff j)), ?_, ?_, ?_⟩
  · intro r
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  · rw [map_left_eval]
    exact monicPoly_eq_of_monic f hf a hfa
  · rw [map_right_eval]
    exact monicPoly_eq_of_monic g hg b hgb

theorem part2a (R K : Type) [CommRing R] [Field K] (n : ℕ)
    (φ : MvPolynomial (Fin n) R →+* K) (f g : Polynomial K)
    (hf : f.Monic) (hg : g.Monic) (hf1 : 1 ≤ f.natDegree) (hg1 : 1 ≤ g.natDegree)
    (h : (univSpecPoly R n).map φ = f * g) :
    PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ reducibleLocus R n := by
  have hdeg : f.natDegree + g.natDegree = n := by
    rw [← hf.natDegree_mul hg, ← h, univ_eq, monicPoly_map]
    exact monicPoly_natDegree n _
  have han : f.natDegree < n := by omega
  have hab : f.natDegree + (n - f.natDegree) = n := by omega
  obtain ⟨ψ, hψC, hL, hR⟩ :=
    exists_psi φ f.natDegree (n - f.natDegree) f g hf hg rfl (by omega)
  have hcomp : ψ.comp (factorRingHomEq R hab) = φ := by
    apply hom_eq_of_map
    · intro r
      rw [RingHom.comp_apply, factorEq_C, hψC]
    · rw [← Polynomial.map_map, key_eq R hab, Polynomial.map_mul, hL, hR, h]
  unfold reducibleLocus
  rw [Set.mem_iUnion]
  refine ⟨⟨f.natDegree, hf1, han⟩, ?_⟩
  show PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈
    Set.range (PrimeSpectrum.comap (factorRingHomEq R hab))
  exact ⟨PrimeSpectrum.comap ψ ⟨⊥, Ideal.isPrime_bot⟩,
    by rw [← PrimeSpectrum.comap_comp_apply, hcomp]⟩

theorem cover_isIntegral (R : Type) [CommRing R] (n : ℕ) : (specCoverHom R n).IsIntegral := by
  have h := (univ_monic R n).quotient_isIntegral
    (I := Ideal.span ({univSpecPoly R n} : Set (Polynomial (MvPolynomial (Fin n) R))))
    (Ideal.subset_span (Set.mem_singleton _))
  have e : specCoverHom R n = ((Ideal.Quotient.mkₐ (MvPolynomial (Fin n) R)
      (Ideal.span ({univSpecPoly R n} : Set (Polynomial (MvPolynomial (Fin n) R))))).comp
      (Algebra.ofId (MvPolynomial (Fin n) R) (Polynomial (MvPolynomial (Fin n) R)))).toRingHom :=
    RingHom.ext fun x => rfl
  rw [e]
  exact h

theorem cyc_smooth (k : Type) [Field k] (m : ℕ) (hn : ((m + 1 : ℕ) : k) ≠ 0)
    (s₀ : Polynomial k)
    (hs₀ : ∀ z₀ : k, s₀.eval z₀ = 0 → (Polynomial.derivative s₀).eval z₀ ≠ 0)
    (s : Fin (m + 1) → Polynomial k) (hs : ∀ i, s i = if i.1 = 0 then s₀ else 0) (z₀ x₀ : k) :
    isSmoothAt s z₀ x₀ := by
  have hP : evalSpecPoly (fun i => (s i).eval z₀) =
      Polynomial.X ^ (m + 1) + Polynomial.C (s₀.eval z₀) := by
    simp [evalSpecPoly, hs, Fin.sum_univ_succ]
  have hD : (∑ i : Fin (m + 1), (Polynomial.derivative (s i)).eval z₀ * x₀ ^ i.1) =
      (Polynomial.derivative s₀).eval z₀ := by
    simp [hs, Fin.sum_univ_succ]
  unfold isSmoothAt
  rw [hP, hD]
  intro hev
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
  by_cases hx : x₀ = 0
  · right
    have h0 : (0 : k) ^ (m + 1) = 0 := zero_pow (Nat.succ_ne_zero m)
    exact hs₀ z₀ (by rw [hx, h0, zero_add] at hev; exact hev)
  · left
    rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero hn (pow_ne_zero _ hx)

theorem evalSpec_natDegree {k : Type} [CommRing k] [Nontrivial k] {n : ℕ} (s : Fin n → k) :
    (evalSpecPoly s).natDegree = n :=
  monicPoly_natDegree n s

theorem not_irr {k : Type} [Field k] [IsAlgClosed k] (p : Polynomial k) (hp : 2 ≤ p.natDegree) :
    ¬ Irreducible p := by
  intro h
  have h1 : p.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
    (IsAlgClosed.degree_eq_one_of_irreducible k h)
  omega

theorem irr_XpowC (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n) :
    Irreducible ((Polynomial.X : Polynomial (Polynomial k)) ^ n -
      Polynomial.C (Polynomial.X : Polynomial k)) := by
  have hX0 : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
  have hprime : (Ideal.span {(Polynomial.X : Polynomial k)}).IsPrime :=
    (Ideal.span_singleton_prime hX0).mpr Polynomial.prime_X
  have hmonic : ((Polynomial.X : Polynomial (Polynomial k)) ^ n -
      Polynomial.C (Polynomial.X : Polynomial k)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hnat : ((Polynomial.X : Polynomial (Polynomial k)) ^ n -
      Polynomial.C (Polynomial.X : Polynomial k)).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  refine Polynomial.irreducible_of_eisenstein_criterion hprime ?_ ?_ ?_ ?_ hmonic.isPrimitive
  · rw [hmonic.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hprime.ne_top
  · intro m hm
    have hm' : m < n := by
      have := Polynomial.coe_lt_degree.mp hm
      rwa [hnat] at this
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      if_neg (Nat.ne_of_lt hm'), zero_sub, Ideal.neg_mem_iff]
    split_ifs
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.zero_mem _
  · exact Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hnat]; omega)
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      if_neg (show ¬ ((0 : ℕ) = n) by omega), if_pos rfl, zero_sub, Ideal.neg_mem_iff,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hX0
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hle
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_375948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a b
    exact ⟨Sol.base_isIntegral R a b,
      PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (Sol.base_isIntegral R a b)⟩
  · intro R _ n
    exact ⟨(Sol.reducible_closed R n).isOpen_compl, fun B _ ψ =>
      (Sol.reducible_closed R n).isOpen_compl.preimage (PrimeSpectrum.continuous_comap ψ)⟩
  · intro R K _ _ n φ f g hf hg hf1 hg1 h
    exact Sol.part2a R K n φ f g hf hg hf1 hg1 h
  · intro R _ n x hx
    unfold reducibleLocus at hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨⟨a, ha1, han⟩, y, hy⟩ := hx
    exact ⟨a, n - a, Nat.add_sub_of_le (Nat.le_of_lt han), y, ha1, by omega, hy,
      Sol.key_eq R _⟩
  · intro R _ n
    have hI := Sol.cover_isIntegral R n
    have hcl := PrimeSpectrum.isClosedMap_comap_of_isIntegral (R := MvPolynomial (Fin n) R)
      (S := SpecCurveRing R n) (specCoverHom R n) hI
    exact ⟨hI, hcl, fun I => (hcl _ (PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl,
      (hcl _ (PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl⟩
  · intro k _ n s z₀ x₀ h
    unfold isSmoothAt
    exact fun hev => Or.inl (h hev)
  · intro k _ n hnchar s₀ hs₀ z₀ x₀
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · exact (hnchar Nat.cast_zero).elim
      · exact ⟨m, rfl⟩
    exact Sol.cyc_smooth k m hnchar s₀ hs₀ (fun i : Fin (m + 1) => if i.1 = 0 then s₀ else 0)
      (fun i => rfl) z₀ x₀
  · intro k _ _ n hn
    refine ⟨fun s => Sol.not_irr _ ?_, Sol.irr_XpowC k n hn, fun z₀ => Sol.not_irr _ ?_⟩
    · rw [Sol.evalSpec_natDegree]
      exact hn
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact hn
