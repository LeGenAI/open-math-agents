import OMAStatements.S_mo_414492
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open MvPolynomial

namespace Sol
open OMA.S_mo_414492

/-- Rank factorisation of a square matrix through `Fin n`, `n` its rank. -/
theorem factor {F : Type} [Field F] {d : ℕ} (A : Matrix (Fin d) (Fin d) F) (n : ℕ)
    (hn : A.rank = n) :
    ∃ (B : Matrix (Fin d) (Fin n) F) (C : Matrix (Fin n) (Fin d) F), B * C = A := by
  subst hn
  let W := LinearMap.range A.mulVecLin
  let b := Module.finBasisOfFinrankEq F W (rfl : Module.finrank F W = A.rank)
  have hv : ∀ c : Fin d, (fun a => A a c) ∈ W := by
    intro c
    refine LinearMap.mem_range.mpr ⟨Pi.single c 1, ?_⟩
    funext a
    simp [Matrix.mulVec_single_one]
  refine ⟨Matrix.of fun a j => ((b j : W) : Fin d → F) a,
    Matrix.of fun j c => b.repr ⟨_, hv c⟩ j, ?_⟩
  ext a c
  have h0 := congrArg (fun w : W => (w : Fin d → F) a) (b.sum_repr ⟨_, hv c⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h0
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [← h0]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem pencil_map {I : Type} [Fintype I] {d : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (A : I → Sq d R) :
    MvPolynomial.map φ (pencil A) = pencil (fun i => (A i).map φ) := by
  unfold pencil
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_X, map_C]

theorem eval_discrepancy {I : Type} [Fintype I] {k : ℕ} {F : Type} [Field F]
    (f : MvPolynomial I F) (d : ℕ) (r : I → Fin (k+1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (discrepancy f d r) = pencil (products r z) - f := by
  unfold discrepancy
  rw [map_sub, pencil_map, MvPolynomial.map_map]
  have h1 : (eval z).comp (C : F →+* MvPolynomial (Params d r) F) = RingHom.id F := by
    ext a
    simp
  rw [h1, MvPolynomial.map_id]
  have key : ∀ i, (products r (X : Params d r → MvPolynomial (Params d r) F) i).map (eval z)
      = products r z i := by
    intro i
    ext a b
    simp [products, Matrix.map_mul, Matrix.mul_apply, Matrix.map_apply, map_sum, eval_X]
  simp only [key]

theorem coeff_mem {I : Type} [Fintype I] {k : ℕ} {F : Type} [Field F]
    (f : MvPolynomial I F) (d : ℕ) (r : I → Fin (k+1)) (m : I →₀ ℕ) :
    coeff m (discrepancy f d r) ∈ testIdeal f d r := by
  show coeff m (discrepancy f d r) ∈
    Ideal.span ((fun m => coeff m (discrepancy f d r)) '' (↑(discrepancy f d r).support))
  by_cases h : coeff m (discrepancy f d r) = 0
  · rw [h]
    exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨m, by simpa [mem_support_iff] using h, rfl⟩

theorem not_one_mem {I : Type} [Fintype I] {k : ℕ} {F : Type} [Field F]
    (f : MvPolynomial I F) (d : ℕ) (r : I → Fin (k+1)) (z : Params d r → F)
    (hz : pencil (products r z) = f) :
    (1 : MvPolynomial (Params d r) F) ∉ testIdeal f d r := by
  intro h1
  have hker : testIdeal f d r ≤ RingHom.ker (eval z) := by
    show Ideal.span ((fun m => coeff m (discrepancy f d r)) '' (↑(discrepancy f d r).support))
      ≤ RingHom.ker (eval z)
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨m, -, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← MvPolynomial.coeff_map, eval_discrepancy, hz,
      sub_self, coeff_zero]
  have h2 := hker h1
  rw [RingHom.mem_ker, map_one] at h2
  exact one_ne_zero h2

theorem exists_point {I : Type} [Fintype I] {k : ℕ} {F : Type} [Field F] [IsAlgClosed F]
    (f : MvPolynomial I F) (d : ℕ) (r : I → Fin (k+1))
    (h : (1 : MvPolynomial (Params d r) F) ∉ testIdeal f d r) :
    ∃ z : Params d r → F, pencil (products r z) = f := by
  have hne : testIdeal f d r ≠ ⊤ := fun h' => h (h' ▸ Submodule.mem_top)
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨x, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal F hM
  refine ⟨x, ?_⟩
  have h0 : MvPolynomial.map (eval x) (discrepancy f d r) = 0 := by
    ext m
    rw [coeff_map, coeff_zero]
    have h3 := hJM (coeff_mem f d r m)
    rw [mem_vanishingIdeal_singleton_iff] at h3
    first
      | exact h3
      | simpa using h3
  rw [eval_discrepancy] at h0
  exact sub_eq_zero.mp h0

theorem rank_products {I : Type} [Fintype I] {k d : ℕ} {F : Type} [Field F]
    (r : I → Fin (k+1)) (z : Params d r → F) (i : I) : (products r z i).rank ≤ k := by
  unfold products
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans ?_)
  have := (r i).isLt
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_414492.main := by
  intro F I _ _ _ f d k
  constructor
  · rintro ⟨A, hA, hf⟩
    let r : I → Fin (k+1) := fun i => ⟨(A i).rank, Nat.lt_succ_of_le (hA i)⟩
    have hfac : ∀ i, ∃ (B : Matrix (Fin d) (Fin (r i).val) F)
        (C : Matrix (Fin (r i).val) (Fin d) F), B * C = A i :=
      fun i => Sol.factor (A i) _ rfl
    choose B C hBC using hfac
    let z : OMA.S_mo_414492.Params d r → F := fun p =>
      match p with
      | ⟨i, Sum.inl (a, j)⟩ => B i a j
      | ⟨i, Sum.inr (j, b)⟩ => C i j b
    have hz : OMA.S_mo_414492.products r z = A := by
      funext i
      rw [← hBC i]
      rfl
    refine ⟨r, Sol.not_one_mem f d r z ?_⟩
    rw [hz]
    exact hf
  · rintro ⟨r, hr⟩
    obtain ⟨z, hz⟩ := Sol.exists_point f d r hr
    exact ⟨OMA.S_mo_414492.products r z, Sol.rank_products r z, hz⟩
