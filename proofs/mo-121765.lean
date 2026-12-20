import OMAStatements.S_mo_121765
import Mathlib

namespace Sol

open OMA.S_mo_121765 WeierstrassCurve

theorem Delta_E {F : Type} [Field F] (s : F) (h2 : (2 : F) = 0) : (E s).Δ = s := by
  simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination (-s - 216 * s ^ 2) * h2

theorem nonsing_E {F : Type} [Field F] (s y : F) (hy : y ^ 2 = s) (hs : s ≠ 0) :
    (E s).Nonsingular 0 y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  simp only [E]
  refine ⟨by linear_combination hy, Or.inl ?_⟩
  intro h
  apply hs
  rw [← hy]
  linear_combination y * h

theorem P_add_self {F : Type} [Field F] [DecidableEq F] (s y : F) (h2 : (2 : F) = 0)
    (h : (E s).Nonsingular 0 y) :
    Affine.Point.some 0 y h + Affine.Point.some 0 y h = 0 := by
  apply Affine.Point.add_self_of_Y_eq
  simp only [Affine.negY, E]
  linear_combination y * h2

/-- The subgroup `{0, P}` for a point `P` of order dividing two. -/
def twoSub {G : Type} [AddCommGroup G] (P : G) (hP : P + P = 0) : AddSubgroup G where
  carrier := {Q | Q = 0 ∨ Q = P}
  add_mem' := by
    intro x z hx hz
    change x = 0 ∨ x = P at hx
    change z = 0 ∨ z = P at hz
    change x + z = 0 ∨ x + z = P
    rcases hx with hx | hx <;> rcases hz with hz | hz <;> rw [hx, hz] <;> simp [hP]
  zero_mem' := by
    change (0 : G) = 0 ∨ (0 : G) = P
    exact Or.inl rfl
  neg_mem' := by
    intro x hx
    change x = 0 ∨ x = P at hx
    change -x = 0 ∨ -x = P
    rcases hx with hx | hx <;> rw [hx]
    · simp
    · right
      exact neg_eq_of_add_eq_zero_right hP

theorem two_torsion_subgroup {G : Type} [AddCommGroup G] (P : G) (hP : P + P = 0) :
    ∃ N : AddSubgroup G, ∀ Q, Q ∈ N ↔ Q = 0 ∨ Q = P :=
  ⟨twoSub P hP, fun _ => Iff.rfl⟩

theorem sigma_fix {L : Type} [Field L] [Algebra K L] (y : L) (h2 : (2 : L) = 0)
    (hy : y ^ 2 = algebraMap K L RatFunc.X) (σ : L ≃ₐ[K] L) : σ y = y := by
  have hs : σ y ^ 2 = algebraMap K L RatFunc.X := by
    rw [← map_pow, hy]
    exact σ.commutes _
  have h0 : (σ y - y) ^ 2 = 0 := by
    linear_combination hs - hy + (y ^ 2 - σ y * y) * h2
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

theorem not_sq_X : ¬ ∃ r : K, r ^ 2 = RatFunc.X := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hX : (RatFunc.X : K) = 0 := by
      rw [← hr]
      ring
    exact RatFunc.X_ne_zero hX
  have h := congrArg RatFunc.intDegree hr
  rw [pow_two, RatFunc.intDegree_mul hr0 hr0, RatFunc.intDegree_X] at h
  omega

theorem ideal_ne {L : Type} [Field L] [Algebra K L] (y : L)
    (hy : y ^ 2 = algebraMap K L RatFunc.X) (I : Ideal (Polynomial K)) :
    Ideal.map (Polynomial.mapRingHom (algebraMap K L)) I ≠
      Ideal.span {(Polynomial.X : Polynomial L) - Polynomial.C y} := by
  intro hI
  obtain ⟨f, rfl⟩ : ∃ f, I = Ideal.span {f} :=
    ⟨_, (Ideal.span_singleton_generator I).symm⟩
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at hI
  obtain ⟨u, hu⟩ := hI
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hc] at hu
  have h1 : algebraMap K L (f.coeff 1) * c = 1 := by
    have := congrArg (fun p => Polynomial.coeff p 1) hu
    simpa [Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_X_one,
      Polynomial.coeff_C] using this
  have h0 : algebraMap K L (f.coeff 0) * c = -y := by
    have := congrArg (fun p => Polynomial.coeff p 0) hu
    simpa [Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_X_zero,
      Polynomial.coeff_C] using this
  have hf1 : algebraMap K L (f.coeff 1) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hyr : y = algebraMap K L (-(f.coeff 0) / f.coeff 1) := by
    rw [map_div₀, map_neg, eq_div_iff hf1]
    linear_combination -(algebraMap K L (f.coeff 0)) * h1 + algebraMap K L (f.coeff 1) * h0
  apply not_sq_X
  refine ⟨-(f.coeff 0) / f.coeff 1, ?_⟩
  apply (algebraMap K L).injective
  rw [map_pow, ← hyr, hy]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_121765.main := by
  intro t
  have hK2 : (2 : OMA.S_mo_121765.K) = 0 := CharTwo.two_eq_zero
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  refine ⟨?_, ?_⟩
  · rw [Sol.Delta_E t hK2]
    exact ht
  · intro L _ _ _ _ a
    have h2 : (2 : L) = 0 := by
      haveI := charP_of_injective_algebraMap (algebraMap OMA.S_mo_121765.K L).injective 2
      exact CharTwo.two_eq_zero
    have hat : a t ≠ 0 := (map_ne_zero a).mpr ht
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a t) (n := 2) (by norm_num)
    have hns := Sol.nonsing_E (a t) y hy hat
    refine ⟨?_, y, hns, ?_⟩
    · rw [Sol.Delta_E _ h2]
      exact hat
    · intro P
      have hPP : P + P = 0 := Sol.P_add_self (a t) y h2 hns
      exact ⟨hy, WeierstrassCurve.Affine.Point.some_ne_zero hns, hPP,
        Sol.two_torsion_subgroup P hPP, fun σ => Sol.sigma_fix y h2 hy σ,
        fun I => Sol.ideal_ne y hy I⟩
