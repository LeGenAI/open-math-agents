import OMAStatements.S_mo_41084

namespace NodalCubicProof

open OMA.S_mo_41084

theorem obstruction (R : Type) [CommRing R] [IsDomain R]
    {A : Type} [CommRing A] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) :
    IsEmpty (R ≃+* A) := by
  refine ⟨fun e => ?_⟩
  have hz : e.symm a * e.symm b = 0 := by
    rw [← map_mul, hab, map_zero]
  rcases mul_eq_zero.mp hz with h | h
  · exact ha (e.symm.map_eq_zero_iff.mp h)
  · exact hb (e.symm.map_eq_zero_iff.mp h)

theorem noPi (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (S : Fin r → Type)
    [∀ i, CommRing (S i)] [∀ i, Nontrivial (S i)] (hr : 2 ≤ r) :
    IsEmpty (R ≃+* (∀ i : Fin r, S i)) := by
  let a : ∀ i, S i := fun i => if i.val = 0 then 1 else 0
  let b : ∀ i, S i := fun i => if i.val = 0 then 0 else 1
  refine obstruction R a b ?_ ?_ ?_
  · intro h
    let i : Fin r := ⟨0, by omega⟩
    have hi : (1 : S i) = 0 := congrFun h i
    exact one_ne_zero hi
  · intro h
    let j : Fin r := ⟨1, by omega⟩
    have hj : (1 : S j) = 0 := congrFun h j
    exact one_ne_zero hj
  · funext i
    change a i * b i = 0
    by_cases hi : i.val = 0
    · simp only [a, b, if_pos hi, mul_zero]
    · simp only [a, b, if_neg hi, zero_mul]

theorem noPair (R A B : Type) [CommRing R] [IsDomain R]
    [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B] :
    IsEmpty (R ≃+* (A × B)) := by
  refine obstruction R (A := A × B) (1, 0) (0, 1) ?_ ?_ ?_
  · intro h
    have h' : (1 : A) = 0 := congrArg Prod.fst h
    exact one_ne_zero h'
  · intro h
    have h' : (1 : B) = 0 := congrArg Prod.snd h
    exact one_ne_zero h'
  · apply Prod.ext
    · exact mul_zero (1 : A)
    · exact zero_mul (1 : B)

variable {k : Type} [Field k]

-- Evaluate a univariate polynomial by mapping its exponent n to a^n.
noncomputable def atPoint (a : k) : Polynomial k →+* k :=
  (AddMonoidAlgebra.liftNCRingHom (RingHom.id k) (powersHom k a)
    (fun _ _ => Commute.all _ _)).comp (Polynomial.toFinsuppIso k).toRingHom

theorem atPoint_C (a c : k) : atPoint a (Polynomial.C c) = c := by
  have hc : (Polynomial.toFinsuppIso k).toRingHom (Polynomial.C c) =
      AddMonoidAlgebra.single 0 c := Polynomial.toFinsupp_C c
  rw [atPoint, RingHom.comp_apply, hc, AddMonoidAlgebra.liftNCRingHom_single,
    RingHom.id_apply, powersHom_apply, toAdd_ofAdd, pow_zero, mul_one]

theorem atPoint_X (a : k) : atPoint a Polynomial.X = a := by
  have hx : (Polynomial.toFinsuppIso k).toRingHom Polynomial.X =
      AddMonoidAlgebra.single 1 (1 : k) := Polynomial.toFinsupp_X
  rw [atPoint, RingHom.comp_apply, hx, AddMonoidAlgebra.liftNCRingHom_single,
    RingHom.id_apply, powersHom_apply, toAdd_ofAdd, pow_one, one_mul]

-- Substitute x and y for the two variables by first mapping exponent vectors.
noncomputable def powersXY (x y : Polynomial k) :
    Multiplicative (Fin 2 →₀ ℕ) →* Polynomial k where
  toFun d := x ^ (d.toAdd 0) * y ^ (d.toAdd 1)
  map_one' := by
    simp only [toAdd_one, Finsupp.zero_apply, pow_zero, mul_one]
  map_mul' := by
    intro d e
    simp only [toAdd_mul, Finsupp.add_apply, pow_add]
    exact mul_mul_mul_comm _ _ _ _

noncomputable def substXY (x y : Polynomial k) :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  AddMonoidAlgebra.liftNCRingHom Polynomial.C (powersXY x y) (fun _ _ => Commute.all _ _)

theorem substXY_monomial (x y : Polynomial k) (d : Fin 2 →₀ ℕ) (c : k) :
    substXY x y (MvPolynomial.monomial d c) =
      Polynomial.C c * (x ^ (d 0) * y ^ (d 1)) := by
  rw [substXY, ← MvPolynomial.single_eq_monomial]
  exact AddMonoidAlgebra.liftNCRingHom_single Polynomial.C (powersXY x y)
    (fun _ _ => Commute.all _ _) d c

theorem substXY_C (x y : Polynomial k) (c : k) :
    substXY x y (MvPolynomial.C c) = Polynomial.C c := by
  simp only [MvPolynomial.C_apply, substXY_monomial, Finsupp.zero_apply, pow_zero, mul_one]

theorem substXY_first (x y : Polynomial k) : substXY x y (MvPolynomial.X 0) = x := by
  simp only [MvPolynomial.X, substXY_monomial, Polynomial.C_1, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_zero, pow_one, one_mul, mul_one]

theorem substXY_second (x y : Polynomial k) : substXY x y (MvPolynomial.X 1) = y := by
  simp only [MvPolynomial.X, substXY_monomial, Polynomial.C_1, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), pow_zero, pow_one, one_mul]

noncomputable def param (t : Polynomial k) : MvPolynomial (Fin 2) k →+* Polynomial k :=
  substXY (t ^ 2 - 1) (t * (t ^ 2 - 1))

theorem param_nodal (t : Polynomial k) : param t (nodalPoly k) = 0 := by
  simp only [nodalPoly, param, map_sub, map_pow, map_mul, map_add, map_one,
    substXY_first, substXY_second, sub_add_cancel]
  rw [mul_pow, mul_comm (t ^ 2), sub_self]

noncomputable def curveMap (K : Type) [Field K] : NodalRing K →+* Polynomial K :=
  Ideal.Quotient.lift (Ideal.span {nodalPoly K}) (param (Polynomial.X : Polynomial K)) (by
    intro p hp
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, param_nodal, mul_zero])

theorem point_param (a : k) (ha : a ^ 2 = 1) :
    (atPoint a).comp (param Polynomial.X) = MvPolynomial.constantCoeff := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, param, substXY_C, atPoint_C, MvPolynomial.constantCoeff_C]
  · intro i
    rw [RingHom.comp_apply, param, MvPolynomial.constantCoeff_X]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [substXY_first, map_sub, map_pow, atPoint_X, map_one, ha, sub_self]
    · rw [substXY_second, map_mul, map_sub, map_pow, atPoint_X, map_one, ha, sub_self,
        mul_zero]

theorem sameFiber (a b : k) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Ideal.comap (curveMap k) (RingHom.ker (atPoint a)) =
      Ideal.comap (curveMap k) (RingHom.ker (atPoint b)) := by
  have h : (atPoint a).comp (curveMap k) = (atPoint b).comp (curveMap k) := by
    apply Ideal.Quotient.ringHom_ext
    simp only [RingHom.comp_assoc, curveMap, Ideal.Quotient.lift_comp_mk]
    exact (point_param a ha).trans (point_param b hb).symm
  rw [RingHom.comap_ker, RingHom.comap_ker, h]

theorem distinctPoints (h2 : (2 : k) ≠ 0) :
    RingHom.ker (atPoint (1 : k)) ≠ RingHom.ker (atPoint (-1 : k)) := by
  intro h
  have hm : (Polynomial.X - 1 : Polynomial k) ∈ RingHom.ker (atPoint (1 : k)) := by
    rw [RingHom.mem_ker, map_sub, atPoint_X, map_one, sub_self]
  rw [h, RingHom.mem_ker, map_sub, atPoint_X, map_one, sub_eq_zero] at hm
  apply h2
  rw [← one_add_one_eq_two]
  exact neg_eq_iff_add_eq_zero.mp hm

theorem main_proof :
    (∀ (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (S : Fin r → Type)
        [∀ i, CommRing (S i)] [∀ i, Nontrivial (S i)],
      2 ≤ r → IsEmpty (R ≃+* (∀ i : Fin r, S i))) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      ∃ (φ : NodalRing k →+* Polynomial k)
        (q₁ q₂ : Ideal (Polynomial k)) (_ : q₁.IsPrime) (_ : q₂.IsPrime),
        q₁ ≠ q₂ ∧
        Ideal.comap φ q₁ = Ideal.comap φ q₂ ∧
        IsEmpty (Polynomial k ≃+*
          (Localization.AtPrime q₁ × Localization.AtPrime q₂))) := by
  refine ⟨noPi, ?_⟩
  intro k _ h2
  let q₁ := RingHom.ker (atPoint (1 : k))
  let q₂ := RingHom.ker (atPoint (-1 : k))
  letI hp₁ : q₁.IsPrime := RingHom.ker_isPrime (atPoint (1 : k))
  letI hp₂ : q₂.IsPrime := RingHom.ker_isPrime (atPoint (-1 : k))
  refine ⟨curveMap k, q₁, q₂, hp₁, hp₂, distinctPoints h2,
    sameFiber (1 : k) (-1) (one_pow 2) neg_one_sq, ?_⟩
  letI : Nontrivial (Localization.AtPrime q₁) := IsLocalization.AtPrime.nontrivial _ q₁
  letI : Nontrivial (Localization.AtPrime q₂) := IsLocalization.AtPrime.nontrivial _ q₂
  exact noPair (Polynomial k) (Localization.AtPrime q₁) (Localization.AtPrime q₂)

end NodalCubicProof

theorem OMA.solution : type_of% @OMA.S_mo_41084.main := NodalCubicProof.main_proof
