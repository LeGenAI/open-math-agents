import OMAStatements.S_mo_458008

namespace Sol

open MvPolynomial OMA.S_mo_458008

theorem fibre_iff {T : Type} [CommRing T] (x y : T) : fibre x y ↔ IsUnit (1 + x * y) := by
  unfold fibre
  constructor
  · rintro ⟨h, -, -⟩
    exact h
  · intro h
    refine ⟨h, ?_, ?_⟩
    · rw [mul_comm]
      exact h
    · rw [mul_comm]

noncomputable def phi {T : Type} [CommRing T] [Algebra ℂ T] (x y : T) : B →ₐ[ℂ] T :=
  MvPolynomial.aeval (fun i : Bool => cond i y x)

theorem phi_z {T : Type} [CommRing T] [Algebra ℂ T] (x y : T) : phi x y z = 1 + x * y := by
  simp [phi, z]

theorem map_z {T : Type} [CommRing T] [Algebra ℂ T] (p : A →ₐ[ℂ] T) :
    p (algebraMap B A z) = 1 + p a * p b := by
  simp only [z, a, b, map_add, map_one, map_mul]

theorem z_unit : IsUnit (algebraMap B A z) :=
  IsLocalization.Away.algebraMap_isUnit z

theorem ext_A {T : Type} [CommRing T] [Algebra ℂ T] (p q : A →ₐ[ℂ] T)
    (ha : p a = q a) (hb : p b = q b) : p = q := by
  have h1 : p.comp (IsScalarTower.toAlgHom ℂ B A) = q.comp (IsScalarTower.toAlgHom ℂ B A) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · show p (algebraMap B A (X false)) = q (algebraMap B A (X false))
      exact ha
    · show p (algebraMap B A (X true)) = q (algebraMap B A (X true))
      exact hb
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  apply RingHom.ext
  intro r
  have h2 := AlgHom.congr_fun h1 r
  exact h2

theorem exists_unique_hom {T : Type} [CommRing T] [Algebra ℂ T] (x y : T)
    (h : IsUnit (1 + x * y)) : ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y := by
  have hu : IsUnit (phi x y z) := by
    rw [phi_z]
    exact h
  have ha : IsLocalization.Away.liftAlgHom z hu a = x := by
    simp [a, phi]
  have hb : IsLocalization.Away.liftAlgHom z hu b = y := by
    simp [b, phi]
  refine ⟨IsLocalization.Away.liftAlgHom z hu, ⟨ha, hb⟩, ?_⟩
  rintro q ⟨hqa, hqb⟩
  apply ext_A
  · rw [hqa, ha]
  · rw [hqb, hb]

theorem part1 (T : Type) [CommRing T] [Algebra ℂ T] (x y : T) :
    (fibre x y ↔ ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y) ∧
      (∀ g : Tˣ, (g : T) * x * (↑g⁻¹ : T) = x ∧ (g : T) * y * (↑g⁻¹ : T) = y) := by
  refine ⟨?_, ?_⟩
  · rw [fibre_iff]
    constructor
    · exact exists_unique_hom x y
    · rintro ⟨p, ⟨hpa, hpb⟩, -⟩
      have hu := z_unit.map p
      rw [map_z, hpa, hpb] at hu
      exact hu
  · intro g
    constructor
    · rw [mul_comm (g : T) x, mul_assoc, Units.mul_inv, mul_one]
    · rw [mul_comm (g : T) y, mul_assoc, Units.mul_inv, mul_one]

theorem smoothA : Algebra.Smooth ℂ A := by
  haveI : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
  haveI : Algebra.Smooth ℂ B := {}
  exact Algebra.Smooth.comp ℂ B A

theorem eval_const (f : Polynomial ℂ) (hf : IsUnit f) :
    Polynomial.eval 0 f = Polynomial.eval 1 f := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hf)]
  simp

theorem not_cc : ¬ commonCenter := by
  rintro ⟨c, hc⟩
  have key : ∀ p : A →ₐ[ℂ] ℂ, c (algebraMap B A z) = p (algebraMap B A z) := by
    intro p
    obtain ⟨f, hf⟩ := hc p
    have hu : IsUnit (f (algebraMap B A z)) := z_unit.map f
    have h0 := (hf (algebraMap B A z)).1
    have h1 := (hf (algebraMap B A z)).2
    rw [← h0, ← h1]
    exact eval_const _ hu
  obtain ⟨p0, ⟨hp0a, hp0b⟩, -⟩ := exists_unique_hom (T := ℂ) (0 : ℂ) 0 (by simp)
  obtain ⟨p1, ⟨hp1a, hp1b⟩, -⟩ :=
    exists_unique_hom (T := ℂ) (1 : ℂ) 1 (by rw [isUnit_iff_ne_zero]; norm_num)
  have e0 := key p0
  have e1 := key p1
  rw [map_z p0, hp0a, hp0b] at e0
  rw [map_z p1, hp1a, hp1b] at e1
  rw [e0] at e1
  norm_num at e1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_458008.main :=
  ⟨Sol.part1, Sol.smoothA, Sol.not_cc⟩
