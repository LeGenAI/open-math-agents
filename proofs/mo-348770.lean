import OMAStatements.S_mo_348770
import Mathlib

namespace Sol

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_348770

theorem toLaurent_coeff_neg {R : Type} [CommRing R] (f : Polynomial R) (m : ℤ) (hm : m < 0) :
    (Polynomial.toLaurent f).coeff m = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp only [Nat.castEmbedding_apply] at hn
  omega

theorem restrict_zero (R : Type) [CommRing R] :
    restrictOverlap R = (zeroChart R).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom ≫
        CommRingCat.ofHom Polynomial.toLaurent := by
  rw [restrictOverlap, overlap, Scheme.Hom.comp_appTop, Category.assoc, intoZeroChart,
    Scheme.ΓSpecIso_naturality]

theorem overlap_eq (R : Type) [CommRing R] :
    overlap R = intoInfinityChart R ≫ infinityChart R := by
  letI := projectiveLinePushout R
  exact pushout.condition

theorem inversion_hom (R : Type) [CommRing R] :
    (torusInversion R).hom = Spec.map
      (RingEquiv.toCommRingCatIso (LaurentPolynomial.invert (R := R)).toRingEquiv).inv :=
  rfl

theorem restrict_inf (R : Type) [CommRing R] :
    restrictOverlap R = (infinityChart R).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom ≫
        CommRingCat.ofHom Polynomial.toLaurent ≫
          (RingEquiv.toCommRingCatIso (LaurentPolynomial.invert (R := R)).toRingEquiv).inv := by
  rw [restrictOverlap, overlap_eq, intoInfinityChart, inversion_hom, intoZeroChart,
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc,
    Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality_assoc]

theorem restrict_const (R : Type) [CommRing R] (s : Γ(projectiveLine R, ⊤)) :
    ∃ r : R, restrictOverlap R s = LaurentPolynomial.C r := by
  obtain ⟨q, hq⟩ : ∃ q : LaurentPolynomial R, q = restrictOverlap R s := ⟨_, rfl⟩
  have hf : q = Polynomial.toLaurent ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom
      ((zeroChart R).appTop s)) := by
    rw [hq, restrict_zero]
    try rfl
  have hg : q = LaurentPolynomial.invert (Polynomial.toLaurent
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom ((infinityChart R).appTop s))) := by
    rw [hq, restrict_inf]
    try rfl
  refine ⟨q.coeff 0, ?_⟩
  rw [← hq]
  apply LaurentPolynomial.ext
  intro m
  rw [LaurentPolynomial.C_apply]
  split_ifs with hm
  · rw [hm]
  · rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hf]
      exact toLaurent_coeff_neg _ m hlt
    · rw [hg, LaurentPolynomial.invert_apply]
      exact toLaurent_coeff_neg _ (-m) (by omega)

theorem iso_const (R : Type) [CommRing R] (a b : Modification R) (h : Isomorphic R a b) :
    ∃ r : R, LaurentPolynomial.C r * (a : LaurentPolynomial R) = b := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := restrict_const R (globalMultiplier v)
  refine ⟨r, ?_⟩
  rw [hr] at hv
  exact hv

noncomputable def epsT (k : Type) [Field k] : LaurentPolynomial (DualNumber k) :=
  AddMonoidAlgebra.single 1 DualNumber.eps

theorem epsT_sq (k : Type) [Field k] : epsT k * epsT k = 0 := by
  rw [epsT, AddMonoidAlgebra.single_mul_single, DualNumber.eps_mul_eps,
    AddMonoidAlgebra.single_zero]

noncomputable def bUnit (k : Type) [Field k] : Modification (DualNumber k) where
  val := 1 + epsT k
  inv := 1 - epsT k
  val_inv := by
    rw [show (1 + epsT k) * (1 - epsT k) = 1 - epsT k * epsT k by ring, epsT_sq, sub_zero]
  inv_val := by
    rw [show (1 - epsT k) * (1 + epsT k) = 1 - epsT k * epsT k by ring, epsT_sq, sub_zero]

theorem spec_b (k : Type) [Field k] : specialize k 1 = specialize k (bUnit k) := by
  rw [map_one]
  apply Units.ext
  show (1 : LaurentPolynomial k) =
    AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient k) (1 + epsT k)
  have hq0 : dualNumberQuotient k DualNumber.eps = 0 := by
    first
    | rfl
    | simp [dualNumberQuotient]
  rw [map_add, map_one, epsT, AddMonoidAlgebra.mapRingHom_single, hq0,
    AddMonoidAlgebra.single_zero, add_zero]

theorem no_const (k : Type) [Field k] (r : DualNumber k)
    (hr : LaurentPolynomial.C r * ((1 : Modification (DualNumber k)) :
      LaurentPolynomial (DualNumber k)) = (bUnit k : LaurentPolynomial (DualNumber k))) :
    False := by
  rw [Units.val_one, mul_one] at hr
  have h1 : (LaurentPolynomial.C r : LaurentPolynomial (DualNumber k)).coeff 1 =
      (bUnit k : LaurentPolynomial (DualNumber k)).coeff 1 := by rw [hr]
  rw [LaurentPolynomial.C_apply, if_neg (by decide)] at h1
  have h2 : (bUnit k : LaurentPolynomial (DualNumber k)).coeff 1 = DualNumber.eps := by
    show (1 + epsT k).coeff 1 = DualNumber.eps
    rw [epsT, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_eq_same, ← LaurentPolynomial.T_zero (R := DualNumber k),
      LaurentPolynomial.T_apply, if_neg (by decide), zero_add]
  rw [h2] at h1
  have h3 := congrArg TrivSqZeroExt.snd h1
  rw [TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at h3
  exact zero_ne_one h3

end Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348770.main) := by
  intro h
  obtain ⟨r, hr⟩ := Sol.iso_const _ 1 (Sol.bUnit (ZMod 2))
    (h (ZMod 2) 1 (Sol.bUnit (ZMod 2)) (Sol.spec_b (ZMod 2)))
  exact Sol.no_const (ZMod 2) r hr
