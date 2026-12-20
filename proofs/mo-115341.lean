import OMAStatements.S_mo_115341
import Mathlib

namespace Sol

open OMA.S_mo_115341

/-- The commutative ring structure carried by a `QuadExt`. -/
abbrev ringE (E : QuadExt) : CommRing E.carrier :=
  @CommRing.ofMinimalAxioms E.carrier ⟨E.add⟩ ⟨E.mul⟩ ⟨E.neg⟩ ⟨E.zero⟩ ⟨E.one⟩
    E.add_assoc E.zero_add
    (fun a => by
      show E.add (E.neg a) a = E.zero
      rw [E.add_comm]
      exact E.add_neg a)
    E.mul_assoc E.mul_comm E.one_mul E.left_distrib

/-- The commutative group structure carried by a `MultAbGrp`. -/
abbrev grpC (C : MultAbGrp) : CommGroup C.carrier :=
  letI : Group C.carrier := @Group.ofRightAxioms C.carrier ⟨C.mul⟩ ⟨C.inv⟩ ⟨C.one⟩ C.mul_assoc
    (fun a => by
      show C.mul a C.one = a
      rw [C.mul_comm]
      exact C.one_mul a)
    C.mul_inv
  { mul_comm := C.mul_comm }

theorem mul_ne_zero' (E : QuadExt) (x y : E.carrier) (hx : x ≠ E.zero) (hy : y ≠ E.zero) :
    E.mul x y ≠ E.zero := by
  letI := ringE E
  intro h
  apply hy
  have h1 : (x * y : E.carrier) = 0 := h
  have h2 : (x * E.inv x : E.carrier) = 1 := E.mul_inv x hx
  show y = 0
  linear_combination E.inv x * h1 - y * h2

theorem sigma_zero (E : QuadExt) : E.sigma E.zero = E.zero := by
  letI := ringE E
  have h := E.sigma_add E.zero E.zero
  rw [E.zero_add E.zero] at h
  have h' : E.sigma (0 : E.carrier) = E.sigma 0 + E.sigma 0 := h
  show E.sigma (0 : E.carrier) = 0
  linear_combination -h'

theorem sigma_ne_zero (E : QuadExt) (y : E.carrier) (hy : y ≠ E.zero) :
    E.sigma y ≠ E.zero := by
  intro h
  apply hy
  rw [← E.sigma_invol y, h, sigma_zero]

theorem normEF_ne_zero (E : QuadExt) (y : E.carrier) (hy : y ≠ E.zero) :
    normEF E y ≠ E.zero :=
  mul_ne_zero' E y (E.sigma y) hy (sigma_ne_zero E y hy)

theorem torus_mul (E : QuadExt) (s t : E.carrier) (hs : InAnisoTorus E s)
    (ht : InAnisoTorus E t) : InAnisoTorus E (E.mul s t) := by
  letI := ringE E
  have h1 : (s * E.sigma s : E.carrier) = 1 := hs
  have h2 : (t * E.sigma t : E.carrier) = 1 := ht
  have sm : E.sigma (s * t) = E.sigma s * E.sigma t := E.sigma_mul s t
  show (s * t * E.sigma (s * t) : E.carrier) = 1
  rw [sm]
  linear_combination (t * E.sigma t) * h1 + h2

theorem mul_fix (E : QuadExt) (s t p q : E.carrier) (hp : E.mul s (E.sigma p) = p)
    (hq : E.mul t (E.sigma q) = q) :
    E.mul (E.mul s t) (E.sigma (E.mul p q)) = E.mul p q := by
  letI := ringE E
  have h1 : (s * E.sigma p : E.carrier) = p := hp
  have h2 : (t * E.sigma q : E.carrier) = q := hq
  have sm : E.sigma (p * q) = E.sigma p * E.sigma q := E.sigma_mul p q
  show (s * t * E.sigma (p * q) : E.carrier) = p * q
  rw [sm]
  linear_combination (t * E.sigma q) * h1 + p * h2

theorem liftUnit_spec (E : QuadExt) (t : E.carrier) (ht : InAnisoTorus E t) :
    liftUnit E t ≠ E.zero ∧ E.mul t (E.sigma (liftUnit E t)) = liftUnit E t := by
  letI := ringE E
  have ht' : (t * E.sigma t : E.carrier) = 1 := ht
  have sa : ∀ x y : E.carrier, E.sigma (x + y) = E.sigma x + E.sigma y := E.sigma_add
  have s1 : E.sigma (1 : E.carrier) = 1 := E.sigma_one
  have sd : E.sigma E.delta = - E.delta := E.sigma_delta
  by_cases h : t = E.neg E.one
  · have e : liftUnit E t = E.delta := by
      simp only [liftUnit]
      exact if_pos h
    rw [e]
    refine ⟨E.delta_ne_zero, ?_⟩
    have h' : t = -1 := h
    show t * E.sigma E.delta = E.delta
    rw [sd, h']
    ring
  · have e : liftUnit E t = E.add E.one t := by
      simp only [liftUnit]
      exact if_neg h
    rw [e]
    constructor
    · intro h2
      apply h
      have h2' : (1 + t : E.carrier) = 0 := h2
      show t = -1
      linear_combination h2'
    · show t * E.sigma (1 + t) = 1 + t
      rw [sa, s1]
      linear_combination ht'

theorem base_ratio (E : QuadExt) (t L u : E.carrier)
    (hL : L ≠ E.zero) (hu : u ≠ E.zero) (htL : E.mul t (E.sigma L) = L)
    (htu : E.mul t (E.sigma u) = u) :
    ∃ x, x ≠ E.zero ∧ InBaseField E x ∧ u = E.mul x L := by
  letI := ringE E
  have hLi : E.mul L (E.inv L) = E.one := E.mul_inv L hL
  have hLi' : E.inv L ≠ E.zero := by
    intro h
    apply E.zero_ne_one
    have h1 : (L * E.inv L : E.carrier) = 1 := hLi
    have h2 : E.inv L = (0 : E.carrier) := h
    show (0 : E.carrier) = 1
    linear_combination h1 - L * h2
  refine ⟨E.mul u (E.inv L), mul_ne_zero' E _ _ hu hLi', ?_, ?_⟩
  · have hs : E.mul (E.sigma L) (E.sigma (E.inv L)) = E.one := by
      rw [← E.sigma_mul, hLi, E.sigma_one]
    have h1 : (E.sigma L * E.sigma (E.inv L) : E.carrier) = 1 := hs
    have h2 : (L * E.inv L : E.carrier) = 1 := hLi
    have h3 : (t * E.sigma L : E.carrier) = L := htL
    have h4 : (t * E.sigma u : E.carrier) = u := htu
    have sm : E.sigma (u * E.inv L) = E.sigma u * E.sigma (E.inv L) := E.sigma_mul u (E.inv L)
    show (E.sigma (u * E.inv L) : E.carrier) = u * E.inv L
    rw [sm]
    linear_combination (-(E.sigma u * E.sigma (E.inv L))) * h2 +
      E.inv L * (-(E.sigma u * E.sigma (E.inv L)) * h3 + t * E.sigma u * h1 + h4)
  · have h2 : (L * E.inv L : E.carrier) = 1 := hLi
    show u = u * E.inv L * L
    linear_combination -u * h2

theorem cocycle_even {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) (g h : W.carrier)
    (hg : W.sgn g = false) : a.toFun (W.mul g h) = C.mul (a.toFun g) (a.toFun h) := by
  rw [a.cocycle g h]
  simp [galActTorus, hg]

theorem cocycle_odd {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) (g h : W.carrier)
    (hg : W.sgn g = true) : a.toFun (W.mul g h) = C.mul (a.toFun g) (C.inv (a.toFun h)) := by
  rw [a.cocycle g h]
  simp [galActTorus, hg]

theorem cocycle_one {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) :
    a.toFun W.one = C.one := by
  letI := grpC C
  have h := cocycle_even a W.one W.one W.sgn_one
  rw [W.one_mul] at h
  have h' : a.toFun W.one = a.toFun W.one * a.toFun W.one := h
  exact left_eq_mul.mp h'

theorem cocycle_inv_wSigma {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) :
    a.toFun (W.inv W.wSigma) = a.toFun W.wSigma := by
  letI := grpC C
  have h := cocycle_odd a W.wSigma (W.inv W.wSigma) W.sgn_wSigma
  rw [W.mul_inv, cocycle_one] at h
  have h' : (1 : C.carrier) = a.toFun W.wSigma * (a.toFun (W.inv W.wSigma))⁻¹ := h
  exact (mul_inv_eq_one.mp h'.symm).symm

theorem cocycle_conj {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) (h : W.carrier)
    (hh : W.sgn h = false) :
    a.toFun (W.mul (W.mul W.wSigma h) (W.inv W.wSigma)) = C.inv (a.toFun h) := by
  letI := grpC C
  have s : W.sgn (W.mul W.wSigma h) = true := by
    simp [W.sgn_mul, W.sgn_wSigma, hh]
  rw [cocycle_odd a _ _ s, cocycle_odd a _ _ W.sgn_wSigma, cocycle_inv_wSigma]
  show a.toFun W.wSigma * (a.toFun h)⁻¹ * (a.toFun W.wSigma)⁻¹ = (a.toFun h)⁻¹
  exact mul_inv_cancel_comm _ _

theorem cocycle_sq {W : WeilQuadGroup} {C : MultAbGrp} (a : Cocycle1 W C) :
    a.toFun (W.mul W.wSigma W.wSigma) = C.one := by
  rw [cocycle_odd a _ _ W.sgn_wSigma]
  exact C.mul_inv _

theorem art_norm {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp} (A : Reciprocity E W)
    (a : Cocycle1 W C) (y : E.carrier) (hy : y ≠ E.zero) :
    a.toFun (A.art (normEF E y)) = C.one := by
  show a.toFun (A.art (E.mul y (E.sigma y))) = C.one
  rw [A.prod y (E.sigma y) hy (sigma_ne_zero E y hy), A.conj y hy,
    cocycle_even a _ _ (A.even y hy), cocycle_conj a _ (A.even y hy)]
  exact C.mul_inv _

theorem art_base {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp} (A : Reciprocity E W)
    (a : Cocycle1 W C) (x : E.carrier) (hx : x ≠ E.zero) (hb : InBaseField E x) :
    a.toFun (A.art x) = C.one := by
  obtain ⟨y, hy, hxy | hxy⟩ := A.cosets x hx hb
  · rw [hxy]
    exact art_norm A a y hy
  · rw [hxy, A.prod _ _ A.hc (normEF_ne_zero E y hy), cocycle_even a _ _ (A.even _ A.hc),
      art_norm A a y hy, A.square, cocycle_sq]
    exact C.one_mul _

theorem claim1 {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp} (A : Reciprocity E W)
    (a : Cocycle1 W C) (t : E.carrier) (ht : InAnisoTorus E t) (u : E.carrier)
    (hu : u ≠ E.zero) (htu : E.mul t (E.sigma u) = u) :
    value A a t = a.toFun (A.art u) := by
  obtain ⟨hL, htL⟩ := liftUnit_spec E t ht
  obtain ⟨x, hx, hxb, hux⟩ := base_ratio E t (liftUnit E t) u hL hu htL htu
  show a.toFun (A.art (liftUnit E t)) = a.toFun (A.art u)
  rw [hux, A.prod x _ hx hL, cocycle_even a _ _ (A.even x hx), art_base A a x hx hxb, C.one_mul]

theorem claim2 {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp} (A : Reciprocity E W)
    (a : Cocycle1 W C) (s t : E.carrier) (hs : InAnisoTorus E s) (ht : InAnisoTorus E t) :
    value A a (E.mul s t) = C.mul (value A a s) (value A a t) := by
  obtain ⟨hLs, hsL⟩ := liftUnit_spec E s hs
  obtain ⟨hLt, htL⟩ := liftUnit_spec E t ht
  rw [claim1 A a (E.mul s t) (torus_mul E s t hs ht) _ (mul_ne_zero' E _ _ hLs hLt)
    (mul_fix E s t _ _ hsL htL)]
  show a.toFun (A.art (E.mul (liftUnit E s) (liftUnit E t))) =
    C.mul (a.toFun (A.art (liftUnit E s))) (a.toFun (A.art (liftUnit E t)))
  rw [A.prod _ _ hLs hLt, cocycle_even a _ _ (A.even _ hLs)]

theorem claim3 {E : QuadExt} {W : WeilQuadGroup} {C : MultAbGrp} (A : Reciprocity E W)
    (a b : Cocycle1 W C) (hab : IsCohomologous a b) (t : E.carrier) (ht : InAnisoTorus E t) :
    value A a t = value A b t := by
  obtain ⟨z, hz⟩ := hab
  obtain ⟨hL, -⟩ := liftUnit_spec E t ht
  show a.toFun (A.art (liftUnit E t)) = b.toFun (A.art (liftUnit E t))
  have hg : galActTorus W C (A.art (liftUnit E t)) z = z := by
    simp [galActTorus, A.even _ hL]
  rw [hz, hg, C.mul_inv, C.mul_comm, C.one_mul]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_115341.main := by
  intro E W C A a
  exact ⟨fun t ht u hu htu => Sol.claim1 A a t ht u hu htu,
    fun s t hs ht => Sol.claim2 A a s t hs ht,
    fun b hab t ht => Sol.claim3 A a b hab t ht⟩
