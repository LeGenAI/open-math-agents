import OMAStatements.S_mo_104127
import Mathlib

namespace Sol

open OMA.S_mo_104127

variable {Hc Qc Ac : Type}

/-! ## Additive view of an abstract abelian group -/

/-- The additive commutative group carried by an abelian group structure. -/
abbrev toACG (A : AbGrpStruct Ac) : AddCommGroup Ac :=
  letI : Add Ac := ⟨A.mul⟩
  letI : Neg Ac := ⟨A.inv⟩
  letI : Zero Ac := ⟨A.one⟩
  { AddGroup.ofLeftAxioms (G := Ac) A.mul_assoc A.one_mul A.inv_mul_cancel with
    add_comm := A.mul_comm }

theorem amulOne (A : AbGrpStruct Ac) (a : Ac) : A.mul a A.one = a :=
  (A.mul_comm a A.one).trans (A.one_mul a)

theorem ainvOne (A : AbGrpStruct Ac) : A.inv A.one = A.one :=
  (amulOne A (A.inv A.one)).symm.trans (A.inv_mul_cancel A.one)

/-! ## Elementary group facts -/

theorem homOne {H : GrpStruct Hc} {Q : GrpStruct Qc} (φ : GrpHom H Q) :
    φ.toFun H.one = Q.one := by
  have h1 : Q.mul (φ.toFun H.one) (φ.toFun H.one) = φ.toFun H.one := by
    rw [← φ.map_mul, H.one_mul]
  calc φ.toFun H.one
      = Q.mul (Q.mul (Q.inv (φ.toFun H.one)) (φ.toFun H.one)) (φ.toFun H.one) := by
        rw [Q.inv_mul_cancel, Q.one_mul]
    _ = Q.mul (Q.inv (φ.toFun H.one)) (Q.mul (φ.toFun H.one) (φ.toFun H.one)) :=
        Q.mul_assoc _ _ _
    _ = Q.mul (Q.inv (φ.toFun H.one)) (φ.toFun H.one) := by rw [h1]
    _ = Q.one := Q.inv_mul_cancel _

theorem invMulLeft (Q : GrpStruct Qc) (a b : Qc) : Q.mul (Q.inv a) (Q.mul a b) = b := by
  rw [← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul]

/-- Conjugation `x ↦ k x k⁻¹`. -/
def cj (Q : GrpStruct Qc) (k x : Qc) : Qc := Q.mul (Q.mul k x) (Q.inv k)

theorem cjOne (Q : GrpStruct Qc) (k : Qc) : cj Q k Q.one = Q.one := by
  unfold cj
  rw [Q.mul_one, Q.mul_inv_cancel]

theorem cjMul (Q : GrpStruct Qc) (k x y : Qc) :
    Q.mul (cj Q k x) (cj Q k y) = cj Q k (Q.mul x y) := by
  unfold cj
  simp only [Q.mul_assoc, invMulLeft Q]

theorem cjMulK (Q : GrpStruct Qc) (k x : Qc) : Q.mul (cj Q k x) k = Q.mul k x := by
  unfold cj
  simp only [Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]

/-! ## Cocycles: product, inverse, unit, pullback -/

theorem cocExt {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω₁ ω₂ : NormCocycle3 Q A)
    (h : ∀ x y z, ω₁.f x y z = ω₂.f x y z) : ω₁ = ω₂ := by
  obtain ⟨f1, a1, b1, c1, d1⟩ := ω₁
  obtain ⟨f2, a2, b2, c2, d2⟩ := ω₂
  have hf : f1 = f2 := funext fun x => funext fun y => funext fun z => h x y z
  subst hf
  rfl

theorem mkEq {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω₁ ω₂ : NormCocycle3 Q A)
    (h : ∀ x y z, ω₁.f x y z = ω₂.f x y z) :
    Quot.mk (H3Rel Q A) ω₁ = Quot.mk (H3Rel Q A) ω₂ :=
  congrArg (Quot.mk (H3Rel Q A)) (cocExt ω₁ ω₂ h)

def cocOne (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : NormCocycle3 Q A where
  f _ _ _ := A.one
  norm1 _ _ := rfl
  norm2 _ _ := rfl
  norm3 _ _ := rfl
  cocycle _ _ _ _ := by simp only [A.one_mul]

def cocMul {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω₁ ω₂ : NormCocycle3 Q A) :
    NormCocycle3 Q A where
  f x y z := A.mul (ω₁.f x y z) (ω₂.f x y z)
  norm1 y z := by simp only [ω₁.norm1, ω₂.norm1, A.one_mul]
  norm2 x z := by simp only [ω₁.norm2, ω₂.norm2, A.one_mul]
  norm3 x y := by simp only [ω₁.norm3, ω₂.norm3, A.one_mul]
  cocycle x y z w := by
    have h1 := ω₁.cocycle x y z w
    have h2 := ω₂.cocycle x y z w
    letI := toACG A
    have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
    simp only [hm] at h1 h2 ⊢
    linear_combination (norm := abel) h1 + h2

theorem cocMul_f {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω₁ ω₂ : NormCocycle3 Q A)
    (x y z : Qc) : (cocMul ω₁ ω₂).f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z) := rfl

def cocInv {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω : NormCocycle3 Q A) :
    NormCocycle3 Q A where
  f x y z := A.inv (ω.f x y z)
  norm1 y z := by simp only [ω.norm1, ainvOne]
  norm2 x z := by simp only [ω.norm2, ainvOne]
  norm3 x y := by simp only [ω.norm3, ainvOne]
  cocycle x y z w := by
    have h := ω.cocycle x y z w
    letI := toACG A
    have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
    have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
    simp only [hm, hi] at h ⊢
    linear_combination (norm := abel) -h

theorem cocInv_f {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω : NormCocycle3 Q A)
    (x y z : Qc) : (cocInv ω).f x y z = A.inv (ω.f x y z) := rfl

def chInv {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (η : NormCochain2 Q A) :
    NormCochain2 Q A where
  g x y := A.inv (η.g x y)
  norm1 y := by simp only [η.norm1, ainvOne]
  norm2 x := by simp only [η.norm2, ainvOne]

theorem chInv_g {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (η : NormCochain2 Q A) (x y : Qc) :
    (chInv η).g x y = A.inv (η.g x y) := rfl

theorem relMulLeft {Q : GrpStruct Qc} {A : AbGrpStruct Ac} {ω₁ ω₁' : NormCocycle3 Q A}
    (ω₂ : NormCocycle3 Q A) (h : H3Rel Q A ω₁ ω₁') :
    H3Rel Q A (cocMul ω₁ ω₂) (cocMul ω₁' ω₂) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨η, fun x y z => ?_⟩
  have e := hη x y z
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
  simp only [cocMul_f, hm, hi] at e ⊢
  linear_combination (norm := abel) e

theorem relMulRight {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω₁ : NormCocycle3 Q A)
    {ω₂ ω₂' : NormCocycle3 Q A} (h : H3Rel Q A ω₂ ω₂') :
    H3Rel Q A (cocMul ω₁ ω₂) (cocMul ω₁ ω₂') := by
  obtain ⟨η, hη⟩ := h
  refine ⟨η, fun x y z => ?_⟩
  have e := hη x y z
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
  simp only [cocMul_f, hm, hi] at e ⊢
  linear_combination (norm := abel) e

theorem relInv {Q : GrpStruct Qc} {A : AbGrpStruct Ac} {ω ω' : NormCocycle3 Q A}
    (h : H3Rel Q A ω ω') : H3Rel Q A (cocInv ω) (cocInv ω') := by
  obtain ⟨η, hη⟩ := h
  refine ⟨chInv η, fun x y z => ?_⟩
  have e := hη x y z
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
  simp only [coboundary3, cocInv_f, chInv_g, hm, hi] at e ⊢
  linear_combination (norm := abel) -e

def pbCoc {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    (ω : NormCocycle3 Q A) : NormCocycle3 H A where
  f x y z := ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)
  norm1 y z := by simp only [homOne φ, ω.norm1]
  norm2 x z := by simp only [homOne φ, ω.norm2]
  norm3 x y := by simp only [homOne φ, ω.norm3]
  cocycle x y z w := by
    simp only [φ.map_mul]
    exact ω.cocycle _ _ _ _

theorem pbCoc_f {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    (ω : NormCocycle3 Q A) (x y z : Hc) :
    (pbCoc φ ω).f x y z = ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z) := rfl

def pbCh {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    (η : NormCochain2 Q A) : NormCochain2 H A where
  g x y := η.g (φ.toFun x) (φ.toFun y)
  norm1 y := by simp only [homOne φ, η.norm1]
  norm2 x := by simp only [homOne φ, η.norm2]

theorem pbCh_g {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    (η : NormCochain2 Q A) (x y : Hc) :
    (pbCh φ η).g x y = η.g (φ.toFun x) (φ.toFun y) := rfl

theorem pbCob {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    (η : NormCochain2 Q A) (x y z : Hc) :
    coboundary3 (pbCh φ η) x y z = coboundary3 η (φ.toFun x) (φ.toFun y) (φ.toFun z) := by
  simp only [coboundary3, pbCh_g, φ.map_mul]

theorem pbRel {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    {ω₁ ω₂ : NormCocycle3 Q A} (h : H3Rel Q A ω₁ ω₂) :
    H3Rel H A (pbCoc φ ω₁) (pbCoc φ ω₂) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨pbCh φ η, fun x y z => ?_⟩
  rw [pbCob]
  exact hη (φ.toFun x) (φ.toFun y) (φ.toFun z)

/-! ## The group `H³(Q, A)` -/

theorem h3ind {Q : GrpStruct Qc} {A : AbGrpStruct Ac} {P : H3 Q A → Prop}
    (h : ∀ ω : NormCocycle3 Q A, P (Quot.mk (H3Rel Q A) ω)) (c : H3 Q A) : P c :=
  @Quot.ind (NormCocycle3 Q A) (H3Rel Q A) P h c

def h3mul (Q : GrpStruct Qc) (A : AbGrpStruct Ac) (c₁ c₂ : H3 Q A) : H3 Q A :=
  Quot.map₂ (r := H3Rel Q A) (s := H3Rel Q A) (t := H3Rel Q A) cocMul
    (fun a _ _ h => relMulRight a h) (fun _ _ b h => relMulLeft b h) c₁ c₂

def h3inv (Q : GrpStruct Qc) (A : AbGrpStruct Ac) (c : H3 Q A) : H3 Q A :=
  @Quot.lift (NormCocycle3 Q A) (H3Rel Q A) (H3 Q A)
    (fun ω => Quot.mk (H3Rel Q A) (cocInv ω)) (fun _ _ h => Quot.sound (relInv h)) c

theorem h3_assoc {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (a b c : H3 Q A) :
    h3mul Q A (h3mul Q A a b) c = h3mul Q A a (h3mul Q A b c) := by
  induction a using h3ind with
  | h ω₁ =>
    induction b using h3ind with
    | h ω₂ =>
      induction c using h3ind with
      | h ω₃ =>
        exact mkEq (cocMul (cocMul ω₁ ω₂) ω₃) (cocMul ω₁ (cocMul ω₂ ω₃))
          (fun x y z => A.mul_assoc (ω₁.f x y z) (ω₂.f x y z) (ω₃.f x y z))

theorem h3_one_mul {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (a : H3 Q A) :
    h3mul Q A (Quot.mk (H3Rel Q A) (cocOne Q A)) a = a := by
  induction a using h3ind with
  | h ω => exact mkEq (cocMul (cocOne Q A) ω) ω (fun x y z => A.one_mul (ω.f x y z))

theorem h3_comm {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (a b : H3 Q A) :
    h3mul Q A a b = h3mul Q A b a := by
  induction a using h3ind with
  | h ω₁ =>
    induction b using h3ind with
    | h ω₂ =>
      exact mkEq (cocMul ω₁ ω₂) (cocMul ω₂ ω₁)
        (fun x y z => A.mul_comm (ω₁.f x y z) (ω₂.f x y z))

theorem h3_inv_mul {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (a : H3 Q A) :
    h3mul Q A (h3inv Q A a) a = Quot.mk (H3Rel Q A) (cocOne Q A) := by
  induction a using h3ind with
  | h ω =>
    exact mkEq (cocMul (cocInv ω) ω) (cocOne Q A) (fun x y z => A.inv_mul_cancel (ω.f x y z))

def h3Grp (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : AbGrpStruct (H3 Q A) where
  mul := h3mul Q A
  one := Quot.mk (H3Rel Q A) (cocOne Q A)
  inv := h3inv Q A
  mul_assoc := h3_assoc
  one_mul := h3_one_mul
  mul_comm := h3_comm
  inv_mul_cancel := h3_inv_mul

/-! ## Pullback -/

def pbMap {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (φ : GrpHom H Q)
    (c : H3 Q A) : H3 H A :=
  @Quot.lift (NormCocycle3 Q A) (H3Rel Q A) (H3 H A)
    (fun ω => Quot.mk (H3Rel H A) (pbCoc φ ω)) (fun _ _ h => Quot.sound (pbRel φ h)) c

theorem pbMap_mul {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (φ : GrpHom H Q) (a b : H3 Q A) :
    pbMap φ (h3mul Q A a b) = h3mul H A (pbMap φ a) (pbMap φ b) := by
  induction a using h3ind with
  | h ω₁ =>
    induction b using h3ind with
    | h ω₂ =>
      exact mkEq (pbCoc φ (cocMul ω₁ ω₂)) (cocMul (pbCoc φ ω₁) (pbCoc φ ω₂))
        (fun _ _ _ => rfl)

def pbHom {H : GrpStruct Hc} {Q : GrpStruct Qc} (A : AbGrpStruct Ac) (φ : GrpHom H Q) :
    AbHom (h3Grp Q A) (h3Grp H A) where
  toFun := pbMap φ
  map_mul := pbMap_mul φ

/-! ## Conjugation acts trivially -/

/-- The explicit normalized 2-cochain contracting conjugation by `k`. -/
def cjEta {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω : NormCocycle3 Q A) (k : Qc) :
    NormCochain2 Q A where
  g x y := A.mul (ω.f (cj Q k x) k y) (A.inv (A.mul (ω.f k x y) (ω.f (cj Q k x) (cj Q k y) k)))
  norm1 y := by simp only [cjOne, ω.norm1, ω.norm2, A.one_mul, ainvOne]
  norm2 x := by simp only [cjOne, ω.norm2, ω.norm3, A.one_mul, ainvOne]

theorem cjEta_g {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω : NormCocycle3 Q A) (k x y : Qc) :
    (cjEta ω k).g x y =
      A.mul (ω.f (cj Q k x) k y) (A.inv (A.mul (ω.f k x y) (ω.f (cj Q k x) (cj Q k y) k))) :=
  rfl

set_option maxHeartbeats 1000000 in
theorem conjKey {Q : GrpStruct Qc} {A : AbGrpStruct Ac} (ω : NormCocycle3 Q A) (k x y z : Qc) :
    A.mul (ω.f (cj Q k x) (cj Q k y) (cj Q k z)) (A.inv (ω.f x y z)) =
      coboundary3 (cjEta ω k) x y z := by
  have h1 := ω.cocycle k x y z
  have h2 := ω.cocycle (cj Q k x) k y z
  have h3 := ω.cocycle (cj Q k x) (cj Q k y) k z
  have h4 := ω.cocycle (cj Q k x) (cj Q k y) (cj Q k z) k
  simp only [cjMul, cjMulK] at h2 h3 h4
  simp only [coboundary3, cjEta_g]
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
  simp only [hm, hi] at h1 h2 h3 h4 ⊢
  linear_combination (norm := abel) -h1 + h2 - h3 + h4

theorem conjInv {H : GrpStruct Hc} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (φ ψ : GrpHom H Q) (g : Qc)
    (hψ : ∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g)) (c : H3 Q A) :
    pbMap φ c = pbMap ψ c := by
  induction c using h3ind with
  | h ω =>
    have hrel : H3Rel H A (pbCoc ψ ω) (pbCoc φ ω) := by
      refine ⟨pbCh φ (cjEta ω g), fun x y z => ?_⟩
      rw [pbCob, pbCoc_f, pbCoc_f]
      simp only [hψ]
      exact conjKey ω g (φ.toFun x) (φ.toFun y) (φ.toFun z)
    exact (Quot.sound hrel).symm

/-! ## `H³(ℤ/2, A) ≅ A[2]` -/

theorem ttt_sq {A : AbGrpStruct Ac} (ω : NormCocycle3 z2Grp A) :
    A.mul (ω.f true true true) (ω.f true true true) = A.one := by
  have h := ω.cocycle true true true true
  have e : z2Grp.mul true true = z2Grp.one := rfl
  rw [e, ω.norm2, ω.norm3, ω.norm1, A.one_mul, amulOne] at h
  exact h

theorem ttt_rel {A : AbGrpStruct Ac} {ω₁ ω₂ : NormCocycle3 z2Grp A}
    (h : H3Rel z2Grp A ω₁ ω₂) : ω₁.f true true true = ω₂.f true true true := by
  obtain ⟨η, hη⟩ := h
  have h1 := hη true true true
  have e : z2Grp.mul true true = z2Grp.one := rfl
  simp only [coboundary3, e, η.norm1, η.norm2] at h1
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
  have hz : A.one = 0 := rfl
  simp only [hm, hi, hz] at h1
  linear_combination (norm := abel) h1

theorem torsMul (A : AbGrpStruct Ac) {a b : Ac} (ha : A.mul a a = A.one)
    (hb : A.mul b b = A.one) : A.mul (A.mul a b) (A.mul a b) = A.one := by
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hz : A.one = 0 := rfl
  simp only [hm, hz] at ha hb ⊢
  linear_combination (norm := abel) ha + hb

theorem torsInv (A : AbGrpStruct Ac) {a : Ac} (ha : A.mul a a = A.one) :
    A.mul (A.inv a) (A.inv a) = A.one := by
  letI := toACG A
  have hm : ∀ u v : Ac, A.mul u v = u + v := fun _ _ => rfl
  have hi : ∀ u : Ac, A.inv u = -u := fun _ => rfl
  have hz : A.one = 0 := rfl
  simp only [hm, hi, hz] at ha ⊢
  linear_combination (norm := abel) -ha

def tGrp (A : AbGrpStruct Ac) : AbGrpStruct (TwoTorsion A) where
  mul u v := ⟨A.mul u.1 v.1, torsMul A u.2 v.2⟩
  one := ⟨A.one, A.one_mul A.one⟩
  inv u := ⟨A.inv u.1, torsInv A u.2⟩
  mul_assoc u v w := Subtype.ext (A.mul_assoc u.1 v.1 w.1)
  one_mul u := Subtype.ext (A.one_mul u.1)
  mul_comm u v := Subtype.ext (A.mul_comm u.1 v.1)
  inv_mul_cancel u := Subtype.ext (A.inv_mul_cancel u.1)

/-- The cocycle on `ℤ/2` equal to `a` at `(1,1,1)` and trivial elsewhere. -/
def zc (A : AbGrpStruct Ac) (a : Ac) (ha : A.mul a a = A.one) : NormCocycle3 z2Grp A where
  f x y z := cond (x && (y && z)) a A.one
  norm1 _ _ := rfl
  norm2 x _ := by cases x <;> rfl
  norm3 x y := by cases x <;> cases y <;> rfl
  cocycle x y z w := by
    have p1 : A.mul (A.mul A.one A.one) A.one = A.mul A.one A.one := by
      simp only [A.one_mul]
    have p2 : A.mul (A.mul A.one A.one) a = A.mul a A.one := by
      simp only [A.one_mul, amulOne]
    have p3 : A.mul (A.mul A.one a) A.one = A.mul A.one a := by
      simp only [A.one_mul, amulOne]
    have p4 : A.mul (A.mul A.one a) A.one = A.mul a A.one := by
      simp only [A.one_mul, amulOne]
    have p5 : A.mul (A.mul a A.one) A.one = A.mul A.one a := by
      simp only [A.one_mul, amulOne]
    have p6 : A.mul (A.mul a A.one) a = A.mul A.one A.one := by
      simp only [A.one_mul, amulOne, ha]
    cases x <;> cases y <;> cases z <;> cases w <;>
      first
        | exact p1 | exact p2 | exact p3 | exact p4 | exact p5 | exact p6

def toTF (A : AbGrpStruct Ac) (c : H3 z2Grp A) : TwoTorsion A :=
  @Quot.lift (NormCocycle3 z2Grp A) (H3Rel z2Grp A) (TwoTorsion A)
    (fun ω => ⟨ω.f true true true, ttt_sq ω⟩) (fun _ _ h => Subtype.ext (ttt_rel h)) c

def ofT (A : AbGrpStruct Ac) (a : TwoTorsion A) : H3 z2Grp A :=
  Quot.mk (H3Rel z2Grp A) (zc A a.1 a.2)

theorem toT_mul (A : AbGrpStruct Ac) (a b : H3 z2Grp A) :
    toTF A (h3mul z2Grp A a b) = (tGrp A).mul (toTF A a) (toTF A b) := by
  induction a using h3ind with
  | h ω₁ =>
    induction b using h3ind with
    | h ω₂ => exact Subtype.ext rfl

theorem ofT_mul (A : AbGrpStruct Ac) (a b : TwoTorsion A) :
    ofT A ((tGrp A).mul a b) = h3mul z2Grp A (ofT A a) (ofT A b) := by
  refine mkEq (zc A (A.mul a.1 b.1) (torsMul A a.2 b.2)) (cocMul (zc A a.1 a.2) (zc A b.1 b.2))
    (fun x y z => ?_)
  cases x <;> cases y <;> cases z <;>
    first
      | rfl
      | exact (A.one_mul A.one).symm

def toTH (A : AbGrpStruct Ac) : AbHom (h3Grp z2Grp A) (tGrp A) where
  toFun := toTF A
  map_mul := toT_mul A

def ofTH (A : AbGrpStruct Ac) : AbHom (tGrp A) (h3Grp z2Grp A) where
  toFun := ofT A
  map_mul := ofT_mul A

theorem toT_ofT (A : AbGrpStruct Ac) (a : TwoTorsion A) : toTF A (ofT A a) = a :=
  Subtype.ext rfl

theorem ofT_toT (A : AbGrpStruct Ac) (c : H3 z2Grp A) : ofT A (toTF A c) = c := by
  induction c using h3ind with
  | h ω =>
    refine mkEq (zc A (ω.f true true true) (ttt_sq ω)) ω (fun x y z => ?_)
    cases x <;> cases y <;> cases z <;>
      first
        | rfl
        | exact (ω.norm1 _ _).symm
        | exact (ω.norm2 _ _).symm
        | exact (ω.norm3 _ _).symm

theorem twoClasses (A : AbGrpStruct Ac) (ζ : Ac) (h1 : ζ ≠ A.one) (h2 : A.mul ζ ζ = A.one)
    (h3 : ∀ a : Ac, A.mul a a = A.one → a = A.one ∨ a = ζ) :
    ∃ c0 c1 : H3 z2Grp A, c0 ≠ c1 ∧ ∀ c : H3 z2Grp A, c = c0 ∨ c = c1 := by
  refine ⟨ofT A ⟨A.one, A.one_mul A.one⟩, ofT A ⟨ζ, h2⟩, ?_, ?_⟩
  · intro h
    exact h1 (congrArg (fun c => (toTF A c).1) h).symm
  · intro c
    rcases h3 (toTF A c).1 (toTF A c).2 with hc | hc
    · left
      exact (ofT_toT A c).symm.trans (congrArg (ofT A) (Subtype.ext hc))
    · right
      exact (ofT_toT A c).symm.trans (congrArg (ofT A) (Subtype.ext hc))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_104127.main := by
  refine ⟨?_, ?_⟩
  · intro Hc Qc Ac H Q A
    exact ⟨Sol.h3Grp Q A, Sol.h3Grp H A, fun φ => Sol.pbHom A φ,
      fun ω₁ ω₂ => ⟨Sol.cocMul ω₁ ω₂, fun _ _ _ => rfl, rfl⟩,
      fun ω₁ ω₂ => ⟨Sol.cocMul ω₁ ω₂, fun _ _ _ => rfl, rfl⟩,
      fun φ ω => ⟨Sol.pbCoc φ ω, fun _ _ _ => rfl, rfl⟩,
      fun φ ψ g hψ c => Sol.conjInv φ ψ g hψ c⟩
  · intro Ac A
    exact ⟨Sol.h3Grp OMA.S_mo_104127.z2Grp A, Sol.tGrp A, Sol.toTH A, Sol.ofTH A,
      fun _ _ => rfl, rfl, fun _ => rfl, Sol.ofT_toT A, Sol.toT_ofT A,
      fun ζ h1 h2 h3 => Sol.twoClasses A ζ h1 h2 h3⟩
