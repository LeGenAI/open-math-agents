import OMAStatements.S_mo_366928
import Mathlib

open OMA.S_mo_366928
open scoped DirectSum TensorProduct

namespace Sol
noncomputable section

/-! 0. Linear structure on the graded pieces, casts, flexible actions -/

section Infra
variable {k : Type} [Field k]

instance gvZero (G : GradedVect k) (p : ℤ) : Zero (G.V p) := ⟨G.zero⟩
instance gvAdd (G : GradedVect k) (p : ℤ) : Add (G.V p) := ⟨G.add⟩
instance gvNeg (G : GradedVect k) (p : ℤ) : Neg (G.V p) := ⟨G.neg⟩

instance gvACG (G : GradedVect k) (p : ℤ) : AddCommGroup (G.V p) where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun x => (G.add_comm x G.zero).trans (G.zero_add x)
  neg_add_cancel := fun x => (G.add_comm (G.neg x) x).trans (G.add_neg_cancel x)
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub := fun x y => G.add x (G.neg y)
  sub_eq_add_neg := fun _ _ => rfl

instance gvMod (G : GradedVect k) (p : ℤ) : Module k (G.V p) where
  smul := G.smul
  one_smul := G.one_smul
  mul_smul := G.smul_smul
  smul_zero := fun c => by
    have h : (G.smul c G.zero : G.V p) + G.smul c G.zero = G.smul c G.zero + 0 := by
      show G.add (G.smul c G.zero) (G.smul c G.zero) = G.add (G.smul c G.zero) G.zero
      rw [← G.smul_add, G.zero_add, G.add_comm, G.zero_add]
    exact add_left_cancel h
  smul_add := G.smul_add
  add_smul := G.add_smul
  zero_smul := fun x => by
    have h : (G.smul 0 x : G.V p) + G.smul 0 x = G.smul 0 x + 0 := by
      show G.add (G.smul 0 x) (G.smul 0 x) = G.add (G.smul 0 x) G.zero
      rw [← G.add_smul, add_zero, G.add_comm, G.zero_add]
    exact add_left_cancel h

theorem add_def (G : GradedVect k) {p : ℤ} (x y : G.V p) : G.add x y = x + y := rfl
theorem zero_def (G : GradedVect k) {p : ℤ} : (G.zero : G.V p) = 0 := rfl
theorem neg_def (G : GradedVect k) {p : ℤ} (x : G.V p) : G.neg x = -x := rfl
theorem smul_def (G : GradedVect k) {p : ℤ} (c : k) (x : G.V p) : G.smul c x = c • x := rfl

/-- Transport along an equality of degrees, as a linear map. -/
def castL (G : GradedVect k) {p p' : ℤ} (h : p = p') : G.V p →ₗ[k] G.V p' where
  toFun x := h ▸ x
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl

theorem castL_apply (G : GradedVect k) {p p' : ℤ} (h : p = p') (x : G.V p) :
    castL G h x = h ▸ x := rfl
theorem castL_rfl (G : GradedVect k) {p : ℤ} (h : p = p) (x : G.V p) : castL G h x = x := rfl
theorem rec_castL (G : GradedVect k) {a b : ℤ} (h : a = b) (y : G.V a) :
    (h ▸ y : G.V b) = castL G h y := rfl

theorem castL_castL (G : GradedVect k) {p p' p'' : ℤ} (h : p = p') (h' : p' = p'') (x : G.V p) :
    castL G h' (castL G h x) = castL G (h.trans h') x := by
  subst h; subst h'; rfl

/-- The action with a flexible target degree. -/
def actF {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (a : A.V p) (x : N.V q) :
    N.V e := h ▸ N.act a x

theorem actF_rfl {A : DGAlg k} (N : DGMod A) {p q : ℤ} (a : A.V p) (x : N.V q) :
    actF N rfl a x = N.act a x := rfl
theorem actF_eq_castL {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (a : A.V p)
    (x : N.V q) : actF N h a x = castL N.toGradedVect h (N.act a x) := rfl
theorem castL_actF {A : DGAlg k} (N : DGMod A) {p q e e' : ℤ} (h : p + q = e) (h' : e = e')
    (a : A.V p) (x : N.V q) :
    castL N.toGradedVect h' (actF N h a x) = actF N (h.trans h') a x := by
  subst h'; rfl
theorem actF_castA {A : DGAlg k} (N : DGMod A) {p p' q e : ℤ} (h0 : p = p') (h : p' + q = e)
    (h' : p + q = e) (a : A.V p) (x : N.V q) :
    actF N h (castL A.toGradedVect h0 a) x = actF N h' a x := by
  subst h0; rfl
theorem actF_castN {A : DGAlg k} (N : DGMod A) {p q q' e : ℤ} (h0 : q = q') (h : p + q' = e)
    (h' : p + q = e) (a : A.V p) (x : N.V q) :
    actF N h a (castL N.toGradedVect h0 x) = actF N h' a x := by
  subst h0; rfl
theorem actF_assoc {A : DGAlg k} (N : DGMod A) {p p' q e e' : ℤ} (h1 : p + p' + q = e)
    (h2 : p + e' = e) (h3 : p' + q = e') (a : A.V p) (b : A.V p') (x : N.V q) :
    actF N h1 (A.mul a b) x = actF N h2 a (actF N h3 b x) := by
  subst h3; subst h2; exact N.act_assoc a b x
theorem actF_one {A : DGAlg k} (N : DGMod A) {q : ℤ} (h : 0 + q = q) (x : N.V q) :
    actF N h A.one x = x := N.one_act x
theorem d_actF {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (h1 : p + 1 + q = e + 1)
    (h2 : p + (q + 1) = e + 1) (a : A.V p) (x : N.V q) :
    N.d (actF N h a x) =
      actF N h1 (A.d a) x + (OMA.S_mo_366928.sign p : k) • actF N h2 a (N.d x) := by
  subst h; exact N.d_act a x
theorem d_castL {A : DGAlg k} (N : DGMod A) {q q' : ℤ} (h : q = q') (x : N.V q) :
    N.d (castL N.toGradedVect h x) = castL N.toGradedVect (congrArg (· + 1) h) (N.d x) := by
  subst h; rfl

/-- Bilinear packaging of the structure maps. -/
def mulL (A : DGAlg k) (p q : ℤ) : A.V p →ₗ[k] A.V q →ₗ[k] A.V (p + q) :=
  LinearMap.mk₂ k (fun a b => A.mul a b) (fun a b c => A.mul_add_left a b c)
    (fun c a b => A.mul_smul_left c a b) (fun a b c => A.mul_add_right a b c)
    (fun c a b => A.mul_smul_right c a b)

def dAL (A : DGAlg k) (p : ℤ) : A.V p →ₗ[k] A.V (p + 1) where
  toFun x := A.d x
  map_add' x y := A.d_add x y
  map_smul' c x := A.d_smul c x

def actL {A : DGAlg k} (N : DGMod A) (p q : ℤ) : A.V p →ₗ[k] N.V q →ₗ[k] N.V (p + q) :=
  LinearMap.mk₂ k (fun a x => N.act a x) (fun a b x => N.act_add_left a b x)
    (fun c a x => N.act_smul_left c a x) (fun a x y => N.act_add_right a x y)
    (fun c a x => N.act_smul_right c a x)

def dL {A : DGAlg k} (N : DGMod A) (q : ℤ) : N.V q →ₗ[k] N.V (q + 1) where
  toFun x := N.d x
  map_add' x y := N.d_add x y
  map_smul' c x := N.d_smul c x

theorem actF_add_left {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (a b : A.V p)
    (x : N.V q) : actF N h (a + b) x = actF N h a x + actF N h b x := by
  subst h; exact N.act_add_left a b x
theorem actF_add_right {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (a : A.V p)
    (x y : N.V q) : actF N h a (x + y) = actF N h a x + actF N h a y := by
  subst h; exact N.act_add_right a x y
theorem actF_smul_left {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (c : k)
    (a : A.V p) (x : N.V q) : actF N h (c • a) x = c • actF N h a x := by
  subst h; exact N.act_smul_left c a x
theorem actF_smul_right {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (c : k)
    (a : A.V p) (x : N.V q) : actF N h a (c • x) = c • actF N h a x := by
  subst h; exact N.act_smul_right c a x
theorem actF_zero_left {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (x : N.V q) :
    actF N h (0 : A.V p) x = 0 := by
  have := actF_smul_left N h (0 : k) 0 x
  rwa [zero_smul, zero_smul] at this
theorem actF_zero_right {A : DGAlg k} (N : DGMod A) {p q e : ℤ} (h : p + q = e) (a : A.V p) :
    actF N h a (0 : N.V q) = 0 := by
  have := actF_smul_right N h (0 : k) a 0
  rwa [zero_smul, zero_smul] at this

/-- Morphisms commute with casts and flexible actions. -/
theorem hom_castL {A : DGAlg k} {N N' : DGMod A} (f : DGModHom N N') {q q' : ℤ} (h : q = q')
    (x : N.V q) : f.f (castL N.toGradedVect h x) = castL N'.toGradedVect h (f.f x) := by
  subst h; rfl
theorem hom_actF {A : DGAlg k} {N N' : DGMod A} (f : DGModHom N N') {p q e : ℤ} (h : p + q = e)
    (a : A.V p) (x : N.V q) : f.f (actF N h a x) = actF N' h a (f.f x) := by
  subst h; exact f.map_act a x
theorem hom_zero {A : DGAlg k} {N N' : DGMod A} (f : DGModHom N N') {q : ℤ} :
    f.f (0 : N.V q) = 0 := by
  have := f.map_smul (0 : k) (0 : N.V q)
  rwa [smul_def, smul_def, zero_smul, zero_smul] at this

theorem d_eq_dL {A : DGAlg k} (N : DGMod A) {q : ℤ} (x : N.V q) : N.d x = dL N q x := rfl

theorem d_neg {A : DGAlg k} (N : DGMod A) {q : ℤ} (y : N.V q) : N.d (N.neg y) = N.neg (N.d y) :=
  map_neg (dL N q) y

/-- a morphism as a linear map in each degree -/
def homL {A : DGAlg k} {N N' : DGMod A} (f : DGModHom N N') (q : ℤ) : N.V q →ₗ[k] N'.V q where
  toFun x := f.f x
  map_add' x y := f.map_add x y
  map_smul' c x := f.map_smul c x

theorem hom_eq_homL {A : DGAlg k} {N N' : DGMod A} (f : DGModHom N N') {q : ℤ} (x : N.V q) :
    f.f x = homL f q x := rfl

theorem hom_neg {A : DGAlg k} {N N' : DGMod A} (f : DGModHom N N') {q : ℤ} (y : N.V q) :
    f.f (N.neg y) = N'.neg (f.f y) := map_neg (homL f q) y

theorem act_sum {A : DGAlg k} (N : DGMod A) {q d : ℤ} (a : A.V q) {r : ℕ} (f : Fin r → N.V d) :
    N.act a (∑ j, f j) = ∑ j, N.act a (f j) := map_sum (actL N q d a) f Finset.univ

/-- The custom finite sum is the Finset sum. -/
theorem finSum_eq_sum (G : GradedVect k) {d : ℤ} {r : ℕ} (f : Fin r → G.V d) :
    finSum G f = ∑ j, f j := by
  induction r with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih => rw [Fin.sum_univ_succ, ← ih]; rfl

theorem sign_add (p q : ℤ) :
    (OMA.S_mo_366928.sign (p + q) : k) = OMA.S_mo_366928.sign p * OMA.S_mo_366928.sign q := by
  unfold OMA.S_mo_366928.sign
  split_ifs <;> first | (exfalso; omega) | simp
theorem sign_succ (p : ℤ) :
    (OMA.S_mo_366928.sign (p + 1) : k) = - OMA.S_mo_366928.sign p := by
  unfold OMA.S_mo_366928.sign
  split_ifs <;> first | (exfalso; omega) | simp
theorem sign_mul_self (p : ℤ) :
    (OMA.S_mo_366928.sign p : k) * OMA.S_mo_366928.sign p = 1 := by
  unfold OMA.S_mo_366928.sign
  split_ifs <;> simp

theorem sign_zero : (OMA.S_mo_366928.sign 0 : k) = 1 := by
  unfold OMA.S_mo_366928.sign
  simp

end Infra

/-! 1. The two-sided bar resolution `B(A, A, M) = A ⊗ V`

Levels: `T base = M`, `T (up l) = ↓(A ⊗ T l)`; `V = ⨁ T l`, `B = A ⊗ V`. -/

inductive Lv : Type
  | base : Lv
  | up : Lv → Lv
  deriving DecidableEq

section Bar
variable {k : Type} [Field k] (A : DGAlg k) (M : DGMod A)

abbrev Idx (d : ℤ) : Type := {pq : ℤ × ℤ // pq.1 + pq.2 = d}

abbrev T (l : Lv) : ℤ → ModuleCat.{0} k :=
  Lv.rec (motive := fun _ => ℤ → ModuleCat.{0} k)
    (fun q => ModuleCat.of k (M.V q))
    (fun _ Tl q => ModuleCat.of k (⨁ (i : Idx (q + 1)), A.V i.1.1 ⊗[k] (Tl i.1.2).carrier)) l

abbrev VV (q : ℤ) : Type := ⨁ (l : Lv), (T A M l q).carrier

abbrev BB (d : ℤ) : Type := ⨁ (i : Idx d), A.V i.1.1 ⊗[k] VV A M i.1.2

variable {A M}

/-- pure tensor `a ⊗ v` in a chosen total degree -/
def tB {p q d : ℤ} (h : p + q = d) : A.V p →ₗ[k] VV A M q →ₗ[k] BB A M d :=
  (TensorProduct.mk k (A.V p) (VV A M q)).compr₂
    (DirectSum.lof k (Idx d) (fun i => A.V i.1.1 ⊗[k] VV A M i.1.2) ⟨(p, q), h⟩)

def inV (l : Lv) (q : ℤ) : (T A M l q).carrier →ₗ[k] VV A M q :=
  DirectSum.lof k Lv (fun l => (T A M l q).carrier) l

def inM (q : ℤ) : M.V q →ₗ[k] VV A M q := inV Lv.base q

def proj0 (q : ℤ) : VV A M q →ₗ[k] M.V q :=
  DirectSum.component k Lv (fun l => (T A M l q).carrier) Lv.base

/-- pure tensor `a ⊗ y` in level `up l` -/
def tT {l : Lv} {p r q : ℤ} (h : p + r = q + 1) :
    A.V p →ₗ[k] (T A M l r).carrier →ₗ[k] (T A M (Lv.up l) q).carrier :=
  (TensorProduct.mk k (A.V p) (T A M l r).carrier).compr₂
    (DirectSum.lof k (Idx (q + 1)) (fun i => A.V i.1.1 ⊗[k] (T A M l i.1.2).carrier) ⟨(p, r), h⟩)

/-- left action of `A` on `B` -/
def actB {p e e' : ℤ} (h : p + e = e') : A.V p →ₗ[k] BB A M e →ₗ[k] BB A M e' :=
  (DirectSum.toModule k (Idx e) (A.V p →ₗ[k] BB A M e') (fun i =>
    (((LinearMap.rTensorHom (VV A M i.1.2)) ∘ₗ (mulL A p i.1.1)).compr₂
      (DirectSum.lof k (Idx e') (fun j => A.V j.1.1 ⊗[k] VV A M j.1.2)
        ⟨(p + i.1.1, i.1.2), by have := i.2; omega⟩)).flip)).flip

/-- augmentation `a ⊗ v ↦ a · v₀` -/
def epsB (d : ℤ) : BB A M d →ₗ[k] M.V d :=
  DirectSum.toModule k (Idx d) (M.V d) (fun i =>
    TensorProduct.lift (((actL M i.1.1 i.1.2).compl₂ (proj0 (A := A) i.1.2)).compr₂
      (castL M.toGradedVect i.2)))

/-- the `k`-linear section `m ↦ 1 ⊗ m` -/
def iotaB (q : ℤ) : M.V q →ₗ[k] BB A M q := (tB (A := A) (M := M) (zero_add q) A.one) ∘ₗ (inM q)

/-- `a ⊗ v ↦ ↓(a ⊗ v) ∈ V` -/
def JB {d q : ℤ} (h : d = q + 1) : BB A M d →ₗ[k] VV A M q :=
  DirectSum.toModule k (Idx d) (VV A M q) (fun i =>
    (DirectSum.toModule k Lv (VV A M q) (fun l =>
        (inV (Lv.up l) q) ∘ₗ
          (DirectSum.lof k (Idx (q + 1)) (fun j => A.V j.1.1 ⊗[k] (T A M l j.1.2).carrier)
            ⟨i.1, by have := i.2; omega⟩)))
      ∘ₗ (TensorProduct.directSumRight k k (A.V i.1.1) (fun l => (T A M l i.1.2).carrier)).toLinearMap)

/-- contracting homotopy `x ↦ 1 ⊗ ↓x` -/
def sB {d q : ℤ} (h : d = q + 1) : BB A M d →ₗ[k] BB A M q :=
  (tB (A := A) (M := M) (zero_add q) A.one) ∘ₗ (JB h)

/-- `a ⊗ y ↦ a ⊗ y` from level `l` into `B` -/
def bB {l : Lv} {q : ℤ} (i : Idx q) : A.V i.1.1 ⊗[k] (T A M l i.1.2).carrier →ₗ[k] BB A M q :=
  TensorProduct.lift ((tB (A := A) (M := M) i.2).compl₂ (inV (A := A) (M := M) l i.1.2))

/-- `D(a ⊗ y)` computed from a given `E` on level `l` -/
def dB1 {l : Lv} {q : ℤ} (i : Idx q) (e : (T A M l i.1.2).carrier →ₗ[k] BB A M (i.1.2 + 1)) :
    A.V i.1.1 ⊗[k] (T A M l i.1.2).carrier →ₗ[k] BB A M (q + 1) :=
  TensorProduct.lift (((tB (A := A) (M := M) (p := i.1.1 + 1) (q := i.1.2) (d := q + 1)
      (by have := i.2; omega)).compl₂ (inV (A := A) (M := M) l i.1.2)).comp (dAL A i.1.1))
  + (OMA.S_mo_366928.sign i.1.1 : k) •
      TensorProduct.lift ((actB (A := A) (M := M) (p := i.1.1) (e := i.1.2 + 1) (e' := q + 1)
        (by have := i.2; omega)).compl₂ e)

/-- one recursion step: `E(↓b) = b - ι ε b - s (D b)` -/
def stepB {l : Lv} {q : ℤ} (i : Idx (q + 1))
    (e : (T A M l i.1.2).carrier →ₗ[k] BB A M (i.1.2 + 1)) :
    A.V i.1.1 ⊗[k] (T A M l i.1.2).carrier →ₗ[k] BB A M (q + 1) :=
  bB i - (iotaB (A := A) (M := M) (q + 1)) ∘ₗ (epsB (A := A) (M := M) (q + 1)) ∘ₗ bB i
    - (sB (A := A) (M := M) (d := q + 1 + 1) (q := q + 1) rfl) ∘ₗ dB1 i e

/-- `E(t) = D(1 ⊗ t)` on level `l` -/
def Elev : (l : Lv) → (q : ℤ) → ((T A M l q).carrier →ₗ[k] BB A M (q + 1))
  | Lv.base, q => (iotaB (A := A) (M := M) (q + 1)).comp (dL M q)
  | Lv.up l, q => DirectSum.toModule k (Idx (q + 1)) (BB A M (q + 1))
      (fun i => stepB i (Elev l i.1.2))

def EV (q : ℤ) : VV A M q →ₗ[k] BB A M (q + 1) :=
  DirectSum.toModule k Lv (BB A M (q + 1)) (fun l => Elev l q)

/-- the bar differential `D(a ⊗ t) = da ⊗ t + (-1)^|a| a · E(t)` -/
def DB {d d' : ℤ} (h : d + 1 = d') : BB A M d →ₗ[k] BB A M d' :=
  DirectSum.toModule k (Idx d) (BB A M d') (fun i =>
    TensorProduct.lift ((tB (A := A) (M := M) (p := i.1.1 + 1) (q := i.1.2) (d := d')
        (by have := i.2; omega)).comp (dAL A i.1.1))
    + (OMA.S_mo_366928.sign i.1.1 : k) •
      TensorProduct.lift ((actB (A := A) (M := M) (p := i.1.1) (e := i.1.2 + 1) (e' := d')
          (by have := i.2; omega)).compl₂ (EV (A := A) (M := M) i.1.2)))

end Bar

/-! Generators, evaluation lemmas -/

section BarLemmas
variable {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}

theorem VV_ext {X : Type} [AddCommGroup X] [Module k X] {q : ℤ} {f g : VV A M q →ₗ[k] X}
    (H : ∀ (l : Lv) (y : (T A M l q).carrier), f (inV l q y) = g (inV l q y)) : f = g :=
  DirectSum.linearMap_ext k (fun l => LinearMap.ext (fun y => H l y))

theorem BB_ext {X : Type} [AddCommGroup X] [Module k X] {d : ℤ} {f g : BB A M d →ₗ[k] X}
    (H : ∀ (p q : ℤ) (h : p + q = d) (l : Lv) (a : A.V p) (y : (T A M l q).carrier),
      f (tB h a (inV l q y)) = g (tB h a (inV l q y))) : f = g := by
  apply DirectSum.linearMap_ext k
  rintro ⟨⟨p, q⟩, h⟩
  apply TensorProduct.ext'
  intro a v
  have hv : ∀ v : VV A M q, f (tB h a v) = g (tB h a v) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of l y => exact H p q h l a y
    | add x y hx hy => simp only [map_add, hx, hy]
  exact hv v

theorem Tup_ext {X : Type} [AddCommGroup X] [Module k X] {l : Lv} {q : ℤ}
    {f g : (T A M (Lv.up l) q).carrier →ₗ[k] X}
    (H : ∀ (p r : ℤ) (h : p + r = q + 1) (a : A.V p) (y : (T A M l r).carrier),
      f (tT h a y) = g (tT h a y)) : f = g := by
  apply DirectSum.linearMap_ext k
  rintro ⟨⟨p, r⟩, h⟩
  apply TensorProduct.ext'
  intro a y
  exact H p r h a y

theorem actB_tB {p p' q e e' : ℤ} (h : p + e = e') (h' : p' + q = e) (h'' : p + p' + q = e')
    (a : A.V p) (a' : A.V p') (v : VV A M q) :
    actB h a (tB h' a' v) = tB h'' (A.mul a a') v := by
  subst h'
  simp [actB, tB, mulL]

theorem epsB_tB {p q d : ℤ} (h : p + q = d) (a : A.V p) (v : VV A M q) :
    epsB d (tB h a v) = actF M h a (proj0 q v) := by
  simp [epsB, tB, actL, actF_eq_castL]

theorem proj0_inM (q : ℤ) (m : M.V q) : proj0 q (inM (A := A) q m) = m := by
  simp [proj0, inM, inV]

theorem proj0_inV_up (l : Lv) (q : ℤ) (y : (T A M (Lv.up l) q).carrier) :
    proj0 q (inV (Lv.up l) q y) = 0 := by
  simp [proj0, inV, DirectSum.component.of]

theorem EV_inV (l : Lv) (q : ℤ) (y : (T A M l q).carrier) : EV q (inV l q y) = Elev l q y := by
  simp [EV, inV]

theorem Elev_base (q : ℤ) (m : M.V q) : Elev (A := A) Lv.base q m = iotaB (q + 1) (M.d m) := rfl

theorem iotaB_def (q : ℤ) (m : M.V q) : iotaB q m = tB (A := A) (zero_add q) A.one (inM q m) := rfl

theorem sB_tB {p q d q' : ℤ} (h : d = q' + 1) (h' : p + q = d) (l : Lv) (a : A.V p)
    (y : (T A M l q).carrier) :
    sB h (tB h' a (inV l q y)) =
      tB (zero_add q') A.one (inV (Lv.up l) q' (tT (by omega) a y)) := by
  subst h'
  simp only [sB, JB, tB, LinearMap.comp_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    DirectSum.toModule_lof, LinearEquiv.coe_coe]
  rw [show (inV l q y : VV A M q) = DirectSum.lof k Lv (fun l => (T A M l q).carrier) l y from rfl,
    TensorProduct.directSumRight_tmul_lof, DirectSum.toModule_lof]
  rfl

theorem DB_tB {p q d d' : ℤ} (h : d + 1 = d') (h' : p + q = d) (a : A.V p) (v : VV A M q) :
    DB h (tB h' a v) = tB (by omega : p + 1 + q = d') (A.d a) v
      + (OMA.S_mo_366928.sign p : k) • actB (by omega : p + (q + 1) = d') a (EV q v) := by
  subst h'
  simp only [DB, tB, LinearMap.compr₂_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
    LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearMap.compl₂_apply]
  rfl

theorem Elev_up {l : Lv} {p r q : ℤ} (h : p + r = q + 1) (a : A.V p) (y : (T A M l r).carrier) :
    Elev (Lv.up l) q (tT h a y) = tB h a (inV l r y)
      - iotaB (q + 1) (epsB (q + 1) (tB h a (inV l r y)))
      - sB rfl (DB rfl (tB h a (inV l r y))) := by
  rw [DB_tB rfl h, EV_inV]
  simp only [Elev, tT, stepB, bB, dB1, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    DirectSum.toModule_lof, LinearMap.sub_apply, LinearMap.comp_apply, TensorProduct.lift.tmul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₂_apply]
  rfl

/-! Structural identities of the bar construction -/

theorem tB_castA {p p' q d : ℤ} (h0 : p = p') (h : p' + q = d) (h' : p + q = d) (a : A.V p)
    (v : VV A M q) : tB h (castL A.toGradedVect h0 a) v = tB h' a v := by
  subst h0; rfl


theorem actB_assoc {p p' e e' e'' : ℤ} (h1 : p + p' + e = e'') (h2 : p + e' = e'')
    (h3 : p' + e = e') (a : A.V p) (b : A.V p') (x : BB A M e) :
    actB h1 (A.mul a b) x = actB h2 a (actB h3 b x) := by
  have key : actB (M := M) h1 (A.mul a b) = (actB h2 a).comp (actB h3 b) := by
    apply BB_ext
    intro p₀ q h0 l c y
    rw [LinearMap.comp_apply, actB_tB h3 h0 (by omega : p' + p₀ + q = e'),
      actB_tB h2 (by omega : p' + p₀ + q = e') (by omega : p + (p' + p₀) + q = e''),
      actB_tB h1 h0 (by omega : p + p' + p₀ + q = e''),
      ← tB_castA (Int.add_assoc p p' p₀) (by omega : p + (p' + p₀) + q = e'')
        (by omega : p + p' + p₀ + q = e'') (A.mul (A.mul a b) c)]
    have e1 : castL A.toGradedVect (Int.add_assoc p p' p₀) (A.mul (A.mul a b) c) =
        A.mul a (A.mul b c) := A.mul_assoc a b c
    rw [e1]
  exact LinearMap.congr_fun key x

theorem actB_one {e : ℤ} (h : 0 + e = e) (x : BB A M e) : actB h A.one x = x := by
  have key : actB (M := M) h A.one = LinearMap.id := by
    apply BB_ext
    intro p q h' l a y
    rw [actB_tB h h' (by omega), LinearMap.id_apply,
      ← tB_castA (Int.zero_add p) h' (by omega) (A.mul A.one a)]
    have e1 : castL A.toGradedVect (Int.zero_add p) (A.mul A.one a) = a := A.one_mul a
    rw [e1]
  exact LinearMap.congr_fun key x

theorem DB_actB {p e e' f e'' : ℤ} (h' : p + e = e') (h : e' + 1 = f) (h1 : p + 1 + e = f)
    (h3 : e + 1 = e'') (h2 : p + e'' = f) (a : A.V p) (x : BB A M e) :
    DB h (actB h' a x) =
      actB h1 (A.d a) x + (OMA.S_mo_366928.sign p : k) • actB h2 a (DB h3 x) := by
  have key : (DB (A := A) (M := M) h).comp (actB h' a) =
      actB h1 (A.d a) + (OMA.S_mo_366928.sign p : k) • (actB h2 a).comp (DB h3) := by
    apply BB_ext
    intro p' q h0 l b y
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rw [actB_tB h' h0 (by omega : p + p' + q = e'), DB_tB h (by omega : p + p' + q = e'),
      DB_tB h3 h0, map_add, map_smul, actB_tB h1 h0 (by omega : p + 1 + p' + q = f),
      actB_tB h2 (by omega : p' + 1 + q = e'') (by omega : p + (p' + 1) + q = f),
      ← actB_assoc (by omega : p + p' + (q + 1) = f) h2 (by omega : p' + (q + 1) = e'') a b,
      sign_add, smul_add, smul_smul]
    have e2 : tB (by omega : p + p' + 1 + q = f) (A.d (A.mul a b)) (inV l q y) =
        tB (by omega : p + 1 + p' + q = f) (A.mul (A.d a) b) (inV l q y) +
        (OMA.S_mo_366928.sign p : k) •
          tB (by omega : p + (p' + 1) + q = f) (A.mul a (A.d b)) (inV l q y) := by
      rw [A.d_mul a b, add_def, smul_def, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply]
      congr 1
      · exact tB_castA _ _ _ _ _
      · congr 1
        exact tB_castA _ _ _ _ _
    rw [e2, add_assoc]
  exact LinearMap.congr_fun key x

theorem epsB_actB {p e e' : ℤ} (h : p + e = e') (a : A.V p) (x : BB A M e) :
    epsB e' (actB h a x) = actF M h a (epsB e x) := by
  have key : (epsB (A := A) (M := M) e').comp (actB h a) =
      (castL M.toGradedVect h).comp ((actL M p e a).comp (epsB e)) := by
    apply BB_ext
    intro p' q h' l b y
    simp only [LinearMap.comp_apply]
    rw [actB_tB h h' (by omega : p + p' + q = e'), epsB_tB, epsB_tB,
      actF_assoc M _ h h' a b]
    rfl
  exact LinearMap.congr_fun key x

theorem epsB_iotaB (q : ℤ) (m : M.V q) : epsB q (iotaB (A := A) q m) = m := by
  rw [iotaB_def, epsB_tB, proj0_inM]
  exact actF_one M _ m

theorem epsB_sB {d q : ℤ} (h : d = q + 1) (x : BB A M d) : epsB q (sB h x) = 0 := by
  have key : (epsB q).comp (sB (A := A) (M := M) h) = 0 := by
    apply BB_ext
    intro p r h' l a y
    rw [LinearMap.comp_apply, sB_tB h h' l a y, epsB_tB, proj0_inV_up, LinearMap.zero_apply]
    exact actF_zero_right M _ A.one
  exact LinearMap.congr_fun key x

theorem epsB_EV (q : ℤ) (v : VV A M q) : epsB (q + 1) (EV q v) = M.d (proj0 q v) := by
  have key : (epsB (A := A) (M := M) (q + 1)).comp (EV q) = (dL M q).comp (proj0 q) := by
    apply VV_ext
    intro l y
    simp only [LinearMap.comp_apply]
    rw [EV_inV]
    cases l with
    | base =>
      rw [Elev_base, epsB_iotaB, show (inV Lv.base q y : VV A M q) = inM q y from rfl, proj0_inM]
      rfl
    | up l =>
      rw [proj0_inV_up, map_zero]
      have k2 : (epsB (A := A) (M := M) (q + 1)).comp (Elev (Lv.up l) q) = 0 := by
        apply Tup_ext
        intro p r h a z
        rw [LinearMap.comp_apply, Elev_up, map_sub, map_sub, epsB_iotaB, epsB_sB, sub_self,
          sub_zero, LinearMap.zero_apply]
      exact LinearMap.congr_fun k2 y
  exact LinearMap.congr_fun key v

theorem epsB_DB {d d' : ℤ} (h : d + 1 = d') (x : BB A M d) :
    epsB d' (DB h x) = castL M.toGradedVect h (M.d (epsB d x)) := by
  subst h
  have key : (epsB (A := A) (M := M) (d + 1)).comp (DB rfl) = (dL M d).comp (epsB d) := by
    apply BB_ext
    intro p q h0 l a y
    simp only [LinearMap.comp_apply]
    rw [DB_tB, map_add, map_smul, epsB_tB, epsB_actB, epsB_EV, epsB_tB]
    exact (d_actF M h0 _ _ a _).symm
  exact LinearMap.congr_fun key x

theorem DB_iotaB {q q' : ℤ} (h : q + 1 = q') (m : M.V q) :
    DB h (iotaB (A := A) q m) = iotaB q' (castL M.toGradedVect h (M.d m)) := by
  subst h
  rw [iotaB_def, DB_tB, A.d_one, zero_def, map_zero, LinearMap.zero_apply, zero_add, sign_zero,
    one_smul, show (inM q m : VV A M q) = inV Lv.base q m from rfl, EV_inV, Elev_base, actB_one,
    castL_rfl]

theorem contract {d q d' : ℤ} (h1 : q + 1 = d) (h2 : d = q + 1) (h3 : d' = d + 1)
    (h4 : d + 1 = d') (x : BB A M d) :
    DB h1 (sB h2 x) + sB h3 (DB h4 x) = x - iotaB d (epsB d x) := by
  subst h1; subst h3
  have key : (DB (A := A) (M := M) (d := q) (d' := q + 1) rfl).comp (sB h2) +
      (sB (rfl : q + 1 + 1 = q + 1 + 1)).comp (DB h4) =
      LinearMap.id - (iotaB (q + 1)).comp (epsB (q + 1)) := by
    apply BB_ext
    intro p r h0 l a y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [sB_tB h2 h0 l a y, DB_tB rfl (zero_add q), A.d_one, zero_def, map_zero,
      LinearMap.zero_apply, zero_add, sign_zero, one_smul, EV_inV, Elev_up (by omega : p + r = q + 1) a y,
      actB_one]
    abel
  exact LinearMap.congr_fun key x

theorem DB_DB_tB {p q d d' d'' : ℤ} (h' : p + q = d) (h : d + 1 = d') (h'' : d' + 1 = d'')
    (h2 : p + (q + 1 + 1) = d'') (a : A.V p) (v : VV A M q) :
    DB h'' (DB h (tB h' a v)) = actB h2 a (DB rfl (EV q v)) := by
  rw [DB_tB h h', map_add, map_smul, DB_tB h'' (by omega : p + 1 + q = d'),
    DB_actB (by omega : p + (q + 1) = d') h'' (by omega : p + 1 + (q + 1) = d'') rfl h2,
    A.d_sq, zero_def, map_zero, LinearMap.zero_apply, zero_add, sign_succ, smul_add, smul_smul,
    sign_mul_self, one_smul, ← add_assoc, ← add_smul, neg_add_cancel, zero_smul, zero_add]

theorem DB_EV {q d : ℤ} (h : q + 1 + 1 = d) (v : VV A M q) : DB h (EV q v) = 0 := by
  subst h
  have key : ∀ (l : Lv) (q : ℤ) (y : (T A M l q).carrier),
      DB (A := A) (M := M) (rfl : q + 1 + 1 = q + 1 + 1) (Elev l q y) = 0 := by
    intro l
    induction l with
    | base =>
      intro q y
      rw [Elev_base, DB_iotaB, M.d_sq, castL_rfl, zero_def, map_zero]
    | up l ih =>
      intro q y
      have k2 : (DB (A := A) (M := M) (rfl : q + 1 + 1 = q + 1 + 1)).comp (Elev (Lv.up l) q) = 0 := by
        apply Tup_ext
        intro p r h a z
        rw [LinearMap.comp_apply, Elev_up, map_sub, map_sub, LinearMap.zero_apply]
        have c1 := contract (A := A) (M := M) (d := q + 1 + 1) (q := q + 1) (d' := q + 1 + 1 + 1)
          rfl rfl rfl rfl (DB rfl (tB h a (inV l r z)))
        rw [DB_DB_tB h rfl rfl (by omega : p + (r + 1 + 1) = q + 1 + 1 + 1), EV_inV, ih, map_zero,
          map_zero, add_zero] at c1
        rw [c1, DB_iotaB, epsB_DB]
        abel
      exact LinearMap.congr_fun k2 y
  have k3 : (DB (A := A) (M := M) (rfl : q + 1 + 1 = q + 1 + 1)).comp (EV q) = 0 := by
    apply VV_ext
    intro l y
    rw [LinearMap.comp_apply, EV_inV, key, LinearMap.zero_apply]
  exact LinearMap.congr_fun k3 v

theorem DB_DB {d d' d'' : ℤ} (h : d + 1 = d') (h' : d' + 1 = d'') (x : BB A M d) :
    DB h' (DB h x) = 0 := by
  have key : (DB (A := A) (M := M) h').comp (DB h) = 0 := by
    apply BB_ext
    intro p q h0 l a y
    rw [LinearMap.comp_apply, DB_DB_tB h0 h h' (by omega : p + (q + 1 + 1) = d''), DB_EV, map_zero,
      LinearMap.zero_apply]
  exact LinearMap.congr_fun key x

/-! Casts and the exact shapes of the structure fields -/

theorem castB_tB {p q d d' : ℤ} (h0 : p + q = d) (h : d = d') (a : A.V p) (v : VV A M q) :
    (h ▸ tB h0 a v : BB A M d') = tB (h0.trans h) a v := by
  subst h; rfl

theorem castB_actB {p e e₁ e₂ : ℤ} (h0 : p + e = e₁) (h : e₁ = e₂) (a : A.V p) (x : BB A M e) :
    (h ▸ actB h0 a x : BB A M e₂) = actB (h0.trans h) a x := by
  subst h; rfl

theorem castB_DB {d d₁ d₂ : ℤ} (h0 : d + 1 = d₁) (h : d₁ = d₂) (x : BB A M d) :
    (h ▸ DB h0 x : BB A M d₂) = DB (h0.trans h) x := by
  subst h; rfl

theorem castB_sB {d q q' : ℤ} (h0 : d = q + 1) (h : q = q') (x : BB A M d) :
    (h ▸ sB h0 x : BB A M q') = sB (h0.trans (congrArg (· + 1) h)) x := by
  subst h; rfl

theorem actAssocField {p q r : ℤ} (a : A.V p) (b : A.V q) (x : BB A M r) :
    ((Int.add_assoc p q r) ▸ actB rfl (A.mul a b) x : BB A M (p + (q + r))) =
      actB rfl a (actB rfl b x) := by
  rw [castB_actB]; exact actB_assoc _ _ _ a b x

theorem oneActField {p : ℤ} (x : BB A M p) :
    ((Int.zero_add p) ▸ actB rfl A.one x : BB A M p) = x := by
  rw [castB_actB]; exact actB_one _ x

theorem dActField {p q : ℤ} (a : A.V p) (x : BB A M q) :
    DB rfl (actB rfl a x) =
      ((by omega : p + 1 + q = p + q + 1) ▸ actB rfl (A.d a) x : BB A M (p + q + 1))
      + (OMA.S_mo_366928.sign p : k) •
        ((by omega : p + (q + 1) = p + q + 1) ▸ actB rfl a (DB rfl x) : BB A M (p + q + 1)) := by
  rw [castB_actB, castB_actB]; exact DB_actB _ _ _ _ _ a x

theorem tActField {p q r : ℤ} (a : A.V p) (b : A.V q) (v : VV A M r) :
    ((Int.add_assoc p q r) ▸ tB rfl (A.mul a b) v : BB A M (p + (q + r))) =
      actB rfl a (tB rfl b v) := by
  rw [castB_tB, actB_tB]

theorem contractField {d : ℤ} (x : BB A M d) :
    ((by omega : (d - 1) + 1 = d) ▸ DB rfl (sB (by omega : d = d - 1 + 1) x) : BB A M d)
      + ((by omega : (d + 1) - 1 = d) ▸ sB (by omega : d + 1 = d + 1 - 1 + 1) (DB rfl x) : BB A M d)
      = x + -(iotaB d (epsB d x)) := by
  rw [castB_DB, castB_sB, ← sub_eq_add_neg]; exact contract _ _ _ _ x

end BarLemmas

/-! Assembly of the bar resolution -/

section Assembly
variable {k : Type} [Field k]

abbrev gvOf (X : ℤ → Type) [∀ d, AddCommGroup (X d)] [∀ d, Module k (X d)] : GradedVect k where
  V := X
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun c x => c • x
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  add_neg_cancel := fun x => add_neg_cancel x
  smul_add := fun c x y => smul_add c x y
  add_smul := fun a b x => add_smul a b x
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x

variable (A : DGAlg k) (M : DGMod A)

def mkB : DGMod A where
  V := BB A M
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun c x => c • x
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  add_neg_cancel := fun x => add_neg_cancel x
  smul_add := fun c x y => smul_add c x y
  add_smul := fun a b x => add_smul a b x
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x
  act := fun a x => actB rfl a x
  act_add_left := fun a b x => by
    show actB rfl (a + b) x = actB rfl a x + actB rfl b x
    rw [map_add, LinearMap.add_apply]
  act_add_right := fun a x y => map_add (actB rfl a) x y
  act_smul_left := fun c a x => by
    show actB rfl (c • a) x = c • actB rfl a x
    rw [map_smul, LinearMap.smul_apply]
  act_smul_right := fun c a x => map_smul (actB rfl a) c x
  act_assoc := fun a b x => actAssocField a b x
  one_act := fun x => oneActField x
  d := fun x => DB rfl x
  d_add := fun x y => map_add (DB rfl) x y
  d_smul := fun c x => map_smul (DB rfl) c x
  d_sq := fun x => DB_DB rfl rfl x
  d_act := fun a x => dActField a x

variable {A M}

def epsHom : DGModHom (mkB A M) M where
  f := fun x => epsB _ x
  map_add := fun x y => map_add (epsB _) x y
  map_smul := fun c x => map_smul (epsB _) c x
  map_act := fun a x => epsB_actB rfl a x
  map_d := fun x => epsB_DB rfl x

def liftB (W : GradedVect k) (φ : ∀ {p q : ℤ}, A.V p → (gvOf (VV A M)).V q → W.V (p + q))
    (h₁ : ∀ {p q : ℤ} (a₁ a₂ : A.V p) (v : (gvOf (VV A M)).V q),
      φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v))
    (h₂ : ∀ {p q : ℤ} (a : A.V p) (v₁ v₂ : (gvOf (VV A M)).V q),
      φ a ((gvOf (VV A M)).add v₁ v₂) = W.add (φ a v₁) (φ a v₂))
    (h₃ : ∀ {p q : ℤ} (c : k) (a : A.V p) (v : (gvOf (VV A M)).V q),
      φ (A.smul c a) v = W.smul c (φ a v))
    (h₄ : ∀ {p q : ℤ} (c : k) (a : A.V p) (v : (gvOf (VV A M)).V q),
      φ a ((gvOf (VV A M)).smul c v) = W.smul c (φ a v))
    (d : ℤ) : BB A M d →ₗ[k] W.V d :=
  DirectSum.toModule k (Idx d) (W.V d) (fun i => TensorProduct.lift
    ((LinearMap.mk₂ k (fun (a : A.V i.1.1) (v : VV A M i.1.2) => φ a v)
      (fun a₁ a₂ v => h₁ a₁ a₂ v) (fun c a v => h₃ c a v) (fun a v₁ v₂ => h₂ a v₁ v₂)
      (fun c a v => h₄ c a v)).compr₂ (castL W i.2)))

theorem liftB_t (W : GradedVect k) (φ : ∀ {p q : ℤ}, A.V p → (gvOf (VV A M)).V q → W.V (p + q))
    (h₁ : ∀ {p q : ℤ} (a₁ a₂ : A.V p) (v : (gvOf (VV A M)).V q),
      φ (A.add a₁ a₂) v = W.add (φ a₁ v) (φ a₂ v))
    (h₂ : ∀ {p q : ℤ} (a : A.V p) (v₁ v₂ : (gvOf (VV A M)).V q),
      φ a ((gvOf (VV A M)).add v₁ v₂) = W.add (φ a v₁) (φ a v₂))
    (h₃ : ∀ {p q : ℤ} (c : k) (a : A.V p) (v : (gvOf (VV A M)).V q),
      φ (A.smul c a) v = W.smul c (φ a v))
    (h₄ : ∀ {p q : ℤ} (c : k) (a : A.V p) (v : (gvOf (VV A M)).V q),
      φ a ((gvOf (VV A M)).smul c v) = W.smul c (φ a v))
    {p q : ℤ} (a : A.V p) (v : VV A M q) :
    liftB W φ h₁ h₂ h₃ h₄ (p + q) (tB rfl a v) = φ a v := by
  simp only [liftB, tB, LinearMap.compr₂_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rfl

theorem liftB_uniq (W : GradedVect k) (g₁ g₂ : ∀ {d : ℤ}, BB A M d → W.V d)
    (h₁ : ∀ {d : ℤ} (x y : BB A M d), g₁ (x + y) = W.add (g₁ x) (g₁ y))
    (h₂ : ∀ {d : ℤ} (c : k) (x : BB A M d), g₁ (c • x) = W.smul c (g₁ x))
    (h₃ : ∀ {d : ℤ} (x y : BB A M d), g₂ (x + y) = W.add (g₂ x) (g₂ y))
    (h₄ : ∀ {d : ℤ} (c : k) (x : BB A M d), g₂ (c • x) = W.smul c (g₂ x))
    (ht : ∀ {p q : ℤ} (a : A.V p) (v : VV A M q), g₁ (tB rfl a v) = g₂ (tB rfl a v)) :
    ∀ {d : ℤ} (x : BB A M d), g₁ x = g₂ x := by
  intro d x
  have ht' : ∀ (p q : ℤ) (h : p + q = d) (a : A.V p) (v : VV A M q),
      g₁ (tB h a v) = g₂ (tB h a v) := by
    intro p q h a v; subst h; exact ht a v
  let f₁ : BB A M d →ₗ[k] W.V d := { toFun := g₁, map_add' := h₁, map_smul' := h₂ }
  let f₂ : BB A M d →ₗ[k] W.V d := { toFun := g₂, map_add' := h₃, map_smul' := h₄ }
  have key : f₁ = f₂ := by
    apply DirectSum.linearMap_ext k
    rintro ⟨⟨p, q⟩, h⟩
    apply TensorProduct.ext'
    intro a v
    exact ht' p q h a v
  exact LinearMap.congr_fun key x

def tfB : IsTensorFree A (mkB A M) where
  V := gvOf (VV A M)
  t := fun a v => tB rfl a v
  t_add_left := fun a₁ a₂ v => by
    show tB rfl (a₁ + a₂) v = tB rfl a₁ v + tB rfl a₂ v
    rw [map_add, LinearMap.add_apply]
  t_add_right := fun a v₁ v₂ => map_add (tB rfl a) v₁ v₂
  t_smul_left := fun c a v => by
    show tB rfl (c • a) v = c • tB rfl a v
    rw [map_smul, LinearMap.smul_apply]
  t_smul_right := fun c a v => map_smul (tB rfl a) c v
  t_act := fun a b v => tActField a b v
  lift := fun W φ h₁ h₂ h₃ h₄ {d} x => liftB W φ h₁ h₂ h₃ h₄ d x
  lift_add := fun W φ h₁ h₂ h₃ h₄ {d} x y => map_add (liftB W φ h₁ h₂ h₃ h₄ d) x y
  lift_smul := fun W φ h₁ h₂ h₃ h₄ {d} c x => map_smul (liftB W φ h₁ h₂ h₃ h₄ d) c x
  lift_t := fun W φ h₁ h₂ h₃ h₄ {p q} a v => liftB_t W φ h₁ h₂ h₃ h₄ a v
  lift_uniq := fun W g₁ g₂ h₁ h₂ h₃ h₄ ht {d} x => liftB_uniq W g₁ g₂ h₁ h₂ h₃ h₄ ht x

variable (A M)

/-- The bar resolution of `M` (with the trivial bar filtration). -/
def barRes : BarResolution A M where
  B := mkB A M
  eps := epsHom
  iota := fun x => iotaB _ x
  iota_add := fun x y => map_add (iotaB _) x y
  iota_smul := fun c x => map_smul (iotaB _) c x
  eps_iota := fun x => epsB_iotaB _ x
  s := fun {d} x => sB (by omega : d = d - 1 + 1) x
  s_add := fun x y => map_add (sB _) x y
  s_smul := fun c x => map_smul (sB _) c x
  eps_s := fun x => epsB_sB _ x
  contracting := fun x => contractField x
  barStage := fun _ _ _ => True
  barStage_zero_mem := by intros; trivial
  barStage_add := by intros; trivial
  barStage_neg := by intros; trivial
  barStage_smul := by intros; trivial
  barStage_act := by intros; trivial
  barStage_d := by intros; trivial
  barStage_mono := by intros; trivial
  iota_mem_zero := by intros; trivial
  s_mem_succ := by intros; trivial
  tensorFree := tfB

end Assembly

/-! 2. Sections from a semi-free filtration (any bar resolution) -/

section Part2
variable {k : Type} [Field k] {A : DGAlg k} {M : DGMod A}

/-- image of the generator `gen i j`: `ι g + s (σ (d g) - d (ι g))` -/
def gimg (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : Fin p)
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x → BR.B.V d)
    (j : Fin (F.rank i)) : BR.B.V (F.genDeg i j) :=
  BR.B.add (BR.iota (F.gen i j))
    (castL BR.B.toGradedVect (by omega : F.genDeg i j + 1 - 1 = F.genDeg i j)
      (BR.s (BR.B.add (σ _ (M.d (F.gen i j)) (F.gen_d_mem i j))
        (BR.B.neg (BR.B.d (BR.iota (F.gen i j)))))))

/-- the section on stage `i`, built by induction along the filtration -/
def sig (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) :
    (i : ℕ) → (hi : i ≤ p) → ∀ (d : ℤ) (x : M.V d), F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → BR.B.V d
  | 0, _, _, _, _ => BR.B.zero
  | i + 1, hi, d, x, hx =>
      BR.B.add
        (sig BR F i (Nat.le_of_succ_le hi) d (F.decompY ⟨i, hi⟩ d x hx)
          (F.decompY_mem ⟨i, hi⟩ d x hx))
        (finSum BR.B.toGradedVect (fun j =>
          (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) ▸
            BR.B.act (F.decompC ⟨i, hi⟩ d x hx j)
              (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j)))

/-- `σ` is a stagewise DG section on stage `i` landing in bar stage `i`. -/
structure IsSec (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ) (hi : i ≤ p)
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → BR.B.V d) : Prop where
  eps : ∀ d x hx, BR.eps.f (σ d x hx) = x
  bar : ∀ d x hx, BR.barStage i d (σ d x hx)
  add : ∀ d x y hx hy hxy, σ d (M.add x y) hxy = BR.B.add (σ d x hx) (σ d y hy)
  smul : ∀ d (c : k) x hx hcx, σ d (M.smul c x) hcx = BR.B.smul c (σ d x hx)
  act : ∀ (q d : ℤ) (a : A.V q) x hx hax, σ (q + d) (M.act a x) hax = BR.B.act a (σ d x hx)
  dd : ∀ d x hx hdx, σ (d + 1) (M.d x) hdx = BR.B.d (σ d x hx)

theorem bar_actF (BR : BarResolution A M) (n : ℕ) {p q e : ℤ} (h : p + q = e) (a : A.V p)
    (x : BR.B.V q) (hx : BR.barStage n q x) : BR.barStage n e (actF BR.B h a x) := by
  subst h; exact BR.barStage_act n a x hx

theorem bar_castL (BR : BarResolution A M) (n : ℕ) {q e : ℤ} (h : q = e)
    (x : BR.B.V q) (hx : BR.barStage n q x) : BR.barStage n e (castL BR.B.toGradedVect h x) := by
  subst h; exact hx

/-- `ι` as a linear map -/
def iotaL (BR : BarResolution A M) (q : ℤ) : M.V q →ₗ[k] BR.B.V q where
  toFun x := BR.iota x
  map_add' x y := BR.iota_add x y
  map_smul' c x := BR.iota_smul c x

theorem iota_eq_iotaL (BR : BarResolution A M) {q : ℤ} (x : M.V q) : BR.iota x = iotaL BR q x := rfl

theorem iota_zero (BR : BarResolution A M) {q : ℤ} : BR.iota (0 : M.V q) = 0 := map_zero (iotaL BR q)

/-- `s` as a linear map -/
def sL (BR : BarResolution A M) (q : ℤ) : BR.B.V q →ₗ[k] BR.B.V (q - 1) where
  toFun x := BR.s x
  map_add' x y := BR.s_add x y
  map_smul' c x := BR.s_smul c x

theorem s_eq_sL (BR : BarResolution A M) {q : ℤ} (x : BR.B.V q) : BR.s x = sL BR q x := rfl

theorem bar_finSum (BR : BarResolution A M) (n : ℕ) {d : ℤ} :
    ∀ {r : ℕ} (f : Fin r → BR.B.V d), (∀ j, BR.barStage n d (f j)) →
      BR.barStage n d (finSum BR.B.toGradedVect f)
  | 0, _, _ => BR.barStage_zero_mem n d
  | _ + 1, f, hf => BR.barStage_add n d _ _ (hf _) (bar_finSum BR n (fun j => f j.succ) (fun _ => hf _))

theorem bar_mono_le (BR : BarResolution A M) {m n : ℕ} (hmn : m ≤ n) {d : ℤ} {x : BR.B.V d}
    (hx : BR.barStage m d x) : BR.barStage n d x := by
  induction hmn with
  | refl => exact hx
  | step _ ih => exact BR.barStage_mono _ _ _ ih

theorem s_zero (BR : BarResolution A M) {e : ℤ} : BR.s (0 : BR.B.V e) = 0 := by
  have h0 := BR.s_smul (0 : k) (0 : BR.B.V e)
  rwa [smul_def, smul_def, zero_smul, zero_smul] at h0

theorem dL_castL {A : DGAlg k} (N : DGMod A) {a b : ℤ} (h : a = b) (y : N.V a) :
    dL N b (castL N.toGradedVect h y) = castL N.toGradedVect (by omega : a + 1 = b + 1) (N.d y) := by
  subst h; rfl

theorem sec_congr {p : ℕ} {F : SemiFreeFiltration M p} {i : ℕ} {hi : i ≤ p}
    {BR : BarResolution A M}
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → BR.B.V d)
    {d : ℤ} {x y : M.V d} (hx : F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x)
    (hy : F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d y) (h : x = y) : σ d x hx = σ d y hy := by
  subst h; rfl

theorem sec_zero_val {p : ℕ} {F : SemiFreeFiltration M p} {i : ℕ} {hi : i ≤ p}
    {BR : BarResolution A M}
    {σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → BR.B.V d}
    (H : IsSec BR F i hi σ) (d : ℤ) (hz : F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d M.zero) :
    σ d M.zero hz = 0 := by
  have e : M.smul (0 : k) (M.zero : M.V d) = M.zero := by rw [smul_def, zero_smul]; rfl
  have h1 := H.smul d 0 M.zero hz (F.stage_smul _ d 0 M.zero hz)
  rw [sec_congr (hi := hi) σ _ hz e, smul_def, zero_smul] at h1
  exact h1

theorem stage_finSum {p : ℕ} (F : SemiFreeFiltration M p) (n : Fin (p + 1)) {d : ℤ} :
    ∀ {r : ℕ} (f : Fin r → M.V d), (∀ j, F.stage n d (f j)) →
      F.stage n d (finSum M.toGradedVect f)
  | 0, _, _ => F.stage_zero_mem n d
  | _ + 1, f, hf => F.stage_add n d _ _ (hf _) (stage_finSum F n (fun j => f j.succ) (fun _ => hf _))

theorem stage_castL {p : ℕ} (F : SemiFreeFiltration M p) (n : Fin (p + 1)) {a b : ℤ} (h : a = b)
    (x : M.V a) (hx : F.stage n a x) : F.stage n b (castL M.toGradedVect h x) := by
  subst h; exact hx

theorem sec_castL {p : ℕ} {F : SemiFreeFiltration M p} {i : ℕ} {hi : i ≤ p}
    {BR : BarResolution A M}
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → BR.B.V d)
    {a b : ℤ} (h : a = b) (x : M.V a) (hx : F.stage ⟨i, Nat.lt_succ_of_le hi⟩ a x)
    (hb : F.stage ⟨i, Nat.lt_succ_of_le hi⟩ b (castL M.toGradedVect h x)) :
    σ b (castL M.toGradedVect h x) hb = castL BR.B.toGradedVect h (σ a x hx) := by
  subst h; rfl

theorem sec_finSum {p : ℕ} {F : SemiFreeFiltration M p} {i : ℕ} {hi : i ≤ p}
    {BR : BarResolution A M}
    {σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → BR.B.V d}
    (H : IsSec BR F i hi σ) {d : ℤ} :
    ∀ {r : ℕ} (f : Fin r → M.V d) (hf : ∀ j, F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d (f j)) hs,
      σ d (finSum M.toGradedVect f) hs = finSum BR.B.toGradedVect (fun j => σ d (f j) (hf j))
  | 0, _, _, hs => sec_zero_val H d hs
  | _ + 1, f, hf, hs => by
      show σ d (M.add _ _) hs = BR.B.add _ _
      rw [H.add d _ _ (hf _) (stage_finSum F _ (fun j => f j.succ) (fun _ => hf _)) hs,
        sec_finSum H (fun j => f j.succ) (fun _ => hf _)]

theorem d_finSum {A : DGAlg k} (N : DGMod A) {q : ℤ} {r : ℕ} (f : Fin r → N.V q) :
    N.d (finSum N.toGradedVect f) = finSum N.toGradedVect (fun j => N.d (f j)) := by
  rw [finSum_eq_sum, finSum_eq_sum, d_eq_dL, map_sum]; rfl

/-- `ι` is a chain map (from the contracting homotopy). -/
theorem iotaChain (BR : BarResolution A M) {d : ℤ} (x : M.V d) :
    BR.B.d (BR.iota x) = BR.iota (M.d x) := by
  have c0 := BR.contracting (BR.iota x)
  have c1 := BR.contracting (BR.B.d (BR.iota x))
  simp only [rec_castL, add_def, neg_def] at c0 c1
  rw [BR.eps_iota, add_neg_cancel] at c0
  rw [BR.eps.map_d, BR.eps_iota, BR.B.d_sq, zero_def, s_zero, map_zero, add_zero] at c1
  have c2 := congrArg (dL BR.B d) c0
  rw [map_add, map_zero, dL_castL, dL_castL, BR.B.d_sq, zero_def, map_zero, zero_add] at c2
  rw [c2] at c1
  exact (add_neg_eq_zero.mp c1.symm)

theorem sec_zero (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) :
    IsSec BR F 0 (Nat.zero_le p) (sig BR F 0 (Nat.zero_le p)) := by
  have hz : ∀ d (x : M.V d), F.stage ⟨0, Nat.lt_succ_of_le (Nat.zero_le p)⟩ d x → x = M.zero :=
    fun d x hx => (F.stage_bot d x).1 hx
  refine ⟨fun d x hx => ?_, fun d x hx => BR.barStage_zero_mem 0 d, fun d x y hx hy hxy => ?_,
    fun d c x hx hcx => ?_, fun q d a x hx hax => ?_, fun d x hx hdx => ?_⟩
  · show BR.eps.f BR.B.zero = x
    rw [hz d x hx]; exact hom_zero BR.eps
  · show BR.B.zero = BR.B.add BR.B.zero BR.B.zero
    exact (add_zero (0 : BR.B.V d)).symm
  · show BR.B.zero = BR.B.smul c BR.B.zero
    exact (smul_zero c).symm
  · show BR.B.zero = BR.B.act a BR.B.zero
    exact (actF_zero_right BR.B rfl a).symm
  · show BR.B.zero = BR.B.d BR.B.zero
    exact (map_zero (dL BR.B d)).symm

theorem gimg_eps (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : Fin p)
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x → BR.B.V d)
    (hσ : IsSec BR F i.1 (Nat.le_of_lt i.2) σ) (j : Fin (F.rank i)) :
    BR.eps.f (gimg BR F i σ j) = F.gen i j := by
  unfold gimg
  rw [BR.eps.map_add, BR.eps_iota, hom_castL, BR.eps_s, zero_def, map_zero, add_def, add_zero]

theorem gimg_d (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : Fin p)
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x → BR.B.V d)
    (hσ : IsSec BR F i.1 (Nat.le_of_lt i.2) σ) (j : Fin (F.rank i)) :
    BR.B.d (gimg BR F i σ j) = σ _ (M.d (F.gen i j)) (F.gen_d_mem i j) := by
  have hdd : σ _ (M.d (M.d (F.gen i j))) (F.stage_d _ _ (F.gen_d_mem i j)) = 0 := by
    rw [sec_congr (hi := Nat.le_of_lt i.2) σ _ (F.stage_zero_mem _ _) (M.d_sq (F.gen i j))]
    exact sec_zero_val hσ _ _
  have hd1 : BR.B.d (σ _ (M.d (F.gen i j)) (F.gen_d_mem i j)) = 0 := by
    rw [← hσ.dd _ _ (F.gen_d_mem i j) (F.stage_d _ _ (F.gen_d_mem i j)), hdd]
  have he1 : BR.eps.f (σ _ (M.d (F.gen i j)) (F.gen_d_mem i j)) = M.d (F.gen i j) :=
    hσ.eps _ _ _
  have hz := BR.contracting (BR.B.add (σ _ (M.d (F.gen i j)) (F.gen_d_mem i j))
      (BR.B.neg (BR.B.d (BR.iota (F.gen i j)))))
  rw [BR.B.d_add, hd1, d_neg, BR.B.d_sq, BR.eps.map_add, he1, hom_neg, BR.eps.map_d,
    BR.eps_iota] at hz
  simp only [rec_castL, add_def, neg_def, zero_def, neg_zero, add_zero, add_neg_cancel, s_zero,
    map_zero, iota_zero] at hz
  unfold gimg
  rw [BR.B.d_add, d_castL]
  simp only [add_def, neg_def]
  rw [hz]
  abel

theorem gimg_bar (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : Fin p)
    (σ : ∀ (d : ℤ) (x : M.V d), F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x → BR.B.V d)
    (hσ : IsSec BR F i.1 (Nat.le_of_lt i.2) σ) (j : Fin (F.rank i)) :
    BR.barStage (i.1 + 1) (F.genDeg i j) (gimg BR F i σ j) := by
  unfold gimg
  apply BR.barStage_add
  · exact bar_mono_le BR (Nat.zero_le _) (BR.iota_mem_zero _)
  · apply bar_castL
    apply BR.s_mem_succ
    apply BR.barStage_add
    · exact hσ.bar _ _ _
    · apply BR.barStage_neg
      exact bar_mono_le BR (Nat.zero_le _) (BR.barStage_d 0 _ (BR.iota_mem_zero _))

/-- `sig (i+1)` can be computed from any decomposition (uniqueness of decompositions). -/
theorem sig_succ_eq (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (d : ℤ) (x : M.V d) (hx : F.stage ⟨i + 1, Nat.lt_succ_of_le hi⟩ d x)
    (y : M.V d) (hy : F.stage ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ d y)
    (c : ∀ j : Fin (F.rank ⟨i, hi⟩), A.V (d - F.genDeg ⟨i, hi⟩ j))
    (hxyc : x = M.add y (finSum M.toGradedVect (fun j =>
      (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) ▸ M.act (c j) (F.gen ⟨i, hi⟩ j)))) :
    sig BR F (i + 1) hi d x hx =
      BR.B.add (sig BR F i (Nat.le_of_succ_le hi) d y hy)
        (finSum BR.B.toGradedVect (fun j =>
          (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) ▸
            BR.B.act (c j) (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j))) := by
  obtain ⟨h1, h2⟩ := F.decomp_uniq ⟨i, hi⟩ d (F.decompY ⟨i, hi⟩ d x hx) y
    (F.decompC ⟨i, hi⟩ d x hx) c (F.decompY_mem ⟨i, hi⟩ d x hx) hy
    ((F.decomp_eq ⟨i, hi⟩ d x hx).symm.trans hxyc)
  have hc : F.decompC ⟨i, hi⟩ d x hx = c := funext h2
  rw [sig, hc, sec_congr (hi := Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi)) _ hy h1]

theorem succ_eps (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    ∀ d x hx, BR.eps.f (sig BR F (i + 1) hi d x hx) = x := by
  intro d x hx
  rw [sig]
  conv_rhs => rw [F.decomp_eq ⟨i, hi⟩ d x hx]
  simp only [rec_castL]
  rw [BR.eps.map_add, H.eps, hom_eq_homL BR.eps (finSum _ _), finSum_eq_sum, finSum_eq_sum,
    map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← hom_eq_homL, hom_castL, BR.eps.map_act, gimg_eps BR F ⟨i, hi⟩ _ H j]

theorem succ_bar (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    ∀ d x hx, BR.barStage (i + 1) d (sig BR F (i + 1) hi d x hx) := by
  intro d x hx
  rw [sig]
  apply BR.barStage_add
  · exact BR.barStage_mono _ _ _ (H.bar _ _ _)
  · apply bar_finSum
    intro j
    exact bar_actF BR (i + 1) _ _ _ (gimg_bar BR F ⟨i, hi⟩ _ H j)

theorem succ_add (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    ∀ d x y hx hy hxy, sig BR F (i + 1) hi d (M.add x y) hxy =
      BR.B.add (sig BR F (i + 1) hi d x hx) (sig BR F (i + 1) hi d y hy) := by
  intro d x y hx hy hxy
  have hYx := F.decompY_mem ⟨i, hi⟩ d x hx
  have hYy := F.decompY_mem ⟨i, hi⟩ d y hy
  rw [sig_succ_eq BR F i hi d (M.add x y) hxy
      (M.add (F.decompY ⟨i, hi⟩ d x hx) (F.decompY ⟨i, hi⟩ d y hy))
      (F.stage_add _ _ _ _ hYx hYy)
      (fun j => A.add (F.decompC ⟨i, hi⟩ d x hx j) (F.decompC ⟨i, hi⟩ d y hy j)) ?_]
  · rw [sig, sig, H.add d _ _ hYx hYy]
    simp only [BR.B.act_add_left]
    simp only [rec_castL, add_def, finSum_eq_sum, map_add, Finset.sum_add_distrib]
    abel
  · conv_lhs => rw [F.decomp_eq ⟨i, hi⟩ d x hx, F.decomp_eq ⟨i, hi⟩ d y hy]
    simp only [M.act_add_left]
    simp only [rec_castL, add_def, finSum_eq_sum, map_add, Finset.sum_add_distrib]
    abel

theorem succ_smul (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    ∀ d (c : k) x hx hcx, sig BR F (i + 1) hi d (M.smul c x) hcx =
      BR.B.smul c (sig BR F (i + 1) hi d x hx) := by
  intro d c x hx hcx
  have hYx := F.decompY_mem ⟨i, hi⟩ d x hx
  rw [sig_succ_eq BR F i hi d (M.smul c x) hcx (M.smul c (F.decompY ⟨i, hi⟩ d x hx))
      (F.stage_smul _ _ _ _ hYx) (fun j => A.smul c (F.decompC ⟨i, hi⟩ d x hx j)) ?_]
  · rw [sig, H.smul d c _ hYx]
    simp only [BR.B.act_smul_left]
    simp only [rec_castL, add_def, smul_def, finSum_eq_sum, map_smul, ← Finset.smul_sum, smul_add]
  · conv_lhs => rw [F.decomp_eq ⟨i, hi⟩ d x hx]
    simp only [M.act_smul_left]
    simp only [rec_castL, add_def, smul_def, finSum_eq_sum, map_smul, ← Finset.smul_sum, smul_add]

theorem succ_act (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    ∀ (q d : ℤ) (a : A.V q) x hx hax, sig BR F (i + 1) hi (q + d) (M.act a x) hax =
      BR.B.act a (sig BR F (i + 1) hi d x hx) := by
  intro q d a x hx hax
  have hYx := F.decompY_mem ⟨i, hi⟩ d x hx
  rw [sig_succ_eq BR F i hi (q + d) (M.act a x) hax (M.act a (F.decompY ⟨i, hi⟩ d x hx))
      (F.stage_act _ a _ hYx)
      (fun j => castL A.toGradedVect
        (by omega : q + (d - F.genDeg ⟨i, hi⟩ j) = q + d - F.genDeg ⟨i, hi⟩ j)
        (A.mul a (F.decompC ⟨i, hi⟩ d x hx j))) ?_]
  · rw [sig, H.act q d a _ hYx, BR.B.act_add_right]
    congr 1
    simp only [rec_castL, finSum_eq_sum, act_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← actF_eq_castL, ← actF_eq_castL,
      actF_castA BR.B _ _
        (by omega : q + (d - F.genDeg ⟨i, hi⟩ j) + F.genDeg ⟨i, hi⟩ j = q + d),
      actF_assoc BR.B _ rfl (Int.sub_add_cancel _ _)]
    rfl
  · conv_lhs => rw [F.decomp_eq ⟨i, hi⟩ d x hx]
    rw [M.act_add_right]
    congr 1
    simp only [rec_castL, finSum_eq_sum, act_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← actF_eq_castL, ← actF_eq_castL,
      actF_castA M _ _
        (by omega : q + (d - F.genDeg ⟨i, hi⟩ j) + F.genDeg ⟨i, hi⟩ j = q + d),
      actF_assoc M _ rfl (Int.sub_add_cancel _ _)]
    rfl

theorem succ_dd (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    ∀ d x hx hdx, sig BR F (i + 1) hi (d + 1) (M.d x) hdx =
      BR.B.d (sig BR F (i + 1) hi d x hx) := by
  intro d x hx hdx
  have hYx := F.decompY_mem ⟨i, hi⟩ d x hx
  have hT : ∀ j, F.stage ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ (d + 1) (castL M.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1) (M.act (F.decompC ⟨i, hi⟩ d x hx j) (M.d (F.gen ⟨i, hi⟩ j)))) :=
    fun j => stage_castL F _ _ _ (F.stage_act _ _ _ (F.gen_d_mem ⟨i, hi⟩ j))
  have hsT : ∀ j, F.stage ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ (d + 1)
      (M.smul (OMA.S_mo_366928.sign (d - F.genDeg ⟨i, hi⟩ j) : k) (castL M.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1) (M.act (F.decompC ⟨i, hi⟩ d x hx j) (M.d (F.gen ⟨i, hi⟩ j))))) := fun j => F.stage_smul _ _ _ _ (hT j)
  have hS := stage_finSum F _ _ hsT
  have hY' := F.stage_add _ _ _ _ (F.stage_d _ _ hYx) hS
  have E1 : ∀ j, sig BR F i (Nat.le_of_succ_le hi) (d + 1) (M.smul (OMA.S_mo_366928.sign (d - F.genDeg ⟨i, hi⟩ j) : k) (castL M.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1) (M.act (F.decompC ⟨i, hi⟩ d x hx j) (M.d (F.gen ⟨i, hi⟩ j))))) (hsT j) =
      BR.B.smul (OMA.S_mo_366928.sign (d - F.genDeg ⟨i, hi⟩ j) : k) (castL BR.B.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1)
        (BR.B.act (F.decompC ⟨i, hi⟩ d x hx j) (sig BR F i (Nat.le_of_succ_le hi) (F.genDeg ⟨i, hi⟩ j + 1) (M.d (F.gen ⟨i, hi⟩ j)) (F.gen_d_mem ⟨i, hi⟩ j)))) := by
    intro j
    rw [H.smul _ _ _ (hT j), sec_castL (hi := Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi)) _ _
        (F.stage_act _ _ _ (F.gen_d_mem ⟨i, hi⟩ j)),
      H.act _ _ _ _ (F.gen_d_mem ⟨i, hi⟩ j)]
  have E2 : ∀ j, BR.B.d (castL BR.B.toGradedVect (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) (BR.B.act (F.decompC ⟨i, hi⟩ d x hx j) (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j))) =
      BR.B.add (castL BR.B.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 + F.genDeg ⟨i, hi⟩ j = d + 1) (BR.B.act (A.d (F.decompC ⟨i, hi⟩ d x hx j)) (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j)))
        (BR.B.smul (OMA.S_mo_366928.sign (d - F.genDeg ⟨i, hi⟩ j) : k) (castL BR.B.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1)
          (BR.B.act (F.decompC ⟨i, hi⟩ d x hx j) (sig BR F i (Nat.le_of_succ_le hi) (F.genDeg ⟨i, hi⟩ j + 1) (M.d (F.gen ⟨i, hi⟩ j)) (F.gen_d_mem ⟨i, hi⟩ j))))) := by
    intro j
    have h3 := d_actF BR.B (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 + F.genDeg ⟨i, hi⟩ j = d + 1) (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1) (F.decompC ⟨i, hi⟩ d x hx j) (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j)
    rw [gimg_d BR F ⟨i, hi⟩ _ H j] at h3
    exact h3
  have E3 : ∀ j, castL BR.B.toGradedVect (Int.sub_add_cancel (d + 1) (F.genDeg ⟨i, hi⟩ j))
      (BR.B.act (castL A.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 = d + 1 - F.genDeg ⟨i, hi⟩ j) (A.d (F.decompC ⟨i, hi⟩ d x hx j))) (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j)) =
      castL BR.B.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 + F.genDeg ⟨i, hi⟩ j = d + 1) (BR.B.act (A.d (F.decompC ⟨i, hi⟩ d x hx j)) (gimg BR F ⟨i, hi⟩ (sig BR F i (Nat.le_of_succ_le hi)) j)) := by
    intro j
    exact actF_castA BR.B _ _ _ _ _
  have F2 : ∀ j, M.d (castL M.toGradedVect (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) (M.act (F.decompC ⟨i, hi⟩ d x hx j) (F.gen ⟨i, hi⟩ j))) =
      M.add (castL M.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 + F.genDeg ⟨i, hi⟩ j = d + 1) (M.act (A.d (F.decompC ⟨i, hi⟩ d x hx j)) (F.gen ⟨i, hi⟩ j)))
        (M.smul (OMA.S_mo_366928.sign (d - F.genDeg ⟨i, hi⟩ j) : k) (castL M.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1) (M.act (F.decompC ⟨i, hi⟩ d x hx j) (M.d (F.gen ⟨i, hi⟩ j))))) := by
    intro j
    exact d_actF M (Int.sub_add_cancel d (F.genDeg ⟨i, hi⟩ j)) (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 + F.genDeg ⟨i, hi⟩ j = d + 1) (by omega : d - F.genDeg ⟨i, hi⟩ j + (F.genDeg ⟨i, hi⟩ j + 1) = d + 1) (F.decompC ⟨i, hi⟩ d x hx j) (F.gen ⟨i, hi⟩ j)
  have F3 : ∀ j, castL M.toGradedVect (Int.sub_add_cancel (d + 1) (F.genDeg ⟨i, hi⟩ j))
      (M.act (castL A.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 = d + 1 - F.genDeg ⟨i, hi⟩ j) (A.d (F.decompC ⟨i, hi⟩ d x hx j))) (F.gen ⟨i, hi⟩ j)) =
      castL M.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 + F.genDeg ⟨i, hi⟩ j = d + 1) (M.act (A.d (F.decompC ⟨i, hi⟩ d x hx j)) (F.gen ⟨i, hi⟩ j)) := by
    intro j
    exact actF_castA M _ _ _ _ _
  rw [sig_succ_eq BR F i hi (d + 1) (M.d x) hdx _ hY'
      (fun j => castL A.toGradedVect (by omega : d - F.genDeg ⟨i, hi⟩ j + 1 = d + 1 - F.genDeg ⟨i, hi⟩ j) (A.d (F.decompC ⟨i, hi⟩ d x hx j))) ?_]
  · rw [sig, H.add _ _ _ (F.stage_d _ _ hYx) hS hY', H.dd _ _ hYx, sec_finSum H _ hsT hS,
      BR.B.d_add, d_finSum]
    simp only [rec_castL]
    simp only [E1, E2, E3]
    simp only [finSum_eq_sum, add_def, smul_def, Finset.sum_add_distrib]
    abel
  · conv_lhs => rw [F.decomp_eq ⟨i, hi⟩ d x hx]
    rw [M.d_add, d_finSum]
    simp only [rec_castL]
    simp only [F2, F3]
    simp only [finSum_eq_sum, add_def, smul_def, Finset.sum_add_distrib]
    abel

theorem sec_succ (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) (i : ℕ)
    (hi : i + 1 ≤ p) (H : IsSec BR F i (Nat.le_of_succ_le hi) (sig BR F i (Nat.le_of_succ_le hi))) :
    IsSec BR F (i + 1) hi (sig BR F (i + 1) hi) :=
  ⟨succ_eps BR F i hi H, succ_bar BR F i hi H, succ_add BR F i hi H, succ_smul BR F i hi H,
    succ_act BR F i hi H, succ_dd BR F i hi H⟩

theorem sec_all (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) :
    ∀ (i : ℕ) (hi : i ≤ p), IsSec BR F i hi (sig BR F i hi)
  | 0, _ => sec_zero BR F
  | i + 1, hi => sec_succ BR F i hi (sec_all BR F i (Nat.le_of_succ_le hi))

theorem part2 (BR : BarResolution A M) {p : ℕ} (F : SemiFreeFiltration M p) :
    ∃ σ : DGModHom M BR.B, (∀ d (x : M.V d), BR.eps.f (σ.f x) = x) ∧
      (∀ d (x : M.V d), BR.barStage p d (σ.f x)) := by
  have H := sec_all BR F p le_rfl
  exact ⟨{ f := fun {d} x => sig BR F p le_rfl d x (F.stage_top d x)
           map_add := fun x y => H.add _ x y _ _ _
           map_smul := fun c x => H.smul _ c x _ _
           map_act := fun a x => H.act _ _ a x _ _
           map_d := fun x => H.dd _ x _ _ },
    fun d x => H.eps d x _, fun d x => H.bar d x _⟩

end Part2

/-! 3. Dual numbers: a bar section forces freeness -/

section DualDefs

def epsD (k : Type) [Field k] : (dualNumbersAlg k).V 0 := fun _ => (0, 1)

def fD (k : Type) [Field k] : (prodFieldAlg k).V 0 := fun _ => (0, 1)

def eL (k : Type) [Field k] : (prodFieldAlg k).V 0 := fun _ => (1, 0)

end DualDefs

section Part3
variable {k : Type} [Field k]

/-- multiplication by `ε` on `M₀` -/
def epsL (M : DGMod (dualNumbersAlg k)) : M.V 0 →ₗ[k] M.V 0 where
  toFun x := actF M (add_zero 0) (epsD k) x
  map_add' x y := actF_add_right M _ _ x y
  map_smul' c x := actF_smul_right M _ c _ x

theorem epsL_sq (M : DGMod (dualNumbersAlg k)) (x : M.V 0) : epsL M (epsL M x) = 0 := by
  show actF M (add_zero 0) (epsD k) (actF M (add_zero 0) (epsD k) x) = 0
  rw [← actF_assoc M (by omega : (0:ℤ) + 0 + 0 = 0) (add_zero 0) (add_zero 0)]
  have e1 : (dualNumbersAlg k).mul (epsD k) (epsD k) = (dualNumbersAlg k).zero := by
    funext h
    simp [dualNumbersAlg, epsD]
  rw [e1, zero_def]
  exact actF_zero_left M _ x

theorem dual_act (M : DGMod (dualNumbersAlg k)) (c : (dualNumbersAlg k).V 0) (x : M.V 0) :
    actF M (add_zero 0) c x = (c rfl).1 • x + (c rfl).2 • epsL M x := by
  have hc : c = (dualNumbersAlg k).add ((dualNumbersAlg k).smul (c rfl).1 (dualNumbersAlg k).one)
      ((dualNumbersAlg k).smul (c rfl).2 (epsD k)) := by
    funext h
    show c rfl = _
    simp [dualNumbersAlg, epsD]
  conv_lhs => rw [hc]
  rw [add_def, smul_def, smul_def, actF_add_left, actF_smul_left, actF_smul_left, actF_one]
  rfl

/-- the `k`-linear map `(α, β) ↦ (β, 0)` on `k[ε]`, a homotopy for multiplication by `ε` -/
def RD (p : ℤ) : (dualNumbersAlg k).V p →ₗ[k] (dualNumbersAlg k).V p where
  toFun a := fun h => ((a h).2, 0)
  map_add' a b := funext fun h => Prod.ext rfl (add_zero (0 : k)).symm
  map_smul' c a := funext fun h => Prod.ext rfl (mul_zero c).symm

theorem RD_apply (p : ℤ) (a : (dualNumbersAlg k).V p) (h : p = 0) :
    RD p a h = ((a h).2, 0) := rfl

def RB (M : DGMod (dualNumbersAlg k)) : BB (dualNumbersAlg k) M 0 →ₗ[k] BB (dualNumbersAlg k) M 0 :=
  DirectSum.toModule k (Idx 0) (BB (dualNumbersAlg k) M 0) (fun i =>
    (DirectSum.lof k (Idx 0)
      (fun j => (dualNumbersAlg k).V j.1.1 ⊗[k] VV (dualNumbersAlg k) M j.1.2) i) ∘ₗ
      (LinearMap.rTensor (VV (dualNumbersAlg k) M i.1.2) (RD i.1.1)))

theorem RB_tB (M : DGMod (dualNumbersAlg k)) {p q : ℤ} (h : p + q = 0)
    (a : (dualNumbersAlg k).V p) (v : VV (dualNumbersAlg k) M q) :
    RB M (tB h a v) = tB h (RD p a) v := by
  simp only [RB, tB, LinearMap.compr₂_apply, TensorProduct.mk_apply, DirectSum.toModule_lof,
    LinearMap.comp_apply, LinearMap.rTensor_tmul]

theorem dualHomotopy (M : DGMod (dualNumbersAlg k)) (x : BB (dualNumbersAlg k) M 0) :
    actB (add_zero 0) (epsD k) (RB M x) + RB M (actB (add_zero 0) (epsD k) x) = x := by
  have hcast : ∀ {a b : ℤ} (e : a = b) (u : (dualNumbersAlg k).V a) (hb : b = 0),
      (castL (dualNumbersAlg k).toGradedVect e u) hb = u (e.trans hb) := by
    intro a b e u hb; subst e; rfl
  have key : (actB (A := dualNumbersAlg k) (M := M) (add_zero 0) (epsD k)).comp (RB M) +
      (RB M).comp (actB (add_zero 0) (epsD k)) = LinearMap.id := by
    apply BB_ext
    intro p q h l a y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [RB_tB, actB_tB (add_zero 0) h (by omega : 0 + p + q = 0),
      actB_tB (add_zero 0) h (by omega : 0 + p + q = 0), RB_tB, ← LinearMap.add_apply, ← map_add,
      ← add_def]
    have e1 : (dualNumbersAlg k).add ((dualNumbersAlg k).mul (epsD k) (RD p a))
        (RD (0 + p) ((dualNumbersAlg k).mul (epsD k) a)) =
        castL (dualNumbersAlg k).toGradedVect (zero_add p).symm a := by
      funext h0
      rw [hcast]
      have hp : p = 0 := by omega
      subst hp
      simp [dualNumbersAlg, epsD, RD_apply]
      exact Prod.ext rfl (add_zero _)
    rw [e1, tB_castA]
  exact LinearMap.congr_fun key x

theorem secKer (M : DGMod (dualNumbersAlg k)) (σ : DGModHom M (barRes (dualNumbersAlg k) M).B)
    (hσ : ∀ d (x : M.V d), (barRes (dualNumbersAlg k) M).eps.f (σ.f x) = x)
    (x : M.V 0) (hx : epsL M x = 0) : ∃ y, x = epsL M y := by
  have h1 : actB (A := dualNumbersAlg k) (M := M) (add_zero 0) (epsD k) (σ.f x) = 0 := by
    have h0 := hom_actF σ (add_zero 0) (epsD k) x
    rw [show actF M (add_zero 0) (epsD k) x = epsL M x from rfl, hx, hom_zero] at h0
    exact h0.symm
  refine ⟨(barRes (dualNumbersAlg k) M).eps.f (RB M (σ.f x)), ?_⟩
  have h2 := dualHomotopy M (σ.f x)
  rw [h1, map_zero, add_zero] at h2
  calc x = (barRes (dualNumbersAlg k) M).eps.f (σ.f x) := (hσ 0 x).symm
    _ = (barRes (dualNumbersAlg k) M).eps.f
          (actB (add_zero 0) (epsD k) (RB M (σ.f x))) := by rw [h2]
    _ = epsL M ((barRes (dualNumbersAlg k) M).eps.f (RB M (σ.f x))) :=
          hom_actF (barRes (dualNumbersAlg k) M).eps (add_zero 0) (epsD k) _

theorem fdFinite (M : DGMod (dualNumbersAlg k)) (hM : IsFinDimDegZero M) :
    FiniteDimensional k (M.V 0) := by
  obtain ⟨-, n, toC, ofC, hadd, hsmul, h1, h2⟩ := hM
  let e : M.V 0 ≃ₗ[k] (Fin n → k) :=
    { toFun := toC
      invFun := ofC
      map_add' := fun x y => funext fun i => hadd x y i
      map_smul' := fun c x => funext fun i => hsmul c x i
      left_inv := h1
      right_inv := h2 }
  exact LinearEquiv.finiteDimensional e.symm

theorem freeBasis {X : Type} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (L : X →ₗ[k] X) (hLL : ∀ x, L (L x) = 0) (hker : ∀ x, L x = 0 → ∃ y, x = L y) :
    ∃ (r : ℕ) (g : Fin r → X), ∀ x : X,
      ∃! c : Fin r → k × k, x = ∑ j, ((c j).1 • g j + (c j).2 • L (g j)) := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let b := Module.finBasis k W
  have hsum : ∀ w : W, (w : X) = ∑ j, b.repr w j • ((b j : W) : X) := by
    intro w
    conv_lhs => rw [← b.sum_repr w]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  have hmem : ∀ α : Fin (Module.finrank k W) → k, ∑ j, α j • ((b j : W) : X) ∈ W :=
    fun α => Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (b j).2)
  have hli : ∀ α : Fin (Module.finrank k W) → k, ∑ j, α j • ((b j : W) : X) = 0 → α = 0 := by
    intro α hα
    have h1 : ∑ j, α j • b j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul, Submodule.coe_zero] using hα
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent α h1)
  have hdisj : ∀ z : X, z ∈ LinearMap.range L → z ∈ W → z = 0 :=
    fun z h1 h2 => Submodule.disjoint_def.mp hW.disjoint z h1 h2
  have htop : ∀ z : X, z ∈ LinearMap.range L ⊔ W := fun z => by rw [hW.sup_eq_top]; trivial
  have hexp : ∀ c : Fin (Module.finrank k W) → k × k,
      ∑ j, ((c j).1 • ((b j : W) : X) + (c j).2 • L ((b j : W) : X)) =
        ∑ j, (c j).1 • ((b j : W) : X) + L (∑ j, (c j).2 • ((b j : W) : X)) := by
    intro c
    rw [Finset.sum_add_distrib, map_sum]
    simp only [map_smul]
  refine ⟨Module.finrank k W, fun j => ((b j : W) : X), fun x => ?_⟩
  obtain ⟨u, ⟨y, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop x)
  obtain ⟨u', ⟨z, rfl⟩, w', hw', rfl⟩ := Submodule.mem_sup.mp (htop y)
  have hx : L (L z + w') + w = w + L w' := by rw [map_add, hLL, zero_add, add_comm]
  refine ⟨fun j => (b.repr ⟨w, hw⟩ j, b.repr ⟨w', hw'⟩ j), ?_, ?_⟩
  · show L (L z + w') + w = _
    rw [hx, hexp]
    dsimp only
    rw [← hsum ⟨w, hw⟩, ← hsum ⟨w', hw'⟩]
  · intro c hc
    rw [hx, hexp] at hc
    have h1 : w - ∑ j, (c j).1 • ((b j : W) : X) = 0 := by
      apply hdisj
      · refine ⟨∑ j, (c j).2 • ((b j : W) : X) - w', ?_⟩
        rw [map_sub, sub_eq_sub_iff_add_eq_add, hc, add_comm]
      · exact Submodule.sub_mem _ hw (hmem _)
    have hLw : L w' = L (∑ j, (c j).2 • ((b j : W) : X)) := by
      have h3 := hc
      rw [sub_eq_zero.mp h1] at h3
      exact add_left_cancel h3
    have h2 : ∑ j, (c j).2 • ((b j : W) : X) - w' = 0 := by
      apply hdisj
      · obtain ⟨t, ht⟩ := hker (∑ j, (c j).2 • ((b j : W) : X) - w')
          (by rw [map_sub, hLw, sub_self])
        exact ⟨t, ht.symm⟩
      · exact Submodule.sub_mem _ (hmem _) hw'
    have hc1 : (fun j => b.repr ⟨w, hw⟩ j - (c j).1) = 0 := by
      apply hli
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hsum ⟨w, hw⟩]
      exact h1
    have hc2 : (fun j => (c j).2 - b.repr ⟨w', hw'⟩ j) = 0 := by
      apply hli
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hsum ⟨w', hw'⟩]
      exact h2
    funext j
    have e1 := congrFun hc1 j
    have e2 := congrFun hc2 j
    simp only [Pi.zero_apply, sub_eq_zero] at e1 e2
    exact Prod.ext e1.symm e2

theorem fd_sum (M : DGMod (dualNumbersAlg k)) {r : ℕ} (g : Fin r → M.V 0)
    (c : Fin r → (dualNumbersAlg k).V (0 - 0)) (h00 : (0 : ℤ) - 0 = 0) :
    finSum M.toGradedVect (fun j => castL M.toGradedVect (Int.sub_add_cancel (0 : ℤ) 0)
      (M.act (c j) (g j))) = ∑ j, ((c j h00).1 • g j + (c j h00).2 • epsL M (g j)) := by
  rw [finSum_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← actF_eq_castL, ← actF_castA M h00 (add_zero 0), dual_act]
  try rfl

theorem fd_eq (M : DGMod (dualNumbersAlg k)) {r : ℕ} (g : Fin r → M.V 0)
    (c : Fin r → (dualNumbersAlg k).V (0 - 0)) (h00 : (0 : ℤ) - 0 = 0) (y : M.V 0)
    (hy : y = ∑ j, ((c j h00).1 • g j + (c j h00).2 • epsL M (g j))) :
    y = M.add M.zero (finSum M.toGradedVect (fun j => castL M.toGradedVect
      (Int.sub_add_cancel (0 : ℤ) 0) (M.act (c j) (g j)))) := by
  rw [fd_sum M g c h00, zero_def, add_def, zero_add]
  exact hy

theorem fd_zero_of_ne (M : DGMod (dualNumbersAlg k)) {d : ℤ} (hd : d ≠ 0)
    (c : (dualNumbersAlg k).V (d - 0)) : c = (dualNumbersAlg k).zero :=
  funext fun h => absurd h (by omega)

theorem fdFilt (M : DGMod (dualNumbersAlg k)) (hM : IsFinDimDegZero M) (r : ℕ) (g : Fin r → M.V 0)
    (hg : ∀ x : M.V 0, ∃! c : Fin r → k × k, x = ∑ j, ((c j).1 • g j + (c j).2 • epsL M (g j))) :
    IsFiniteSemiFreeLen M 1 := by
  refine ⟨{
    stage := fun i _ x => i.1 = 1 ∨ x = M.zero
    stage_zero_mem := fun _ _ => Or.inr rfl
    stage_add := ?_
    stage_neg := ?_
    stage_smul := ?_
    stage_act := ?_
    stage_d := ?_
    stage_bot := fun _ _ => ⟨fun h => h.resolve_left Nat.zero_ne_one, Or.inr⟩
    stage_mono := fun i _ _ _ => Or.inl (show i.1 + 1 = 1 by have := i.2; omega)
    stage_top := fun _ _ => Or.inl rfl
    rank := fun _ => r
    genDeg := fun _ _ => 0
    gen := fun _ j => g j
    gen_mem := fun i _ => Or.inl (show i.1 + 1 = 1 by have := i.2; omega)
    gen_d_mem := fun _ j => Or.inr (hM.1 _ (by omega) _)
    decompY := fun _ _ _ _ => M.zero
    decompC := fun _ d x _ j => fun h =>
      Classical.choose (hg (castL M.toGradedVect (by omega : d = 0) x)).exists j
    decompY_mem := fun _ _ _ _ => Or.inr rfl
    decomp_eq := ?_
    decomp_uniq := ?_ }⟩
  · intro i d x y hx hy
    rcases hx with h | h
    · exact Or.inl h
    rcases hy with h' | h'
    · exact Or.inl h'
    right; simp only [h, h', add_def, zero_def, add_zero]
  · intro i d x hx
    rcases hx with h | h
    · exact Or.inl h
    right; simp only [h, neg_def, zero_def, neg_zero]
  · intro i d c x hx
    rcases hx with h | h
    · exact Or.inl h
    right; simp only [h, smul_def, zero_def, smul_zero]
  · intro i q d a x hx
    rcases hx with h | h
    · exact Or.inl h
    right; rw [h, zero_def]; exact actF_zero_right M rfl a
  · intro i d x hx
    rcases hx with h | h
    · exact Or.inl h
    right; rw [h, d_eq_dL, zero_def, map_zero]; rfl
  · intro i d x hx
    rcases eq_or_ne d 0 with rfl | hd
    · have hs := Classical.choose_spec (hg (castL M.toGradedVect (rfl : (0 : ℤ) = 0) x)).exists
      exact fd_eq M g (fun j _ => Classical.choose
        (hg (castL M.toGradedVect (rfl : (0 : ℤ) = 0) x)).exists j) (by omega) x
        ((castL_rfl M.toGradedVect rfl x).symm.trans hs)
    · exact (hM.1 d hd x).trans (hM.1 d hd _).symm
  · intro i d y₁ y₂ c₁ c₂ h1 h2 he
    have e1 : y₁ = M.zero := h1.resolve_left (show ¬ i.1 = 1 by have := i.2; omega)
    have e2 : y₂ = M.zero := h2.resolve_left (show ¬ i.1 = 1 by have := i.2; omega)
    subst e1
    subst e2
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne d 0 with rfl | hd
    · have h00 : (0 : ℤ) - 0 = 0 := by omega
      have he' : M.add M.zero (finSum M.toGradedVect (fun j => castL M.toGradedVect
          (Int.sub_add_cancel (0 : ℤ) 0) (M.act (c₁ j) (g j)))) =
          M.add M.zero (finSum M.toGradedVect (fun j => castL M.toGradedVect
          (Int.sub_add_cancel (0 : ℤ) 0) (M.act (c₂ j) (g j)))) := he
      rw [fd_sum M g _ h00, fd_sum M g _ h00, zero_def, add_def, add_def, zero_add,
        zero_add] at he'
      have hu := (hg (∑ j, ((c₁ j h00).1 • g j + (c₁ j h00).2 • epsL M (g j)))).unique
        (y₁ := fun j => c₁ j h00) (y₂ := fun j => c₂ j h00) rfl he'
      intro j
      funext h
      exact congrFun hu j
    · intro j
      rw [fd_zero_of_ne M hd (c₁ j), fd_zero_of_ne M hd (c₂ j)]

theorem part3 (M : DGMod (dualNumbersAlg k)) (hM : IsFinDimDegZero M) :
    IsFiniteSemiFree M ↔ ∀ (BR : BarResolution (dualNumbersAlg k) M),
      ∃ σ : DGModHom M BR.B, ∀ d (x : M.V d), BR.eps.f (σ.f x) = x := by
  constructor
  · rintro ⟨p, ⟨F⟩⟩ BR
    obtain ⟨σ, h1, -⟩ := part2 BR F
    exact ⟨σ, h1⟩
  · intro h
    obtain ⟨σ, hσ⟩ := h (barRes (dualNumbersAlg k) M)
    haveI := fdFinite M hM
    obtain ⟨r, g, hg⟩ := freeBasis (epsL M) (epsL_sq M) (secKer M σ hσ)
    exact ⟨1, fdFilt M hM r g hg⟩

end Part3

/-! 4, 5. Non-semi-free modules; the projective module `k × 0` -/

section Part45
variable {k : Type} [Field k]

/-- A nonzero degree-`0` element killing a nonzero module rules out semi-free filtrations. -/
theorem notSF {A : DGAlg k} (M : DGMod A) (a : A.V 0) (ha : a ≠ 0)
    (hkill : ∀ (q : ℤ) (m : M.V q), M.act a m = M.zero)
    (hne : ∃ (d : ℤ) (x : M.V d), x ≠ M.zero) : ¬ IsFiniteSemiFree M := by
  rintro ⟨p, ⟨F⟩⟩
  obtain ⟨d, x, hx⟩ := hne
  have hrank : ∀ i : Fin p, F.rank i = 0 := by
    intro i
    by_contra hr
    obtain ⟨j⟩ : Nonempty (Fin (F.rank i)) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
    have hL : ∀ j' : Fin (F.rank i), castL M.toGradedVect
        (Int.sub_add_cancel (F.genDeg i j) (F.genDeg i j'))
        (M.act (if h : j' = j then castL A.toGradedVect (by subst h; omega) a else 0)
          (F.gen i j')) = 0 := by
      intro j'
      by_cases h : j' = j
      · subst h
        rw [dif_pos rfl, ← actF_eq_castL,
          actF_castA M _ _ (by omega : 0 + F.genDeg i j' = F.genDeg i j'), actF_eq_castL, hkill,
          zero_def, map_zero]
      · rw [dif_neg h, ← actF_eq_castL]
        exact actF_zero_left M _ _
    have hR : ∀ j' : Fin (F.rank i), castL M.toGradedVect
        (Int.sub_add_cancel (F.genDeg i j) (F.genDeg i j'))
        (M.act (0 : A.V (F.genDeg i j - F.genDeg i j')) (F.gen i j')) = 0 := by
      intro j'
      rw [← actF_eq_castL]
      exact actF_zero_left M _ _
    have key := F.decomp_uniq i (F.genDeg i j) M.zero M.zero
      (fun j' => if h : j' = j then castL A.toGradedVect (by subst h; omega) a else 0)
      (fun _ => 0) (F.stage_zero_mem _ _) (F.stage_zero_mem _ _)
      (by simp only [rec_castL, finSum_eq_sum, hL, hR])
    have h2 : castL A.toGradedVect (by omega : (0 : ℤ) = F.genDeg i j - F.genDeg i j) a = 0 := by
      have h3 := key.2 j
      rwa [dif_pos rfl] at h3
    apply ha
    have h4 := congrArg (castL A.toGradedVect (by omega : F.genDeg i j - F.genDeg i j = 0)) h2
    rwa [castL_castL, castL_rfl, map_zero] at h4
  have hall : ∀ (i : ℕ) (hi : i ≤ p) (d : ℤ) (x : M.V d),
      F.stage ⟨i, Nat.lt_succ_of_le hi⟩ d x → x = M.zero := by
    intro i
    induction i with
    | zero => intro hi d x hx; exact (F.stage_bot d x).1 hx
    | succ n ih =>
      intro hi d x hx
      haveI : IsEmpty (Fin (F.rank ⟨n, hi⟩)) := by rw [hrank]; infer_instance
      rw [F.decomp_eq ⟨n, hi⟩ d x hx, ih (Nat.le_of_succ_le hi) d _ (F.decompY_mem ⟨n, hi⟩ d x hx)]
      simp only [finSum_eq_sum, Finset.univ_eq_empty, Finset.sum_empty, add_def, zero_def,
        add_zero]
  exact hx (hall p le_rfl d x (F.stage_top d x))

theorem trivFD : IsFinDimDegZero (dualNumbersTrivMod k) := by
  refine ⟨fun d hd x => funext fun h => absurd h hd, 1, fun x _ => x rfl, fun v _ => v 0,
    fun x y i => rfl, fun c x i => rfl, fun x => rfl, fun v => ?_⟩
  funext i
  show v 0 = v i
  rw [Subsingleton.elim i 0]

theorem epsD_ne : epsD k ≠ 0 := by
  intro h
  have h2 : (1 : k) = 0 := congrArg Prod.snd (congrFun h rfl)
  exact one_ne_zero h2

theorem triv_kill : ∀ (q : ℤ) (m : (dualNumbersTrivMod k).V q),
    (dualNumbersTrivMod k).act (epsD k) m = (dualNumbersTrivMod k).zero := by
  intro q m
  funext h
  simp [dualNumbersTrivMod, epsD]

theorem triv_ne : ∃ (d : ℤ) (x : (dualNumbersTrivMod k).V d), x ≠ (dualNumbersTrivMod k).zero := by
  refine ⟨0, fun _ => 1, fun h => ?_⟩
  have h2 : (1 : k) = 0 := congrFun h rfl
  exact one_ne_zero h2

theorem fD_ne : fD k ≠ 0 := by
  intro h
  have h2 : (1 : k) = 0 := congrArg Prod.snd (congrFun h rfl)
  exact one_ne_zero h2

theorem prod_kill : ∀ (q : ℤ) (m : (prodFieldLeftMod k).V q),
    (prodFieldLeftMod k).act (fD k) m = (prodFieldLeftMod k).zero := by
  intro q m
  funext h
  simp [prodFieldLeftMod, fD]

theorem prod_ne : ∃ (d : ℤ) (x : (prodFieldLeftMod k).V d), x ≠ (prodFieldLeftMod k).zero := by
  refine ⟨0, fun _ => 1, fun h => ?_⟩
  have h2 : (1 : k) = 0 := congrFun h rfl
  exact one_ne_zero h2

/-- the section `m ↦ (1,0) · ι m` -/
def prodSecF (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)) {d : ℤ}
    (x : (prodFieldLeftMod k).V d) : BR.B.V d :=
  actF BR.B (zero_add d) (eL k) (BR.iota x)

theorem prodSec_act (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)) {p q : ℤ}
    (a : (prodFieldAlg k).V p) (x : (prodFieldLeftMod k).V q) :
    prodSecF BR ((prodFieldLeftMod k).act a x) = BR.B.act a (prodSecF BR x) := by
  have iota_castL : ∀ {u v : ℤ} (h : u = v) (y : (prodFieldLeftMod k).V u),
      BR.iota (castL (prodFieldLeftMod k).toGradedVect h y) = castL BR.B.toGradedVect h (BR.iota y) := by
    intro u v h y; subst h; rfl
  have hcastA : ∀ {u v : ℤ} (e : u = v) (w : (prodFieldAlg k).V u) (hb : v = 0),
      (castL (prodFieldAlg k).toGradedVect e w) hb = w (e.trans hb) := by
    intro u v e w hb; subst e; rfl
  unfold prodSecF
  by_cases hp : p = 0
  · subst hp
    have hact : (prodFieldLeftMod k).act a x =
        (prodFieldLeftMod k).act ((prodFieldAlg k).smul (a rfl).1 (prodFieldAlg k).one) x := by
      funext h
      simp [prodFieldLeftMod, prodFieldAlg]
    have hone : (prodFieldLeftMod k).act (prodFieldAlg k).one x =
        castL (prodFieldLeftMod k).toGradedVect (zero_add q).symm x := by
      have h1 := (prodFieldLeftMod k).one_act x
      rw [rec_castL] at h1
      conv_rhs => rw [← h1]
      rw [castL_castL, castL_rfl]
    have hmul : (prodFieldAlg k).mul a (eL k) = castL (prodFieldAlg k).toGradedVect
        (by omega : (0 : ℤ) = 0 + 0) ((prodFieldAlg k).smul (a rfl).1 (eL k)) := by
      funext h
      rw [hcastA]
      simp [prodFieldAlg, eL]
    rw [hact, (prodFieldLeftMod k).act_smul_left, hone, BR.iota_smul, iota_castL, smul_def,
      actF_smul_right, actF_castN BR.B _ _ (by omega : 0 + q = 0 + q)]
    rw [show BR.B.act a (actF BR.B (zero_add q) (eL k) (BR.iota x)) =
        actF BR.B rfl a (actF BR.B (zero_add q) (eL k) (BR.iota x)) from rfl,
      ← actF_assoc BR.B (by omega : 0 + 0 + q = 0 + q), hmul,
      actF_castA BR.B _ _ (by omega : 0 + q = 0 + q), smul_def, actF_smul_left]
  · have ha0 : a = 0 := funext fun h => absurd h hp
    have hx0 : (prodFieldLeftMod k).act a x = 0 := by
      rw [ha0]; exact actF_zero_left _ rfl x
    rw [hx0, iota_zero, actF_zero_right, ha0]
    exact (actF_zero_left BR.B rfl _).symm

theorem prodSec_d (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)) {d : ℤ}
    (x : (prodFieldLeftMod k).V d) :
    prodSecF BR ((prodFieldLeftMod k).d x) = BR.B.d (prodSecF BR x) := by
  unfold prodSecF
  rw [d_actF BR.B (zero_add d) (by omega) (by omega), iotaChain,
    show (prodFieldAlg k).d (eL k) = 0 from rfl, actF_zero_left, zero_add, sign_zero, one_smul]

theorem prodSec_eps (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)) {d : ℤ}
    (x : (prodFieldLeftMod k).V d) : BR.eps.f (prodSecF BR x) = x := by
  have hcast : ∀ {a b : ℤ} (e : a = b) (u : (prodFieldLeftMod k).V a) (hb : b = 0),
      (castL (prodFieldLeftMod k).toGradedVect e u) hb = u (e.trans hb) := by
    intro a b e u hb; subst e; rfl
  unfold prodSecF
  rw [hom_actF, BR.eps_iota, actF_eq_castL]
  funext hb
  rw [hcast]
  simp [prodFieldLeftMod, eL]

theorem prodSec (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)) :
    ∃ σ : DGModHom (prodFieldLeftMod k) BR.B,
      (∀ d (x : (prodFieldLeftMod k).V d), BR.eps.f (σ.f x) = x) ∧
      (∀ d (x : (prodFieldLeftMod k).V d), BR.barStage 0 d (σ.f x)) := by
  refine ⟨{ f := fun x => prodSecF BR x
            map_add := fun x y => ?_
            map_smul := fun c x => ?_
            map_act := fun a x => prodSec_act BR a x
            map_d := fun x => prodSec_d BR x }, fun d x => prodSec_eps BR x, fun d x => ?_⟩
  · show actF BR.B _ (eL k) (BR.iota _) = _
    rw [BR.iota_add]
    exact actF_add_right BR.B _ _ _ _
  · show actF BR.B _ (eL k) (BR.iota _) = _
    rw [BR.iota_smul]
    exact actF_smul_right BR.B _ _ _ _
  · exact bar_actF BR 0 _ (eL k) _ (BR.iota_mem_zero x)

end Part45

end
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_366928.main := by
  intro k _ _
  refine ⟨fun A M => ⟨Sol.barRes A M⟩, fun A M BR p hF => ?_, fun M hM => Sol.part3 M hM,
    ⟨Sol.trivFD, Sol.notSF _ (Sol.epsD k) Sol.epsD_ne Sol.triv_kill Sol.triv_ne⟩,
    ⟨Sol.prodSec, Sol.notSF _ (Sol.fD k) Sol.fD_ne Sol.prod_kill Sol.prod_ne⟩⟩
  obtain ⟨F⟩ := hF
  exact Sol.part2 BR F
