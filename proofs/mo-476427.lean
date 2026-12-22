import OMAStatements.S_mo_476427
import Mathlib

namespace Sol

open OMA.S_mo_476427 (AbGroup AbHom AbIso StrictMonoFin faceSimplex CoverSheaf CoverSheafHom
  cechCochain altSign altSum cechDiff CechCocycle IsCechCoboundary cechSetoid cechH CohomTheory
  ProjAffinePoint stdAffineOpen FinSuppInt PolyNonneg PolyNonpos cechDiffP1)

/-! Additive structure on the abstract groups -/

instance abInst (A : AbGroup) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := @nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩)

@[simp] theorem add_def (A : AbGroup) (x y : A.carrier) : A.add x y = x + y := rfl
@[simp] theorem zero_def (A : AbGroup) : A.zero = (0 : A.carrier) := rfl
@[simp] theorem neg_def (A : AbGroup) (x : A.carrier) : A.neg x = -x := rfl

def toAMH {A B : AbGroup} (f : AbHom A B) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem hom_add {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := (toAMH f).map_zero

theorem hom_zero' {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := (toAMH f).map_zero

theorem hom_neg {A B : AbGroup} (f : AbHom A B) (x : A.carrier) : f.toFun (-x) = -f.toFun x :=
  (toAMH f).map_neg x

theorem hom_sub {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAMH f).map_sub x y

theorem hom_sum {A B : AbGroup} (f : AbHom A B) {ι : Type} (s : Finset ι) (g : ι → A.carrier) :
    f.toFun (∑ i ∈ s, g i) = ∑ i ∈ s, f.toFun (g i) := map_sum (toAMH f) g s

/-! Alternating signs and sums -/

theorem altSign_even (A : AbGroup) (k : ℕ) (x : A.carrier) (h : k % 2 = 0) :
    altSign A k x = x := if_pos h

theorem altSign_odd (A : AbGroup) (k : ℕ) (x : A.carrier) (h : ¬ k % 2 = 0) :
    altSign A k x = -x := if_neg h

theorem altSign_hom {A B : AbGroup} (f : AbHom A B) (k : ℕ) (x : A.carrier) :
    f.toFun (altSign A k x) = altSign B k (f.toFun x) := by
  by_cases h : k % 2 = 0
  · rw [altSign_even A k x h, altSign_even B k _ h]
  · rw [altSign_odd A k x h, altSign_odd B k _ h, hom_neg]

theorem altSign_add (A : AbGroup) (k : ℕ) (x y : A.carrier) :
    altSign A k (x + y) = altSign A k x + altSign A k y := by
  by_cases h : k % 2 = 0
  · rw [altSign_even A k _ h, altSign_even A k _ h, altSign_even A k _ h]
  · rw [altSign_odd A k _ h, altSign_odd A k _ h, altSign_odd A k _ h, neg_add]

theorem altSign_sum (A : AbGroup) (k : ℕ) {ι : Type} (s : Finset ι) (g : ι → A.carrier) :
    altSign A k (∑ i ∈ s, g i) = ∑ i ∈ s, altSign A k (g i) := by
  by_cases h : k % 2 = 0
  · rw [altSign_even A k _ h]
    exact Finset.sum_congr rfl (fun i _ => (altSign_even A k _ h).symm)
  · rw [altSign_odd A k _ h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => (altSign_odd A k _ h).symm)

theorem altSign_altSign (A : AbGroup) (j i : ℕ) (x : A.carrier) :
    altSign A j (altSign A i x) = altSign A (j + i) x := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · rw [altSign_even A i _ hi, altSign_even A j _ hj, altSign_even A (j + i) _ (by omega)]
  · rw [altSign_even A i _ hi, altSign_odd A j _ hj, altSign_odd A (j + i) _ (by omega)]
  · rw [altSign_odd A i _ hi, altSign_even A j _ hj, altSign_odd A (j + i) _ (by omega)]
  · rw [altSign_odd A i _ hi, altSign_odd A j _ hj, altSign_even A (j + i) _ (by omega), neg_neg]

theorem altSign_succ_add (A : AbGroup) (k : ℕ) (x : A.carrier) :
    altSign A (k + 1) x + altSign A k x = 0 := by
  by_cases h : k % 2 = 0
  · rw [altSign_odd A (k + 1) x (by omega), altSign_even A k x h, neg_add_cancel]
  · rw [altSign_even A (k + 1) x (by omega), altSign_odd A k x h, add_neg_cancel]

theorem altSum_eq (A : AbGroup) : ∀ (m : ℕ) (f : Fin m → A.carrier),
    altSum A m f = ∑ i : Fin m, altSign A i.val (f i)
  | 0, f => by rw [Fin.sum_univ_zero]; rfl
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [← altSum_eq A m]
    rfl

/-! The square of the Cech differential vanishes -/

def invol (p : ℕ) (x : Fin (p + 1 + 2) × Fin (p + 2)) : Fin (p + 1 + 2) × Fin (p + 2) :=
  if h : x.2.val < x.1.val then
    (⟨x.2.val, by omega⟩, ⟨x.1.val - 1, by omega⟩)
  else
    (⟨x.2.val + 1, by omega⟩, ⟨x.1.val, by omega⟩)

theorem invol_lt (p j i : ℕ) (hj : j + 1 < p + 1 + 2) (hi : i < p + 2) (h : i ≤ j) :
    invol p (⟨j + 1, hj⟩, ⟨i, hi⟩) = (⟨i, by omega⟩, ⟨j, by omega⟩) := by
  unfold invol
  dsimp only
  rw [dif_pos (show i < j + 1 by omega)]
  rfl

theorem invol_ge (p j i : ℕ) (hj : j < p + 1 + 2) (hi : i < p + 2) (h : ¬ i < j) :
    invol p (⟨j, hj⟩, ⟨i, hi⟩) = (⟨i + 1, by omega⟩, ⟨j, by omega⟩) := by
  unfold invol
  dsimp only
  rw [dif_neg h]

theorem invol_invol (p : ℕ) (x : Fin (p + 1 + 2) × Fin (p + 2)) : invol p (invol p x) = x := by
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := x
  by_cases h : i < j
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [invol_lt p j' i hj hi (by omega), invol_ge p i j' (by omega) (by omega) (by omega)]
  · rw [invol_ge p j i hj hi h, invol_lt p i j (by omega) (by omega) (by omega)]

theorem dd_abstract (A : AbGroup) (p : ℕ) (T : Fin (p + 1 + 2) → Fin (p + 2) → A.carrier)
    (hT : ∀ (a b : ℕ) (ha : a < p + 2) (hb : b < p + 2), a ≤ b →
      T ⟨b + 1, by omega⟩ ⟨a, ha⟩ = T ⟨a, by omega⟩ ⟨b, hb⟩) :
    ∑ j : Fin (p + 1 + 2), ∑ i : Fin (p + 2), altSign A (j.val + i.val) (T j i) = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution (invol p) ?_ ?_ (fun _ => Finset.mem_univ _) (invol_invol p)
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases h : i < j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [invol_lt p j' i hj hi (by omega)]
      dsimp only
      rw [hT i j' hi (by omega) (by omega), show j' + 1 + i = (i + j') + 1 by omega]
      exact altSign_succ_add A (i + j') _
    · rw [invol_ge p j i hj hi h]
      dsimp only
      rw [← hT j i (by omega) hi (by omega), show i + 1 + j = (j + i) + 1 by omega, add_comm]
      exact altSign_succ_add A (j + i) _
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _ heq
    by_cases h : i < j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [invol_lt p j' i hj hi (by omega)] at heq
      have h1 := congrArg (fun x => x.1.val) heq
      dsimp only at h1
      omega
    · rw [invol_ge p j i hj hi h] at heq
      have h1 := congrArg (fun x => x.2.val) heq
      have h2 := congrArg (fun x => x.1.val) heq
      dsimp only at h1 h2
      omega

theorem transport_eq {n p : ℕ} (F : CoverSheaf n) (c : ∀ σ : StrictMonoFin n p, (F.sec σ).carrier)
    {s t : StrictMonoFin n p} (h : s = t) : (h ▸ c s : (F.sec t).carrier) = c t := by
  subst h; rfl

theorem dd_zero {n : ℕ} (F : CoverSheaf n) (p : ℕ) (c : (cechCochain F p).carrier) :
    cechDiff F (p + 1) (cechDiff F p c) = (cechCochain F (p + 2)).zero := by
  funext τ
  show altSum (F.sec τ) (p + 1 + 2) (fun j => (F.resFace j τ).toFun
      (altSum (F.sec (faceSimplex j τ)) (p + 2) (fun i => (F.resFace i (faceSimplex j τ)).toFun
        (c (faceSimplex i (faceSimplex j τ)))))) = 0
  simp only [altSum_eq, hom_sum, altSign_hom, altSign_sum, altSign_altSign]
  refine dd_abstract (F.sec τ) p (fun j i => (F.resFace j τ).toFun
    ((F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ))))) ?_
  intro a b ha hb hab
  have key := F.res_face_face τ a b ha hb hab
    (c (faceSimplex ⟨a, by omega⟩ (faceSimplex ⟨b + 1, by omega⟩ τ)))
  refine key.trans ?_
  exact congrArg (fun z => (F.resFace ⟨a, by omega⟩ τ).toFun
    ((F.resFace ⟨b, hb⟩ (faceSimplex ⟨a, by omega⟩ τ)).toFun z)) (transport_eq F c _)

theorem dd_zero' {n : ℕ} (F : CoverSheaf n) (p : ℕ) (c : (cechCochain F p).carrier) :
    cechDiff F (p + 1) (cechDiff F p c) = 0 := dd_zero F p c

/-! Additivity of the differential and of cochain maps -/

theorem diff_add {n : ℕ} (F : CoverSheaf n) (p : ℕ) (c1 c2 : (cechCochain F p).carrier) :
    cechDiff F p (c1 + c2) = cechDiff F p c1 + cechDiff F p c2 := by
  funext σ
  show altSum (F.sec σ) (p + 2)
      (fun k => (F.resFace k σ).toFun (c1 (faceSimplex k σ) + c2 (faceSimplex k σ))) =
    altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c1 (faceSimplex k σ))) +
    altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c2 (faceSimplex k σ)))
  simp only [altSum_eq, hom_add, altSign_add, Finset.sum_add_distrib]

def diffHom {n : ℕ} (F : CoverSheaf n) (p : ℕ) :
    (cechCochain F p).carrier →+ (cechCochain F (p + 1)).carrier :=
  AddMonoidHom.mk' (cechDiff F p) (diff_add F p)

theorem diff_sub {n : ℕ} (F : CoverSheaf n) (p : ℕ) (c1 c2 : (cechCochain F p).carrier) :
    cechDiff F p (c1 - c2) = cechDiff F p c1 - cechDiff F p c2 := (diffHom F p).map_sub c1 c2

theorem diff_zero {n : ℕ} (F : CoverSheaf n) (p : ℕ) : cechDiff F p 0 = 0 :=
  (diffHom F p).map_zero

def cmap {n : ℕ} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : ℕ)
    (c : (cechCochain F p).carrier) : (cechCochain G p).carrier :=
  fun σ => (φ.mapSec σ).toFun (c σ)

theorem cmap_add {n : ℕ} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : ℕ)
    (c1 c2 : (cechCochain F p).carrier) : cmap φ p (c1 + c2) = cmap φ p c1 + cmap φ p c2 :=
  funext fun σ => hom_add (φ.mapSec σ) (c1 σ) (c2 σ)

def cmapHom {n : ℕ} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : ℕ) :
    (cechCochain F p).carrier →+ (cechCochain G p).carrier :=
  AddMonoidHom.mk' (cmap φ p) (cmap_add φ p)

theorem cmap_sub {n : ℕ} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : ℕ)
    (c1 c2 : (cechCochain F p).carrier) : cmap φ p (c1 - c2) = cmap φ p c1 - cmap φ p c2 :=
  (cmapHom φ p).map_sub c1 c2

theorem cmap_zero {n : ℕ} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : ℕ) :
    cmap φ p 0 = 0 := (cmapHom φ p).map_zero

theorem cmap_diff {n : ℕ} {F G : CoverSheaf n} (φ : CoverSheafHom F G) (p : ℕ)
    (c : (cechCochain F p).carrier) : cechDiff G p (cmap φ p c) = cmap φ (p + 1) (cechDiff F p c) := by
  funext σ
  show altSum (G.sec σ) (p + 2) (fun k => (G.resFace k σ).toFun
      ((φ.mapSec (faceSimplex k σ)).toFun (c (faceSimplex k σ)))) =
    (φ.mapSec σ).toFun (altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (c (faceSimplex k σ))))
  simp only [φ.commFace, altSum_eq, hom_sum, altSign_hom]

/-! Degree zero -/

theorem diff0_apply {n : ℕ} (F : CoverSheaf n) (c : (cechCochain F 0).carrier)
    (σ : StrictMonoFin n 1) :
    cechDiff F 0 c σ = (F.resFace ⟨0, by decide⟩ σ).toFun (c (faceSimplex ⟨0, by decide⟩ σ)) -
      (F.resFace ⟨1, by decide⟩ σ).toFun (c (faceSimplex ⟨1, by decide⟩ σ)) := by
  show (F.sec σ).add ((F.sec σ).add (F.sec σ).zero
      (altSign (F.sec σ) 0 ((F.resFace ⟨0, by decide⟩ σ).toFun (c (faceSimplex ⟨0, by decide⟩ σ)))))
      (altSign (F.sec σ) 1 ((F.resFace ⟨1, by decide⟩ σ).toFun (c (faceSimplex ⟨1, by decide⟩ σ)))) = _
  rw [altSign_even _ 0 _ rfl, altSign_odd _ 1 _ (by decide)]
  simp only [add_def, zero_def]
  rw [zero_add, sub_eq_add_neg]

theorem cocycle0 {n : ℕ} (F : CoverSheaf n) (c : (cechCochain F 0).carrier)
    (hc : cechDiff F 0 c = (cechCochain F (0 + 1)).zero) (σ : StrictMonoFin n 1) :
    (F.resFace ⟨0, by decide⟩ σ).toFun (c (faceSimplex ⟨0, by decide⟩ σ)) =
      (F.resFace ⟨1, by decide⟩ σ).toFun (c (faceSimplex ⟨1, by decide⟩ σ)) := by
  have h := congrFun hc σ
  rw [diff0_apply] at h
  exact sub_eq_zero.mp h

noncomputable def glue0 {n : ℕ} (F : CoverSheaf n) (c : CechCocycle F 0) : F.secGlobal.carrier :=
  Classical.choose (F.sheaf_glue c.1 (cocycle0 F c.1 c.2))

theorem glue0_spec {n : ℕ} (F : CoverSheaf n) (c : CechCocycle F 0) (σ : StrictMonoFin n 0) :
    (F.resGlobal σ).toFun (glue0 F c) = c.1 σ :=
  Classical.choose_spec (F.sheaf_glue c.1 (cocycle0 F c.1 c.2)) σ

def resG {n : ℕ} (F : CoverSheaf n) (x : F.secGlobal.carrier) : (cechCochain F 0).carrier :=
  fun σ => (F.resGlobal σ).toFun x

theorem resG_cocycle {n : ℕ} (F : CoverSheaf n) (x : F.secGlobal.carrier) :
    cechDiff F 0 (resG F x) = 0 := by
  funext σ
  exact (diff0_apply F _ σ).trans (sub_eq_zero.mpr (F.res_global_compat σ x))

theorem resG_add {n : ℕ} (F : CoverSheaf n) (x y : F.secGlobal.carrier) :
    resG F (x + y) = resG F x + resG F y := funext fun σ => hom_add (F.resGlobal σ) x y

theorem resG_sub {n : ℕ} (F : CoverSheaf n) (x y : F.secGlobal.carrier) :
    resG F (x - y) = resG F x - resG F y := funext fun σ => hom_sub (F.resGlobal σ) x y

theorem cocyc_add {n : ℕ} (F : CoverSheaf n) (p : ℕ) (c1 c2 : CechCocycle F p) :
    cechDiff F p (c1.1 + c2.1) = 0 := by
  have h1 : cechDiff F p c1.1 = 0 := c1.2
  have h2 : cechDiff F p c2.1 = 0 := c2.2
  rw [diff_add, h1, h2, add_zero]

theorem cechH_eq_iff {n : ℕ} (F : CoverSheaf n) (p : ℕ) (c1 c2 : CechCocycle F p) :
    Quotient.mk (cechSetoid F p) c1 = Quotient.mk (cechSetoid F p) c2 ↔
      IsCechCoboundary F p (c1.1 - c2.1) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

noncomputable def H0iso {n : ℕ} (F : CoverSheaf n) : AbIso (cechH F 0) F.secGlobal where
  toHom := ⟨Quotient.lift (glue0 F) (fun c1 c2 h => by
      have h' : c1.1 - c2.1 = 0 := h
      exact congrArg (glue0 F) (Subtype.ext (sub_eq_zero.mp h'))), by
    intro x y
    obtain ⟨c1, rfl⟩ := Quotient.exists_rep x
    obtain ⟨c2, rfl⟩ := Quotient.exists_rep y
    apply F.sheaf_sep
    intro σ
    have e1 := glue0_spec F c1 σ
    have e2 := glue0_spec F c2 σ
    have e3 := glue0_spec F ⟨c1.1 + c2.1, cocyc_add F 0 c1 c2⟩ σ
    exact e3.trans ((congrArg₂ (· + ·) e1 e2).symm.trans ((F.resGlobal σ).map_add _ _).symm)⟩
  invHom := ⟨fun x => Quotient.mk (cechSetoid F 0) ⟨resG F x, resG_cocycle F x⟩, by
    intro x y
    exact congrArg (Quotient.mk (cechSetoid F 0)) (Subtype.ext (resG_add F x y))⟩
  left_inv := by
    intro z
    obtain ⟨c, rfl⟩ := Quotient.exists_rep z
    exact congrArg (Quotient.mk (cechSetoid F 0)) (Subtype.ext (funext (glue0_spec F c)))
  right_inv := by
    intro x
    exact F.sheaf_sep _ _ (fun σ => glue0_spec F ⟨resG F x, resG_cocycle F x⟩ σ)

/-! Isomorphism bookkeeping -/

def isoSymm {A B : AbGroup} (e : AbIso A B) : AbIso B A :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def isoTrans {A B C : AbGroup} (e : AbIso A B) (f : AbIso B C) : AbIso A C :=
  ⟨⟨fun x => f.toHom.toFun (e.toHom.toFun x), fun x y => by
      show f.toHom.toFun (e.toHom.toFun (A.add x y)) = C.add _ _
      rw [e.toHom.map_add, f.toHom.map_add]⟩,
   ⟨fun z => e.invHom.toFun (f.invHom.toFun z), fun x y => by
      show e.invHom.toFun (f.invHom.toFun (C.add x y)) = A.add _ _
      rw [f.invHom.map_add, e.invHom.map_add]⟩,
   fun x => by
      show e.invHom.toFun (f.invHom.toFun (f.toHom.toFun (e.toHom.toFun x))) = x
      rw [f.left_inv, e.left_inv],
   fun z => by
      show f.toHom.toFun (e.toHom.toFun (e.invHom.toFun (f.invHom.toFun z))) = z
      rw [e.right_inv, f.right_inv]⟩

theorem isoOfRel (Z X : AbGroup) (Y : Type) (u : Y → Z.carrier) (v : Y → X.carrier)
    (hu : ∀ z, ∃ y, u y = z) (hv : ∀ x, ∃ y, v y = x)
    (huv : ∀ y y', u y = u y' ↔ v y = v y')
    (hadd : ∀ y1 y2, ∃ y3, u y3 = Z.add (u y1) (u y2) ∧ v y3 = X.add (v y1) (v y2)) :
    Nonempty (AbIso Z X) := by
  let g : Z.carrier → X.carrier := fun z => v (Classical.choose (hu z))
  let h : X.carrier → Z.carrier := fun x => u (Classical.choose (hv x))
  have hg : ∀ y, g (u y) = v y := fun y => (huv _ _).mp (Classical.choose_spec (hu (u y)))
  have hh : ∀ y, h (v y) = u y := fun y => (huv _ _).mpr (Classical.choose_spec (hv (v y)))
  refine ⟨⟨⟨g, ?_⟩, ⟨h, ?_⟩, ?_, ?_⟩⟩
  · intro z1 z2
    obtain ⟨y1, rfl⟩ := hu z1
    obtain ⟨y2, rfl⟩ := hu z2
    obtain ⟨y3, h3u, h3v⟩ := hadd y1 y2
    rw [← h3u, hg, hg, hg, h3v]
  · intro x1 x2
    obtain ⟨y1, rfl⟩ := hv x1
    obtain ⟨y2, rfl⟩ := hv x2
    obtain ⟨y3, h3u, h3v⟩ := hadd y1 y2
    rw [← h3v, hh, hh, hh, h3u]
  · intro z
    obtain ⟨y, rfl⟩ := hu z
    show h (g (u y)) = u y
    rw [hg, hh]
  · intro x
    obtain ⟨y, rfl⟩ := hv x
    show g (h (v y)) = v y
    rw [hh, hg]

/-! Short exact sequences of cover sheaves and connecting maps -/

structure SES {n : ℕ} (F I Q : CoverSheaf n) where
  ι : CoverSheafHom F I
  π : CoverSheafHom I Q
  inj : ∀ {p} (σ : StrictMonoFin n p) (x y : (F.sec σ).carrier),
    (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y
  ex : ∀ {p} (σ : StrictMonoFin n p) (y : (I.sec σ).carrier),
    (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y
  surj : ∀ {p} (σ : StrictMonoFin n p) (z : (Q.sec σ).carrier), ∃ y, (π.mapSec σ).toFun y = z
  acyc : ∀ p (x : (cechH I (p + 1)).carrier), x = (cechH I (p + 1)).zero

theorem c_inj {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ)
    (a a' : (cechCochain F p).carrier) (h : cmap S.ι p a = cmap S.ι p a') : a = a' :=
  funext fun σ => S.inj σ _ _ (congrFun h σ)

theorem c_ex {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ)
    (b : (cechCochain I p).carrier) (h : cmap S.π p b = 0) : ∃ a, cmap S.ι p a = b :=
  ⟨fun σ => Classical.choose ((S.ex σ (b σ)).mp (congrFun h σ)),
   funext fun σ => Classical.choose_spec ((S.ex σ (b σ)).mp (congrFun h σ))⟩

theorem c_pi_iota {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ)
    (a : (cechCochain F p).carrier) : cmap S.π p (cmap S.ι p a) = 0 :=
  funext fun σ => (S.ex σ _).mpr ⟨a σ, rfl⟩

theorem c_surj {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ)
    (z : (cechCochain Q p).carrier) : ∃ b, cmap S.π p b = z :=
  ⟨fun σ => Classical.choose (S.surj σ (z σ)),
   funext fun σ => Classical.choose_spec (S.surj σ (z σ))⟩

theorem I_exact {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ)
    (z : (cechCochain I (p + 1)).carrier) (hz : cechDiff I (p + 1) z = 0) :
    ∃ b, cechDiff I p b = z := by
  have h : Quotient.mk (cechSetoid I (p + 1)) ⟨z, hz⟩ =
      Quotient.mk (cechSetoid I (p + 1)) ⟨0, diff_zero I (p + 1)⟩ := S.acyc p _
  have h2 : IsCechCoboundary I (p + 1) (z - 0) := Quotient.exact h
  obtain ⟨b, hb⟩ := h2
  exact ⟨b, hb.trans (sub_zero z)⟩

def Conn {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (z : (cechCochain Q q).carrier) (a : (cechCochain F (q + 1)).carrier) : Prop :=
  ∃ b, cmap S.π q b = z ∧ cechDiff I q b = cmap S.ι (q + 1) a

theorem conn_exists {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (z : (cechCochain Q q).carrier) (hz : cechDiff Q q z = 0) : ∃ a, Conn S q z a := by
  obtain ⟨b, hb⟩ := c_surj S q z
  have h1 : cmap S.π (q + 1) (cechDiff I q b) = 0 := by rw [← cmap_diff, hb, hz]
  obtain ⟨a, ha⟩ := c_ex S (q + 1) _ h1
  exact ⟨a, b, hb, ha.symm⟩

theorem conn_cocycle {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (z : (cechCochain Q q).carrier) (a : (cechCochain F (q + 1)).carrier) (h : Conn S q z a) :
    cechDiff F (q + 1) a = 0 := by
  obtain ⟨b, _, hb⟩ := h
  apply c_inj S (q + 1 + 1)
  rw [← cmap_diff, ← hb, dd_zero', cmap_zero]

theorem conn_zcocycle {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (z : (cechCochain Q q).carrier) (a : (cechCochain F (q + 1)).carrier) (h : Conn S q z a) :
    cechDiff Q q z = 0 := by
  obtain ⟨b, hb, hb2⟩ := h
  rw [← hb, cmap_diff, hb2, c_pi_iota]

theorem conn_add {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (z z' : (cechCochain Q q).carrier) (a a' : (cechCochain F (q + 1)).carrier)
    (h : Conn S q z a) (h' : Conn S q z' a') : Conn S q (z + z') (a + a') := by
  obtain ⟨b, hb, hb2⟩ := h
  obtain ⟨b', hb', hb2'⟩ := h'
  exact ⟨b + b', by rw [cmap_add, hb, hb'], by rw [diff_add, cmap_add, hb2, hb2']⟩

theorem conn_sub {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (z z' : (cechCochain Q q).carrier) (a a' : (cechCochain F (q + 1)).carrier)
    (h : Conn S q z a) (h' : Conn S q z' a') : Conn S q (z - z') (a - a') := by
  obtain ⟨b, hb, hb2⟩ := h
  obtain ⟨b', hb', hb2'⟩ := h'
  exact ⟨b - b', by rw [cmap_sub, hb, hb'], by rw [diff_sub, cmap_sub, hb2, hb2']⟩

theorem conn_of_cocycle {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (q : ℕ)
    (a : (cechCochain F (q + 1)).carrier) (ha : cechDiff F (q + 1) a = 0) : ∃ z, Conn S q z a := by
  have h1 : cechDiff I (q + 1) (cmap S.ι (q + 1) a) = 0 := by rw [cmap_diff, ha, cmap_zero]
  obtain ⟨b, hb⟩ := I_exact S q _ h1
  exact ⟨cmap S.π q b, b, rfl, hb⟩

theorem conn_ker_succ {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ)
    (w : (cechCochain Q (p + 1)).carrier) (e : (cechCochain F (p + 1 + 1)).carrier)
    (h : Conn S (p + 1) w e) :
    (∃ c, cechDiff Q p c = w) ↔ (∃ d, cechDiff F (p + 1) d = e) := by
  obtain ⟨b, hb, hb2⟩ := h
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨v, hv⟩ := c_surj S p c
    have h1 : cmap S.π (p + 1) (b - cechDiff I p v) = 0 := by
      rw [cmap_sub, hb, ← cmap_diff, hv, hc, sub_self]
    obtain ⟨d, hd⟩ := c_ex S (p + 1) _ h1
    refine ⟨d, c_inj S (p + 1 + 1) _ _ ?_⟩
    rw [← cmap_diff, hd, diff_sub, dd_zero', sub_zero, hb2]
  · rintro ⟨d, hd⟩
    have h1 : cechDiff I (p + 1) (b - cmap S.ι (p + 1) d) = 0 := by
      rw [diff_sub, cmap_diff, hd, hb2, sub_self]
    obtain ⟨v, hv⟩ := I_exact S p _ h1
    refine ⟨cmap S.π p v, ?_⟩
    rw [cmap_diff, hv, cmap_sub, c_pi_iota, sub_zero, hb]

theorem conn_ker_zero {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q)
    (y : Q.secGlobal.carrier) (e : (cechCochain F (0 + 1)).carrier)
    (h : Conn S 0 (resG Q y) e) :
    (∃ x, S.π.mapGlobal.toFun x = y) ↔ (∃ d, cechDiff F 0 d = e) := by
  obtain ⟨b, hb, hb2⟩ := h
  constructor
  · rintro ⟨x, rfl⟩
    have hv : cmap S.π 0 (resG I x) = resG Q (S.π.mapGlobal.toFun x) :=
      funext fun σ => (S.π.commGlobal σ x).symm
    have h1 : cmap S.π 0 (b - resG I x) = 0 := by rw [cmap_sub, hb, hv, sub_self]
    obtain ⟨d, hd⟩ := c_ex S 0 _ h1
    refine ⟨d, c_inj S (0 + 1) _ _ ?_⟩
    rw [← cmap_diff, hd, diff_sub, resG_cocycle, sub_zero, hb2]
  · rintro ⟨d, hd⟩
    have h1 : cechDiff I 0 (b - cmap S.ι 0 d) = 0 := by
      rw [diff_sub, cmap_diff, hd, hb2, sub_self]
    have h2 : cmap S.π 0 (b - cmap S.ι 0 d) = resG Q y := by
      rw [cmap_sub, c_pi_iota, sub_zero, hb]
    obtain ⟨cc, hcc⟩ : ∃ cc : CechCocycle I 0, cc.1 = b - cmap S.ι 0 d := ⟨⟨_, h1⟩, rfl⟩
    refine ⟨glue0 I cc, Q.sheaf_sep _ _ (fun σ => ?_)⟩
    rw [S.π.commGlobal σ, glue0_spec, hcc]
    exact congrFun h2 σ

theorem deg1 {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (X : AbGroup)
    (δ₀ : AbHom Q.secGlobal X)
    (hker : ∀ y, δ₀.toFun y = X.zero ↔ ∃ x, S.π.mapGlobal.toFun x = y)
    (hsurj : ∀ z, ∃ y, δ₀.toFun y = z) : Nonempty (AbIso (cechH F 1) X) := by
  refine isoOfRel (cechH F 1) X
    {pr : Q.secGlobal.carrier × (cechCochain F (0 + 1)).carrier // Conn S 0 (resG Q pr.1) pr.2}
    (fun y => Quotient.mk (cechSetoid F 1) ⟨y.1.2, conn_cocycle S 0 _ _ y.2⟩)
    (fun y => δ₀.toFun y.1.1) ?_ ?_ ?_ ?_
  · intro z
    obtain ⟨c, rfl⟩ := Quotient.exists_rep z
    obtain ⟨w, hw⟩ := conn_of_cocycle S 0 c.1 c.2
    have hwc := conn_zcocycle S 0 w c.1 hw
    have hres : resG Q (glue0 Q ⟨w, hwc⟩) = w := funext fun σ => glue0_spec Q ⟨w, hwc⟩ σ
    refine ⟨⟨(glue0 Q ⟨w, hwc⟩, c.1), ?_⟩, rfl⟩
    show Conn S 0 (resG Q (glue0 Q ⟨w, hwc⟩)) c.1
    rw [hres]
    exact hw
  · intro x
    obtain ⟨q, rfl⟩ := hsurj x
    obtain ⟨a, ha⟩ := conn_exists S 0 (resG Q q) (resG_cocycle Q q)
    exact ⟨⟨(q, a), ha⟩, rfl⟩
  · rintro ⟨⟨q, a⟩, h⟩ ⟨⟨q', a'⟩, h'⟩
    have hc : Conn S 0 (resG Q (q - q')) (a - a') := by
      rw [resG_sub]
      exact conn_sub S 0 _ _ _ _ h h'
    have key := conn_ker_zero S (q - q') (a - a') hc
    have hδ : δ₀.toFun q = δ₀.toFun q' ↔ δ₀.toFun (q - q') = X.zero := by
      rw [hom_sub]
      exact sub_eq_zero.symm
    exact (cechH_eq_iff F 1 _ _).trans ((key.symm.trans (hker (q - q')).symm).trans hδ.symm)
  · rintro ⟨⟨q1, a1⟩, h1⟩ ⟨⟨q2, a2⟩, h2⟩
    have hc : Conn S 0 (resG Q (q1 + q2)) (a1 + a2) := by
      rw [resG_add]
      exact conn_add S 0 _ _ _ _ h1 h2
    exact ⟨⟨(q1 + q2, a1 + a2), hc⟩, rfl, δ₀.map_add q1 q2⟩

theorem degShift {n : ℕ} {F I Q : CoverSheaf n} (S : SES F I Q) (p : ℕ) :
    Nonempty (AbIso (cechH F (p + 2)) (cechH Q (p + 1))) := by
  suffices h : Nonempty (AbIso (cechH Q (p + 1)) (cechH F (p + 2))) by
    obtain ⟨e⟩ := h
    exact ⟨isoSymm e⟩
  refine isoOfRel (cechH Q (p + 1)) (cechH F (p + 2))
    {pr : (cechCochain Q (p + 1)).carrier × (cechCochain F (p + 1 + 1)).carrier //
      Conn S (p + 1) pr.1 pr.2}
    (fun y => Quotient.mk (cechSetoid Q (p + 1)) ⟨y.1.1, conn_zcocycle S (p + 1) _ _ y.2⟩)
    (fun y => Quotient.mk (cechSetoid F (p + 2)) ⟨y.1.2, conn_cocycle S (p + 1) _ _ y.2⟩)
    ?_ ?_ ?_ ?_
  · intro z
    obtain ⟨c, rfl⟩ := Quotient.exists_rep z
    obtain ⟨a, ha⟩ := conn_exists S (p + 1) c.1 c.2
    exact ⟨⟨(c.1, a), ha⟩, rfl⟩
  · intro x
    obtain ⟨c, rfl⟩ := Quotient.exists_rep x
    obtain ⟨w, hw⟩ := conn_of_cocycle S (p + 1) c.1 c.2
    exact ⟨⟨(w, c.1), hw⟩, rfl⟩
  · rintro ⟨⟨z, a⟩, h⟩ ⟨⟨z', a'⟩, h'⟩
    have key := conn_ker_succ S p (z - z') (a - a') (conn_sub S (p + 1) _ _ _ _ h h')
    exact (cechH_eq_iff Q (p + 1) _ _).trans (key.trans (cechH_eq_iff F (p + 2)
      ⟨a, conn_cocycle S (p + 1) _ _ h⟩ ⟨a', conn_cocycle S (p + 1) _ _ h'⟩).symm)
  · rintro ⟨⟨z1, a1⟩, h1⟩ ⟨⟨z2, a2⟩, h2⟩
    exact ⟨⟨(z1 + z2, a1 + a2), conn_add S (p + 1) _ _ _ _ h1 h2⟩, rfl, rfl⟩

def mkSES {n : ℕ} {F I Q : CoverSheaf n} (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hses : ∀ {p} (σ : StrictMonoFin n p),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z))
    (hI : ∀ p, ∀ x : (cechH I (p + 1)).carrier, x = (cechH I (p + 1)).zero) : SES F I Q :=
  ⟨ι, π, fun σ => (hses σ).1, fun σ => (hses σ).2.1, fun σ => (hses σ).2.2, hI⟩

theorem leray {n : ℕ} (T : CohomTheory n) : ∀ (p : ℕ) (F : T.Obj), T.IsAcyclic F →
    Nonempty (AbIso (cechH (T.toSheaf F) p) (T.H p F))
  | 0, F, _ => ⟨isoTrans (H0iso (T.toSheaf F)) (isoSymm (T.H0_iso F))⟩
  | 1, F, hF => by
    obtain ⟨I, Q, ι, π, _, hI, hses, ⟨δ₀, hker, hsurj⟩, _⟩ := T.efface F hF
    exact deg1 (mkSES ι π hses hI) (T.H 1 F) δ₀ hker hsurj
  | q + 2, F, hF => by
    obtain ⟨I, Q, ι, π, hQ, hI, hses, _, hiso⟩ := T.efface F hF
    obtain ⟨e1⟩ := degShift (mkSES ι π hses hI) q
    obtain ⟨e2⟩ := leray T (q + 1) Q hQ
    obtain ⟨e3⟩ := hiso q
    exact ⟨isoTrans e1 (isoTrans e2 e3)⟩

/-! Vanishing above `n` -/

theorem smf_empty {n p : ℕ} (hp : n < p) (σ : StrictMonoFin n p) : False := by
  have key : ∀ k (hk : k < p + 1), k ≤ (σ.1 ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := σ.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
      omega
  have h1 := key p (by omega)
  have h2 := (σ.1 ⟨p, by omega⟩).isLt
  omega

theorem cech_trivial {n : ℕ} (F : CoverSheaf n) (p : ℕ) (hp : n < p) (x : (cechH F p).carrier) :
    x = (cechH F p).zero := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  exact congrArg (Quotient.mk (cechSetoid F p))
    (Subtype.ext (funext fun σ => (smf_empty hp σ).elim))

theorem vanish {n : ℕ} (T : CohomTheory n) (F : T.Obj) (hF : T.IsAcyclic F) (p : ℕ) (hp : p > n)
    (x : (T.H p F).carrier) : x = (T.H p F).zero := by
  obtain ⟨e⟩ := leray T p F hF
  rw [← e.right_inv x, cech_trivial _ p hp (e.invHom.toFun x)]
  exact hom_zero' e.toHom

/-! Laurent polynomial computations -/

instance ringInst (A : OMA.S_mo_476427.CommRing) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := @nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.carrier ⟨A.zero⟩ ⟨A.add⟩)

@[simp] theorem radd_def (A : OMA.S_mo_476427.CommRing) (x y : A.carrier) : A.add x y = x + y := rfl
@[simp] theorem rzero_def (A : OMA.S_mo_476427.CommRing) : A.zero = (0 : A.carrier) := rfl
@[simp] theorem rneg_def (A : OMA.S_mo_476427.CommRing) (x : A.carrier) : A.neg x = -x := rfl

theorem fsi_ext {A : OMA.S_mo_476427.CommRing} (h1 h2 : FinSuppInt A)
    (h : ∀ k, h1.1 k = h2.1 k) : h1 = h2 := Subtype.ext (funext h)

theorem pn_ext {A : OMA.S_mo_476427.CommRing} (f1 f2 : PolyNonneg A)
    (h : ∀ k, f1.1.1 k = f2.1.1 k) : f1 = f2 := Subtype.ext (Subtype.ext (funext h))

theorem pp_ext {A : OMA.S_mo_476427.CommRing} (f1 f2 : PolyNonpos A)
    (h : ∀ k, f1.1.1 k = f2.1.1 k) : f1 = f2 := Subtype.ext (Subtype.ext (funext h))

def mkF (A : OMA.S_mo_476427.CommRing) (h : FinSuppInt A) (c : ℤ) (hc : -1 ≤ c) : PolyNonneg A :=
  ⟨⟨fun k => if c < k then -h.1 k else 0, by
      obtain ⟨N, hN⟩ := h.2
      exact ⟨N, fun k hk => by
        show (if c < k then -h.1 k else 0) = A.zero
        split_ifs
        · rw [hN k hk]; simp
        · rfl⟩⟩,
   fun k hk => by
     show (if c < k then -h.1 k else 0) = A.zero
     rw [if_neg (by omega)]; rfl⟩

def mkG (A : OMA.S_mo_476427.CommRing) (h : FinSuppInt A) (d : ℤ) (hd1 : -2 ≤ d) (hd2 : d ≤ 0) :
    PolyNonpos A :=
  ⟨⟨fun j => if j ≤ 0 then h.1 (j + d) else 0, by
      obtain ⟨N, hN⟩ := h.2
      exact ⟨N + 2, fun k hk => by
        show (if k ≤ 0 then h.1 (k + d) else 0) = A.zero
        split_ifs with h0
        · exact hN (k + d) (by omega)
        · rfl⟩⟩,
   fun k hk => by
     show (if k ≤ 0 then h.1 (k + d) else 0) = A.zero
     rw [if_neg (by omega)]; rfl⟩

theorem p3_surj (A : OMA.S_mo_476427.CommRing) (d c : ℤ) (hd1 : -2 ≤ d) (hd2 : d ≤ 0)
    (hc : -1 ≤ c) (hdc : d ≤ c) (h : FinSuppInt A)
    (hz : ∀ k, d < k → k ≤ c → h.1 k = A.zero) :
    cechDiffP1 A d (mkF A h c hc) (mkG A h d hd1 hd2) = h := by
  apply fsi_ext
  intro k
  show (if k - d ≤ 0 then h.1 (k - d + d) else 0) - (if c < k then -h.1 k else 0) = h.1 k
  rw [sub_add_cancel]
  split_ifs with h1 h2 h2
  · exfalso; omega
  · simp
  · simp
  · rw [hz k (by omega) (by omega)]; simp

theorem p3_inj (A : OMA.S_mo_476427.CommRing) (d : ℤ) (hd : d < 0) (f1 : PolyNonneg A)
    (g1 : PolyNonpos A) (f2 : PolyNonneg A) (g2 : PolyNonpos A)
    (h : cechDiffP1 A d f1 g1 = cechDiffP1 A d f2 g2) : f1 = f2 ∧ g1 = g2 := by
  have hk : ∀ k, g1.1.1 (k - d) - f1.1.1 k = g2.1.1 (k - d) - f2.1.1 k :=
    fun k => congrFun (congrArg Subtype.val h) k
  have hf : ∀ k, f1.1.1 k = f2.1.1 k := by
    intro k
    by_cases h0 : k < 0
    · rw [f1.2 k h0, f2.2 k h0]
    · have e := hk k
      rw [g1.2 (k - d) (by omega), g2.2 (k - d) (by omega)] at e
      simpa using e
  refine ⟨pn_ext _ _ hf, pp_ext _ _ (fun j => ?_)⟩
  by_cases hj : 0 < j
  · rw [g1.2 j hj, g2.2 j hj]
  · have e := hk (j + d)
    rw [hf (j + d)] at e
    simpa using e

def mono (A : OMA.S_mo_476427.CommRing) (a : A.carrier) : FinSuppInt A :=
  ⟨fun k => if k = 0 then a else 0, ⟨0, fun k hk => by
    show (if k = 0 then a else 0) = A.zero
    rw [if_neg (by omega)]; rfl⟩⟩

def monoF (A : OMA.S_mo_476427.CommRing) (a : A.carrier) : PolyNonneg A :=
  ⟨mono A a, fun k hk => by
    show (if k = 0 then a else 0) = A.zero
    rw [if_neg (by omega)]; rfl⟩

def monoG (A : OMA.S_mo_476427.CommRing) (a : A.carrier) : PolyNonpos A :=
  ⟨mono A a, fun k hk => by
    show (if k = 0 then a else 0) = A.zero
    rw [if_neg (by omega)]; rfl⟩

theorem mono_ker (A : OMA.S_mo_476427.CommRing) (a : A.carrier) :
    cechDiffP1 A 0 (monoF A a) (monoG A a) = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ := by
  apply fsi_ext
  intro k
  show (if k - 0 = 0 then a else 0) - (if k = 0 then a else 0) = A.zero
  simp

theorem ker_left (A : OMA.S_mo_476427.CommRing) (a : A.carrier) : (monoF A a).1.1 0 = a := by
  show (if (0 : ℤ) = 0 then a else 0) = a
  exact if_pos rfl

theorem ker_char (A : OMA.S_mo_476427.CommRing)
    (x : { p : PolyNonneg A × PolyNonpos A //
      cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ }) :
    (⟨(monoF A (x.1.1.1.1 0), monoG A (x.1.1.1.1 0)), mono_ker A _⟩ :
      { p : PolyNonneg A × PolyNonpos A //
        cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ }) = x := by
  obtain ⟨⟨f, g⟩, hx⟩ := x
  have hk : ∀ k, g.1.1 k = f.1.1 k := fun k => by
    have e : g.1.1 (k - 0) - f.1.1 k = A.zero := congrFun (congrArg Subtype.val hx) k
    simp only [sub_zero] at e
    exact sub_eq_zero.mp e
  apply Subtype.ext
  apply Prod.ext
  · apply pn_ext
    intro k
    show (if k = 0 then f.1.1 0 else 0) = f.1.1 k
    by_cases h0 : k = 0
    · subst h0; rw [if_pos rfl]
    · rw [if_neg h0]
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact (f.2 k hlt).symm
      · have e := hk k
        rw [g.2 k hgt] at e
        exact e
  · apply pp_ext
    intro k
    show (if k = 0 then f.1.1 0 else 0) = g.1.1 k
    by_cases h0 : k = 0
    · subst h0; rw [if_pos rfl, hk 0]
    · rw [if_neg h0]
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · rw [hk k, f.2 k hlt, rzero_def]
      · exact (g.2 k hgt).symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_476427.main := by
  refine ⟨fun n F => ⟨fun p c => Sol.dd_zero F p c, ⟨Sol.H0iso F⟩⟩,
    fun n T F hF => ⟨fun p => Sol.leray T p F hF, fun p hp x => Sol.vanish T F hF p hp x⟩, ?_, ?_⟩
  · intro k n m V p hV
    obtain ⟨i, hi⟩ := p.proj_nonzero
    exact ⟨i, hV, hi⟩
  · intro A
    refine ⟨⟨fun f1 g1 f2 g2 h => Sol.p3_inj A (-1) (by norm_num) f1 g1 f2 g2 h, fun h =>
        ⟨Sol.mkF A h (-1) le_rfl, Sol.mkG A h (-1) (by norm_num) (by norm_num),
          Sol.p3_surj A (-1) (-1) (by norm_num) (by norm_num) le_rfl le_rfl h
            (fun k h1 h2 => absurd h2 (by omega))⟩⟩,
      ⟨fun h => ⟨Sol.mkF A h 0 (by norm_num), Sol.mkG A h 0 (by norm_num) le_rfl,
          Sol.p3_surj A 0 0 (by norm_num) le_rfl (by norm_num) le_rfl h
            (fun k h1 h2 => absurd h2 (by omega))⟩,
        ⟨fun a => ⟨(Sol.monoF A a, Sol.monoG A a), Sol.mono_ker A a⟩, fun x => x.1.1.1.1 0,
          fun a => Sol.ker_left A a, fun x => Sol.ker_char A x⟩⟩,
      ⟨fun f1 g1 f2 g2 h => Sol.p3_inj A (-2) (by norm_num) f1 g1 f2 g2 h, fun h => ⟨?_, ?_⟩⟩⟩
    · rintro ⟨f, g, rfl⟩
      show g.1.1 (-1 - -2) - f.1.1 (-1) = A.zero
      rw [g.2 (-1 - -2) (by norm_num), f.2 (-1) (by norm_num)]
      simp
    · intro hh
      refine ⟨Sol.mkF A h (-1) le_rfl, Sol.mkG A h (-2) (by norm_num) (by norm_num),
        Sol.p3_surj A (-2) (-1) le_rfl (by norm_num) (by norm_num) (by norm_num) h ?_⟩
      intro k h1 h2
      have hk : k = -1 := by omega
      subst hk
      exact hh
