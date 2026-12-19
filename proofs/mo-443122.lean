import OMAStatements.S_mo_443122
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel

open OMA.S_mo_443122

namespace Sol

section General

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem qext {p q : QuadMap A B} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p with
  | mk f hf1 hf2 =>
    cases q with
    | mk g hg1 hg2 =>
      have hfg : f = g := funext h
      subst hfg
      rfl

theorem q_zero (q : QuadMap A B) : q.toFun 0 = 0 := by
  have h := q.cross_add_left' 0 0 0
  simp only [add_zero] at h
  calc q.toFun 0 = (q.toFun 0 - q.toFun 0 - q.toFun 0) -
        ((q.toFun 0 - q.toFun 0 - q.toFun 0) + (q.toFun 0 - q.toFun 0 - q.toFun 0)) := by abel
    _ = 0 := sub_eq_zero.mpr h

/-- The cross-effect of a quadratic map. -/
def bq (q : QuadMap A B) (x y : A) : B := q.toFun (x + y) - q.toFun x - q.toFun y

theorem bq_add_left (q : QuadMap A B) (x y z : A) :
    bq q (x + y) z = bq q x z + bq q y z :=
  q.cross_add_left' x y z

theorem bq_comm (q : QuadMap A B) (x y : A) : bq q x y = bq q y x := by
  unfold bq
  rw [add_comm x y]
  abel

theorem bq_add_right (q : QuadMap A B) (x y z : A) :
    bq q x (y + z) = bq q x y + bq q x z := by
  rw [bq_comm q x (y + z), bq_add_left, bq_comm q y x, bq_comm q z x]

theorem bq_zero_right (q : QuadMap A B) (x : A) : bq q x 0 = 0 := by
  unfold bq
  rw [add_zero, q_zero q]
  abel

theorem bq_self (q : QuadMap A B) (x : A) : bq q x x = q.toFun x + q.toFun x := by
  have h := bq_add_right q x x (-x)
  rw [add_neg_cancel, bq_zero_right] at h
  have h2 : bq q x (-x) = -(q.toFun x + q.toFun x) := by
    unfold bq
    rw [add_neg_cancel, q_zero q, q.map_neg']
    abel
  rw [h2] at h
  calc bq q x x = (bq q x x + -(q.toFun x + q.toFun x)) + (q.toFun x + q.toFun x) := by abel
    _ = q.toFun x + q.toFun x := by rw [← h, zero_add]

/-! Part 1: the universal property of the Whitehead functor. -/

theorem rel_neg_mem (x : A) :
    FreeAbelianGroup.of (-x) - FreeAbelianGroup.of x ∈ whiteheadRel A := by
  unfold whiteheadRel
  exact AddSubgroup.subset_closure (Set.mem_union_left _ ⟨x, rfl⟩)

theorem rel_cross_mem (x y z : A) :
    FreeAbelianGroup.of (x + y + z) - FreeAbelianGroup.of (x + y) -
      FreeAbelianGroup.of (x + z) - FreeAbelianGroup.of (y + z) +
      FreeAbelianGroup.of x + FreeAbelianGroup.of y + FreeAbelianGroup.of z ∈ whiteheadRel A := by
  unfold whiteheadRel
  exact AddSubgroup.subset_closure (Set.mem_union_right _ ⟨x, y, z, rfl⟩)

theorem rel_le_ker (q : QuadMap A B) :
    whiteheadRel A ≤ (FreeAbelianGroup.lift q.toFun).ker := by
  unfold whiteheadRel
  rw [AddSubgroup.closure_le]
  rintro g (⟨x, rfl⟩ | ⟨x, y, z, rfl⟩)
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub,
      FreeAbelianGroup.lift_apply_of]
    rw [q.map_neg', sub_self]
  · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add,
      FreeAbelianGroup.lift_apply_of]
    have key := q.cross_add_left' x y z
    have e : q.toFun (x + y + z) - q.toFun (x + y) - q.toFun (x + z) - q.toFun (y + z) +
        q.toFun x + q.toFun y + q.toFun z =
        (q.toFun (x + y + z) - q.toFun (x + y) - q.toFun z) -
        ((q.toFun (x + z) - q.toFun x - q.toFun z) +
          (q.toFun (y + z) - q.toFun y - q.toFun z)) := by
      abel
    exact e.trans (sub_eq_zero.mpr key)

/-- A homomorphism on the free abelian group killing the relations gives a quadratic map. -/
def quadOfHom (ψ : FreeAbelianGroup A →+ B) (hψ : ∀ g ∈ whiteheadRel A, ψ g = 0) :
    QuadMap A B where
  toFun x := ψ (FreeAbelianGroup.of x)
  map_neg' x := by
    have h := hψ _ (rel_neg_mem x)
    rw [map_sub, sub_eq_zero] at h
    exact h
  cross_add_left' x y z := by
    have h := hψ _ (rel_cross_mem x y z)
    simp only [map_sub, map_add] at h
    have e : ψ (FreeAbelianGroup.of (x + y + z)) - ψ (FreeAbelianGroup.of (x + y)) -
          ψ (FreeAbelianGroup.of z) -
        ((ψ (FreeAbelianGroup.of (x + z)) - ψ (FreeAbelianGroup.of x) -
            ψ (FreeAbelianGroup.of z)) +
          (ψ (FreeAbelianGroup.of (y + z)) - ψ (FreeAbelianGroup.of y) -
            ψ (FreeAbelianGroup.of z))) =
        ψ (FreeAbelianGroup.of (x + y + z)) - ψ (FreeAbelianGroup.of (x + y)) -
          ψ (FreeAbelianGroup.of (x + z)) - ψ (FreeAbelianGroup.of (y + z)) +
          ψ (FreeAbelianGroup.of x) + ψ (FreeAbelianGroup.of y) +
          ψ (FreeAbelianGroup.of z) := by
      abel
    exact sub_eq_zero.mp (e.trans h)

def toQuad (φ : WhiteheadGamma A →+ B) : QuadMap A B :=
  quadOfHom (φ.comp (QuotientAddGroup.mk' (whiteheadRel A))) (fun g hg => by
    have h0 : QuotientAddGroup.mk' (whiteheadRel A) g = 0 :=
      (QuotientAddGroup.eq_zero_iff g).mpr hg
    rw [AddMonoidHom.comp_apply, h0, map_zero])

def fromQuad (q : QuadMap A B) : WhiteheadGamma A →+ B :=
  QuotientAddGroup.lift (whiteheadRel A) (FreeAbelianGroup.lift q.toFun) (rel_le_ker q)

def gammaEquiv : (WhiteheadGamma A →+ B) ≃+ QuadMap A B where
  toFun := toQuad
  invFun := fromQuad
  left_inv φ := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro x
    exact FreeAbelianGroup.lift_apply_of (toQuad φ).toFun x
  right_inv q := qext (fun x => FreeAbelianGroup.lift_apply_of q.toFun x)
  map_add' φ ψ := qext (fun _ => rfl)

/-! Part 2: the trace of an abelian 3-cocycle. -/

theorem tr_cross (u : AbelianThreeCocycle A B) (x y : A) :
    u.c (x + y) (x + y) - u.c x x - u.c y y = u.c x y + u.c y x := by
  have e1 := u.hex₁ x y (x + y)
  have e2 := sub_eq_zero.mpr (u.hex₂ x x y)
  have e3 := sub_eq_zero.mpr (u.hex₂ y x y)
  have e4 := u.cocycle x y x y
  rw [add_comm y x] at e4
  have key : u.c (x + y) (x + y) - u.c x x - u.c y y - (u.c x y + u.c y x) =
      (u.h x y (x + y) - u.h x (x + y) y + u.h (x + y) x y + u.c (x + y) (x + y) -
          u.c x (x + y) - u.c y (x + y)) -
        ((u.h x x y - u.h x x y + u.h x y x) - (u.c x (x + y) - u.c x x - u.c x y)) -
        ((u.h y x y - u.h x y y + u.h x y y) - (u.c y (x + y) - u.c y x - u.c y y)) +
        (u.h y x y - u.h (x + y) x y + u.h x (x + y) y - u.h x y (x + y) + u.h x y x) := by
    abel
  rw [← sub_eq_zero, key, e1, e2, e3, e4]
  simp

theorem tr_bil (u : AbelianThreeCocycle A B) (x y z : A) :
    u.c (x + y) z + u.c z (x + y) = (u.c x z + u.c z x) + (u.c y z + u.c z y) := by
  have e1 := u.hex₁ x y z
  have e2 := sub_eq_zero.mpr (u.hex₂ z x y)
  have key : u.c (x + y) z + u.c z (x + y) - ((u.c x z + u.c z x) + (u.c y z + u.c z y)) =
      (u.h x y z - u.h x z y + u.h z x y + u.c (x + y) z - u.c x z - u.c y z) -
        ((u.h z x y - u.h x z y + u.h x y z) - (u.c z (x + y) - u.c z x - u.c z y)) := by
    abel
  rw [← sub_eq_zero, key, e1, e2, sub_self]

theorem tr_zero (u : AbelianThreeCocycle A B) : u.c 0 0 = 0 := by
  have h1 := tr_cross u 0 0
  have h2 := tr_bil u 0 0 0
  simp only [add_zero] at h1 h2
  calc u.c 0 0 = ((u.c 0 0 - u.c 0 0 - u.c 0 0) - (u.c 0 0 + u.c 0 0)) -
        ((u.c 0 0 + u.c 0 0) - (u.c 0 0 + u.c 0 0 + (u.c 0 0 + u.c 0 0))) -
        ((u.c 0 0 + u.c 0 0) - (u.c 0 0 + u.c 0 0 + (u.c 0 0 + u.c 0 0))) := by abel
    _ = 0 := by rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2]; simp

theorem tr_neg (u : AbelianThreeCocycle A B) (x : A) : u.c (-x) (-x) = u.c x x := by
  have h1 := tr_cross u x (-x)
  rw [add_neg_cancel, tr_zero u] at h1
  have h2 := tr_bil u x (-x) x
  rw [add_neg_cancel] at h2
  have h3 := tr_bil u 0 0 x
  rw [add_zero] at h3
  have key : u.c (-x) (-x) - u.c x x =
      -((0 - u.c x x - u.c (-x) (-x)) - (u.c x (-x) + u.c (-x) x)) +
        ((u.c 0 x + u.c x 0) - ((u.c x x + u.c x x) + (u.c (-x) x + u.c x (-x)))) +
        ((u.c 0 x + u.c x 0) - ((u.c 0 x + u.c x 0) + (u.c 0 x + u.c x 0))) := by
    abel
  rw [← sub_eq_zero, key, sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3]
  simp

def traceQ (u : AbelianThreeCocycle A B) : QuadMap A B where
  toFun x := u.c x x
  map_neg' x := tr_neg u x
  cross_add_left' x y z := by
    show u.c (x + y + z) (x + y + z) - u.c (x + y) (x + y) - u.c z z =
      (u.c (x + z) (x + z) - u.c x x - u.c z z) + (u.c (y + z) (y + z) - u.c y y - u.c z z)
    rw [tr_cross u (x + y) z, tr_cross u x z, tr_cross u y z]
    exact tr_bil u x y z

def trHom : AbelianThreeCocycle A B →+ QuadMap A B where
  toFun := traceQ
  map_zero' := qext (fun _ => rfl)
  map_add' _ _ := qext (fun _ => rfl)

def trH3 : AbelianH3 A B →+ QuadMap A B :=
  QuotientAddGroup.lift (AbelianThreeCoboundary A B) trHom (by
    intro g hg
    have hg' : g ∈ Set.range (coboundary (A := A) (B := B)) := hg
    obtain ⟨f, rfl⟩ := hg'
    rw [AddMonoidHom.mem_ker]
    exact qext (fun x => by
      show f x x - f x x = 0
      exact sub_self _))

end General

/-! Part 3: every quadratic map on a free abelian group is a trace. -/

section Free

variable {I B : Type*} [AddCommGroup B]

theorem fag_ext (f g : FreeAbelianGroup I → B)
    (hf : ∀ a b, f (a + b) = f a + f b) (hg : ∀ a b, g (a + b) = g a + g b)
    (h : ∀ i, f (FreeAbelianGroup.of i) = g (FreeAbelianGroup.of i))
    (x : FreeAbelianGroup I) : f x = g x := by
  have e := FreeAbelianGroup.lift_ext (AddMonoidHom.mk' f hf) (AddMonoidHom.mk' g hg) h
  exact DFunLike.congr_fun e x

variable [LinearOrder I]

def dEnt (q : QuadMap (FreeAbelianGroup I) B) (i j : I) : B :=
  if i < j then bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j)
  else if i = j then q.toFun (FreeAbelianGroup.of i) else 0

def cH (q : QuadMap (FreeAbelianGroup I) B) :
    FreeAbelianGroup I →+ FreeAbelianGroup I →+ B :=
  FreeAbelianGroup.lift (fun i => FreeAbelianGroup.lift (fun j => dEnt q i j))

theorem cH_of (q : QuadMap (FreeAbelianGroup I) B) (i j : I) :
    cH q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) = dEnt q i j := by
  simp only [cH, FreeAbelianGroup.lift_apply_of]

theorem dEnt_sym (q : QuadMap (FreeAbelianGroup I) B) (i j : I) :
    dEnt q i j + dEnt q j i = bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : ¬ j < i := lt_asymm hij
    have h2 : j ≠ i := hij.ne'
    rw [dEnt, dEnt, if_pos hij, if_neg h1, if_neg h2, add_zero]
  · rw [dEnt, if_neg (lt_irrefl i), if_pos rfl]
    exact (bq_self q _).symm
  · have h1 : ¬ i < j := lt_asymm hji
    have h2 : i ≠ j := hji.ne'
    rw [dEnt, dEnt, if_neg h1, if_neg h2, if_pos hji, zero_add]
    exact bq_comm q _ _

theorem cH_sym_of (q : QuadMap (FreeAbelianGroup I) B) (j : I) (x : FreeAbelianGroup I) :
    cH q x (FreeAbelianGroup.of j) + cH q (FreeAbelianGroup.of j) x =
      bq q x (FreeAbelianGroup.of j) := by
  refine fag_ext (fun x => cH q x (FreeAbelianGroup.of j) + cH q (FreeAbelianGroup.of j) x)
    (fun x => bq q x (FreeAbelianGroup.of j)) ?_ ?_ ?_ x
  · intro a b
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  · intro a b
    exact bq_add_left q a b (FreeAbelianGroup.of j)
  · intro i
    show cH q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) +
        cH q (FreeAbelianGroup.of j) (FreeAbelianGroup.of i) =
      bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j)
    rw [cH_of, cH_of]
    exact dEnt_sym q i j

theorem cH_sym (q : QuadMap (FreeAbelianGroup I) B) (x y : FreeAbelianGroup I) :
    cH q x y + cH q y x = bq q x y := by
  refine fag_ext (fun y => cH q x y + cH q y x) (fun y => bq q x y) ?_ ?_ ?_ y
  · intro a b
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  · intro a b
    exact bq_add_right q x a b
  · intro j
    exact cH_sym_of q j x

theorem cH_diag (q : QuadMap (FreeAbelianGroup I) B) (x : FreeAbelianGroup I) :
    cH q x x = q.toFun x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero, AddMonoidHom.zero_apply, q_zero]
  | of i =>
    rw [cH_of, dEnt, if_neg (lt_irrefl i), if_pos rfl]
  | neg i ih =>
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg, q.map_neg', ih]
  | add a b ha hb =>
    have hs := cH_sym q a b
    simp only [map_add, AddMonoidHom.add_apply]
    have e : q.toFun (a + b) = q.toFun a + q.toFun b + bq q a b := by
      unfold bq
      abel
    rw [e, ← ha, ← hb, ← hs]
    abel

def zOf (q : QuadMap (FreeAbelianGroup I) B) : AbelianThreeCocycle (FreeAbelianGroup I) B where
  h _ _ _ := 0
  c x y := cH q x y
  cocycle _ _ _ _ := by simp
  hex₁ x y z := by
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  hex₂ x y z := by
    simp only [map_add]
    abel

theorem part3 (q : QuadMap (FreeAbelianGroup I) B) :
    ∃ z : AbelianThreeCocycle (FreeAbelianGroup I) B, ∀ x, z.c x x = q.toFun x :=
  ⟨zOf q, fun x => cH_diag q x⟩

end Free

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_443122.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _
    exact ⟨Sol.gammaEquiv, fun φ x => rfl⟩
  · intro A B _ _
    exact ⟨Sol.trH3, fun z x => rfl, fun z x y => Sol.tr_cross z x y⟩
  · intro I B _ q
    obtain ⟨lo, -⟩ := exists_wellFoundedLT I
    letI : LinearOrder I := lo
    exact Sol.part3 q
