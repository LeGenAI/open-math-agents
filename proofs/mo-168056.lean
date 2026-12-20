import OMAStatements.S_mo_168056
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace Sol

open OMA.S_mo_168056

section Modules

variable {S : OMA.S_mo_168056.Ring}

/-- The additive group underlying a left module. -/
def smodACG (M : SMod S) : AddCommGroup M.Carrier where
  add := M.add
  add_assoc := M.add_assoc
  zero := M.zero
  zero_add := M.zero_add
  add_zero := M.add_zero
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  neg := M.neg
  sub := M.sub
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm

theorem hom_zero {M M' : SMod S} (f : SModHom M M') : f.toFun M.zero = M'.zero := by
  letI i1 := smodACG M
  letI i2 := smodACG M'
  exact map_zero (AddMonoidHom.mk' f.toFun f.map_add)

theorem hom_neg {M M' : SMod S} (f : SModHom M M') (x : M.Carrier) :
    f.toFun (M.neg x) = M'.neg (f.toFun x) := by
  letI i1 := smodACG M
  letI i2 := smodACG M'
  exact map_neg (AddMonoidHom.mk' f.toFun f.map_add) x

theorem hom_sub {M M' : SMod S} (f : SModHom M M') (x y : M.Carrier) :
    f.toFun (M.sub x y) = M'.sub (f.toFun x) (f.toFun y) := by
  letI i1 := smodACG M
  letI i2 := smodACG M'
  exact map_sub (AddMonoidHom.mk' f.toFun f.map_add) x y

theorem act_sub (M : SMod S) (s : S.Carrier) (x y : M.Carrier) :
    M.act s (M.sub x y) = M.sub (M.act s x) (M.act s y) := by
  letI i1 := smodACG M
  exact map_sub (AddMonoidHom.mk' (M.act s) (M.act_add s)) x y

theorem sm_sub_self (M : SMod S) (u : M.Carrier) : M.sub u u = M.zero := by
  letI i1 := smodACG M
  show u - u = 0
  exact sub_self u

theorem sm_sub_add_cancel (M : SMod S) (u e : M.Carrier) : M.add (M.sub u e) e = u := by
  letI i1 := smodACG M
  show u - e + e = u
  exact sub_add_cancel u e

theorem sm_sub_sub_zero (M : SMod S) (u e : M.Carrier) (he : e = M.zero) :
    M.sub u (M.sub u e) = M.zero := by
  letI i1 := smodACG M
  subst he
  show u - (u - 0) = 0
  rw [sub_zero, sub_self]

theorem sm_eq_of_sub (M : SMod S) (a b : M.Carrier) (h : M.sub a b = M.zero) : a = b := by
  letI i1 := smodACG M
  have h' : a - b = 0 := h
  exact sub_eq_zero.mp h'

theorem sm_add_sub_add (M : SMod S) (a b c d : M.Carrier) :
    M.sub (M.add a b) (M.add c d) = M.add (M.sub a c) (M.sub b d) := by
  letI i1 := smodACG M
  show (a + b) - (c + d) = (a - c) + (b - d)
  abel

theorem sub_congr (M : SMod S) {a a' b b' : M.Carrier} (ha : a = a') (hb : b = b') :
    M.sub a b = M.sub a' b' := by
  rw [ha, hb]

/-- The image of a module map, as a module. -/
def imMod {X Y : SMod S} (h : SModHom X Y) : SMod S where
  Carrier := {y : Y.Carrier // ∃ x, h.toFun x = y}
  zero := ⟨Y.zero, X.zero, hom_zero h⟩
  add := fun a b => ⟨Y.add a.1 b.1, by
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨z, hz⟩ := b.2
    exact ⟨X.add x z, by rw [h.map_add, hx, hz]⟩⟩
  neg := fun a => ⟨Y.neg a.1, by
    obtain ⟨x, hx⟩ := a.2
    exact ⟨X.neg x, by rw [hom_neg h, hx]⟩⟩
  act := fun s a => ⟨Y.act s a.1, by
    obtain ⟨x, hx⟩ := a.2
    exact ⟨X.act s x, by rw [h.map_act, hx]⟩⟩
  add_assoc := fun a b c => Subtype.ext (Y.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (Y.zero_add a.1)
  add_zero := fun a => Subtype.ext (Y.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (Y.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (Y.add_comm a.1 b.1)
  act_add := fun s a b => Subtype.ext (Y.act_add s a.1 b.1)
  add_act := fun s t a => Subtype.ext (Y.add_act s t a.1)
  mul_act := fun s t a => Subtype.ext (Y.mul_act s t a.1)
  one_act := fun a => Subtype.ext (Y.one_act a.1)

/-- Corestriction of a module map to its image. -/
def coRestr {X Y : SMod S} (h : SModHom X Y) : SModHom X (imMod h) where
  toFun := fun x => ⟨h.toFun x, x, rfl⟩
  map_add := fun x y => Subtype.ext (h.map_add x y)
  map_act := fun s x => Subtype.ext (h.map_act s x)

/-- Projectivity of the terms of a resolution: lifting through any map along whose image
the target map takes its values. -/
theorem liftThrough {N : SMod S} (P : ProjResolution N) (n : Nat) {X Y : SMod S}
    (h : SModHom X Y) (f : SModHom (P.obj n) Y) (hf : ∀ x, ∃ z, h.toFun z = f.toFun x) :
    ∃ g : SModHom (P.obj n) X, ∀ x, h.toFun (g.toFun x) = f.toFun x := by
  let f' : SModHom (P.obj n) (imMod h) :=
    { toFun := fun x => ⟨f.toFun x, hf x⟩
      map_add := fun x y => Subtype.ext (f.map_add x y)
      map_act := fun s x => Subtype.ext (f.map_act s x) }
  obtain ⟨g, hg⟩ := P.proj n X (imMod h) (coRestr h) (fun b => Classical.choose b.2)
    (fun b => Subtype.ext (Classical.choose_spec b.2)) f'
  exact ⟨g, fun x => congrArg Subtype.val (hg x)⟩

/-! Comparison chain maps. -/

structure CStep {N : SMod S} (P Q : ProjResolution N) (n : Nat) where
  a : SModHom (P.obj n) (Q.obj n)
  b : SModHom (P.obj (n + 1)) (Q.obj (n + 1))
  comm : ∀ x, (Q.d n).toFun (b.toFun x) = a.toFun ((P.d n).toFun x)

theorem c0_ex {N : SMod S} (P Q : ProjResolution N) :
    ∃ g : SModHom (P.obj 0) (Q.obj 0), ∀ x, Q.aug.toFun (g.toFun x) = P.aug.toFun x :=
  liftThrough P 0 Q.aug P.aug (fun x => ⟨Q.aug_sec (P.aug.toFun x), Q.aug_sec_eq _⟩)

noncomputable def c0 {N : SMod S} (P Q : ProjResolution N) : SModHom (P.obj 0) (Q.obj 0) :=
  Classical.choose (c0_ex P Q)

theorem c0_spec {N : SMod S} (P Q : ProjResolution N) :
    ∀ x, Q.aug.toFun ((c0 P Q).toFun x) = P.aug.toFun x :=
  Classical.choose_spec (c0_ex P Q)

theorem c1_ex {N : SMod S} (P Q : ProjResolution N) :
    ∃ g : SModHom (P.obj (0 + 1)) (Q.obj (0 + 1)),
      ∀ x, (Q.d 0).toFun (g.toFun x) = (c0 P Q).toFun ((P.d 0).toFun x) :=
  liftThrough P (0 + 1) (Q.d 0) (SModHom.comp (c0 P Q) (P.d 0)) (fun x => by
    have hx : Q.aug.toFun ((c0 P Q).toFun ((P.d 0).toFun x)) = N.zero := by
      rw [c0_spec, P.aug_d0]
    exact ⟨(Q.d0_sec _ hx).1, (Q.d0_sec _ hx).2⟩)

theorem cnext_ex {N : SMod S} {P Q : ProjResolution N} {n : Nat} (st : CStep P Q n) :
    ∃ g : SModHom (P.obj (n + 1 + 1)) (Q.obj (n + 1 + 1)),
      ∀ x, (Q.d (n + 1)).toFun (g.toFun x) = st.b.toFun ((P.d (n + 1)).toFun x) :=
  liftThrough P (n + 1 + 1) (Q.d (n + 1)) (SModHom.comp st.b (P.d (n + 1))) (fun x => by
    have hx : (Q.d n).toFun (st.b.toFun ((P.d (n + 1)).toFun x)) = (Q.obj n).zero := by
      rw [st.comm, P.d_comp, hom_zero]
    exact ⟨(Q.d_sec n _ hx).1, (Q.d_sec n _ hx).2⟩)

noncomputable def cbase {N : SMod S} (P Q : ProjResolution N) : CStep P Q 0 where
  a := c0 P Q
  b := Classical.choose (c1_ex P Q)
  comm := Classical.choose_spec (c1_ex P Q)

noncomputable def cnext {N : SMod S} {P Q : ProjResolution N} {n : Nat} (st : CStep P Q n) :
    CStep P Q (n + 1) where
  a := st.b
  b := Classical.choose (cnext_ex st)
  comm := Classical.choose_spec (cnext_ex st)

noncomputable def cstep {N : SMod S} (P Q : ProjResolution N) : (n : Nat) → CStep P Q n
  | 0 => cbase P Q
  | n + 1 => cnext (cstep P Q n)

noncomputable def chainMapOf {N : SMod S} (P Q : ProjResolution N) : ChainMap P Q where
  f := fun n => (cstep P Q n).a
  comm_aug := c0_spec P Q
  comm_d := fun n x => (cstep P Q n).comm x

/-! Chain homotopies between any two comparison maps. -/

def subHom {X Y : SMod S} (α β : SModHom X Y) : SModHom X Y where
  toFun := fun x => Y.sub (α.toFun x) (β.toFun x)
  map_add := fun x y => by
    show Y.sub (α.toFun (X.add x y)) (β.toFun (X.add x y)) =
      Y.add (Y.sub (α.toFun x) (β.toFun x)) (Y.sub (α.toFun y) (β.toFun y))
    rw [α.map_add, β.map_add]
    exact sm_add_sub_add Y _ _ _ _
  map_act := fun s x => by
    show Y.sub (α.toFun (X.act s x)) (β.toFun (X.act s x)) =
      Y.act s (Y.sub (α.toFun x) (β.toFun x))
    rw [α.map_act, β.map_act]
    exact (act_sub Y s _ _).symm

def Tm {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) (n : Nat)
    (s : SModHom (P.obj n) (Q.obj (n + 1))) : SModHom (P.obj (n + 1)) (Q.obj (n + 1)) :=
  subHom (subHom (φ.f (n + 1)) (ψ.f (n + 1))) (SModHom.comp s (P.d n))

structure HStep {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) (n : Nat) where
  s : SModHom (P.obj n) (Q.obj (n + 1))
  t : SModHom (P.obj (n + 1)) (Q.obj (n + 1 + 1))
  rel : ∀ x, (Q.d (n + 1)).toFun (t.toFun x) = (Tm φ ψ n s).toFun x

theorem hs0_ex {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    ∃ s : SModHom (P.obj 0) (Q.obj (0 + 1)),
      ∀ x, (Q.d 0).toFun (s.toFun x) = (subHom (φ.f 0) (ψ.f 0)).toFun x :=
  liftThrough P 0 (Q.d 0) (subHom (φ.f 0) (ψ.f 0)) (fun x => by
    have hx : Q.aug.toFun ((subHom (φ.f 0) (ψ.f 0)).toFun x) = N.zero := by
      show Q.aug.toFun ((Q.obj 0).sub ((φ.f 0).toFun x) ((ψ.f 0).toFun x)) = N.zero
      rw [hom_sub, φ.comm_aug, ψ.comm_aug]
      exact sm_sub_self N _
    exact ⟨(Q.d0_sec _ hx).1, (Q.d0_sec _ hx).2⟩)

noncomputable def hs0 {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    SModHom (P.obj 0) (Q.obj (0 + 1)) :=
  Classical.choose (hs0_ex φ ψ)

theorem hs0_spec {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    ∀ x, (Q.d 0).toFun ((hs0 φ ψ).toFun x) = (subHom (φ.f 0) (ψ.f 0)).toFun x :=
  Classical.choose_spec (hs0_ex φ ψ)

theorem extendH {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) (n : Nat)
    (s : SModHom (P.obj n) (Q.obj (n + 1)))
    (K : ∀ x, (Q.d n).toFun ((Tm φ ψ n s).toFun x) = (Q.obj n).zero) :
    ∃ t : SModHom (P.obj (n + 1)) (Q.obj (n + 1 + 1)),
      ∀ x, (Q.d (n + 1)).toFun (t.toFun x) = (Tm φ ψ n s).toFun x :=
  liftThrough P (n + 1) (Q.d (n + 1)) (Tm φ ψ n s)
    (fun x => ⟨(Q.d_sec n _ (K x)).1, (Q.d_sec n _ (K x)).2⟩)

theorem K0 {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    ∀ x, (Q.d 0).toFun ((Tm φ ψ 0 (hs0 φ ψ)).toFun x) = (Q.obj 0).zero := by
  intro x
  show (Q.d 0).toFun ((Q.obj (0 + 1)).sub ((Q.obj (0 + 1)).sub ((φ.f (0 + 1)).toFun x)
    ((ψ.f (0 + 1)).toFun x)) ((hs0 φ ψ).toFun ((P.d 0).toFun x))) = (Q.obj 0).zero
  rw [hom_sub, hom_sub, φ.comm_d, ψ.comm_d, hs0_spec]
  exact sm_sub_self _ _

theorem K_of_rel {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) (n : Nat)
    (s : SModHom (P.obj n) (Q.obj (n + 1))) (t : SModHom (P.obj (n + 1)) (Q.obj (n + 1 + 1)))
    (hrel : ∀ x, (Q.d (n + 1)).toFun (t.toFun x) = (Tm φ ψ n s).toFun x) :
    ∀ x, (Q.d (n + 1)).toFun ((Tm φ ψ (n + 1) t).toFun x) = (Q.obj (n + 1)).zero := by
  intro x
  show (Q.d (n + 1)).toFun ((Q.obj (n + 1 + 1)).sub ((Q.obj (n + 1 + 1)).sub
    ((φ.f (n + 1 + 1)).toFun x) ((ψ.f (n + 1 + 1)).toFun x))
    (t.toFun ((P.d (n + 1)).toFun x))) = (Q.obj (n + 1)).zero
  rw [hom_sub, hom_sub, φ.comm_d, ψ.comm_d, hrel]
  have hz : (SModHom.comp s (P.d n)).toFun ((P.d (n + 1)).toFun x) = (Q.obj (n + 1)).zero := by
    show s.toFun ((P.d n).toFun ((P.d (n + 1)).toFun x)) = (Q.obj (n + 1)).zero
    rw [P.d_comp, hom_zero]
  exact sm_sub_sub_zero (Q.obj (n + 1))
    ((Q.obj (n + 1)).sub ((φ.f (n + 1)).toFun ((P.d (n + 1)).toFun x))
      ((ψ.f (n + 1)).toFun ((P.d (n + 1)).toFun x))) _ hz

noncomputable def hbase {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    HStep φ ψ 0 where
  s := hs0 φ ψ
  t := Classical.choose (extendH φ ψ 0 (hs0 φ ψ) (K0 φ ψ))
  rel := Classical.choose_spec (extendH φ ψ 0 (hs0 φ ψ) (K0 φ ψ))

noncomputable def hnext {N : SMod S} {P Q : ProjResolution N} {φ ψ : ChainMap P Q} {n : Nat}
    (st : HStep φ ψ n) : HStep φ ψ (n + 1) where
  s := st.t
  t := Classical.choose (extendH φ ψ (n + 1) st.t (K_of_rel φ ψ n st.s st.t st.rel))
  rel := Classical.choose_spec (extendH φ ψ (n + 1) st.t (K_of_rel φ ψ n st.s st.t st.rel))

noncomputable def hstep {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    (n : Nat) → HStep φ ψ n
  | 0 => hbase φ ψ
  | n + 1 => hnext (hstep φ ψ n)

noncomputable def homotopyOf {N : SMod S} {P Q : ProjResolution N} (φ ψ : ChainMap P Q) :
    ChainHomotopy φ ψ where
  s := fun n => (hstep φ ψ n).s
  htpy_zero := fun x => (hs0_spec φ ψ x).symm
  htpy_succ := fun n x => by
    have key : (Q.obj (n + 1)).sub ((φ.f (n + 1)).toFun x) ((ψ.f (n + 1)).toFun x) =
        (Q.obj (n + 1)).add ((Q.d (n + 1)).toFun ((hstep φ ψ n).t.toFun x))
          ((hstep φ ψ n).s.toFun ((P.d n).toFun x)) := by
      rw [(hstep φ ψ n).rel x]
      exact (sm_sub_add_cancel (Q.obj (n + 1))
        ((Q.obj (n + 1)).sub ((φ.f (n + 1)).toFun x) ((ψ.f (n + 1)).toFun x))
        ((hstep φ ψ n).s.toFun ((P.d n).toFun x))).symm
    exact key

/-! Homotopic chain maps induce the same map on cohomology classes. -/

theorem htpy_rel {N : SMod S} {X Y : ProjResolution N} {α β : ChainMap X Y}
    (H : ChainHomotopy α β) (M : SMod S) (n : Nat) (φ : ResCocycle Y M n)
    (ψ1 ψ2 : ResCocycle X M n)
    (h1 : ∀ x, ψ1.1.toFun x = φ.1.toFun ((α.f n).toFun x))
    (h2 : ∀ x, ψ2.1.toFun x = φ.1.toFun ((β.f n).toFun x)) :
    ResCohomRel X M n ψ1 ψ2 := by
  cases n with
  | zero =>
    intro x
    have e : φ.1.toFun ((α.f 0).toFun x) = φ.1.toFun ((β.f 0).toFun x) := by
      apply sm_eq_of_sub
      rw [← hom_sub, H.htpy_zero x]
      exact φ.2 _
    exact (h1 x).trans (e.trans (h2 x).symm)
  | succ k =>
    refine ⟨SModHom.comp φ.1 (H.s k), fun x => ?_⟩
    have e : M.sub (φ.1.toFun ((α.f (k + 1)).toFun x)) (φ.1.toFun ((β.f (k + 1)).toFun x)) =
        φ.1.toFun ((H.s k).toFun ((X.d k).toFun x)) := by
      rw [← hom_sub, H.htpy_succ k x, φ.1.map_add, φ.2]
      exact M.zero_add _
    exact (sub_congr M (h1 x) (h2 x)).trans e

end Modules

theorem part1 (S : OMA.S_mo_168056.Ring) (N : SMod S) (P Q : ProjResolution N) :
    ∃ (f : ChainMap P Q) (g : ChainMap Q P),
      Nonempty (ChainHomotopy (ChainMap.comp g f) (ChainMap.id P)) ∧
      Nonempty (ChainHomotopy (ChainMap.comp f g) (ChainMap.id Q)) :=
  ⟨chainMapOf P Q, chainMapOf Q P, ⟨homotopyOf _ _⟩, ⟨homotopyOf _ _⟩⟩

theorem part2 (S : OMA.S_mo_168056.Ring) (N : SMod S) (P Q : ProjResolution N) (M : SMod S) :
    ∃ f : ChainMap P Q, ∀ n : Nat,
      ∃ e : ResExt Q M n ≃ ResExt P M n, ∀ q, e q = inducedExtMap f M n q := by
  refine ⟨chainMapOf P Q, fun n => ⟨⟨inducedExtMap (chainMapOf P Q) M n,
    inducedExtMap (chainMapOf Q P) M n, ?_, ?_⟩, fun q => rfl⟩⟩
  · intro q
    induction q using Quot.ind with
    | mk φ =>
      exact Quot.sound (htpy_rel (homotopyOf (ChainMap.comp (chainMapOf P Q) (chainMapOf Q P))
        (ChainMap.id Q)) M n φ
        (pullCocycle (chainMapOf Q P) M n (pullCocycle (chainMapOf P Q) M n φ)) φ
        (fun _ => rfl) (fun _ => rfl))
  · intro q
    induction q using Quot.ind with
    | mk φ =>
      exact Quot.sound (htpy_rel (homotopyOf (ChainMap.comp (chainMapOf Q P) (chainMapOf P Q))
        (ChainMap.id P)) M n φ
        (pullCocycle (chainMapOf P Q) M n (pullCocycle (chainMapOf Q P) M n φ)) φ
        (fun _ => rfl) (fun _ => rfl))

section Bimodules

variable {A : OMA.S_mo_168056.Ring}

/-- The additive group underlying a bimodule. -/
def bimodACG (M : OMA.S_mo_168056.Bimod A) : AddCommGroup M.Carrier where
  add := M.add
  add_assoc := M.add_assoc
  zero := M.zero
  zero_add := M.zero_add
  add_zero := M.add_zero
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  neg := M.neg
  sub := M.sub
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm

theorem p3a (M : OMA.S_mo_168056.Bimod A) (m : M.Carrier) (a b : A.Carrier) :
    hochD1 M (hochD0 M m) a b = M.zero := by
  letI G := bimodACG M
  have l1 : ∀ (c : A.Carrier) (x y : M.Carrier), M.lact c (x - y) = M.lact c x - M.lact c y :=
    fun c x y => map_sub (AddMonoidHom.mk' (M.lact c) (M.lact_add c)) x y
  have r1 : ∀ (c : A.Carrier) (x y : M.Carrier), M.ract (x - y) c = M.ract x c - M.ract y c :=
    fun c x y =>
      map_sub (AddMonoidHom.mk' (fun z => M.ract z c) (fun z w => M.ract_add z w c)) x y
  show M.lact a (M.lact b m - M.ract m b) - (M.lact (A.mul a b) m - M.ract m (A.mul a b)) +
      M.ract (M.lact a m - M.ract m a) b = 0
  rw [l1, r1, M.mul_lact, M.mul_ract, M.bimod_assoc]
  abel

def invToHH0 (M : OMA.S_mo_168056.Bimod A) (m : BimodInvariants M) : HochCocycle0 M :=
  ⟨m.1, fun a => by
    letI G := bimodACG M
    show M.lact a m.1 - M.ract m.1 a = 0
    rw [m.2 a]
    exact sub_self _⟩

theorem p3b (M : OMA.S_mo_168056.Bimod A) :
    ∃ e0 : HochCocycle0 M ≃ BimodInvariants M, ∀ m, e0 m = hh0ToInv M m :=
  ⟨⟨hh0ToInv M, invToHH0 M, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

def cocToDer (M : OMA.S_mo_168056.Bimod A) (f : HochCocycle1 M) :
    OMA.S_mo_168056.Derivation M where
  toFun := f.1.toFun
  map_add := f.1.map_add
  leibniz := fun a b => by
    letI G := bimodACG M
    have h : M.lact a (f.1.toFun b) - f.1.toFun (A.mul a b) + M.ract (f.1.toFun a) b = 0 :=
      f.2 a b
    show f.1.toFun (A.mul a b) = M.lact a (f.1.toFun b) + M.ract (f.1.toFun a) b
    rw [← sub_eq_zero]
    rw [show f.1.toFun (A.mul a b) - (M.lact a (f.1.toFun b) + M.ract (f.1.toFun a) b) =
      -(M.lact a (f.1.toFun b) - f.1.toFun (A.mul a b) + M.ract (f.1.toFun a) b) by abel,
      h, neg_zero]

def hh1ToOutDer (M : OMA.S_mo_168056.Bimod A) : HH1 M → OutDer M :=
  Quot.lift (fun f => Quot.mk _ (cocToDer M f)) (fun _ _ h => Quot.sound h)

theorem p3c (M : OMA.S_mo_168056.Bimod A) :
    ∃ e1 : OutDer M ≃ HH1 M, ∀ q, e1 q = outDerToHH1 M q := by
  refine ⟨⟨outDerToHH1 M, hh1ToOutDer M, ?_, ?_⟩, fun _ => rfl⟩
  · intro q
    induction q using Quot.ind with
    | mk d => rfl
  · intro q
    induction q using Quot.ind with
    | mk f => rfl

end Bimodules

theorem p4a : outDerToHH1 dualNumBimod (Quot.mk _ epsDer) ≠
    outDerToHH1 dualNumBimod (Quot.mk _ zeroEpsDer) := by
  intro heq
  have hF : ∀ f g : HochCocycle1 dualNumBimod, HochCohom1 dualNumBimod f g →
      (f.1.toFun (0, 1)).2 = (g.1.toFun (0, 1)).2 := by
    intro f g hfg
    obtain ⟨m, hm⟩ := hfg
    have h' : (f.1.toFun (0, 1)).2 + -(g.1.toFun (0, 1)).2 =
        (0 * m.2 + 1 * m.1) + -(m.1 * 1 + m.2 * 0) := congrArg Prod.snd (hm (0, 1))
    omega
  have h3 := congrArg
    (Quot.lift (fun f : HochCocycle1 dualNumBimod => (f.1.toFun (0, 1)).2) hF) heq
  have h4 : (1 : Int) = 0 := h3
  omega

theorem p4b : ¬ ∃ s : dualNumBimod.Carrier → dualNumEnvBimod.Carrier,
    (∀ a x, s (dualNumBimod.lact a x) = dualNumEnvBimod.lact a (s x)) ∧
    (∀ x b, s (dualNumBimod.ract x b) = dualNumEnvBimod.ract (s x) b) ∧
    (∀ x, dualNumMult (s x) = x) := by
  rintro ⟨s, hl, hr, hm⟩
  have e : dualNumBimod.lact (0, 1) (1, 0) = dualNumBimod.ract (1, 0) (0, 1) := rfl
  have k : dualNumEnvBimod.lact (0, 1) (s (1, 0)) = dualNumEnvBimod.ract (s (1, 0)) (0, 1) := by
    rw [← hl, ← hr, e]
  have k2 : 0 * (s (1, 0)).2.1 + 1 * (s (1, 0)).1.1 = (s (1, 0)).2.1 * 0 :=
    congrArg (fun p : dualNumEnvBimod.Carrier => p.2.1) k
  have m1 : (s (1, 0)).1.1 = 1 := congrArg Prod.fst (hm (1, 0))
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_168056.main :=
  ⟨fun S N P Q => Sol.part1 S N P Q, fun S N P Q M => Sol.part2 S N P Q M,
    fun _ M => ⟨Sol.p3a M, Sol.p3b M, Sol.p3c M⟩, Sol.p4a, Sol.p4b⟩
