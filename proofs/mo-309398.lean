import OMAStatements.S_mo_309398
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Choose

namespace Sol

open OMA.S_mo_309398

/-- The Mathlib group structure carried by a first-principles group. -/
instance gi (G : Grp) : Group G.carrier :=
  @Group.ofLeftAxioms G.carrier ⟨G.mul⟩ ⟨G.inv⟩ ⟨G.one⟩ G.mul_assoc G.one_mul G.inv_mul

/-! ### Elementary facts about first-principles abelian groups -/

theorem ab_add_zero (A : AbGrp) (a : A.carrier) : A.add a A.zero = a :=
  (A.add_comm a A.zero).trans (A.zero_add a)

theorem ab_neg_add (A : AbGrp) (a : A.carrier) : A.add (A.neg a) a = A.zero :=
  (A.add_comm (A.neg a) a).trans (A.add_neg a)

theorem ab_eq_of_sub (A : AbGrp) {a b : A.carrier} (h : A.add a (A.neg b) = A.zero) : a = b :=
  calc a = A.add a A.zero := (ab_add_zero A a).symm
    _ = A.add a (A.add (A.neg b) b) := congrArg (A.add a) (ab_neg_add A b).symm
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
    _ = A.add A.zero b := congrArg (fun z => A.add z b) h
    _ = b := A.zero_add b

theorem ab_zero_of_idem (A : AbGrp) {a : A.carrier} (h : A.add a a = a) : a = A.zero :=
  calc a = A.add a A.zero := (ab_add_zero A a).symm
    _ = A.add a (A.add a (A.neg a)) := congrArg (A.add a) (A.add_neg a).symm
    _ = A.add (A.add a a) (A.neg a) := (A.add_assoc a a (A.neg a)).symm
    _ = A.add a (A.neg a) := congrArg (fun z => A.add z (A.neg a)) h
    _ = A.zero := A.add_neg a

theorem rho_zero {G : Grp} {V : AbGrp} (R : GrpRep G V) (g : G.carrier) :
    R.rho g V.zero = V.zero :=
  ab_zero_of_idem V (by rw [← R.rho_add, V.zero_add])

theorem s_zero {X : CrossedMod} (T : TwoRep X) (h : X.H.carrier) :
    T.s h T.V0.zero = T.V1.zero :=
  ab_zero_of_idem T.V1 (by rw [← T.s_add, T.V0.zero_add])

/-! ### The zero complex used to embed heart representations -/

def unitAb : AbGrp :=
  ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

def unitRep (G : Grp) : GrpRep G unitAb :=
  ⟨fun _ _ => (), fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

def zeroHom {G : Grp} {V : AbGrp} (R : GrpRep G V) : RepHom (unitRep G) R :=
  ⟨⟨fun _ => V.zero, fun _ _ => (V.zero_add V.zero).symm⟩, fun g _ => (rho_zero R g).symm⟩

/-! ### The twisted witness: `Z/3 -> Z/2` with trivial boundary and sign action -/

def Z2g : Grp where
  carrier := ZMod 2
  one := 0
  mul := fun a b => a + b
  inv := fun a => -a
  mul_assoc := fun a b c => add_assoc a b c
  one_mul := fun a => zero_add a
  inv_mul := fun a => neg_add_cancel a

def Z3g : Grp where
  carrier := ZMod 3
  one := 0
  mul := fun a b => a + b
  inv := fun a => -a
  mul_assoc := fun a b c => add_assoc a b c
  one_mul := fun a => zero_add a
  inv_mul := fun a => neg_add_cancel a

def Z3a : AbGrp where
  carrier := ZMod 3
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a

def sgn (g : ZMod 2) (h : ZMod 3) : ZMod 3 := if g = 0 then h else -h

def Xw : CrossedMod where
  G := Z2g
  H := Z3g
  bd := fun _ => (0 : ZMod 2)
  bd_mul := fun _ _ => (add_zero (0 : ZMod 2)).symm
  act := sgn
  act_one := (by decide : ∀ h : ZMod 3, sgn 0 h = h)
  act_mul_g := (by decide : ∀ (g1 g2 : ZMod 2) (h : ZMod 3), sgn (g1 + g2) h = sgn g1 (sgn g2 h))
  act_mul_h := (by decide : ∀ (g : ZMod 2) (h1 h2 : ZMod 3), sgn g (h1 + h2) = sgn g h1 + sgn g h2)
  equivar := (by decide : ∀ (g : ZMod 2) (_ : ZMod 3), (0 : ZMod 2) = g + 0 + -g)
  peiffer := (by decide : ∀ h1 h2 : ZMod 3, sgn 0 h2 = h1 + h2 + -h1)

def R0w : GrpRep Xw.G Z3a where
  rho := fun _ v => v
  rho_add := fun _ _ _ => rfl
  rho_one := fun _ => rfl
  rho_mul := fun _ _ _ => rfl

def R1w : GrpRep Xw.G Z3a where
  rho := sgn
  rho_add := (by decide : ∀ (g : ZMod 2) (u v : ZMod 3), sgn g (u + v) = sgn g u + sgn g v)
  rho_one := (by decide : ∀ v : ZMod 3, sgn 0 v = v)
  rho_mul := (by decide : ∀ (g1 g2 : ZMod 2) (v : ZMod 3), sgn (g1 + g2) v = sgn g1 (sgn g2 v))

def dw : RepHom R1w R0w where
  map := ⟨fun _ => (0 : ZMod 3), fun _ _ => (add_zero (0 : ZMod 3)).symm⟩
  comm := fun _ _ => rfl

def Tw : TwoRep Xw where
  V0 := Z3a
  V1 := Z3a
  R0 := R0w
  R1 := R1w
  d := dw
  s := fun (h : ZMod 3) (v : ZMod 3) => h * v
  s_add := fun (h u v : ZMod 3) => mul_add h u v
  d_s := fun (_ : ZMod 3) (v0 : ZMod 3) => (add_neg_cancel v0).symm
  s_d := (by decide : ∀ h v1 : ZMod 3, h * 0 = sgn 0 v1 + -v1)
  s_mul := fun (h1 h2 v0 : ZMod 3) => add_mul h1 h2 v0
  s_equiv := (by decide : ∀ (g : ZMod 2) (h v0 : ZMod 3), sgn g h * v0 = sgn g (h * v0))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_309398.main := by
  refine ⟨fun X => ⟨?_, fun g h => ⟨X.act g h, X.equivar g h⟩, ?_⟩, fun X => ?_, fun X T => ?_,
    fun X V R => ?_, ?_⟩
  -- Part 1: `ker bd` is central
  · intro h1 h2 hb
    have e := X.peiffer h1 h2
    rw [hb, X.act_one] at e
    have e' : h2 = h1 * h2 * h1⁻¹ := e
    show h1 * h2 = h2 * h1
    calc h1 * h2 = h1 * h2 * h1⁻¹ * h1 := (inv_mul_cancel_right (h1 * h2) h1).symm
      _ = h2 * h1 := by rw [← e']
  -- Part 1: `act` preserves `ker bd`
  · intro g h hh
    rw [X.equivar, hh]
    show g * 1 * g⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  -- Part 2: the heart is `Rep(G / im bd)`
  · obtain ⟨N, hmemN⟩ : ∃ N : Subgroup X.G.carrier, ∀ g, g ∈ N ↔ ∃ h, X.bd h = g :=
      ⟨(MonoidHom.mk' X.bd X.bd_mul).range, fun g => MonoidHom.mem_range⟩
    haveI hN : N.Normal := ⟨fun n hn g => by
      obtain ⟨h, rfl⟩ := (hmemN n).1 hn
      exact (hmemN _).2 ⟨X.act g h, X.equivar g h⟩⟩
    have hsurj : ∀ y : X.G.carrier ⧸ N, ∃ g : X.G.carrier,
        (QuotientGroup.mk g : X.G.carrier ⧸ N) = y :=
      QuotientGroup.mk_surjective
    have hone : ∀ g : X.G.carrier, (QuotientGroup.mk g : X.G.carrier ⧸ N) = 1 ↔ ∃ h, X.bd h = g :=
      fun g => (QuotientGroup.eq_one_iff g).trans (hmemN g)
    have hkey : ∀ a b : X.G.carrier, (QuotientGroup.mk a : X.G.carrier ⧸ N) = QuotientGroup.mk b →
        ∃ h, b = X.G.mul a (X.bd h) := by
      intro a b hab
      obtain ⟨h, hh⟩ := (hmemN _).1 (QuotientGroup.eq.1 hab)
      refine ⟨h, ?_⟩
      show b = a * X.bd h
      rw [hh, mul_inv_cancel_left]
    choose pick hpick using hsurj
    refine ⟨⟨X.G.carrier ⧸ N, 1, fun a b => a * b, fun a => a⁻¹, fun a b c => mul_assoc a b c,
      fun a => one_mul a, fun a => inv_mul_cancel a⟩, QuotientGroup.mk, fun g1 g2 => rfl,
      fun y => ⟨pick y, hpick y⟩, hone, ?_, ?_, ?_⟩
    -- descent of heart representations
    · intro V R
      have hR : ∀ a b : X.G.carrier, (QuotientGroup.mk a : X.G.carrier ⧸ N) = QuotientGroup.mk b →
          ∀ v, R.rep.rho a v = R.rep.rho b v := by
        intro a b hab v
        obtain ⟨h, rfl⟩ := hkey a b hab
        rw [R.rep.rho_mul, R.triv_bd]
      refine ⟨⟨fun y v => R.rep.rho (pick y) v, fun y u v => R.rep.rho_add (pick y) u v, ?_, ?_⟩,
        fun g v => hR _ _ (hpick _) v, ?_⟩
      · show ∀ v, R.rep.rho (pick 1) v = v
        intro v
        exact (hR _ _ ((hpick 1).trans (rfl : (1 : X.G.carrier ⧸ N) = QuotientGroup.mk 1)) v).trans
          (R.rep.rho_one v)
      · show ∀ (y1 y2 : X.G.carrier ⧸ N) (v : V.carrier),
          R.rep.rho (pick (y1 * y2)) v = R.rep.rho (pick y1) (R.rep.rho (pick y2) v)
        intro y1 y2 v
        rw [← R.rep.rho_mul]
        show R.rep.rho (pick (y1 * y2)) v = R.rep.rho (pick y1 * pick y2) v
        apply hR
        rw [QuotientGroup.mk_mul, hpick, hpick, hpick]
      · intro RQ' hRQ' y v
        show RQ'.rho y v = R.rep.rho (pick y) v
        rw [← hRQ' (pick y) v, hpick]
    -- pullback of representations of the quotient
    · intro V RQ
      refine ⟨⟨⟨fun g v => RQ.rho (QuotientGroup.mk g : X.G.carrier ⧸ N) v,
        fun g u v => RQ.rho_add (QuotientGroup.mk g : X.G.carrier ⧸ N) u v,
        fun v => RQ.rho_one v,
        fun g1 g2 v => RQ.rho_mul (QuotientGroup.mk g1 : X.G.carrier ⧸ N)
          (QuotientGroup.mk g2 : X.G.carrier ⧸ N) v⟩, ?_⟩, fun g v => rfl⟩
      intro h v
      show RQ.rho (QuotientGroup.mk (X.bd h) : X.G.carrier ⧸ N) v = v
      rw [(hone _).2 ⟨h, rfl⟩]
      exact RQ.rho_one v
    -- morphisms
    · intro V1 V2 R1 R2 RQ1 RQ2 h1 h2 f
      constructor
      · intro hf y v
        rw [← hpick y, h1, h2]
        exact hf (pick y) v
      · intro hf g v
        rw [← h1, ← h2]
        exact hf _ v
  -- Part 3: homology and `pi_1`-monodromy of a 2-representation
  · refine ⟨fun h v0 => ⟨T.s h v0, T.d_s h v0⟩, ?_, ?_, ?_, ?_, fun g a v0 _ => T.s_equiv g a v0⟩
    · intro h v1 hv1
      have e := T.s_d h v1
      rw [hv1, Sol.s_zero] at e
      exact Sol.ab_eq_of_sub _ e.symm
    · intro a v0 ha
      rw [T.d_s, ha, T.R0.rho_one, T.V0.add_neg]
    · intro a v1 ha
      rw [T.s_d, ha, T.R1.rho_one, T.V1.add_neg]
    · intro a1 a2 v0 _ ha2
      rw [T.s_mul, ha2, T.R0.rho_one]
  -- Part 3: heart representations embed with zero monodromy
  · refine ⟨⟨V, Sol.unitAb, R.rep, Sol.unitRep X.G, Sol.zeroHom R.rep, fun _ _ => (),
      fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun x => x, fun x y hxy => hxy, fun y => ⟨y, rfl⟩, fun x y => rfl, fun g v => rfl,
      fun v1 => rfl, fun h v0 => rfl⟩
    intro h v0
    show V.zero = V.add (R.rep.rho (X.bd h) v0) (V.neg v0)
    rw [R.triv_bd, V.add_neg]
  -- Part 4: the twisted witness
  · refine ⟨Sol.Xw, Sol.Tw,
      ⟨(1 : ZMod 2), (by decide : (1 : ZMod 2) ≠ 0), fun _ => (by decide : (0 : ZMod 2) ≠ 1)⟩,
      ⟨(1 : ZMod 3), (by decide : (1 : ZMod 3) ≠ 0), rfl⟩,
      ⟨(1 : ZMod 2), (1 : ZMod 3), rfl, (by decide : Sol.sgn 1 1 ≠ 1)⟩,
      ⟨(1 : ZMod 3), (1 : ZMod 3), rfl, (by decide : (1 : ZMod 3) * 1 ≠ 0)⟩,
      ⟨(1 : ZMod 2), (1 : ZMod 3), rfl, (by decide : Sol.sgn 1 1 ≠ 1)⟩⟩
