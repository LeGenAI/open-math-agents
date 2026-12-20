import OMAStatements.S_mo_443742
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Sol

open OMA.S_mo_443742

-- Generic point-set lemmas

theorem isOpen_of_local {X : Type} (t : TopSpace X) (S : X → Prop)
    (h : ∀ x, S x → ∃ U, t.IsOpen U ∧ U x ∧ ∀ y, U y → S y) : t.IsOpen S := by
  have hEq : S = (fun x => ∃ U, (t.IsOpen U ∧ ∀ y, U y → S y) ∧ U x) := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨U, hU, hUx, hUS⟩ := h x hx
      exact ⟨U, ⟨hU, hUS⟩, hUx⟩
    · rintro ⟨U, ⟨_, hUS⟩, hUx⟩
      exact hUS x hUx
  rw [hEq]
  exact t.isOpen_sUnion (fun U => t.IsOpen U ∧ ∀ y, U y → S y) (fun U hU => hU.1)

theorem haus_of_all_open {X : Type} (t : TopSpace X) (h : ∀ U, t.IsOpen U) : IsHausdorff t :=
  fun x y hxy => ⟨fun z => z = x, fun z => z = y, h _, h _, rfl, rfl,
    fun z hz => hxy (Eq.trans (Eq.symm hz.1) hz.2)⟩

theorem disc_haus (X : Type) : IsHausdorff (discreteTop X) :=
  haus_of_all_open (discreteTop X) (fun _ => trivial)

theorem haus_of_inj {X Y : Type} (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y)
    (hf : Continuous tX tY f) (hinj : ∀ x1 x2, f x1 = f x2 → x1 = x2)
    (hY : IsHausdorff tY) : IsHausdorff tX := by
  intro x y hxy
  obtain ⟨U, V, hU, hV, hUx, hVy, hdisj⟩ := hY (f x) (f y) (fun h => hxy (hinj x y h))
  exact ⟨fun z => U (f z), fun z => V (f z), hf U hU, hf V hV, hUx, hVy, fun z => hdisj (f z)⟩

-- Group identities

theorem g_add_zero (G : TopAbGroup) (x : G.Carrier) : G.add x G.zero = x :=
  (G.add_comm x G.zero).trans (G.zero_add x)

theorem g_neg_zero (G : TopAbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [g_add_zero] at h
  exact h

theorem g_sub_self (G : TopAbGroup) (x : G.Carrier) : G.sub x x = G.zero := by
  show G.add x (G.neg x) = G.zero
  rw [G.add_comm]
  exact G.add_left_neg x

theorem g_sub_zero (G : TopAbGroup) (x : G.Carrier) : G.sub x G.zero = x := by
  show G.add x (G.neg G.zero) = x
  rw [g_neg_zero, g_add_zero]

theorem g_i5 (G : TopAbGroup) (z s : G.Carrier) : G.add z (G.sub s z) = s := by
  show G.add z (G.add s (G.neg z)) = s
  rw [G.add_comm s (G.neg z), ← G.add_assoc, G.add_comm z (G.neg z), G.add_left_neg,
    G.zero_add]

theorem g_i6 (G : TopAbGroup) (z b : G.Carrier) : G.sub (G.add z b) z = b := by
  show G.add (G.add z b) (G.neg z) = b
  rw [G.add_comm z b, G.add_assoc, G.add_comm z (G.neg z), G.add_left_neg, g_add_zero]

theorem g_eq_of_sub (G : TopAbGroup) (x y : G.Carrier) (h : G.sub x y = G.zero) : x = y := by
  have e : G.add (G.sub x y) y = x := by
    show G.add (G.add x (G.neg y)) y = x
    rw [G.add_assoc, G.add_left_neg, g_add_zero]
  rw [h, G.zero_add] at e
  exact e.symm

-- Topological group lemmas

theorem cont_sub (G : TopAbGroup) :
    Continuous (ProdTop G.top G.top) G.top (fun p => G.sub p.1 p.2) := by
  intro V hV p hp
  obtain ⟨U1, U2, h1, h2, hp1, hp2, hsub⟩ := G.cont_add V hV (p.1, G.neg p.2) hp
  exact ⟨U1, fun y => U2 (G.neg y), h1, G.cont_neg U2 h2, hp1, hp2,
    fun q hq1 hq2 => hsub (q.1, G.neg q.2) hq1 hq2⟩

theorem open_transl (G : TopAbGroup) (V : G.Carrier → Prop) (hV : G.top.IsOpen V)
    (b : G.Carrier) : G.top.IsOpen (fun c => V (G.add c b)) := by
  apply isOpen_of_local
  intro c hc
  obtain ⟨U1, U2, hU1, _, hc1, hb2, hsub⟩ := G.cont_add V hV (c, b) hc
  exact ⟨U1, hU1, hc1, fun y hy => hsub (y, b) hy hb2⟩

-- Cohomology basics

theorem cob_zero (C : TopCochainComplex) : ∀ n, IsCoboundary C n (C.obj n).zero
  | 0 => rfl
  | n + 1 => ⟨(C.obj n).zero, C.d_zero n⟩

theorem cob_cocycle (C : TopCochainComplex) :
    ∀ (n : Nat) (b : (C.obj n).Carrier), IsCoboundary C n b → C.d n b = (C.obj (n + 1)).zero
  | 0, b, h => by
    have h' : b = (C.obj 0).zero := h
    rw [h']
    exact C.d_zero 0
  | n + 1, b, h => by
    obtain ⟨y, hy⟩ := h
    rw [← hy]
    exact C.d_comp n y

theorem cob_zero_of_zero_d (M : TopCochainComplex)
    (hz : ∀ k, ∀ x : (M.obj k).Carrier, M.d k x = (M.obj (k + 1)).zero) :
    ∀ (n : Nat) (c : (M.obj n).Carrier), IsCoboundary M n c → c = (M.obj n).zero
  | 0, _, h => h
  | n + 1, c, h => by
    obtain ⟨y, hy⟩ := h
    rw [← hy]
    exact hz n y

def zc (C : TopCochainComplex) (n : Nat) : Cocycle C n := ⟨(C.obj n).zero, C.d_zero n⟩

def csub (C : TopCochainComplex) (n : Nat) (a b : Cocycle C n) : Cocycle C n :=
  ⟨(C.obj n).sub a.val b.val, by
    show C.d n ((C.obj n).add a.val ((C.obj n).neg b.val)) = (C.obj (n + 1)).zero
    rw [C.d_add, C.d_neg, a.property, b.property, g_neg_zero, g_add_zero]⟩

theorem cohom_open_iff (C : TopCochainComplex) (n : Nat) (U : Cohom C n → Prop) :
    (cohomTop C n).IsOpen U ↔ ∃ V : (C.obj n).Carrier → Prop, (C.obj n).top.IsOpen V ∧
      ∀ z : Cocycle C n, (U (Quotient.mk (cohomSetoid C n) z) ↔ V z.val) :=
  Iff.rfl

theorem closed_iff (C : TopCochainComplex) (n : Nat) :
    IsClosed (cocycleTop C n) (coboundarySub C n) ↔ ∃ V : (C.obj n).Carrier → Prop,
      (C.obj n).top.IsOpen V ∧ ∀ z : Cocycle C n, (¬ IsCoboundary C n z.val ↔ V z.val) :=
  Iff.rfl

abbrev img (C : TopCochainComplex) (n : Nat) (U : (C.obj n).Carrier → Prop) :
    Cohom C n → Prop :=
  fun q => ∃ s : Cocycle C n, U s.val ∧ Quotient.mk (cohomSetoid C n) s = q

theorem img_open (C : TopCochainComplex) (n : Nat) (U : (C.obj n).Carrier → Prop)
    (hU : (C.obj n).top.IsOpen U) : (cohomTop C n).IsOpen (img C n U) := by
  refine (cohom_open_iff C n _).mpr
    ⟨fun c => ∃ b, IsCoboundary C n b ∧ U ((C.obj n).add c b), ?_, fun z => ?_⟩
  · apply isOpen_of_local
    rintro c ⟨b, hb, hcb⟩
    exact ⟨fun c' => U ((C.obj n).add c' b), open_transl (C.obj n) U hU b, hcb,
      fun y hy => ⟨b, hb, hy⟩⟩
  · constructor
    · rintro ⟨s, hs, hsz⟩
      have hr : IsCoboundary C n ((C.obj n).sub s.val z.val) := Quotient.exact hsz
      refine ⟨(C.obj n).sub s.val z.val, hr, ?_⟩
      rw [g_i5]
      exact hs
    · rintro ⟨b, hb, hzb⟩
      refine ⟨⟨(C.obj n).add z.val b, ?_⟩, hzb, ?_⟩
      · rw [C.d_add, z.property, cob_cocycle C n b hb, (C.obj (n + 1)).zero_add]
      · apply Quotient.sound
        show IsCoboundary C n ((C.obj n).sub ((C.obj n).add z.val b) z.val)
        rw [g_i6]
        exact hb

theorem cohom_all_open (C : TopCochainComplex) (n : Nat) (hd : ∀ V, (C.obj n).top.IsOpen V)
    (U : Cohom C n → Prop) : (cohomTop C n).IsOpen U :=
  (cohom_open_iff C n U).mpr
    ⟨fun c => ∃ h : C.d n c = (C.obj (n + 1)).zero, U (Quotient.mk (cohomSetoid C n) ⟨c, h⟩),
      hd _, fun z => ⟨fun hz => ⟨z.property, hz⟩, fun hz => Exists.elim hz (fun _ h2 => h2)⟩⟩

theorem cl_zero_iff (C : TopCochainComplex) (n : Nat) (z : Cocycle C n) :
    Quotient.mk (cohomSetoid C n) z = Quotient.mk (cohomSetoid C n) (zc C n) ↔
      IsCoboundary C n z.val := by
  constructor
  · intro h
    have h' : IsCoboundary C n ((C.obj n).sub z.val (C.obj n).zero) := Quotient.exact h
    rw [g_sub_zero] at h'
    exact h'
  · intro h
    apply Quotient.sound
    show IsCoboundary C n ((C.obj n).sub z.val (C.obj n).zero)
    rw [g_sub_zero]
    exact h

-- Part 1

theorem part1a_mp (C : TopCochainComplex) (n : Nat) (hH : IsHausdorff (cohomTop C n)) :
    IsClosed (cocycleTop C n) (coboundarySub C n) := by
  have hO : (cohomTop C n).IsOpen (fun q => q ≠ Quotient.mk (cohomSetoid C n) (zc C n)) := by
    apply isOpen_of_local
    intro q hq
    obtain ⟨U, V, hU, _, hUq, hV0, hdisj⟩ := hH q _ hq
    refine ⟨U, hU, hUq, fun y hy hy0 => hdisj y ⟨hy, ?_⟩⟩
    rw [hy0]
    exact hV0
  obtain ⟨W, hW, hiff⟩ := (cohom_open_iff C n _).mp hO
  refine (closed_iff C n).mpr ⟨W, hW, fun z => ?_⟩
  exact (not_congr (cl_zero_iff C n z).symm).trans (hiff z)

theorem part1a_mpr (C : TopCochainComplex) (n : Nat)
    (hc : IsClosed (cocycleTop C n) (coboundarySub C n)) : IsHausdorff (cohomTop C n) := by
  obtain ⟨V, hV, hiff⟩ := (closed_iff C n).mp hc
  intro x y hxy
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  have hab : ¬ IsCoboundary C n ((C.obj n).sub a.val b.val) := fun h => hxy (Quotient.sound h)
  have hVab : V ((C.obj n).sub a.val b.val) := (hiff (csub C n a b)).mp hab
  obtain ⟨U1, U2, hU1, hU2, ha1, hb2, hsub⟩ := cont_sub (C.obj n) V hV (a.val, b.val) hVab
  refine ⟨img C n U1, img C n U2, img_open C n U1 hU1, img_open C n U2 hU2,
    ⟨a, ha1, rfl⟩, ⟨b, hb2, rfl⟩, ?_⟩
  rintro q ⟨⟨s1, hs1, rfl⟩, ⟨s2, hs2, h12⟩⟩
  have hcob : IsCoboundary C n ((C.obj n).sub s1.val s2.val) := Quotient.exact h12.symm
  exact (hiff (csub C n s1 s2)).mpr (hsub (s1.val, s2.val) hs1 hs2) hcob

theorem part1a (C : TopCochainComplex) (n : Nat) :
    IsHausdorff (cohomTop C n) ↔ IsClosed (cocycleTop C n) (coboundarySub C n) :=
  ⟨part1a_mp C n, part1a_mpr C n⟩

def mapCoc {C D : TopCochainComplex} (F : TopCochainMap C D) (n : Nat) (z : Cocycle C n) :
    Cocycle D n :=
  ⟨F.f n z.val, by rw [F.comm_d, z.property, F.map_zero]⟩

theorem cohomMap_mk {C D : TopCochainComplex} (F : TopCochainMap C D) (n : Nat)
    (z : Cocycle C n) :
    cohomMap F n (Quotient.mk (cohomSetoid C n) z) =
      Quotient.mk (cohomSetoid D n) (mapCoc F n z) := rfl

theorem part1b (C D : TopCochainComplex) (F : TopCochainMap C D) (n : Nat) :
    Continuous (cohomTop C n) (cohomTop D n) (cohomMap F n) := by
  intro U hU
  obtain ⟨V, hV, hiff⟩ := (cohom_open_iff D n U).mp hU
  exact (cohom_open_iff C n _).mpr
    ⟨fun x => V (F.f n x), F.map_cont n V hV, fun z => hiff (mapCoc F n z)⟩

theorem hom_left (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat)
    (x : Cohom C n) : cohomMap E.invFun n (cohomMap E.toFun n x) = x := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  rw [cohomMap_mk, cohomMap_mk]
  apply Quotient.sound
  show IsCoboundary C n ((C.obj n).sub (E.invFun.f n (E.toFun.f n a.val)) a.val)
  cases n with
  | zero =>
    show (C.obj 0).sub (E.invFun.f 0 (E.toFun.f 0 a.val)) a.val = (C.obj 0).zero
    rw [E.left_homotopy_zero, a.property, E.hLeft_zero]
  | succ k =>
    show ∃ y, C.d k y = (C.obj (k + 1)).sub (E.invFun.f (k + 1) (E.toFun.f (k + 1) a.val)) a.val
    refine ⟨E.hLeft k a.val, ?_⟩
    rw [E.left_homotopy_succ, a.property, E.hLeft_zero, g_add_zero]

theorem hom_right (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat)
    (y : Cohom D n) : cohomMap E.toFun n (cohomMap E.invFun n y) = y := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  rw [cohomMap_mk, cohomMap_mk]
  apply Quotient.sound
  show IsCoboundary D n ((D.obj n).sub (E.toFun.f n (E.invFun.f n b.val)) b.val)
  cases n with
  | zero =>
    show (D.obj 0).sub (E.toFun.f 0 (E.invFun.f 0 b.val)) b.val = (D.obj 0).zero
    rw [E.right_homotopy_zero, b.property, E.hRight_zero]
  | succ k =>
    show ∃ y, D.d k y = (D.obj (k + 1)).sub (E.toFun.f (k + 1) (E.invFun.f (k + 1) b.val)) b.val
    refine ⟨E.hRight k b.val, ?_⟩
    rw [E.right_homotopy_succ, b.property, E.hRight_zero, g_add_zero]

theorem hom_haus_iff (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat) :
    IsHausdorff (cohomTop C n) ↔ IsHausdorff (cohomTop D n) := by
  constructor
  · intro hC
    refine haus_of_inj (cohomTop D n) (cohomTop C n) (cohomMap E.invFun n)
      (part1b D C E.invFun n) ?_ hC
    intro y1 y2 h
    rw [← hom_right C D E n y1, ← hom_right C D E n y2, h]
  · intro hD
    refine haus_of_inj (cohomTop C n) (cohomTop D n) (cohomMap E.toFun n)
      (part1b C D E.toFun n) ?_ hD
    intro x1 x2 h
    rw [← hom_left C D E n x1, ← hom_left C D E n x2, h]

theorem part1c (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat) :
    (∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x) ∧
    (∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y) ∧
    (IsHausdorff (cohomTop C n) ↔ IsHausdorff (cohomTop D n)) :=
  ⟨hom_left C D E n, hom_right C D E n, hom_haus_iff C D E n⟩

-- Part 2

def crossCoc {A B T : TopCochainComplex} (P : TopKunnethPairing A B T) (p q : Nat)
    (a : Cocycle A p) (b : Cocycle B q) : Cocycle T (p + q) :=
  ⟨P.mu p q a.val b.val, by
    rw [P.leibniz, a.property, b.property, P.mu_zero_left, P.mu_zero_right]
    have hcast0 : ∀ {m1 m2 : Nat} (h : m1 = m2),
        objCast T h (T.obj m1).zero = (T.obj m2).zero := by
      intro m1 m2 h; cases h; rfl
    have hcast := hcast0 (Nat.succ_add p q)
    rw [hcast, (T.obj (p + q + 1)).zero_add]
    split
    · rfl
    · have h0 := (T.obj (p + q + 1)).add_left_neg (T.obj (p + q + 1)).zero
      rw [(T.obj (p + q + 1)).add_comm, (T.obj (p + q + 1)).zero_add] at h0
      exact h0⟩

theorem part2a (A B T : TopCochainComplex) (P : TopKunnethPairing A B T) (p q : Nat) :
    Continuous (ProdTop (cohomTop A p) (cohomTop B q)) (cohomTop T (p + q))
      (kunnethCross P p q) := by
  intro U hU r hr
  obtain ⟨V, hV, hiff⟩ := (cohom_open_iff T (p + q) U).mp hU
  obtain ⟨x, y⟩ := r
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  have hVab : V (P.mu p q a.val b.val) := (hiff (crossCoc P p q a b)).mp hr
  obtain ⟨U1, U2, hU1, hU2, ha, hb, hsub⟩ := P.mu_cont p q V hV (a.val, b.val) hVab
  refine ⟨img A p U1, img B q U2, img_open A p U1 hU1, img_open B q U2 hU2,
    ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
  intro r h1 h2
  obtain ⟨s1, hs1, e1⟩ := h1
  obtain ⟨s2, hs2, e2⟩ := h2
  obtain ⟨r1, r2⟩ := r
  have e1' : Quotient.mk (cohomSetoid A p) s1 = r1 := e1
  have e2' : Quotient.mk (cohomSetoid B q) s2 = r2 := e2
  subst e1' e2'
  exact (hiff (crossCoc P p q s1 s2)).mpr (hsub (s1.val, s2.val) hs1 hs2)

theorem part2b (X Y : Type) (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y)
    (hf : Continuous tX tY f) (hinj : ∀ x1 x2, f x1 = f x2 → x1 = x2)
    (hY : IsHausdorff tY) : IsHausdorff tX :=
  haus_of_inj tX tY f hf hinj hY

theorem part2c (C M : TopCochainComplex) (E : ContChainHomotopyEquiv C M) (n : Nat)
    (hz : ∀ k, ∀ x : (M.obj k).Carrier, M.d k x = (M.obj (k + 1)).zero)
    (hM : IsHausdorff (M.obj n).top) :
    IsHausdorff (cohomTop C n) ∧ IsClosed (cocycleTop C n) (coboundarySub C n) := by
  have hHM : IsHausdorff (cohomTop M n) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    have hab : a.val ≠ b.val := by
      intro h
      apply hxy
      apply Quotient.sound
      show IsCoboundary M n ((M.obj n).sub a.val b.val)
      rw [h, g_sub_self]
      exact cob_zero M n
    obtain ⟨U, V, hU, hV, hUa, hVb, hdisj⟩ := hM a.val b.val hab
    refine ⟨img M n U, img M n V, img_open M n U hU, img_open M n V hV,
      ⟨a, hUa, rfl⟩, ⟨b, hVb, rfl⟩, ?_⟩
    rintro q ⟨⟨s1, hs1, rfl⟩, ⟨s2, hs2, h12⟩⟩
    have hc : IsCoboundary M n ((M.obj n).sub s1.val s2.val) := Quotient.exact h12.symm
    have h0 := cob_zero_of_zero_d M hz n _ hc
    have he : s1.val = s2.val := g_eq_of_sub _ _ _ h0
    refine hdisj s1.val ⟨hs1, ?_⟩
    rw [he]
    exact hs2
  have hHC : IsHausdorff (cohomTop C n) := (hom_haus_iff C M E n).mpr hHM
  exact ⟨hHC, part1a_mp C n hHC⟩

-- Integer arithmetic helpers

theorem lt_pow2 : ∀ k : Nat, k < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have h := lt_pow2 k
    have e : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

theorem key3 : ∀ k : Nat, ∃ w : Int, 3 * w = ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) - 1
  | 0 => ⟨0, by norm_num⟩
  | k + 1 => by
    obtain ⟨w, hw⟩ := key3 k
    refine ⟨4 * w + 1, ?_⟩
    push_cast at hw ⊢
    linear_combination 4 * hw

theorem int_no3 (y : Int) (h : Int.mul 3 y = Int.add 0 (Int.neg 1)) : False := by
  have h' : 3 * y = 0 + -1 := h
  omega

theorem int_key (w N : Int) (hw : 3 * w = N * N - 1) :
    Int.mul 3 w = Int.add (N * N) (Int.neg 1) :=
  hw.trans Int.sub_eq_add_neg

theorem int_rel (m x : Int) : Int.mul m 0 = Int.add (Int.mul x 1) (Int.neg x) := by
  show m * 0 = x * 1 + -x
  rw [Int.mul_zero, Int.mul_one, Int.add_right_neg]

theorem int_tr (m a b y : Int) (h : Int.mul m y = Int.add (Int.mul a 1) (Int.neg (Int.mul b 1))) :
    Int.mul m y = Int.add a (Int.neg b) := by
  have h' : m * y = a * 1 + -(b * 1) := h
  rw [Int.mul_one, Int.mul_one] at h'
  exact h'

theorem two_rel (x y c : Int) (hc : y - x = ((2 ^ 1 : Nat) : Int) * c) :
    Int.mul 2 c = Int.add y (Int.neg x) := by
  have h2 : y - x = 2 * c := hc
  show 2 * c = y + -x
  omega

theorem odd_aux (x y c y' : Int) (hc : y - x = ((2 ^ 1 : Nat) : Int) * c)
    (hy' : Int.mul 2 y' = y) : Int.mul 2 (y' - c) = x := by
  have h2 : y - x = 2 * c := hc
  have h3 : 2 * y' = y := hy'
  show 2 * (y' - c) = x
  omega

-- 2-adic topology

theorem two_open (k : Nat) (x : Int) :
    twoAdicTop.IsOpen (fun z => ((2 ^ k : Nat) : Int) ∣ (z - x)) := by
  intro z hz
  refine ⟨k, fun w hw => ?_⟩
  have h := Int.dvd_add hw hz
  have e : w - z + (z - x) = w - x := by omega
  rw [e] at h
  exact h

theorem two_haus : IsHausdorff twoAdicTop := by
  intro x y hxy
  refine ⟨fun z => ((2 ^ (x - y).natAbs : Nat) : Int) ∣ (z - x),
    fun z => ((2 ^ (x - y).natAbs : Nat) : Int) ∣ (z - y),
    two_open _ x, two_open _ y,
    ⟨0, (Int.sub_self x).trans (Int.mul_zero _).symm⟩,
    ⟨0, (Int.sub_self y).trans (Int.mul_zero _).symm⟩, ?_⟩
  rintro z ⟨h1, h2⟩
  have h3 := Int.dvd_sub h2 h1
  have e : z - y - (z - x) = x - y := by omega
  rw [e] at h3
  have h4 := Int.natCast_dvd.mp h3
  have hpos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (by omega)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (lt_pow2 _) (Nat.le_of_dvd hpos h4))

theorem odd_open : twoAdicTop.IsOpen (fun c : Int => ¬ ∃ y : Int, Int.mul 2 y = c) := by
  intro x hx
  refine ⟨1, fun y hy hy2 => hx ?_⟩
  obtain ⟨c, hc⟩ := hy
  obtain ⟨y', hy'⟩ := hy2
  exact ⟨y' - c, odd_aux x y c y' hc hy'⟩

-- Part 3

def unitCoc : Cocycle unitDiscComplex 0 := ⟨(1 : Int), rfl⟩

def c3 (x : Int) : Cocycle twoAdicComplex3 1 := ⟨x, rfl⟩

def d3 (x : Int) : Cocycle discComplex3 1 := ⟨x, rfl⟩

theorem p3_obj_haus : ∀ n : Nat, IsHausdorff (twoAdicComplex3.obj n).top
  | 0 => disc_haus Int
  | 1 => two_haus
  | _ + 2 => disc_haus Unit

theorem p3_disc_haus : IsHausdorff (cohomTop discComplex3 1) :=
  haus_of_all_open _ (cohom_all_open discComplex3 1 (fun _ => trivial))

theorem p3_unit_haus : IsHausdorff (cohomTop unitDiscComplex 0) :=
  haus_of_all_open _ (cohom_all_open unitDiscComplex 0 (fun _ => trivial))

theorem p3_cont : Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
    (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) :=
  fun _ _ => cohom_all_open discComplex3 1 (fun _ => trivial) _

theorem p3_inj : ∀ a1 a2 : Cohom discComplex3 1,
    kunnethCross (mulKunnethPairing 3) 1 0 (a1, unitClass) =
      kunnethCross (mulKunnethPairing 3) 1 0 (a2, unitClass) → a1 = a2 := by
  intro a1 a2 h
  obtain ⟨s1, rfl⟩ := Quotient.exists_rep a1
  obtain ⟨s2, rfl⟩ := Quotient.exists_rep a2
  have h' : Quotient.mk (cohomSetoid twoAdicComplex3 1)
        (crossCoc (mulKunnethPairing 3) 1 0 s1 unitCoc) =
      Quotient.mk (cohomSetoid twoAdicComplex3 1)
        (crossCoc (mulKunnethPairing 3) 1 0 s2 unitCoc) := h
  obtain ⟨y, hy⟩ := Quotient.exact h'
  apply Quotient.sound
  exact ⟨y, int_tr 3 s1.val s2.val y hy⟩

theorem p3_surj : ∀ y : Cohom twoAdicComplex3 1,
    ∃ a : Cohom discComplex3 1, kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass) = y := by
  intro y
  obtain ⟨t, rfl⟩ := Quotient.exists_rep y
  refine ⟨Quotient.mk (cohomSetoid discComplex3 1) (d3 t.val), ?_⟩
  show Quotient.mk (cohomSetoid twoAdicComplex3 1)
      (crossCoc (mulKunnethPairing 3) 1 0 (d3 t.val) unitCoc) =
    Quotient.mk (cohomSetoid twoAdicComplex3 1) t
  apply Quotient.sound
  exact ⟨(0 : Int), int_rel 3 t.val⟩

theorem not_haus3 : ¬ IsHausdorff (cohomTop twoAdicComplex3 1) := by
  intro hH
  have hne : Quotient.mk (cohomSetoid twoAdicComplex3 1) (c3 0) ≠
      Quotient.mk (cohomSetoid twoAdicComplex3 1) (c3 1) := by
    intro h
    obtain ⟨y, hy⟩ := Quotient.exact h
    exact int_no3 y hy
  obtain ⟨U, V, hU, _, hU0, hV1, hdisj⟩ := hH _ _ hne
  obtain ⟨W, hW, hiff⟩ := (cohom_open_iff twoAdicComplex3 1 U).mp hU
  have hW0 : W (c3 0).val := (hiff (c3 0)).mp hU0
  obtain ⟨k, hk⟩ := hW (0 : Int) hW0
  obtain ⟨w, hw⟩ := key3 k
  have hWN : W (((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)) :=
    hk _ ⟨((2 ^ k : Nat) : Int), Int.sub_zero _⟩
  have hUN : U (Quotient.mk (cohomSetoid twoAdicComplex3 1)
      (c3 (((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)))) := (hiff _).mpr hWN
  have heq : Quotient.mk (cohomSetoid twoAdicComplex3 1)
      (c3 (((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int))) =
      Quotient.mk (cohomSetoid twoAdicComplex3 1) (c3 1) := by
    apply Quotient.sound
    exact ⟨w, int_key w _ hw⟩
  rw [heq] at hUN
  exact hdisj _ ⟨hUN, hV1⟩

theorem not_closed3 :
    ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1) :=
  fun hc => not_haus3 (part1a_mpr twoAdicComplex3 1 hc)

theorem part3 :
    (∀ n : Nat, IsHausdorff (twoAdicComplex3.obj n).top) ∧
     IsHausdorff (cohomTop discComplex3 1) ∧
     IsHausdorff (cohomTop unitDiscComplex 0) ∧
     Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
       (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) ∧
     (∀ a1 a2 : Cohom discComplex3 1,
       kunnethCross (mulKunnethPairing 3) 1 0 (a1, unitClass) =
         kunnethCross (mulKunnethPairing 3) 1 0 (a2, unitClass) → a1 = a2) ∧
     (∀ y : Cohom twoAdicComplex3 1,
       ∃ a : Cohom discComplex3 1, kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass) = y) ∧
     ¬ IsHausdorff (cohomTop twoAdicComplex3 1) ∧
     ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1) :=
  ⟨p3_obj_haus, p3_disc_haus, p3_unit_haus, p3_cont, p3_inj, p3_surj, not_haus3, not_closed3⟩

-- Part 4

def d2 (x : Int) : Cocycle discComplex2 1 := ⟨x, rfl⟩

theorem rel2 (a b : Cocycle twoAdicComplex2 1)
    (h : IsCoboundary twoAdicComplex2 1 ((twoAdicComplex2.obj 1).sub a.val b.val)) :
    IsCoboundary discComplex2 1 ((discComplex2.obj 1).sub (d2 a.val).val (d2 b.val).val) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hy⟩

def inv2 : Cohom twoAdicComplex2 1 → Cohom discComplex2 1 :=
  Quotient.lift (fun z => Quotient.mk (cohomSetoid discComplex2 1) (d2 z.val))
    (fun a b h => Quotient.sound (rel2 a b h))

theorem closed2 : IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) :=
  (closed_iff twoAdicComplex2 1).mpr
    ⟨fun c => ¬ ∃ y : Int, Int.mul 2 y = c, odd_open, fun _ => Iff.rfl⟩

theorem inv2_cont : Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv2 := by
  intro U _
  refine (cohom_open_iff twoAdicComplex2 1 _).mpr
    ⟨fun c => U (Quotient.mk (cohomSetoid discComplex2 1) (d2 c)), ?_, fun _ => Iff.rfl⟩
  intro x hx
  refine ⟨1, fun y hy => ?_⟩
  have e : Quotient.mk (cohomSetoid discComplex2 1) (d2 y) =
      Quotient.mk (cohomSetoid discComplex2 1) (d2 x) := by
    apply Quotient.sound
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, two_rel x y c hc⟩
  show U (Quotient.mk (cohomSetoid discComplex2 1) (d2 y))
  rw [e]
  exact hx

theorem inv2_left : ∀ a : Cohom discComplex2 1,
    inv2 (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a := by
  intro a
  obtain ⟨s, rfl⟩ := Quotient.exists_rep a
  show Quotient.mk (cohomSetoid discComplex2 1) (d2 (Int.mul s.val 1)) =
    Quotient.mk (cohomSetoid discComplex2 1) s
  apply Quotient.sound
  exact ⟨(0 : Int), int_rel 2 s.val⟩

theorem inv2_right : ∀ y : Cohom twoAdicComplex2 1,
    kunnethCross (mulKunnethPairing 2) 1 0 (inv2 y, unitClass) = y := by
  intro y
  obtain ⟨t, rfl⟩ := Quotient.exists_rep y
  show Quotient.mk (cohomSetoid twoAdicComplex2 1)
      (crossCoc (mulKunnethPairing 2) 1 0 (d2 t.val) unitCoc) =
    Quotient.mk (cohomSetoid twoAdicComplex2 1) t
  apply Quotient.sound
  exact ⟨(0 : Int), int_rel 2 t.val⟩

theorem part4 :
    IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) ∧
     IsHausdorff (cohomTop twoAdicComplex2 1) ∧
     ∃ inv : Cohom twoAdicComplex2 1 → Cohom discComplex2 1,
       Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv ∧
       (∀ a : Cohom discComplex2 1,
         inv (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a) ∧
       (∀ y : Cohom twoAdicComplex2 1,
         kunnethCross (mulKunnethPairing 2) 1 0 (inv y, unitClass) = y) :=
  ⟨closed2, part1a_mpr twoAdicComplex2 1 closed2, inv2, inv2_cont, inv2_left, inv2_right⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_443742.main :=
  ⟨Sol.part1a, Sol.part1b, Sol.part1c, Sol.part2a, Sol.part2b, Sol.part2c, Sol.part3,
    Sol.part4⟩
