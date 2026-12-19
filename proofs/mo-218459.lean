import OMAStatements.S_mo_218459

namespace Sol

open OMA.S_mo_218459

theorem g_add_zero {G : Type} (A : AbGroup G) (x : G) : A.add x A.zero = x := by
  rw [A.add_comm x A.zero]
  exact A.zero_add x

theorem g_add_neg {G : Type} (A : AbGroup G) (x : G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm x (A.neg x)]
  exact A.add_left_neg x

theorem g_cancel {G : Type} (A : AbGroup G) {a b c : G} (h : A.add a b = A.add a c) : b = c :=
  calc b = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg, A.zero_add]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc _ _ _
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc _ _ _).symm
    _ = c := by rw [A.add_left_neg, A.zero_add]

theorem g_cancel_right {G : Type} (A : AbGroup G) {a b c : G} (h : A.add b a = A.add c a) :
    b = c := by
  rw [A.add_comm b a, A.add_comm c a] at h
  exact g_cancel A h

theorem g_neg_unique {G : Type} (A : AbGroup G) {x y : G} (h : A.add y x = A.zero) :
    y = A.neg x := by
  apply g_cancel_right A (a := x)
  rw [h, A.add_left_neg]

theorem g_sub_self {G : Type} (A : AbGroup G) (x : G) : A.sub x x = A.zero :=
  g_add_neg A x

theorem g_sub_add_cancel {G : Type} (A : AbGroup G) (x y : G) : A.add (A.sub x y) y = x := by
  show A.add (A.add x (A.neg y)) y = x
  rw [A.add_assoc, A.add_left_neg, g_add_zero]

theorem g_add_sub_cancel {G : Type} (A : AbGroup G) (x y : G) : A.add y (A.sub x y) = x := by
  rw [A.add_comm y (A.sub x y)]
  exact g_sub_add_cancel A x y

theorem g_sub_sub_self {G : Type} (A : AbGroup G) (x y : G) : A.sub x (A.sub x y) = y := by
  apply g_cancel_right A (a := A.sub x y)
  rw [g_sub_add_cancel A x (A.sub x y), g_add_sub_cancel A x y]

theorem g_eq_of_sub_eq_zero {G : Type} (A : AbGroup G) {x y : G} (h : A.sub x y = A.zero) :
    x = y := by
  rw [← g_sub_add_cancel A x y, h, A.zero_add]

theorem g_neg_zero {G : Type} (A : AbGroup G) : A.neg A.zero = A.zero := by
  rw [← g_add_zero A (A.neg A.zero), A.add_left_neg]

theorem hom_zero {G H : Type} {A : AbGroup G} {B : AbGroup H} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  apply g_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, g_add_zero]

theorem hom_neg {G H : Type} {A : AbGroup G} {B : AbGroup H} (f : AbHom A B) (x : G) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply g_neg_unique B
  rw [← f.map_add, A.add_left_neg, hom_zero f]

theorem hom_sub {G H : Type} {A : AbGroup G} {B : AbGroup H} (f : AbHom A B) (x y : G) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  show f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y))
  rw [f.map_add, hom_neg f]

section Diag

variable {A't At A''t B't Bt B''t Ct : Type}
  {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
  {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}

theorem lift_aux (Δ : InductionDiagram A' A A'' B' B B'' C)
    (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) (y : Bt) :
    ∃ a : At, ∃ y' : B't, Δ.bot.incl.toFun y' = B.sub y (Δ.dCurr.toFun a) := by
  obtain ⟨w, hw⟩ := hs (Δ.bot.proj.toFun y)
  obtain ⟨a, ha⟩ := Δ.top.proj_surj w
  have h1 : Δ.bot.proj.toFun (B.sub y (Δ.dCurr.toFun a)) = B''.zero := by
    rw [hom_sub Δ.bot.proj, Δ.comm_right, ha, hw]
    exact g_sub_self B'' _
  obtain ⟨y', hy'⟩ := (Δ.bot.exact_mid (B.sub y (Δ.dCurr.toFun a))).1 h1
  exact ⟨a, y', hy'⟩

theorem part1a (Δ : InductionDiagram A' A A'' B' B B'' C)
    (hex : ExactAt Δ.dPrev Δ.normPrev) (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) :
    ExactAt Δ.dCurr Δ.norm := by
  intro y
  constructor
  · intro hy
    obtain ⟨a, y', hy'⟩ := lift_aux Δ hs y
    have h2 : Δ.normPrev.toFun y' = C.zero := by
      show Δ.norm.toFun (Δ.bot.incl.toFun y') = C.zero
      rw [hy', hom_sub Δ.norm, hy, Δ.weil_recip]
      exact g_sub_self C _
    obtain ⟨x', hx'⟩ := (hex y').1 h2
    refine ⟨A.add a (Δ.top.incl.toFun x'), ?_⟩
    rw [Δ.dCurr.map_add, Δ.comm_left, hx', hy']
    exact g_add_sub_cancel B y _
  · rintro ⟨x, rfl⟩
    exact Δ.weil_recip x

theorem part1b (Δ : InductionDiagram A' A A'' B' B B'' C)
    (hp : ∀ x y : A't, Δ.dPrev.toFun x = Δ.dPrev.toFun y → x = y)
    (hg : ∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) :
    ∀ x y : At, Δ.dCurr.toFun x = Δ.dCurr.toFun y → x = y := by
  intro x y hxy
  have h1 : Δ.top.proj.toFun x = Δ.top.proj.toFun y := by
    apply hg
    rw [← Δ.comm_right x, ← Δ.comm_right y, hxy]
  have h2 : Δ.top.proj.toFun (A.sub x y) = A''.zero := by
    rw [hom_sub Δ.top.proj, h1]
    exact g_sub_self A'' _
  obtain ⟨a', ha'⟩ := (Δ.top.exact_mid (A.sub x y)).1 h2
  have h3 : Δ.bot.incl.toFun (Δ.dPrev.toFun a') =
      Δ.bot.incl.toFun (Δ.dPrev.toFun A'.zero) := by
    rw [hom_zero Δ.dPrev, hom_zero Δ.bot.incl, ← Δ.comm_left a', ha', hom_sub Δ.dCurr, hxy]
    exact g_sub_self B _
  have h4 : a' = A'.zero := hp _ _ (Δ.bot.incl_inj _ _ h3)
  have h5 : A.sub x y = A.zero := by
    rw [← ha', h4, hom_zero Δ.top.incl]
  exact g_eq_of_sub_eq_zero A h5

theorem part1c (Δ : InductionDiagram A' A A'' B' B B'' C)
    (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) :
    ∀ y : Bt, ∃ y' : B't, ∃ x : At, B.sub y (Δ.bot.incl.toFun y') = Δ.dCurr.toFun x := by
  intro y
  obtain ⟨a, y', hy'⟩ := lift_aux Δ hs y
  refine ⟨y', a, ?_⟩
  rw [hy']
  exact g_sub_sub_self B y _

theorem part1d (Δ : InductionDiagram A' A A'' B' B B'' C)
    (hg : ∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) :
    ∀ y' : B't, (∃ x : At, Δ.dCurr.toFun x = Δ.bot.incl.toFun y') ↔
                (∃ x' : A't, Δ.dPrev.toFun x' = y') := by
  intro y'
  constructor
  · rintro ⟨x, hx⟩
    have h1 : Δ.top.proj.toFun x = A''.zero := by
      apply hg
      rw [← Δ.comm_right x, hx, hom_zero Δ.dGrad]
      exact (Δ.bot.exact_mid _).2 ⟨y', rfl⟩
    obtain ⟨x', hx'⟩ := (Δ.top.exact_mid x).1 h1
    refine ⟨x', Δ.bot.incl_inj _ _ ?_⟩
    rw [← Δ.comm_left x', hx', hx]
  · rintro ⟨x', rfl⟩
    exact ⟨Δ.top.incl.toFun x', Δ.comm_left x'⟩

end Diag

section Filt

variable {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}

theorem part2a (Φ : MerkurjevFiltration M D F) (n : Nat) :
    ∀ x : Mt, (Φ.Mfilt n).mem x → (Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨fun _ => hx, fun h => Φ.boundary_zero_M0 x h⟩
  | succ k ih =>
    intro x hx
    constructor
    · intro h0
      have hd : (Φ.Dfilt k).mem (Φ.boundary.toFun x) := by
        rw [h0]
        exact (Φ.Dfilt k).zero_mem
      exact (ih x (Φ.prop46_4_inj k x hx hd)).1 h0
    · intro h
      exact Φ.boundary_zero_M0 x h

theorem part2b (Φ : MerkurjevFiltration M D F) (n : Nat) :
    ∀ y : Dt, (Φ.Dfilt n).mem y →
      (Φ.norm.toFun y = F.zero ↔ ∃ x : Mt, (Φ.Mfilt n).mem x ∧ Φ.boundary.toFun x = y) := by
  induction n with
  | zero =>
    intro y hy
    constructor
    · intro h
      have hy0 : y = D.zero := Φ.D0_exact y hy h
      refine ⟨M.zero, (Φ.Mfilt 0).zero_mem, ?_⟩
      rw [hy0]
      exact hom_zero Φ.boundary
    · rintro ⟨x, _, rfl⟩
      exact Φ.weil_recip x
  | succ k ih =>
    intro y hy
    constructor
    · intro h
      obtain ⟨x, hx, hxk⟩ := Φ.prop46_4_surj k y hy
      have hn : Φ.norm.toFun (D.sub y (Φ.boundary.toFun x)) = F.zero := by
        rw [hom_sub Φ.norm, h, Φ.weil_recip]
        exact g_sub_self F _
      obtain ⟨x', hx'k, hx'⟩ := (ih _ hxk).1 hn
      refine ⟨M.add x x', (Φ.Mfilt (k + 1)).add_mem hx (Φ.M_mono k x' hx'k), ?_⟩
      rw [Φ.boundary.map_add, hx']
      exact g_add_sub_cancel D y _
    · rintro ⟨x, _, rfl⟩
      exact Φ.weil_recip x

theorem part3 (Φ : MerkurjevFiltration M D F)
    (hM : ∀ x : Mt, ∃ n : Nat, (Φ.Mfilt n).mem x)
    (hD : ∀ y : Dt, ∃ n : Nat, (Φ.Dfilt n).mem y) :
    (∀ x : Mt, Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) ∧
      ExactAt Φ.boundary Φ.norm := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := hM x
    exact part2a Φ n x hn
  · intro y
    obtain ⟨n, hn⟩ := hD y
    constructor
    · intro h
      obtain ⟨x, _, hx⟩ := (part2b Φ n y hn).1 h
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact Φ.weil_recip x

end Filt

theorem pair_ext {p q : Int} {f g : Nat → Int} (h1 : p = q) (h2 : ∀ n : Nat, f n = g n) :
    ((p, f) : Int × (Nat → Int)) = (q, g) := by
  have h3 : f = g := funext h2
  subst h1
  subst h3
  rfl

def ZG : AbGroup Int where
  zero := 0
  add a b := a + b
  neg a := -a
  add_assoc a b c := Int.add_assoc a b c
  zero_add a := Int.zero_add a
  add_left_neg a := Int.add_left_neg a
  add_comm a b := Int.add_comm a b

def PG : AbGroup (Int × (Nat → Int)) where
  zero := (0, fun _ => 0)
  add a b := (a.1 + b.1, fun n => a.2 n + b.2 n)
  neg a := (-a.1, fun n => -a.2 n)
  add_assoc a b c := by
    show ((a.1 + b.1 + c.1, fun n => a.2 n + b.2 n + c.2 n) : Int × (Nat → Int)) =
      (a.1 + (b.1 + c.1), fun n => a.2 n + (b.2 n + c.2 n))
    exact pair_ext (Int.add_assoc _ _ _) (fun n => Int.add_assoc _ _ _)
  zero_add a := by
    show ((0 + a.1, fun n => 0 + a.2 n) : Int × (Nat → Int)) = (a.1, a.2)
    exact pair_ext (Int.zero_add _) (fun n => Int.zero_add _)
  add_left_neg a := by
    show ((-a.1 + a.1, fun n => -a.2 n + a.2 n) : Int × (Nat → Int)) = (0, fun _ => 0)
    exact pair_ext (Int.add_left_neg _) (fun n => Int.add_left_neg _)
  add_comm a b := by
    show ((a.1 + b.1, fun n => a.2 n + b.2 n) : Int × (Nat → Int)) =
      (b.1 + a.1, fun n => b.2 n + a.2 n)
    exact pair_ext (Int.add_comm _ _) (fun n => Int.add_comm _ _)

def topSub : AbSubgroup PG where
  mem _ := True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  neg_mem := fun _ => trivial

def zeroSub : AbSubgroup PG where
  mem y := y = PG.zero
  zero_mem := rfl
  add_mem := by
    intro x y hx hy
    have hx' : x = PG.zero := hx
    have hy' : y = PG.zero := hy
    show PG.add x y = PG.zero
    rw [hx', hy']
    exact PG.zero_add PG.zero
  neg_mem := by
    intro x hx
    have hx' : x = PG.zero := hx
    show PG.neg x = PG.zero
    rw [hx']
    exact g_neg_zero PG

def zeroHom : AbHom PG PG where
  toFun _ := PG.zero
  map_add _ _ := (PG.zero_add PG.zero).symm

def fstHom : AbHom PG ZG where
  toFun p := p.1
  map_add _ _ := rfl

def Phi : MerkurjevFiltration PG PG ZG where
  Mfilt _ := topSub
  Dfilt _ := zeroSub
  M_mono _ _ _ := trivial
  D_mono _ _ h := h
  boundary := zeroHom
  norm := fstHom
  boundary_preserves _ _ _ := rfl
  boundary_zero_M0 _ _ := rfl
  weil_recip _ := rfl
  D0_exact _ h _ := h
  prop46_4_inj _ _ _ _ := trivial
  prop46_4_surj _ y hy := by
    have hy' : y = PG.zero := hy
    refine ⟨PG.zero, trivial, ?_⟩
    show PG.sub y PG.zero = PG.zero
    rw [hy']
    exact g_sub_self PG PG.zero

theorem part4 :
    ∃ (M : AbGroup (Int × (Nat → Int))) (D : AbGroup (Int × (Nat → Int))) (F : AbGroup Int)
       (Φ : MerkurjevFiltration M D F),
      (∃ y : Int × (Nat → Int), Φ.norm.toFun y ≠ F.zero) ∧
      (∃ x : Int × (Nat → Int), (Φ.Mfilt 0).mem x ∧ x ≠ M.zero) := by
  refine ⟨PG, PG, ZG, Phi, ⟨(1, fun _ => 0), ?_⟩, ⟨(1, fun _ => 0), trivial, ?_⟩⟩
  · show (1 : Int) ≠ 0
    omega
  · intro h
    have h1 : (1 : Int) = 0 := congrArg Prod.fst h
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ
    exact ⟨Sol.part1a Δ, Sol.part1b Δ, Sol.part1c Δ, Sol.part1d Δ⟩
  · intro _ _ _ _ _ _ Φ n
    exact ⟨Sol.part2a Φ n, Sol.part2b Φ n⟩
  · intro _ _ _ _ _ _ Φ hM hD
    exact Sol.part3 Φ hM hD
  · exact Sol.part4
