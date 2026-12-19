import OMAStatements.S_mo_67051
import Mathlib

namespace Sol

open OMA.S_mo_67051

/-! Elementary algebra in `AbData` -/

theorem ab_add_zero (A : AbData) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm]
  exact A.zero_add x

theorem ab_neg_add (A : AbData) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm]
  exact A.add_neg x

theorem ab_cancel (A : AbData) (a b c : A.Carrier) (h : A.add a b = A.add a c) : b = c := by
  have hb : b = A.add (A.neg a) (A.add a b) := by
    rw [← A.add_assoc, ab_neg_add, A.zero_add]
  have hc : c = A.add (A.neg a) (A.add a c) := by
    rw [← A.add_assoc, ab_neg_add, A.zero_add]
  rw [hb, hc, h]

theorem ab_neg_zero (A : AbData) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

theorem hom_zero {A B : AbData} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_cancel B (f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

theorem hom_neg {A B : AbData} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_cancel B (f.toFun x)
  rw [← f.map_add, A.add_neg, hom_zero, B.add_neg]

/-- The additive commutative group carried by an `AbData`. -/
def acg (A : AbData) : AddCommGroup A.Carrier :=
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  { add := A.add
    zero := A.zero
    neg := A.neg
    add_assoc := A.add_assoc
    zero_add := A.zero_add
    add_zero := ab_add_zero A
    add_comm := A.add_comm
    neg_add_cancel := ab_neg_add A
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem alg_a {P Q R : AbData} (f : AbHom P R) (g : AbHom Q R) (a b : P.Carrier)
    (c d : Q.Carrier) (h1 : f.toFun a = R.zero)
    (h2 : R.add (g.toFun c) (f.toFun b) = R.zero) (h3 : g.toFun d = R.zero) :
    R.add (f.toFun (P.add a b)) (g.toFun (Q.add c d)) = R.zero := by
  rw [f.map_add, g.map_add, h1, h3, R.zero_add, ab_add_zero, R.add_comm]
  exact h2

theorem alg_b {P Q R : AbData} (f : AbHom P R) (g : AbHom Q R) (a b : P.Carrier)
    (c : Q.Carrier) (h1 : f.toFun a = R.zero)
    (h2 : R.add (g.toFun c) (f.toFun b) = R.zero) :
    R.add (f.toFun (P.add a b)) (g.toFun c) = R.zero := by
  rw [f.map_add, h1, R.zero_add, R.add_comm]
  exact h2

theorem alg_c (A : AbData) (u v w : A.Carrier) (h : A.add u v = w) :
    u = A.add w (A.neg v) := by
  rw [← h, A.add_assoc, A.add_neg, ab_add_zero]

theorem alg_d (A : AbData) (u w v : A.Carrier) (h : u = A.add w (A.neg v)) :
    A.add u v = w := by
  rw [h, A.add_assoc, ab_neg_add, ab_add_zero]

theorem alg_e {P Q R S : AbData} (f : AbHom P R) (g : AbHom Q R) (k : AbHom S Q)
    (l : AbHom S P) (a : P.Carrier) (q : Q.Carrier) (w : S.Carrier)
    (h0 : R.add (f.toFun a) (g.toFun q) = R.zero) (hw : k.toFun w = q)
    (hac : R.add (g.toFun (k.toFun w)) (f.toFun (l.toFun w)) = R.zero) :
    f.toFun (P.add a (P.neg (l.toFun w))) = R.zero := by
  rw [hw] at hac
  have e : f.toFun a = f.toFun (l.toFun w) := by
    apply ab_cancel R (g.toFun q)
    rw [R.add_comm (g.toFun q) (f.toFun a), h0, hac]
  rw [f.map_add, hom_neg, e]
  exact R.add_neg _

theorem alg_f (A : AbData) (x d : A.Carrier) :
    A.add x (A.neg (A.add x (A.neg d))) = d := by
  letI := acg A
  change x + -(x + -d) = d
  abel

theorem alg_g (A : AbData) (u x : A.Carrier) (h : u = x) : u = A.add x (A.neg A.zero) := by
  rw [ab_neg_zero, ab_add_zero]
  exact h

theorem alg_g' (A : AbData) (u x : A.Carrier) (h : u = A.add x (A.neg A.zero)) : u = x := by
  rw [ab_neg_zero, ab_add_zero] at h
  exact h

theorem alg_h {P Q R : AbData} (f : AbHom P R) (g : AbHom Q R) (w : Q.Carrier)
    (x : R.Carrier) :
    R.add (f.toFun P.zero) (g.toFun w) = R.add x (R.neg (R.add x (R.neg (g.toFun w)))) := by
  rw [hom_zero, R.zero_add, alg_f]

theorem alg_i {P Q R : AbData} (f : AbHom P R) (g : AbHom Q R) (a : P.Carrier)
    (c : Q.Carrier) (h : R.add (f.toFun a) (g.toFun c) = R.zero) :
    f.toFun (P.neg a) = g.toFun c := by
  rw [hom_neg]
  apply ab_cancel R (f.toFun a)
  rw [R.add_neg, h]

theorem alg_j {P Q R : AbData} (f : AbHom P R) (g : AbHom Q R) (y : P.Carrier)
    (c : Q.Carrier) (h : f.toFun y = g.toFun c) :
    R.add (f.toFun (P.neg y)) (g.toFun c) = R.zero := by
  rw [hom_neg, h, ab_neg_add]

theorem alg_k (B : AbData) (b₁ b₂ : B.Carrier) :
    B.add (B.add b₁ b₁) (B.neg (B.add b₂ b₂)) =
      B.add (B.add b₁ (B.neg b₂)) (B.add b₁ (B.neg b₂)) := by
  letI := acg B
  change b₁ + b₁ + -(b₂ + b₂) = (b₁ + -b₂) + (b₁ + -b₂)
  abel

/-! The total differential -/

theorem totD_lt {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 1))
    (α : Fin (N + 1)) (h : α.val < N) :
    totD D n x α = (D.obj α n).add ((D.dv α n).toFun (x α))
      ((D.dh ⟨α.val, h⟩ n).toFun (x ⟨α.val + 1, Nat.succ_lt_succ h⟩)) := by
  simp only [totD, dif_pos h]

theorem totD_ge {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 1))
    (α : Fin (N + 1)) (h : ¬ α.val < N) :
    totD D n x α = (D.dv α n).toFun (x α) := by
  simp only [totD, dif_neg h]

theorem totD_totD {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 2)) :
    totD D n (totD D (n + 1) x) = totZero D n := by
  funext α
  by_cases h : α.val < N
  · rw [totD_lt D n (totD D (n + 1) x) α h, totD_lt D (n + 1) x α h]
    by_cases h' : α.val + 1 < N
    · rw [totD_lt D (n + 1) x ⟨α.val + 1, Nat.succ_lt_succ h⟩ h']
      exact alg_a (D.dv α n) (D.dh ⟨α.val, h⟩ n) _ _ _ _ (D.dv_comp α n (x α))
        (D.anticomm ⟨α.val, h⟩ n (x ⟨α.val + 1, Nat.succ_lt_succ h⟩))
        (D.dh_comp α.val (by omega) n (x ⟨α.val + 2, by omega⟩))
    · rw [totD_ge D (n + 1) x ⟨α.val + 1, Nat.succ_lt_succ h⟩ h']
      exact alg_b (D.dv α n) (D.dh ⟨α.val, h⟩ n) _ _ _ (D.dv_comp α n (x α))
        (D.anticomm ⟨α.val, h⟩ n (x ⟨α.val + 1, Nat.succ_lt_succ h⟩))
  · rw [totD_ge D n (totD D (n + 1) x) α h, totD_ge D (n + 1) x α h]
    exact D.dv_comp α n (x α)

theorem totD_split {N : Nat} (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
      (D.dh α n).toFun x = (D.obj α.castSucc n).zero)
    (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x = fun α => (D.dv α n).toFun (x α) := by
  funext α
  by_cases h : α.val < N
  · rw [totD_lt D n x α h, hdh]
    exact ab_add_zero _ _
  · exact totD_ge D n x α h

theorem split_cycle {N : Nat} (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
      (D.dh α n).toFun x = (D.obj α.castSucc n).zero)
    (n : Nat) (x : TotCarrier D (n + 1)) :
    IsTotCycle D n x ↔ ∀ α, IsVertCycle D α n (x α) := by
  have e := totD_split D hdh n x
  constructor
  · intro h α
    have h1 : totD D n x = totZero D n := h
    have h2 : totD D n x α = totZero D n α := congrFun h1 α
    rw [e] at h2
    exact h2
  · intro h
    show totD D n x = totZero D n
    rw [e]
    funext α
    exact h α

theorem split_boundary {N : Nat} (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
      (D.dh α n).toFun x = (D.obj α.castSucc n).zero)
    (n : Nat) (x : TotCarrier D (n + 1)) :
    IsTotBoundary D n x ↔ ∀ α, IsVertBoundary D α n (x α) := by
  constructor
  · rintro ⟨y, hy⟩ α
    rw [totD_split D hdh (n + 1) y] at hy
    exact ⟨y α, congrFun hy α⟩
  · intro h
    have h' : ∀ α, ∃ y : (D.obj α (n + 2)).Carrier, (D.dv α (n + 1)).toFun y = x α := h
    choose y hy using h'
    refine ⟨y, ?_⟩
    rw [totD_split D hdh (n + 1) y]
    funext α
    exact hy α

/-! Two columns -/

theorem fin2_cases (P : Fin (1 + 1) → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ α, P α := fun α =>
  match α with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- A total element of a two-column complex from its two components. -/
def mk2 (D : BoundedDoubleCx 1) (m : Nat) (a : (D.obj ⟨0, by decide⟩ m).Carrier)
    (b : (D.obj ⟨1, by decide⟩ m).Carrier) : TotCarrier D m :=
  fun α =>
    match α with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b

theorem tot2_zero (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨0, by decide⟩ =
      (D.obj ⟨0, by decide⟩ n).add ((D.dv ⟨0, by decide⟩ n).toFun (x ⟨0, by decide⟩))
        ((D.dh ⟨0, by decide⟩ n).toFun (x ⟨1, by decide⟩)) :=
  totD_lt D n x ⟨0, by decide⟩ (by decide)

theorem tot2_one (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨1, by decide⟩ = (D.dv ⟨1, by decide⟩ n).toFun (x ⟨1, by decide⟩) :=
  totD_ge D n x ⟨1, by decide⟩ (by decide)

theorem p2a (D : BoundedDoubleCx 1) (n : Nat) (c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier) :
    IsTotBoundary D n (col0Incl D (n + 1) c₀) ↔
      ∃ c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier,
        IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ ∧
        VertHomologous D ⟨0, by decide⟩ n c₀ ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁) := by
  constructor
  · rintro ⟨y, hy⟩
    have h0 := congrFun hy ⟨0, by decide⟩
    have h1 := congrFun hy ⟨1, by decide⟩
    rw [tot2_zero D (n + 1) y] at h0
    rw [tot2_one D (n + 1) y] at h1
    exact ⟨y ⟨1, by decide⟩, h1, y ⟨0, by decide⟩,
      alg_c (D.obj ⟨0, by decide⟩ (n + 1)) _ _ c₀ h0⟩
  · rintro ⟨c₁, hc₁, z, hz⟩
    refine ⟨mk2 D (n + 2) z c₁, ?_⟩
    apply funext
    apply fin2_cases
    · rw [tot2_zero]
      exact alg_d (D.obj ⟨0, by decide⟩ (n + 1)) _ c₀ _ hz
    · rw [tot2_one]
      exact hc₁

theorem p2b (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1))
    (hx : IsTotCycle D n x) :
    IsVertBoundary D ⟨1, by decide⟩ n (x ⟨1, by decide⟩) ↔
      ∃ c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier,
        IsVertCycle D ⟨0, by decide⟩ n c₀ ∧ TotHomologous D n x (col0Incl D (n + 1) c₀) := by
  have hx' : totD D n x = totZero D n := hx
  have h0 := congrFun hx' ⟨0, by decide⟩
  rw [tot2_zero D n x] at h0
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(D.obj ⟨0, by decide⟩ (n + 1)).add (x ⟨0, by decide⟩)
        ((D.obj ⟨0, by decide⟩ (n + 1)).neg ((D.dh ⟨0, by decide⟩ (n + 1)).toFun w)), ?_, ?_⟩
    · exact alg_e (D.dv ⟨0, by decide⟩ n) (D.dh ⟨0, by decide⟩ n) (D.dv ⟨1, by decide⟩ (n + 1))
        (D.dh ⟨0, by decide⟩ (n + 1)) (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) w h0 hw
        (D.anticomm ⟨0, by decide⟩ n w)
    · refine ⟨mk2 D (n + 2) (D.obj ⟨0, by decide⟩ (n + 2)).zero w, ?_⟩
      apply funext
      apply fin2_cases
      · rw [tot2_zero]
        exact alg_h (D.dv ⟨0, by decide⟩ (n + 1)) (D.dh ⟨0, by decide⟩ (n + 1)) w
          (x ⟨0, by decide⟩)
      · rw [tot2_one]
        exact alg_g (D.obj ⟨1, by decide⟩ (n + 1)) ((D.dv ⟨1, by decide⟩ (n + 1)).toFun w)
          (x ⟨1, by decide⟩) hw
  · rintro ⟨c₀, _, y, hy⟩
    have h1 := congrFun hy ⟨1, by decide⟩
    rw [tot2_one D (n + 1) y] at h1
    exact ⟨y ⟨1, by decide⟩, alg_g' (D.obj ⟨1, by decide⟩ (n + 1)) _ (x ⟨1, by decide⟩) h1⟩

theorem p2c (D : BoundedDoubleCx 1) (n : Nat) (c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier)
    (hc₁ : IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁) :
    (∃ x : TotCarrier D (n + 2), IsTotCycle D (n + 1) x ∧ x ⟨1, by decide⟩ = c₁) ↔
      IsVertBoundary D ⟨0, by decide⟩ n ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁) := by
  constructor
  · rintro ⟨x, hx, hx1⟩
    have hx' : totD D (n + 1) x = totZero D (n + 1) := hx
    have h0 := congrFun hx' ⟨0, by decide⟩
    rw [tot2_zero D (n + 1) x, hx1] at h0
    exact ⟨(D.obj ⟨0, by decide⟩ (n + 2)).neg (x ⟨0, by decide⟩),
      alg_i (D.dv ⟨0, by decide⟩ (n + 1)) (D.dh ⟨0, by decide⟩ (n + 1)) (x ⟨0, by decide⟩)
        c₁ h0⟩
  · rintro ⟨y, hy⟩
    refine ⟨mk2 D (n + 2) ((D.obj ⟨0, by decide⟩ (n + 2)).neg y) c₁, ?_, rfl⟩
    show totD D (n + 1) _ = totZero D (n + 1)
    apply funext
    apply fin2_cases
    · rw [tot2_zero]
      exact alg_j (D.dv ⟨0, by decide⟩ (n + 1)) (D.dh ⟨0, by decide⟩ (n + 1)) y c₁ hy
    · rw [tot2_one]
      exact hc₁

/-! The snake relation -/

theorem snake_total (S : ShortExactSeq) (c : S.C.Carrier) (hc : S.C.add c c = S.C.zero) :
    ∃ a : S.A.Carrier, SnakeDeltaRel S c a := by
  obtain ⟨b, hb⟩ := S.p_surj c
  have h : S.p.toFun (S.B.add b b) = S.C.zero := by
    rw [S.p.map_add, hb, hc]
  obtain ⟨a, ha⟩ := (S.exact (S.B.add b b)).1 h
  exact ⟨a, b, hb, ha⟩

theorem snake_wd (S : ShortExactSeq) (c : S.C.Carrier) (a₁ a₂ : S.A.Carrier)
    (h₁ : SnakeDeltaRel S c a₁) (h₂ : SnakeDeltaRel S c a₂) :
    ∃ u : S.A.Carrier, S.A.add a₁ (S.A.neg a₂) = S.A.add u u := by
  obtain ⟨b₁, hb₁, ha₁⟩ := h₁
  obtain ⟨b₂, hb₂, ha₂⟩ := h₂
  have hp : S.p.toFun (S.B.add b₁ (S.B.neg b₂)) = S.C.zero := by
    rw [S.p.map_add, hom_neg, hb₁, hb₂, S.C.add_neg]
  obtain ⟨u, hu⟩ := (S.exact _).1 hp
  refine ⟨u, S.i_inj _ _ ?_⟩
  rw [S.i.map_add, S.i.map_add, hom_neg, ha₁, ha₂, hu]
  exact alg_k S.B b₁ b₂

/-! Concrete groups and sequences -/

theorem f2_assoc : ∀ a b c : Fin 2, a + b + c = a + (b + c) := by decide
theorem f2_zero_add : ∀ a : Fin 2, 0 + a = a := by decide
theorem f2_comm : ∀ a b : Fin 2, a + b = b + a := by decide
theorem f2_neg : ∀ a : Fin 2, a + -a = 0 := by decide
theorem f2_dbl : ∀ a : Fin 2, a + a = 0 := by decide

def Z2 : AbData where
  Carrier := Fin 2
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := f2_assoc
  zero_add := f2_zero_add
  add_comm := f2_comm
  add_neg := f2_neg

def Z4 : AbData where
  Carrier := Fin 4
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide

def addP (x y : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (x.1 + y.1, x.2 + y.2)

def Z2xZ2 : AbData where
  Carrier := Fin 2 × Fin 2
  zero := (0, 0)
  add := addP
  neg := fun x => (-x.1, -x.2)
  add_assoc := fun x y z => Prod.ext (f2_assoc x.1 y.1 z.1) (f2_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (f2_zero_add x.1) (f2_zero_add x.2)
  add_comm := fun x y => Prod.ext (f2_comm x.1 y.1) (f2_comm x.2 y.2)
  add_neg := fun x => Prod.ext (f2_neg x.1) (f2_neg x.2)

def UnitAb : AbData where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => Subsingleton.elim _ _
  add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl

def fi (a : Fin 2) : Fin 4 := ⟨2 * a.val, by have := a.isLt; omega⟩
def fp (b : Fin 4) : Fin 2 := ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩

theorem fi_add : ∀ x y : Fin 2, fi (x + y) = fi x + fi y := by decide
theorem fp_add : ∀ x y : Fin 4, fp (x + y) = fp x + fp y := by decide
theorem fi_inj : ∀ a₁ a₂ : Fin 2, fi a₁ = fi a₂ → a₁ = a₂ := by decide
theorem fp_surj : ∀ c : Fin 2, ∃ b : Fin 4, fp b = c := by decide
theorem ns_exact : ∀ b : Fin 4, fp b = 0 ↔ ∃ a : Fin 2, fi a = b := by decide
theorem ns_snake : ∀ x : Fin 2, ∃ b : Fin 4, fp b = x ∧ fi x = b + b := by decide

/-- The non-split extension `0 → Z/2 → Z/4 → Z/2 → 0`. -/
def Sns : ShortExactSeq :=
  ⟨Z2, Z4, Z2, ⟨fi, fi_add⟩, ⟨fp, fp_add⟩, fi_inj, fp_surj, ns_exact⟩

def gi (a : Fin 2) : Fin 2 × Fin 2 := (a, 0)
def gp (b : Fin 2 × Fin 2) : Fin 2 := b.2

theorem gi_add (x y : Fin 2) : gi (x + y) = addP (gi x) (gi y) :=
  Prod.ext rfl (f2_zero_add 0).symm
theorem gp_add (x y : Fin 2 × Fin 2) : gp (addP x y) = gp x + gp y := rfl
theorem gi_inj (a₁ a₂ : Fin 2) (h : gi a₁ = gi a₂) : a₁ = a₂ := congrArg Prod.fst h
theorem gp_surj (c : Fin 2) : ∃ b : Fin 2 × Fin 2, gp b = c := ⟨(0, c), rfl⟩
theorem sp_exact (b : Fin 2 × Fin 2) : gp b = 0 ↔ ∃ a : Fin 2, gi a = b := by
  constructor
  · intro h
    exact ⟨b.1, Prod.ext rfl h.symm⟩
  · rintro ⟨a, rfl⟩
    rfl
theorem sp_snake (x : Fin 2) : ∃ b : Fin 2 × Fin 2, gp b = x ∧ gi 0 = addP b b :=
  ⟨(0, x), rfl, Prod.ext (f2_zero_add 0).symm (f2_dbl x).symm⟩

/-- The split extension `0 → Z/2 → Z/2 ⊕ Z/2 → Z/2 → 0`. -/
def Ssp : ShortExactSeq :=
  ⟨Z2, Z2xZ2, Z2, ⟨gi, gi_add⟩, ⟨gp, gp_add⟩, gi_inj, gp_surj, sp_exact⟩

/-- The trivial filtration `0 → Z/4 → Z/4 → 0 → 0`. -/
def Str : ShortExactSeq :=
  ⟨Z4, Z4, UnitAb, ⟨fun a => a, fun _ _ => rfl⟩, ⟨fun _ => (), fun _ _ => rfl⟩,
    fun _ _ h => h, fun _ => ⟨Z4.zero, Subsingleton.elim (α := Unit) _ _⟩,
    fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩⟩

/-! Concrete double complexes -/

def zh (A B : AbData) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

def idh (A : AbData) : AbHom A A := ⟨fun x => x, fun _ _ => rfl⟩

/-- A two-column double complex with all differentials zero. -/
def zeroCx (obj : Fin (1 + 1) → Nat → AbData) : BoundedDoubleCx 1 where
  obj := obj
  dv := fun α n => zh (obj α (n + 1)) (obj α n)
  dh := fun α n => zh (obj α.succ (n + 1)) (obj α.castSucc n)
  dv_comp := fun _ _ _ => rfl
  dh_comp := fun k hk _ _ => absurd hk (by omega)
  anticomm := fun α n _ => (obj α.castSucc n).zero_add (obj α.castSucc n).zero

/-- The mapping cone of the identity of `Z/2` in every degree. -/
def Dns : BoundedDoubleCx 1 where
  obj := fun _ _ => Z2
  dv := fun _ _ => zh Z2 Z2
  dh := fun _ _ => idh Z2
  dv_comp := fun _ _ _ => rfl
  dh_comp := fun k hk _ _ => absurd hk (by omega)
  anticomm := fun _ _ _ => Z2.zero_add Z2.zero

def trObj : Fin (1 + 1) → Nat → AbData
  | ⟨0, _⟩, _ => Z2
  | ⟨1, _⟩, _ => UnitAb

def Dsp : BoundedDoubleCx 1 := zeroCx (fun _ _ => Z2)

def Dtr : BoundedDoubleCx 1 := zeroCx trObj

theorem zeroCx_totD (obj : Fin (1 + 1) → Nat → AbData) (n : Nat)
    (x : TotCarrier (zeroCx obj) (n + 1)) :
    totD (zeroCx obj) n x = totZero (zeroCx obj) n := by
  funext β
  by_cases hb : β.val < 1
  · rw [totD_lt (zeroCx obj) n x β hb]
    exact (obj β n).zero_add (obj β n).zero
  · rw [totD_ge (zeroCx obj) n x β hb]
    rfl

theorem zeroCx_not_triv (obj : Fin (1 + 1) → Nat → AbData) (n : Nat)
    (x : TotCarrier (zeroCx obj) (n + 1)) (hx : x ≠ totZero (zeroCx obj) (n + 1)) :
    ¬ TotHomologyTrivial (zeroCx obj) n := by
  intro h
  obtain ⟨y, hy⟩ := h x (zeroCx_totD obj n x)
  exact hx (hy.symm.trans (zeroCx_totD obj (n + 1) y))

theorem sp_not_triv (n : Nat) : ¬ TotHomologyTrivial Dsp n :=
  zeroCx_not_triv (fun _ _ => Z2) n (fun _ => (1 : Fin 2))
    (fun h => by
      have h' : (1 : Fin 2) = 0 := congrFun h ⟨0, by decide⟩
      exact absurd h' (by decide))

theorem tr_not_triv : ¬ TotHomologyTrivial Dtr 0 :=
  zeroCx_not_triv trObj 0 (mk2 (zeroCx trObj) 1 (1 : Fin 2) ())
    (fun h => by
      have h' : (1 : Fin 2) = 0 := congrFun h ⟨0, by decide⟩
      exact absurd h' (by decide))

theorem ns_triv (n : Nat) : TotHomologyTrivial Dns n := by
  intro x hx
  have hx' : totD Dns n x = totZero Dns n := hx
  have h0 := congrFun hx' ⟨0, by decide⟩
  rw [tot2_zero Dns n x] at h0
  have h1 : x ⟨1, by decide⟩ = Z2.zero := (Z2.zero_add (x ⟨1, by decide⟩)).symm.trans h0
  refine ⟨mk2 Dns (n + 2) Z2.zero (x ⟨0, by decide⟩), ?_⟩
  apply funext
  apply fin2_cases
  · rw [tot2_zero]
    exact Z2.zero_add (x ⟨0, by decide⟩)
  · rw [tot2_one]
    exact h1.symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_67051.main := by
  refine ⟨fun N D => ⟨Sol.totD_totD D, fun hdh n x =>
      ⟨Sol.split_cycle D hdh n x, Sol.split_boundary D hdh n x⟩⟩,
    fun D n => ⟨fun c₀ _ => Sol.p2a D n c₀, fun x hx => Sol.p2b D n x hx,
      fun c₁ hc₁ => Sol.p2c D n c₁ hc₁⟩,
    fun S c hc => ⟨Sol.snake_total S c hc,
      fun a₁ a₂ h₁ h₂ => Sol.snake_wd S c a₁ a₂ h₁ h₂⟩, ?_⟩
  exact ⟨Sol.Sns, Sol.Ssp, Sol.Str, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Sol.Dns, Sol.Dsp, Sol.Dtr,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    ⟨rfl, rfl, fun x => Sol.ns_snake x⟩, ⟨rfl, rfl, fun x => Sol.sp_snake x⟩,
    ⟨rfl, rfl, fun _ => ⟨Sol.Z4.zero,
      ⟨Sol.Z4.zero, Subsingleton.elim (α := Unit) _ _, (Sol.Z4.zero_add Sol.Z4.zero).symm⟩,
      rfl⟩⟩,
    Sol.ns_triv, ⟨Sol.sp_not_triv 0, Sol.sp_not_triv 1⟩, Sol.tr_not_triv⟩
