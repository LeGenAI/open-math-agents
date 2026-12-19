import OMAStatements.S_mo_163397
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic

namespace Sol

open CategoryTheory OMA.S_mo_163397

/-- Data of a bicategory whose 2-cells are all trivial. -/
structure ICD where
  X : Type
  S : X → X → Type
  sid : ∀ x, S x x
  scomp : ∀ x y z, S x y → S y z → S x z

def IC (D : ICD) : Type := D.X

def icHomCat (D : ICD) (x y : D.X) : Category.{0, 0} (D.S x y) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def icIso (D : ICD) {x y : D.X} (f g : D.S x y) : @Iso (D.S x y) (icHomCat D x y) f g :=
  @Iso.mk _ (icHomCat D x y) f g PUnit.unit PUnit.unit rfl rfl

instance icBicat (D : ICD) : Bicategory.{0, 0} (IC D) where
  Hom x y := D.S x y
  id x := D.sid x
  comp f g := D.scomp _ _ _ f g
  homCategory x y := icHomCat D x y
  whiskerLeft := fun {_ _ _} _ {_ _} _ => PUnit.unit
  whiskerRight := fun _ _ => PUnit.unit
  associator := fun _ _ _ => icIso D _ _
  leftUnitor := fun _ => icIso D _ _
  rightUnitor := fun _ => icIso D _ _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- A pseudofunctor into `IC D` from a map on objects and on 1-cells. -/
def mkPF (D : ICD) {A : Type} [Bicategory.{0, 0} A] (φ : A → IC D)
    (m : ∀ a b : A, (a ⟶ b) → D.S (φ a) (φ b)) : Pseudofunctor A (IC D) where
  obj := φ
  map {a b} f := m a b f
  map₂ _ := PUnit.unit
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  mapComp _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

theorem pf_ext (D : ICD) {A : Type} [Bicategory.{0, 0} A] (F G : Pseudofunctor A (IC D))
    (h : ∀ (a b : A) (f : a ⟶ b),
      (⟨F.obj a, F.obj b, F.map f⟩ : Σ x : D.X, Σ y : D.X, D.S x y) =
        ⟨G.obj a, G.obj b, G.map f⟩) : F = G := by
  obtain ⟨⟨⟨⟨Fo, Fm⟩, Fm2⟩, _, _⟩, Fi, Fc, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Go, Gm⟩, Gm2⟩, _, _⟩, Gi, Gc, _, _, _, _, _⟩ := G
  have ho : Fo = Go := funext fun a => congrArg Sigma.fst (h a a (𝟙 a))
  subst ho
  have hm : @Fm = @Gm := by
    funext a b f
    have h1 := Sigma.mk.inj (h a b f)
    have h2 := Sigma.mk.inj (eq_of_heq h1.2)
    exact eq_of_heq h2.2
  subst hm
  have hm2 : @Fm2 = @Gm2 := by
    funext a b f g η
    rfl
  subst hm2
  have hi : Fi = Gi := by
    funext a
    exact Iso.ext rfl
  subst hi
  have hc : @Fc = @Gc := by
    funext a b c f g
    exact Iso.ext rfl
  subst hc
  rfl

theorem sig_eq (D : ICD) {x y x' y' : D.X} (u : D.S x y) (v : D.S x' y') (hx : x = x')
    (hy : y = y') (hs : Subsingleton (D.S x' y')) :
    (⟨x, y, u⟩ : Σ x : D.X, Σ y : D.X, D.S x y) = ⟨x', y', v⟩ := by
  subst hx
  subst hy
  rw [Subsingleton.elim u v]

theorem pf_ext_sub (D : ICD) (hD : ∀ x y, Subsingleton (D.S x y)) {A : Type}
    [Bicategory.{0, 0} A] (F G : Pseudofunctor A (IC D)) (h : F.obj = G.obj) : F = G := by
  apply pf_ext
  intro a b f
  exact sig_eq D (F.map f) (G.map f) (congrFun h a) (congrFun h b) (hD _ _)

/-- The map on 1-cells of a pseudofunctor out of the walking arrow. -/
def arcMap (D : ICD) (φ : ArrowBicat → IC D) (d : D.S (φ false) (φ true)) :
    ∀ b b' : ArrowBicat, (b ⟶ b') → D.S (φ b) (φ b')
  | false, false, _ => D.sid _
  | false, true, _ => d
  | true, true, _ => D.sid _
  | true, false, f => PEmpty.elim f

/-- A two-variable pseudofunctor into `IC D` from its object map and four 1-cells. -/
def mkTV (D : ICD) (ψ : ArrowBicat → ArrowBicat → IC D)
    (hh : ∀ a, D.S (ψ a false) (ψ a true)) (vv : ∀ b, D.S (ψ false b) (ψ true b)) :
    TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D) where
  obj := ψ
  hor a := mkPF D (fun b => ψ a b) (arcMap D (fun b => ψ a b) (hh a))
  ver b := mkPF D (fun a => ψ a b) (arcMap D (fun a => ψ a b) (vv b))
  hor_obj _ _ := rfl
  ver_obj _ _ := rfl
  swap _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  swap_natural_left := by intros; rfl
  swap_natural_right := by intros; rfl
  swap_comp_left := by intros; rfl
  swap_comp_right := by intros; rfl

theorem tv_ext (D : ICD) (Φ Ψ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D))
    (h1 : Φ.obj = Ψ.obj) (h2 : Φ.hor = Ψ.hor) (h3 : Φ.ver = Ψ.ver) : Φ = Ψ := by
  obtain ⟨o1, a1, b1, c1, d1, s1, _, _, _, _⟩ := Φ
  obtain ⟨o2, a2, b2, c2, d2, s2, _, _, _, _⟩ := Ψ
  dsimp only at h1 h2 h3
  subst h1
  subst h2
  subst h3
  obtain rfl : c1 = c2 := rfl
  obtain rfl : d1 = d2 := rfl
  have hs : @s1 = @s2 := by
    funext a a' b b' α β
    exact Iso.ext rfl
  subst hs
  rfl

theorem tv_ext_sub (D : ICD) (hD : ∀ x y, Subsingleton (D.S x y))
    (Φ Ψ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D)) (h : Φ.obj = Ψ.obj) :
    Φ = Ψ := by
  apply tv_ext D Φ Ψ h
  · funext a
    apply pf_ext_sub D hD
    funext b
    rw [Φ.hor_obj, Ψ.hor_obj, h]
  · funext b
    apply pf_ext_sub D hD
    funext a
    rw [Φ.ver_obj, Ψ.ver_obj, h]

-- Common helpers

def uArr : @Quiver.Hom ArrowBicat _ false true := PUnit.unit

theorem hor_ne (D : ICD) (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D))
    (a : ArrowBicat) : Nonempty (D.S (Φ.obj a false) (Φ.obj a true)) := by
  rw [← Φ.hor_obj a false, ← Φ.hor_obj a true]
  exact ⟨(Φ.hor a).map uArr⟩

theorem ver_ne (D : ICD) (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D))
    (b : ArrowBicat) : Nonempty (D.S (Φ.obj false b) (Φ.obj true b)) := by
  rw [← Φ.ver_obj false b, ← Φ.ver_obj true b]
  exact ⟨(Φ.ver b).map uArr⟩

def tup {α : Type} (p : α × α × α × α) : ArrowBicat → ArrowBicat → α
  | false, false => p.1
  | false, true => p.2.1
  | true, false => p.2.2.1
  | true, true => p.2.2.2

theorem tup_inj {α : Type} {p q : α × α × α × α} (h : tup p = tup q) : p = q := by
  have h1 := congrFun (congrFun h false) false
  have h2 := congrFun (congrFun h false) true
  have h3 := congrFun (congrFun h true) false
  have h4 := congrFun (congrFun h true) true
  obtain ⟨a1, a2, a3, a4⟩ := p
  obtain ⟨b1, b2, b3, b4⟩ := q
  simp only [tup] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem tup_self {α : Type} (ψ : ArrowBicat → ArrowBicat → α) :
    tup (ψ false false, ψ false true, ψ true false, ψ true true) = ψ := by
  funext a b
  cases a <;> cases b <;> rfl

abbrev Rep (T : Type) [Bicategory.{0, 0} T] : Prop :=
  ∀ (C : Type) [Bicategory.{0, 0} C],
    Nonempty (Pseudofunctor T C ≃ TwoVarPseudofunctor ArrowBicat ArrowBicat C)

abbrev Up (T : Type) [Bicategory.{0, 0} T] : Type :=
  {U : T → Bool // ∀ a b : T, Nonempty (a ⟶ b) → U a = true → U b = true}

-- Test 1: two objects, exactly one 1-cell between any two

def DA : ICD := ⟨Bool, fun _ _ => PUnit, fun _ => PUnit.unit, fun _ _ _ _ _ => PUnit.unit⟩

theorem DA_sub : ∀ x y, Subsingleton (DA.S x y) := fun _ _ => ⟨fun _ _ => rfl⟩

theorem fin_T {T : Type} [Bicategory.{0, 0} T] (hT : Rep T) : Finite T := by
  classical
  obtain ⟨e⟩ := hT (IC DA)
  let f : (T → Bool) → (Bool → Bool → Bool) :=
    fun φ => (e (mkPF DA φ (fun _ _ _ => PUnit.unit))).obj
  have hf : Function.Injective f := by
    intro φ ψ h
    have h2 := tv_ext_sub DA DA_sub _ _ h
    have h3 := e.injective h2
    exact congrArg (fun F => F.obj) h3
  haveI : Finite (T → Bool) := Finite.of_injective f hf
  refine Finite.of_injective (fun x : T => fun y : T => decide (y = x)) ?_
  intro x y h
  have := congrFun h x
  simp only [decide_true] at this
  exact of_decide_eq_true this.symm

theorem card_T {T : Type} [Bicategory.{0, 0} T] (hT : Rep T) [Finite T] :
    4 ≤ Nat.card T := by
  obtain ⟨e⟩ := hT (IC DA)
  let f : (Bool → Bool → Bool) → (T → Bool) :=
    fun ψ => (e.symm (mkTV DA ψ (fun _ => PUnit.unit) (fun _ => PUnit.unit))).obj
  have hf : Function.Injective f := by
    intro ψ χ h
    have h2 := pf_ext_sub DA DA_sub _ _ h
    have h3 := e.symm.injective h2
    exact congrArg (fun Φ => Φ.obj) h3
  have h16 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fun] at h16
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at h16
  by_contra hlt
  push_neg at hlt
  have : 2 ^ Nat.card T ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h16
  omega

-- Test 2: the walking arrow as a poset

def D2 : ICD := ⟨Bool, fun x y => PLift (x = true → y = true), fun _ => ⟨id⟩,
  fun _ _ _ f g => ⟨fun h => g.down (f.down h)⟩⟩

theorem D2_sub : ∀ x y, Subsingleton (D2.S x y) :=
  fun _ _ => ⟨fun u v => by cases u; cases v; rfl⟩

abbrev Mon2 : Type := {p : Bool × Bool × Bool × Bool //
  (p.1 = true → p.2.1 = true) ∧ (p.2.2.1 = true → p.2.2.2 = true) ∧
  (p.1 = true → p.2.2.1 = true) ∧ (p.2.1 = true → p.2.2.2 = true)}

theorem card_Mon2 : Nat.card Mon2 = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

def hh2 (p : Mon2) : ∀ a : ArrowBicat, D2.S (tup p.1 a false) (tup p.1 a true)
  | false => ⟨p.2.1⟩
  | true => ⟨p.2.2.1⟩

def vv2 (p : Mon2) : ∀ b : ArrowBicat, D2.S (tup p.1 false b) (tup p.1 true b)
  | false => ⟨p.2.2.2.1⟩
  | true => ⟨p.2.2.2.2⟩

def toUp {T : Type} [Bicategory.{0, 0} T] (F : Pseudofunctor T (IC D2)) : Up T :=
  ⟨F.obj, fun _ _ ⟨f⟩ h => (F.map f).down h⟩

theorem card_up_ge {T : Type} [Bicategory.{0, 0} T] (hT : Rep T) [Finite T] :
    6 ≤ Nat.card (Up T) := by
  obtain ⟨e⟩ := hT (IC D2)
  let f : Mon2 → Up T := fun p => toUp (e.symm (mkTV D2 (tup p.1) (hh2 p) (vv2 p)))
  have hf : Function.Injective f := by
    intro p q h
    have h1 := congrArg Subtype.val h
    have h2 := e.symm.injective (pf_ext_sub D2 D2_sub _ _ h1)
    have h3 : tup p.1 = tup q.1 := congrArg (fun Φ => Φ.obj) h2
    exact Subtype.ext (tup_inj h3)
  have := Nat.card_le_card_of_injective f hf
  rw [card_Mon2] at this
  exact this

-- Test 3: two incomparable objects over a bottom object

abbrev R3 (x y : Fin 3) : Prop := x = y ∨ x = 0

theorem R3_trans {x y z : Fin 3} (h1 : R3 x y) (h2 : R3 y z) : R3 x z := by
  rcases h1 with h | h
  · subst h
    exact h2
  · exact Or.inr h

def D3 : ICD := ⟨Fin 3, fun x y => PLift (R3 x y), fun _ => ⟨Or.inl rfl⟩,
  fun _ _ _ f g => ⟨R3_trans f.down g.down⟩⟩

theorem D3_sub : ∀ x y, Subsingleton (D3.S x y) :=
  fun _ _ => ⟨fun u v => by cases u; cases v; rfl⟩

abbrev Mon3 : Type := {p : Fin 3 × Fin 3 × Fin 3 × Fin 3 //
  R3 p.1 p.2.1 ∧ R3 p.2.2.1 p.2.2.2 ∧ R3 p.1 p.2.2.1 ∧ R3 p.2.1 p.2.2.2}

theorem card_Mon3 : Nat.card Mon3 = 11 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem hor3 (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D3)) (a : ArrowBicat) :
    R3 (Φ.obj a false) (Φ.obj a true) := by
  obtain ⟨u⟩ := hor_ne D3 Φ a
  exact u.down

theorem ver3 (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D3)) (b : ArrowBicat) :
    R3 (Φ.obj false b) (Φ.obj true b) := by
  obtain ⟨u⟩ := ver_ne D3 Φ b
  exact u.down

def toMon3 (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D3)) : Mon3 :=
  ⟨(Φ.obj false false, Φ.obj false true, Φ.obj true false, Φ.obj true true),
    hor3 Φ false, hor3 Φ true, ver3 Φ false, ver3 Φ true⟩

theorem toMon3_inj : Function.Injective toMon3 := by
  intro Φ Ψ h
  apply tv_ext_sub D3 D3_sub
  have h1 : tup (toMon3 Φ).1 = tup (toMon3 Ψ).1 := congrArg (fun p : Mon3 => tup p.1) h
  exact (tup_self Φ.obj).symm.trans (h1.trans (tup_self Ψ.obj))

section Dir

variable {T : Type} [Bicategory.{0, 0} T]

def c1 (U : Up T) (x : T) : Fin 3 := if U.1 x = true then 1 else 0

def c2 (U : Up T) (x : T) : Fin 3 := if U.1 x = true then 2 else 0

open Classical in
noncomputable def prm (a b x : T) : Fin 3 :=
  if Nonempty (a ⟶ x) then 1 else if Nonempty (b ⟶ x) then 2 else 0

open Classical in
noncomputable def FF (a b : T) : Up T ⊕ Up T → T → Fin 3
  | Sum.inl U => if ∃ y, U.1 y = true then c1 U else prm a b
  | Sum.inr U => c2 U

theorem FF_inl_pos {a b : T} {U : Up T} (h : ∃ y, U.1 y = true) :
    FF a b (Sum.inl U) = c1 U := by
  simp only [FF, h, if_true]

theorem FF_inl_neg {a b : T} {U : Up T} (h : ¬ ∃ y, U.1 y = true) :
    FF a b (Sum.inl U) = prm a b := by
  simp only [FF, h, if_false]

theorem FF_inr {a b : T} {U : Up T} : FF a b (Sum.inr U) = c2 U := by
  simp only [FF]

theorem c1_mono (U : Up T) {x y : T} (h : Nonempty (x ⟶ y)) : R3 (c1 U x) (c1 U y) := by
  unfold c1
  by_cases hx : U.1 x = true
  · rw [if_pos hx, if_pos (U.2 x y h hx)]
    exact Or.inl rfl
  · rw [if_neg hx]
    exact Or.inr rfl

theorem c2_mono (U : Up T) {x y : T} (h : Nonempty (x ⟶ y)) : R3 (c2 U x) (c2 U y) := by
  unfold c2
  by_cases hx : U.1 x = true
  · rw [if_pos hx, if_pos (U.2 x y h hx)]
    exact Or.inl rfl
  · rw [if_neg hx]
    exact Or.inr rfl

theorem prm_mono {a b : T} (hab : ∀ z, Nonempty (a ⟶ z) → ¬ Nonempty (b ⟶ z)) {x y : T}
    (h : Nonempty (x ⟶ y)) : R3 (prm a b x) (prm a b y) := by
  obtain ⟨f⟩ := h
  unfold prm
  by_cases hax : Nonempty (a ⟶ x)
  · obtain ⟨g⟩ := hax
    rw [if_pos ⟨g⟩, if_pos ⟨g ≫ f⟩]
    exact Or.inl rfl
  · rw [if_neg hax]
    by_cases hbx : Nonempty (b ⟶ x)
    · obtain ⟨g⟩ := hbx
      have hay : ¬ Nonempty (a ⟶ y) := fun hay => hab y hay ⟨g ≫ f⟩
      rw [if_pos ⟨g⟩, if_neg hay, if_pos ⟨g ≫ f⟩]
      exact Or.inl rfl
    · rw [if_neg hbx]
      exact Or.inr rfl

theorem FF_mono {a b : T} (hab : ∀ z, Nonempty (a ⟶ z) → ¬ Nonempty (b ⟶ z))
    (s : Up T ⊕ Up T) {x y : T} (h : Nonempty (x ⟶ y)) : R3 (FF a b s x) (FF a b s y) := by
  cases s with
  | inl U =>
    by_cases hU : ∃ z, U.1 z = true
    · rw [FF_inl_pos hU]
      exact c1_mono U h
    · rw [FF_inl_neg hU]
      exact prm_mono hab h
  | inr U =>
    rw [FF_inr]
    exact c2_mono U h

theorem c1_ne2 (U : Up T) (x : T) : c1 U x ≠ 2 := by
  unfold c1
  split_ifs <;> decide

theorem c2_ne1 (U : Up T) (x : T) : c2 U x ≠ 1 := by
  unfold c2
  split_ifs <;> decide

theorem c1_true {U : Up T} {x : T} (h : U.1 x = true) : c1 U x = 1 := by
  unfold c1
  rw [if_pos h]

theorem c1_inj {U V : Up T} (h : c1 U = c1 V) : U = V := by
  apply Subtype.ext
  funext x
  have hx := congrFun h x
  unfold c1 at hx
  cases hU : U.1 x <;> cases hV : V.1 x <;> simp [hU, hV] at hx ⊢

theorem c2_inj {U V : Up T} (h : c2 U = c2 V) : U = V := by
  apply Subtype.ext
  funext x
  have hx := congrFun h x
  unfold c2 at hx
  cases hU : U.1 x <;> cases hV : V.1 x <;> simp [hU, hV] at hx ⊢

theorem up_empty_eq {U V : Up T} (hU : ¬ ∃ y, U.1 y = true) (hV : ¬ ∃ y, V.1 y = true) :
    U = V := by
  apply Subtype.ext
  funext x
  have h1 : U.1 x = false := by
    cases h : U.1 x
    · rfl
    · exact absurd ⟨x, h⟩ hU
  have h2 : V.1 x = false := by
    cases h : V.1 x
    · rfl
    · exact absurd ⟨x, h⟩ hV
  rw [h1, h2]

theorem prm_a (a b : T) : prm a b a = 1 := by
  unfold prm
  rw [if_pos ⟨𝟙 a⟩]

theorem prm_b {a b : T} (hab : ∀ z, Nonempty (a ⟶ z) → ¬ Nonempty (b ⟶ z)) :
    prm a b b = 2 := by
  unfold prm
  rw [if_neg (fun h => hab b h ⟨𝟙 b⟩), if_pos ⟨𝟙 b⟩]

theorem FF_inj {a b : T} (hab : ∀ z, Nonempty (a ⟶ z) → ¬ Nonempty (b ⟶ z)) :
    Function.Injective (FF a b) := by
  intro s s' h
  cases s with
  | inl U =>
    cases s' with
    | inl V =>
      by_cases hU : ∃ y, U.1 y = true <;> by_cases hV : ∃ y, V.1 y = true
      · rw [FF_inl_pos hU, FF_inl_pos hV] at h
        rw [c1_inj h]
      · rw [FF_inl_pos hU, FF_inl_neg hV] at h
        exact absurd ((congrFun h b).trans (prm_b hab)) (c1_ne2 U b)
      · rw [FF_inl_neg hU, FF_inl_pos hV] at h
        exact absurd ((congrFun h b).symm.trans (prm_b hab)) (c1_ne2 V b)
      · rw [up_empty_eq hU hV]
    | inr V =>
      exfalso
      by_cases hU : ∃ y, U.1 y = true
      · obtain ⟨y, hy⟩ := hU
        rw [FF_inl_pos ⟨y, hy⟩, FF_inr] at h
        have := congrFun h y
        rw [c1_true hy] at this
        exact c2_ne1 V y this.symm
      · rw [FF_inl_neg hU, FF_inr] at h
        have := congrFun h a
        rw [prm_a] at this
        exact c2_ne1 V a this.symm
  | inr U =>
    cases s' with
    | inl V =>
      exfalso
      by_cases hV : ∃ y, V.1 y = true
      · obtain ⟨y, hy⟩ := hV
        rw [FF_inl_pos ⟨y, hy⟩, FF_inr] at h
        have := congrFun h y
        rw [c1_true hy] at this
        exact c2_ne1 U y this
      · rw [FF_inl_neg hV, FF_inr] at h
        have := congrFun h a
        rw [prm_a] at this
        exact c2_ne1 U a this
    | inr V =>
      rw [FF_inr, FF_inr] at h
      rw [c2_inj h]

theorem directed (hT : Rep T) [Finite T] (h6 : 6 ≤ Nat.card (Up T)) (a b : T) :
    ∃ z, Nonempty (a ⟶ z) ∧ Nonempty (b ⟶ z) := by
  by_contra hne
  have hab : ∀ z, Nonempty (a ⟶ z) → ¬ Nonempty (b ⟶ z) := fun z h1 h2 => hne ⟨z, h1, h2⟩
  obtain ⟨e⟩ := hT (IC D3)
  let G : Up T ⊕ Up T → Mon3 := fun s =>
    toMon3 (e (mkPF D3 (FF a b s) (fun _ _ f => ⟨FF_mono hab s ⟨f⟩⟩)))
  have hG : Function.Injective G := by
    intro s s' h
    have h1 := e.injective (toMon3_inj h)
    have h2 : FF a b s = FF a b s' := congrArg (fun F => F.obj) h1
    exact FF_inj hab h2
  have := Nat.card_le_card_of_injective G hG
  rw [Nat.card_sum, card_Mon3] at this
  omega

theorem exists_top [Finite T] [Nonempty T]
    (hdir : ∀ a b : T, ∃ z, Nonempty (a ⟶ z) ∧ Nonempty (b ⟶ z)) :
    ∃ t : T, ∀ x : T, Nonempty (x ⟶ t) := by
  classical
  haveI := Fintype.ofFinite T
  have key : ∀ s : Finset T, ∃ t : T, ∀ x ∈ s, Nonempty (x ⟶ t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary T, by simp⟩
    | insert y s _ ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨z, ⟨f⟩, ⟨g⟩⟩ := hdir t y
      refine ⟨z, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨g⟩
      · obtain ⟨k⟩ := ht x hx
        exact ⟨k ≫ f⟩
  obtain ⟨t, ht⟩ := key Finset.univ
  exact ⟨t, fun x => ht x (Finset.mem_univ x)⟩

theorem up_eq (U : Up T) {x y : T} (h1 : Nonempty (x ⟶ y)) (h2 : Nonempty (y ⟶ x)) :
    U.1 x = U.1 y := by
  cases hx : U.1 x <;> cases hy : U.1 y
  · rfl
  · exact absurd ((U.2 y x h2 hy).symm.trans hx) (by decide)
  · exact absurd ((U.2 x y h1 hx).symm.trans hy) (by decide)
  · rfl

theorem not_all_eq [Finite T] {t : T} (ht : ∀ x, Nonempty (x ⟶ t))
    (h6 : 6 ≤ Nat.card (Up T)) : ∃ x, ¬ Nonempty (t ⟶ x) := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective (fun U : Up T => U.1 t) := by
    intro U V hUV
    apply Subtype.ext
    funext x
    have a1 := up_eq U (h x) (ht x)
    have a2 := up_eq V (h x) (ht x)
    rw [← a1, ← a2]
    exact hUV
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  omega

end Dir

-- Test 4: a 2-object chain whose crossing 1-cells carry a label

def D4 : ICD := ⟨Bool, fun x y => {d : Option (Fin 20) // d = none ∨ (x = false ∧ y = true)},
  fun _ => ⟨none, Or.inl rfl⟩, fun _ _ _ _ _ => ⟨none, Or.inl rfl⟩⟩

theorem d4_spec {x y x' y' : Bool} (u : D4.S x y) (hx : x = x') (hy : y = y') :
    Subtype.val u = none ∨ (x' = false ∧ y' = true) := by
  subst hx
  subst hy
  exact Subtype.property u

theorem loop_none {x : Bool} (u : D4.S x x) : Subtype.val u = none :=
  (d4_spec u rfl rfl).resolve_right (fun h => Bool.false_ne_true (h.1.symm.trans h.2))

theorem sig4 {x y x' y' : Bool} (u : D4.S x y) (v : D4.S x' y') (hx : x = x') (hy : y = y')
    (huv : Subtype.val u = Subtype.val v) :
    (⟨x, y, u⟩ : Σ x : D4.X, Σ y : D4.X, D4.S x y) = ⟨x', y', v⟩ := by
  subst hx
  subst hy
  rw [Subtype.ext huv]

theorem pf4_ext (F G : Pseudofunctor ArrowBicat (IC D4)) (h : F.obj = G.obj)
    (hv : Subtype.val (F.map uArr) = Subtype.val (G.map uArr)) : F = G := by
  apply pf_ext
  intro b b' f
  apply sig4 _ _ (congrFun h b) (congrFun h b')
  cases b <;> cases b'
  · rw [loop_none (F.map f), loop_none (G.map f)]
  · exact hv
  · exact PEmpty.elim f
  · rw [loop_none (F.map f), loop_none (G.map f)]

def hval (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D4)) (a : ArrowBicat) :
    Option (Fin 20) := Subtype.val ((Φ.hor a).map uArr)

def vval (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D4)) (b : ArrowBicat) :
    Option (Fin 20) := Subtype.val ((Φ.ver b).map uArr)

theorem hval_spec (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D4)) (a : ArrowBicat) :
    hval Φ a = none ∨ (Φ.obj a false = false ∧ Φ.obj a true = true) :=
  d4_spec ((Φ.hor a).map uArr) (Φ.hor_obj a false) (Φ.hor_obj a true)

theorem vval_spec (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D4)) (b : ArrowBicat) :
    vval Φ b = none ∨ (Φ.obj false b = false ∧ Φ.obj true b = true) :=
  d4_spec ((Φ.ver b).map uArr) (Φ.ver_obj false b) (Φ.ver_obj true b)

def oor {α : Type} : Option α → Option α → Option α
  | some x, _ => some x
  | none, y => y

theorem oor_none_right {α : Type} (x : Option α) : oor x none = x := by
  cases x <;> rfl

theorem oor_none_left {α : Type} (y : Option α) : oor none y = y := rfl

def keyTV (Φ : TwoVarPseudofunctor ArrowBicat ArrowBicat (IC D4)) :
    (Bool → Bool → Bool) × Option (Fin 20) × Option (Fin 20) :=
  (Φ.obj, oor (hval Φ false) (vval Φ true), oor (vval Φ false) (hval Φ true))

theorem keyTV_inj : Function.Injective keyTV := by
  intro Φ Ψ h
  have hp := Prod.mk.inj h
  have h0 : Φ.obj = Ψ.obj := hp.1
  have hq := Prod.mk.inj hp.2
  have h1 : oor (hval Φ false) (vval Φ true) = oor (hval Ψ false) (vval Ψ true) := hq.1
  have h2 : oor (vval Φ false) (hval Φ true) = oor (vval Ψ false) (hval Ψ true) := hq.2
  have e1 : ∀ a b, Φ.obj a b = Ψ.obj a b := fun a b => by rw [h0]
  have A : hval Φ false = hval Ψ false ∧ vval Φ true = vval Ψ true := by
    cases hc : Φ.obj false true
    · have p1 : hval Φ false = none :=
        (hval_spec Φ false).resolve_right (by rw [hc]; simp)
      have p2 : hval Ψ false = none :=
        (hval_spec Ψ false).resolve_right (by rw [← e1 false true, hc]; simp)
      rw [p1, p2, oor_none_left, oor_none_left] at h1
      exact ⟨p1.trans p2.symm, h1⟩
    · have p1 : vval Φ true = none :=
        (vval_spec Φ true).resolve_right (by rw [hc]; simp)
      have p2 : vval Ψ true = none :=
        (vval_spec Ψ true).resolve_right (by rw [← e1 false true, hc]; simp)
      rw [p1, p2, oor_none_right, oor_none_right] at h1
      exact ⟨h1, p1.trans p2.symm⟩
  have B : vval Φ false = vval Ψ false ∧ hval Φ true = hval Ψ true := by
    cases hc : Φ.obj true false
    · have p1 : vval Φ false = none :=
        (vval_spec Φ false).resolve_right (by rw [hc]; simp)
      have p2 : vval Ψ false = none :=
        (vval_spec Ψ false).resolve_right (by rw [← e1 true false, hc]; simp)
      rw [p1, p2, oor_none_left, oor_none_left] at h2
      exact ⟨p1.trans p2.symm, h2⟩
    · have p1 : hval Φ true = none :=
        (hval_spec Φ true).resolve_right (by rw [hc]; simp)
      have p2 : hval Ψ true = none :=
        (hval_spec Ψ true).resolve_right (by rw [← e1 true false, hc]; simp)
      rw [p1, p2, oor_none_right, oor_none_right] at h2
      exact ⟨h2, p1.trans p2.symm⟩
  have Hh : ∀ a, Φ.hor a = Ψ.hor a := by
    intro a
    apply pf4_ext
    · funext b
      rw [Φ.hor_obj, Ψ.hor_obj, e1]
    · cases a
      · exact A.1
      · exact B.2
  have Hv : ∀ b, Φ.ver b = Ψ.ver b := by
    intro b
    apply pf4_ext
    · funext a
      rw [Φ.ver_obj, Ψ.ver_obj, e1]
    · cases b
      · exact B.1
      · exact A.2
  exact tv_ext D4 Φ Ψ h0 (funext Hh) (funext Hv)

theorem card_key : Nat.card ((Bool → Bool → Bool) × Option (Fin 20) × Option (Fin 20)) = 7056 := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  norm_num

section Final

variable {T : Type} [Bicategory.{0, 0} T]

open Classical in
noncomputable def topInd (t x : T) : Bool := decide (Nonempty (t ⟶ x))

open Classical in
noncomputable def d4v (t : T)
    (g : {x : T // ¬ Nonempty (t ⟶ x)} × {x : T // Nonempty (t ⟶ x)} → Fin 20) (a b : T) :
    Option (Fin 20) :=
  if h : ¬ Nonempty (t ⟶ a) ∧ Nonempty (t ⟶ b) then some (g (⟨a, h.1⟩, ⟨b, h.2⟩)) else none

open Classical in
theorem d4v_spec (t : T)
    (g : {x : T // ¬ Nonempty (t ⟶ x)} × {x : T // Nonempty (t ⟶ x)} → Fin 20) (a b : T) :
    d4v t g a b = none ∨ (topInd t a = false ∧ topInd t b = true) := by
  unfold d4v
  by_cases h : ¬ Nonempty (t ⟶ a) ∧ Nonempty (t ⟶ b)
  · exact Or.inr ⟨decide_eq_false h.1, decide_eq_true h.2⟩
  · rw [dif_neg h]
    exact Or.inl rfl

noncomputable def d4map (t : T)
    (g : {x : T // ¬ Nonempty (t ⟶ x)} × {x : T // Nonempty (t ⟶ x)} → Fin 20) (a b : T) :
    D4.S (topInd t a) (topInd t b) :=
  ⟨d4v t g a b, d4v_spec t g a b⟩

theorem d4map_val (t : T)
    (g : {x : T // ¬ Nonempty (t ⟶ x)} × {x : T // Nonempty (t ⟶ x)} → Fin 20)
    (n : {x : T // ¬ Nonempty (t ⟶ x)}) (m : {x : T // Nonempty (t ⟶ x)}) :
    Subtype.val (d4map t g n.1 m.1) = some (g (n, m)) := by
  show d4v t g n.1 m.1 = some (g (n, m))
  unfold d4v
  rw [dif_pos ⟨n.2, m.2⟩]

theorem final_count (hT : Rep T) [Finite T] (h4 : 4 ≤ Nat.card T) (t : T)
    (ht : ∀ x, Nonempty (x ⟶ t)) (x0 : T) (hx0 : ¬ Nonempty (t ⟶ x0)) : False := by
  classical
  obtain ⟨e⟩ := hT (IC D4)
  have hNM : Nat.card {x : T // Nonempty (t ⟶ x)} + Nat.card {x : T // ¬ Nonempty (t ⟶ x)} =
      Nat.card T := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  haveI : Nonempty {x : T // ¬ Nonempty (t ⟶ x)} := ⟨⟨x0, hx0⟩⟩
  haveI : Nonempty {x : T // Nonempty (t ⟶ x)} := ⟨⟨t, ⟨𝟙 t⟩⟩⟩
  have hN := Nat.card_pos (α := {x : T // ¬ Nonempty (t ⟶ x)})
  have hM := Nat.card_pos (α := {x : T // Nonempty (t ⟶ x)})
  obtain ⟨n', hn'⟩ : ∃ n', Nat.card {x : T // ¬ Nonempty (t ⟶ x)} = n' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hN).symm⟩
  obtain ⟨m', hm'⟩ : ∃ m', Nat.card {x : T // Nonempty (t ⟶ x)} = m' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hM).symm⟩
  have h3 : 3 ≤ Nat.card {x : T // ¬ Nonempty (t ⟶ x)} * Nat.card {x : T // Nonempty (t ⟶ x)} := by
    rw [hn', hm']
    rw [hn', hm'] at hNM
    nlinarith
  let G : ({x : T // ¬ Nonempty (t ⟶ x)} × {x : T // Nonempty (t ⟶ x)} → Fin 20) →
      (Bool → Bool → Bool) × Option (Fin 20) × Option (Fin 20) :=
    fun g => keyTV (e (mkPF D4 (topInd t) (fun a b _ => d4map t g a b)))
  have hG : Function.Injective G := by
    intro g g' h
    have h1 := e.injective (keyTV_inj h)
    funext nm
    obtain ⟨n, m⟩ := nm
    obtain ⟨f⟩ : Nonempty (n.1 ⟶ m.1) := by
      obtain ⟨u⟩ := ht n.1
      obtain ⟨v⟩ := m.2
      exact ⟨u ≫ v⟩
    have h2 := congrArg (fun F : Pseudofunctor T (IC D4) => Subtype.val (F.map f)) h1
    have h3 : Subtype.val (d4map t g n.1 m.1) = Subtype.val (d4map t g' n.1 m.1) := h2
    rw [d4map_val, d4map_val] at h3
    exact Option.some.inj h3
  have hle := Nat.card_le_card_of_injective G hG
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, card_key] at hle
  have h8 : 20 ^ 3 ≤ 20 ^ (Nat.card {x : T // ¬ Nonempty (t ⟶ x)} *
      Nat.card {x : T // Nonempty (t ⟶ x)}) := Nat.pow_le_pow_right (by norm_num) h3
  have := h8.trans hle
  norm_num at this

theorem final (hT : Rep T) : False := by
  haveI := fin_T hT
  have h4 := card_T hT
  have h6 := card_up_ge hT
  haveI : Nonempty T := by
    have : 0 < Nat.card T := by omega
    exact (Nat.card_pos_iff.1 this).1
  obtain ⟨t, ht⟩ := exists_top (directed hT h6)
  obtain ⟨x0, hx0⟩ := not_all_eq ht h6
  exact final_count hT h4 t ht x0 hx0

end Final

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_163397.main := by
  rintro ⟨T, _, hT⟩
  exact Sol.final hT
