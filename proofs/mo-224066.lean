import OMAStatements.S_mo_224066
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DefEqTransformations

namespace Sol

open OMA.S_mo_224066

noncomputable section

variable {A : Type} [CommRing A]

-- Additive group and module structure on carriers

/-- An additive commutative group built from its operations. -/
abbrev mkACG (X : Type) (z : X) (ad : X → X → X) (ng : X → X)
    (h1 : ∀ x y w, ad (ad x y) w = ad x (ad y w)) (h2 : ∀ x, ad z x = x)
    (h3 : ∀ x, ad x z = x) (h4 : ∀ x, ad (ng x) x = z) (h5 : ∀ x y, ad x y = ad y x) :
    AddCommGroup X where
  add := ad
  zero := z
  neg := ng
  add_assoc := h1
  zero_add := h2
  add_zero := h3
  neg_add_cancel := h4
  add_comm := h5
  nsmul := fun n x => @nsmulRec X ⟨z⟩ ⟨ad⟩ n x
  zsmul := fun n x => @zsmulRec X ⟨z⟩ ⟨ad⟩ ⟨ng⟩ (@nsmulRec X ⟨z⟩ ⟨ad⟩) n x

instance instACG (M : AModule A) : AddCommGroup M.carrier :=
  mkACG M.carrier M.zero M.add M.neg M.add_assoc M.zero_add M.add_zero M.add_left_neg M.add_comm

theorem am_eq_zero (M : AModule A) {x : M.carrier} (h : M.add x x = x) : x = M.zero := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2

instance instMod (M : AModule A) : Module A M.carrier where
  smul := M.smul
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_zero a := by
    show M.smul a M.zero = M.zero
    exact am_eq_zero M (by rw [← M.smul_add, M.zero_add])
  smul_add := M.smul_add
  add_smul := M.add_smul
  zero_smul x := by
    show M.smul 0 x = M.zero
    exact am_eq_zero M (by rw [← M.add_smul, add_zero])

theorem am_add (M : AModule A) (x y : M.carrier) : M.add x y = x + y := rfl
theorem am_neg (M : AModule A) (x : M.carrier) : M.neg x = -x := rfl
theorem am_smul (M : AModule A) (a : A) (x : M.carrier) : M.smul a x = a • x := rfl
theorem am_zero (M : AModule A) : M.zero = (0 : M.carrier) := rfl

-- Linear maps

theorem alin_add {M N : AModule A} (f : ALinearMap M N) (x y : M.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

theorem alin_smul {M N : AModule A} (f : ALinearMap M N) (a : A) (x : M.carrier) :
    f.toFun (a • x) = a • f.toFun x := f.map_smul a x

def alin {M N : AModule A} (f : ALinearMap M N) : M.carrier →+ N.carrier :=
  AddMonoidHom.mk' f.toFun (alin_add f)

theorem alin_neg {M N : AModule A} (f : ALinearMap M N) (x : M.carrier) :
    f.toFun (-x) = -f.toFun x := map_neg (alin f) x

theorem alin_sub {M N : AModule A} (f : ALinearMap M N) (x y : M.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := map_sub (alin f) x y

theorem alin_ext {M N : AModule A} {f g : ALinearMap M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  obtain ⟨f, hf1, hf2⟩ := f
  obtain ⟨g, hg1, hg2⟩ := g
  have e : f = g := funext h
  subst e
  rfl

def idLin (M : AModule A) : ALinearMap M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def smulH (M : AModule A) (a : A) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (fun x => a • x) (smul_add a)

-- List sums

theorem hom_list_sum {X Y ι : Type} [AddCommGroup X] [AddCommGroup Y] (F : X →+ Y) (L : List ι)
    (g : ι → X) (h : ι → Y) (hgh : ∀ i, F (g i) = h i) : F (L.map g).sum = (L.map h).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, map_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, map_add, hgh, ih]

theorem sum_smul_list {X ι : Type} [AddCommGroup X] [Module A X] (L : List ι) (c : ι → A)
    (x : X) : (L.map (fun i => c i • x)).sum = (L.map c).sum • x := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, zero_smul]
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, add_smul]

theorem list_sum_add {X ι : Type} [AddCommGroup X] (L : List ι) (f g : ι → X) :
    (L.map (fun i => f i + g i)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, add_zero]
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem modSum_eq (M : AModule A) (L : List M.carrier) : modSum M L = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => exact (congrArg (M.add x) ih).trans List.sum_cons.symm

-- The tensor product

section Tensor

variable {M N : AModule A}

def tzero : ATensor M N := Quot.mk _ FreeTensor.zero

def tmk (x : FreeTensor M N) : ATensor M N := Quot.mk _ x

theorem t_add_assoc (x y z : ATensor M N) : tadd (tadd x y) z = tadd x (tadd y z) := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  obtain ⟨c, rfl⟩ := Quot.exists_rep z
  exact Quot.sound (TensorRel.add_assoc a b c)

theorem t_zero_add (x : ATensor M N) : tadd tzero x = x := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  exact Quot.sound (TensorRel.zero_add a)

theorem t_add_zero (x : ATensor M N) : tadd x tzero = x := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  exact Quot.sound (TensorRel.add_zero a)

theorem t_neg_add (x : ATensor M N) : tadd (tneg x) x = tzero := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  exact Quot.sound (TensorRel.add_left_neg a)

theorem t_add_comm (x y : ATensor M N) : tadd x y = tadd y x := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  exact Quot.sound (TensorRel.add_comm a b)

instance tACG : AddCommGroup (ATensor M N) :=
  mkACG (ATensor M N) tzero tadd tneg t_add_assoc t_zero_add t_add_zero t_neg_add t_add_comm

variable {T : Type} [AddCommGroup T]

def freeEval (f : M.carrier → N.carrier → T) : FreeTensor M N → T
  | .zero => 0
  | .pure m n => f m n
  | .add x y => freeEval f x + freeEval f y
  | .neg x => -freeEval f x

theorem freeEval_rel (f : M.carrier → N.carrier → T)
    (hl : ∀ (m₁ m₂ : M.carrier) (n : N.carrier), f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (hr : ∀ (m : M.carrier) (n₁ n₂ : N.carrier), f m (n₁ + n₂) = f m n₁ + f m n₂)
    (hs : ∀ (a : A) (m : M.carrier) (n : N.carrier), f (a • m) n = f m (a • n))
    {x y : FreeTensor M N} (h : TensorRel M N x y) : freeEval f x = freeEval f y := by
  induction h with
  | add_assoc a b c => exact add_assoc (freeEval f a) (freeEval f b) (freeEval f c)
  | zero_add a => exact zero_add (freeEval f a)
  | add_zero a => exact add_zero (freeEval f a)
  | add_left_neg a => exact neg_add_cancel (freeEval f a)
  | add_comm a b => exact add_comm (freeEval f a) (freeEval f b)
  | @add_congr_left a₁ a₂ b _ ih => exact congrArg (· + freeEval f b) ih
  | @add_congr_right a b₁ b₂ _ ih => exact congrArg (freeEval f a + ·) ih
  | @neg_congr a₁ a₂ _ ih => exact congrArg Neg.neg ih
  | pure_add_left m₁ m₂ n => exact hl m₁ m₂ n
  | pure_add_right m n₁ n₂ => exact hr m n₁ n₂
  | pure_smul a m n => exact hs a m n

/-- The additive map out of the tensor product induced by a biadditive balanced map. -/
def tlift (f : M.carrier → N.carrier → T)
    (hl : ∀ (m₁ m₂ : M.carrier) (n : N.carrier), f (m₁ + m₂) n = f m₁ n + f m₂ n)
    (hr : ∀ (m : M.carrier) (n₁ n₂ : N.carrier), f m (n₁ + n₂) = f m n₁ + f m n₂)
    (hs : ∀ (a : A) (m : M.carrier) (n : N.carrier), f (a • m) n = f m (a • n)) :
    ATensor M N →+ T where
  toFun := @Quot.lift _ (TensorRel M N) _ (freeEval f) (fun _ _ h => freeEval_rel f hl hr hs h)
  map_zero' := rfl
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    rfl

theorem thom_ext {F G : ATensor M N →+ T} (h : ∀ m n, F (pureT m n) = G (pureT m n))
    (t : ATensor M N) : F t = G t := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep t
  induction a with
  | zero => exact (map_zero F).trans (map_zero G).symm
  | pure m n => exact h m n
  | add x y ihx ihy =>
    exact (map_add F (tmk x) (tmk y)).trans
      ((congrArg₂ (· + ·) ihx ihy).trans (map_add G (tmk x) (tmk y)).symm)
  | neg x ih =>
    exact (map_neg F (tmk x)).trans ((congrArg Neg.neg ih).trans (map_neg G (tmk x)).symm)

theorem pure_add_l (m₁ m₂ : M.carrier) (n : N.carrier) :
    pureT (m₁ + m₂) n = pureT m₁ n + pureT m₂ n :=
  Quot.sound (TensorRel.pure_add_left m₁ m₂ n)

theorem pure_add_r (m : M.carrier) (n₁ n₂ : N.carrier) :
    pureT m (n₁ + n₂) = pureT m n₁ + pureT m n₂ :=
  Quot.sound (TensorRel.pure_add_right m n₁ n₂)

theorem pure_smul_l (a : A) (m : M.carrier) (n : N.carrier) :
    pureT (a • m) n = pureT m (a • n) :=
  Quot.sound (TensorRel.pure_smul a m n)

def pureL (n : N.carrier) : M.carrier →+ ATensor M N :=
  AddMonoidHom.mk' (fun m => pureT m n) (fun a b => pure_add_l a b n)

def pureR (m : M.carrier) : N.carrier →+ ATensor M N :=
  AddMonoidHom.mk' (fun n => pureT m n) (fun a b => pure_add_r m a b)

theorem pure_sub_l (m₁ m₂ : M.carrier) (n : N.carrier) :
    pureT (m₁ - m₂) n = pureT m₁ n - pureT m₂ n := map_sub (pureL (M := M) n) m₁ m₂

theorem pure_sub_r (m : M.carrier) (n₁ n₂ : N.carrier) :
    pureT m (n₁ - n₂) = pureT m n₁ - pureT m n₂ := map_sub (pureR (N := N) m) n₁ n₂

def tsmulHom (a : A) : ATensor M N →+ ATensor M N :=
  tlift (fun m n => pureT (a • m) n)
    (fun m₁ m₂ n => (congrArg (fun x => pureT x n) (smul_add a m₁ m₂)).trans (pure_add_l _ _ n))
    (fun m n₁ n₂ => pure_add_r _ _ _)
    (fun b m n => (congrArg (fun x => pureT x n) (smul_comm a b m)).trans
      (pure_smul_l b (a • m) n))

theorem tsmul_pure (a : A) (m : M.carrier) (n : N.carrier) :
    tsmulHom a (pureT m n) = pureT (a • m) n := rfl

end Tensor

/-- The tensor product as a module. -/
abbrev tmod (M N : AModule A) : AModule A where
  carrier := ATensor M N
  zero := tzero
  add := tadd
  neg := tneg
  smul a t := tsmulHom a t
  add_assoc := t_add_assoc
  zero_add := t_zero_add
  add_zero := t_add_zero
  add_left_neg := t_neg_add
  add_comm := t_add_comm
  smul_add a x y := map_add (tsmulHom a) x y
  add_smul a b x := thom_ext (F := tsmulHom (a + b)) (G := tsmulHom a + tsmulHom b)
    (fun m n => by simp only [AddMonoidHom.add_apply, tsmul_pure, add_smul, pure_add_l]) x
  mul_smul a b x := thom_ext (F := tsmulHom (a * b)) (G := (tsmulHom a).comp (tsmulHom b))
    (fun m n => congrArg (fun y => pureT y n) (mul_smul a b m)) x
  one_smul x := thom_ext (F := tsmulHom 1) (G := AddMonoidHom.id _)
    (fun m n => congrArg (fun y => pureT y n) (one_smul A m)) x

instance tMod (M N : AModule A) : Module A (ATensor M N) := instMod (tmod M N)

-- Maps between tensor products

def tmap {M₁ M₂ N₁ N₂ : AModule A} (f : ALinearMap M₁ M₂) (g : ALinearMap N₁ N₂) :
    ATensor M₁ N₁ →+ ATensor M₂ N₂ :=
  tlift (fun m n => pureT (f.toFun m) (g.toFun n))
    (fun m₁ m₂ n => by simp only [alin_add, pure_add_l])
    (fun m n₁ n₂ => by simp only [alin_add, pure_add_r])
    (fun a m n => by simp only [alin_smul, pure_smul_l])

theorem tmap_pure {M₁ M₂ N₁ N₂ : AModule A} (f : ALinearMap M₁ M₂) (g : ALinearMap N₁ N₂)
    (m : M₁.carrier) (n : N₁.carrier) : tmap f g (pureT m n) = pureT (f.toFun m) (g.toFun n) :=
  rfl

def swapT (M N : AModule A) : ATensor M N →+ ATensor N M :=
  tlift (fun m n => pureT n m)
    (fun m₁ m₂ n => pure_add_r n m₁ m₂)
    (fun m n₁ n₂ => pure_add_l n₁ n₂ m)
    (fun a m n => (pure_smul_l a n m).symm)

theorem swap_pure (M N : AModule A) (m : M.carrier) (n : N.carrier) :
    swapT M N (pureT m n) = pureT n m := rfl

theorem swap_swap {M N : AModule A} (t : ATensor M N) : swapT N M (swapT M N t) = t :=
  thom_ext (F := (swapT N M).comp (swapT M N)) (G := AddMonoidHom.id _) (fun _ _ => rfl) t

section Assoc

variable {M N P : AModule A}

theorem pure_add_rT (m : M.carrier) (x y : ATensor N P) :
    pureT (N := tmod N P) m (x + y) = pureT (N := tmod N P) m x + pureT (N := tmod N P) m y :=
  pure_add_r (N := tmod N P) m x y

theorem pure_add_lT (x y : ATensor M N) (p : P.carrier) :
    pureT (M := tmod M N) (x + y) p = pureT (M := tmod M N) x p + pureT (M := tmod M N) y p :=
  pure_add_l (M := tmod M N) x y p

theorem thom_ext2 {T : Type} [AddCommGroup T] {F G : ATensor (tmod M N) P →+ T}
    (h : ∀ (m : M.carrier) (n : N.carrier) (p : P.carrier),
      F (pureT (M := tmod M N) (pureT m n) p) = G (pureT (M := tmod M N) (pureT m n) p))
    (t : ATensor (tmod M N) P) : F t = G t :=
  thom_ext (fun x p => thom_ext (F := F.comp (pureL (M := tmod M N) p))
    (G := G.comp (pureL (M := tmod M N) p)) (fun m n => h m n p) x) t

theorem thom_ext2' {T : Type} [AddCommGroup T] {F G : ATensor M (tmod N P) →+ T}
    (h : ∀ (m : M.carrier) (n : N.carrier) (p : P.carrier),
      F (pureT (N := tmod N P) m (pureT n p)) = G (pureT (N := tmod N P) m (pureT n p)))
    (t : ATensor M (tmod N P)) : F t = G t :=
  thom_ext (fun m x => thom_ext (F := F.comp (pureR (N := tmod N P) m))
    (G := G.comp (pureR (N := tmod N P) m)) (fun n p => h m n p) x) t

end Assoc

def asIn (M N P : AModule A) (p : P.carrier) : ATensor M N →+ ATensor M (tmod N P) :=
  tlift (fun m n => pureT (N := tmod N P) m (pureT n p))
    (fun m₁ m₂ n => pure_add_l (N := tmod N P) m₁ m₂ (pureT n p))
    (fun m n₁ n₂ => (congrArg (pureT (N := tmod N P) m) (pure_add_l n₁ n₂ p)).trans
      (pure_add_rT m _ _))
    (fun a m n => pure_smul_l (N := tmod N P) a m (pureT n p))

theorem asIn_pure (M N P : AModule A) (p : P.carrier) (m : M.carrier) (n : N.carrier) :
    asIn M N P p (pureT m n) = pureT (N := tmod N P) m (pureT n p) := rfl

def asFwd (M N P : AModule A) : ATensor (tmod M N) P →+ ATensor M (tmod N P) :=
  tlift (M := tmod M N) (fun x p => asIn M N P p x)
    (fun x y p => map_add (asIn M N P p) x y)
    (fun x p₁ p₂ => thom_ext (F := asIn M N P (p₁ + p₂)) (G := asIn M N P p₁ + asIn M N P p₂)
      (fun m n => (congrArg (pureT (N := tmod N P) m) (pure_add_r n p₁ p₂)).trans
        (pure_add_rT m _ _)) x)
    (fun a x p => thom_ext (F := (asIn M N P p).comp (tsmulHom a)) (G := asIn M N P (a • p))
      (fun m n => (pure_smul_l (N := tmod N P) a m (pureT n p)).trans
        (congrArg (pureT (N := tmod N P) m) (pure_smul_l a n p))) x)

theorem asFwd_pure (M N P : AModule A) (x : ATensor M N) (p : P.carrier) :
    asFwd M N P (pureT (M := tmod M N) x p) = asIn M N P p x := rfl

def asIn' (M N P : AModule A) (m : M.carrier) : ATensor N P →+ ATensor (tmod M N) P :=
  tlift (fun n p => pureT (M := tmod M N) (pureT m n) p)
    (fun n₁ n₂ p => (congrArg (fun x => pureT (M := tmod M N) (N := P) x p)
      (pure_add_r m n₁ n₂)).trans (pure_add_lT _ _ p))
    (fun n p₁ p₂ => pure_add_r (M := tmod M N) (pureT m n) p₁ p₂)
    (fun a n p => (congrArg (fun x => pureT (M := tmod M N) (N := P) x p)
      (pure_smul_l a m n).symm).trans (pure_smul_l (M := tmod M N) a (pureT m n) p))

def asBwd (M N P : AModule A) : ATensor M (tmod N P) →+ ATensor (tmod M N) P :=
  tlift (N := tmod N P) (fun m x => asIn' M N P m x)
    (fun m₁ m₂ x => thom_ext (F := asIn' M N P (m₁ + m₂)) (G := asIn' M N P m₁ + asIn' M N P m₂)
      (fun n p => (congrArg (fun y => pureT (M := tmod M N) (N := P) y p)
        (pure_add_l m₁ m₂ n)).trans (pure_add_lT _ _ p)) x)
    (fun m x y => map_add (asIn' M N P m) x y)
    (fun a m x => thom_ext (F := asIn' M N P (a • m)) (G := (asIn' M N P m).comp (tsmulHom a))
      (fun n p => congrArg (fun y => pureT (M := tmod M N) (N := P) y p) (pure_smul_l a m n)) x)

theorem asBwd_asFwd (M N P : AModule A) (t : ATensor (tmod M N) P) :
    asBwd M N P (asFwd M N P t) = t :=
  thom_ext2 (F := (asBwd M N P).comp (asFwd M N P)) (G := AddMonoidHom.id _)
    (fun _ _ _ => rfl) t

theorem asFwd_asBwd (M N P : AModule A) (t : ATensor M (tmod N P)) :
    asFwd M N P (asBwd M N P t) = t :=
  thom_ext2' (F := (asFwd M N P).comp (asBwd M N P)) (G := AddMonoidHom.id _)
    (fun _ _ _ => rfl) t

-- Left modules

section Left

variable {lr : LieRinehart A}

theorem lact_add_l (M : LeftDMod lr) (ξ ζ : lr.carrier) (m : M.carrier) :
    M.act (lr.add ξ ζ) m = M.act ξ m + M.act ζ m := M.act_add_left ξ ζ m

theorem lact_add_r (M : LeftDMod lr) (ξ : lr.carrier) (m₁ m₂ : M.carrier) :
    M.act ξ (m₁ + m₂) = M.act ξ m₁ + M.act ξ m₂ := M.act_add_right ξ m₁ m₂

theorem lact_smul_l (M : LeftDMod lr) (a : A) (ξ : lr.carrier) (m : M.carrier) :
    M.act (lr.smul a ξ) m = a • M.act ξ m := M.act_smul_left a ξ m

theorem lact_smul_r (M : LeftDMod lr) (ξ : lr.carrier) (a : A) (m : M.carrier) :
    M.act ξ (a • m) = lr.anchor ξ a • m + a • M.act ξ m := M.act_smul_right ξ a m

theorem lact_bracket (M : LeftDMod lr) (ξ ζ : lr.carrier) (m : M.carrier) :
    M.act (lr.bracket ξ ζ) m = M.act ξ (M.act ζ m) - M.act ζ (M.act ξ m) := by
  rw [sub_eq_add_neg]
  exact M.act_bracket ξ ζ m

def lactHom (M : LeftDMod lr) (ξ : lr.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (fun m => M.act ξ m) (lact_add_r M ξ)

def tactHom (M N : LeftDMod lr) (ξ : lr.carrier) :
    ATensor M.toAModule N.toAModule →+ ATensor M.toAModule N.toAModule :=
  tlift (fun m n => pureT (M.act ξ m) n + pureT m (N.act ξ n))
    (fun m₁ m₂ n => by simp only [lact_add_r, pure_add_l]; abel)
    (fun m n₁ n₂ => by simp only [lact_add_r, pure_add_r]; abel)
    (fun a m n => by simp only [lact_smul_r, pure_add_l, pure_add_r, pure_smul_l]; abel)

theorem tact_pure (M N : LeftDMod lr) (ξ : lr.carrier) (m : M.carrier) (n : N.carrier) :
    tactHom M N ξ (pureT m n) = pureT (M.act ξ m) n + pureT m (N.act ξ n) := rfl

/-- The tensor product of left modules with the Leibniz action. -/
abbrev ltens (M N : LeftDMod lr) : LeftDMod lr where
  toAModule := tmod M.toAModule N.toAModule
  act ξ t := tactHom M N ξ t
  act_add_left ξ ζ t := thom_ext (F := tactHom M N (lr.add ξ ζ))
    (G := tactHom M N ξ + tactHom M N ζ)
    (fun m n => by
      simp only [AddMonoidHom.add_apply, tact_pure, lact_add_l, pure_add_l, pure_add_r]
      abel) t
  act_add_right ξ x y := map_add (tactHom M N ξ) x y
  act_smul_left a ξ t := thom_ext (F := tactHom M N (lr.smul a ξ))
    (G := (tsmulHom a).comp (tactHom M N ξ))
    (fun m n => by
      simp only [AddMonoidHom.comp_apply, tact_pure, tsmul_pure, map_add, lact_smul_l,
        pure_smul_l]) t
  act_smul_right ξ a t := thom_ext (F := (tactHom M N ξ).comp (tsmulHom a))
    (G := tsmulHom (lr.anchor ξ a) + (tsmulHom a).comp (tactHom M N ξ))
    (fun m n => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, tact_pure, tsmul_pure, map_add,
        lact_smul_r, pure_add_l, pure_add_r, pure_smul_l] <;>
      abel) t
  act_bracket ξ ζ t := thom_ext (F := tactHom M N (lr.bracket ξ ζ))
    (G := (tactHom M N ξ).comp (tactHom M N ζ) - (tactHom M N ζ).comp (tactHom M N ξ))
    (fun m n => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, tact_pure, map_add,
        lact_bracket, pure_sub_l, pure_sub_r]
      abel) t

def ltensMap {M₁ M₂ N₁ N₂ : LeftDMod lr} (f : LeftDModHom M₁ M₂) (g : LeftDModHom N₁ N₂) :
    LeftDModHom (ltens M₁ N₁) (ltens M₂ N₂) where
  toFun t := tmap f.toALinearMap g.toALinearMap t
  map_add x y := map_add (tmap f.toALinearMap g.toALinearMap) x y
  map_smul a x := thom_ext (F := (tmap f.toALinearMap g.toALinearMap).comp (tsmulHom a))
    (G := (tsmulHom a).comp (tmap f.toALinearMap g.toALinearMap))
    (fun m n => by simp only [AddMonoidHom.comp_apply, tsmul_pure, tmap_pure, alin_smul]) x
  map_act ξ x := thom_ext (F := (tmap f.toALinearMap g.toALinearMap).comp (tactHom M₁ N₁ ξ))
    (G := (tactHom M₂ N₂ ξ).comp (tmap f.toALinearMap g.toALinearMap))
    (fun m n => by
      simp only [AddMonoidHom.comp_apply, tact_pure, tmap_pure, map_add, f.map_act,
        g.map_act]) x

theorem ltensMap_id_of {M N : LeftDMod lr} (f : LeftDModHom M M) (g : LeftDModHom N N)
    (hf : ∀ x, f.toFun x = x) (hg : ∀ x, g.toFun x = x) (t : (ltens M N).carrier) :
    (ltensMap f g).toFun t = t :=
  thom_ext (F := tmap f.toALinearMap g.toALinearMap) (G := AddMonoidHom.id _)
    (fun m n => by
      show pureT (f.toFun m) (g.toFun n) = pureT m n
      rw [hf, hg]) t

theorem ltensMap_comp_of {M₁ M₂ M₃ N₁ N₂ N₃ : LeftDMod lr} (f₂ : LeftDModHom M₂ M₃)
    (f₁ : LeftDModHom M₁ M₂) (f₃ : LeftDModHom M₁ M₃) (g₂ : LeftDModHom N₂ N₃)
    (g₁ : LeftDModHom N₁ N₂) (g₃ : LeftDModHom N₁ N₃)
    (hf : ∀ x, f₃.toFun x = f₂.toFun (f₁.toFun x)) (hg : ∀ x, g₃.toFun x = g₂.toFun (g₁.toFun x))
    (t : (ltens M₁ N₁).carrier) :
    (ltensMap f₃ g₃).toFun t = (ltensMap f₂ g₂).toFun ((ltensMap f₁ g₁).toFun t) :=
  thom_ext (F := tmap f₃.toALinearMap g₃.toALinearMap)
    (G := (tmap f₂.toALinearMap g₂.toALinearMap).comp (tmap f₁.toALinearMap g₁.toALinearMap))
    (fun m n => by
      show pureT (f₃.toFun m) (g₃.toFun n) = pureT (f₂.toFun (f₁.toFun m)) (g₂.toFun (g₁.toFun n))
      rw [hf, hg]) t

theorem ltensMap_inv {M₁ M₂ N₁ N₂ : LeftDMod lr} (f : LeftDModHom M₁ M₂) (f' : LeftDModHom M₂ M₁)
    (g : LeftDModHom N₁ N₂) (g' : LeftDModHom N₂ N₁) (hf : ∀ x, f'.toFun (f.toFun x) = x)
    (hg : ∀ x, g'.toFun (g.toFun x) = x) (t : (ltens M₁ N₁).carrier) :
    (ltensMap f' g').toFun ((ltensMap f g).toFun t) = t :=
  thom_ext (F := (tmap f'.toALinearMap g'.toALinearMap).comp (tmap f.toALinearMap g.toALinearMap))
    (G := AddMonoidHom.id _)
    (fun m n => by
      show pureT (f'.toFun (f.toFun m)) (g'.toFun (g.toFun n)) = pureT m n
      rw [hf, hg]) t

-- Isomorphisms of left modules

def lmkIso {M N : LeftDMod lr} (f : LeftDModHom M N) (g : N.carrier → M.carrier)
    (h₁ : ∀ x, g (f.toFun x) = x) (h₂ : ∀ y, f.toFun (g y) = y) : LeftDModIso M N where
  toHom := f
  invHom :=
    { toFun := g
      map_add := fun x y => by
        have e : f.toFun (M.add (g x) (g y)) = N.add x y := by rw [f.map_add, h₂, h₂]
        rw [← e, h₁]
      map_smul := fun a x => by
        have e : f.toFun (M.smul a (g x)) = N.smul a x := by rw [f.map_smul, h₂]
        rw [← e, h₁]
      map_act := fun ξ y => by
        have e : f.toFun (M.act ξ (g y)) = N.act ξ y := by rw [f.map_act, h₂]
        rw [← e, h₁] }
  inv_to := h₁
  to_inv := h₂

def lrefl (M : LeftDMod lr) : LeftDModIso M M :=
  ⟨leftId M, leftId M, fun _ => rfl, fun _ => rfl⟩

def lsymm {M N : LeftDMod lr} (e : LeftDModIso M N) : LeftDModIso N M :=
  ⟨e.invHom, e.toHom, e.to_inv, e.inv_to⟩

def ltrans {M N P : LeftDMod lr} (e₁ : LeftDModIso M N) (e₂ : LeftDModIso N P) :
    LeftDModIso M P where
  toHom := leftComp e₂.toHom e₁.toHom
  invHom := leftComp e₁.invHom e₂.invHom
  inv_to m := by
    show e₁.invHom.toFun (e₂.invHom.toFun (e₂.toHom.toFun (e₁.toHom.toFun m))) = m
    rw [e₂.inv_to, e₁.inv_to]
  to_inv p := by
    show e₂.toHom.toFun (e₁.toHom.toFun (e₁.invHom.toFun (e₂.invHom.toFun p))) = p
    rw [e₁.to_inv, e₂.to_inv]

def ltensIso {M₁ M₂ N₁ N₂ : LeftDMod lr} (e₁ : LeftDModIso M₁ M₂) (e₂ : LeftDModIso N₁ N₂) :
    LeftDModIso (ltens M₁ N₁) (ltens M₂ N₂) where
  toHom := ltensMap e₁.toHom e₂.toHom
  invHom := ltensMap e₁.invHom e₂.invHom
  inv_to := ltensMap_inv _ _ _ _ e₁.inv_to e₂.inv_to
  to_inv := ltensMap_inv _ _ _ _ e₁.to_inv e₂.to_inv

-- Unitors, braiding and associator for left modules

def luFwd (M : LeftDMod lr) : ATensor (leftUnit lr).toAModule M.toAModule →+ M.carrier :=
  tlift (fun (a : A) m => a • m)
    (fun (a₁ a₂ : A) m => add_smul a₁ a₂ m)
    (fun (a : A) m₁ m₂ => smul_add a m₁ m₂)
    (fun (b a : A) m => by
      show (b * a) • m = a • b • m
      rw [mul_smul]
      exact smul_comm b a m)

def luHom (M : LeftDMod lr) : LeftDModHom (ltens (leftUnit lr) M) M where
  toFun t := luFwd M t
  map_add x y := map_add (luFwd M) x y
  map_smul a t := thom_ext (F := (luFwd M).comp (tsmulHom a)) (G := (smulH M.toAModule a).comp (luFwd M))
    (fun (b : A) m => by
      show (a * b) • m = a • b • m
      exact mul_smul a b m) t
  map_act ξ t := thom_ext (F := (luFwd M).comp (tactHom (leftUnit lr) M ξ))
    (G := (lactHom M ξ).comp (luFwd M))
    (fun (b : A) m => by
      show lr.anchor ξ b • m + b • M.act ξ m = M.act ξ (b • m)
      rw [lact_smul_r]) t

theorem lu_left (M : LeftDMod lr) (t : (ltens (leftUnit lr) M).carrier) :
    pureT (M := (leftUnit lr).toAModule) (1 : A) (luFwd M t) = t :=
  thom_ext (F := (pureR (M := (leftUnit lr).toAModule) (N := M.toAModule) (1 : A)).comp (luFwd M))
    (G := AddMonoidHom.id _)
    (fun (b : A) m => (pure_smul_l (M := (leftUnit lr).toAModule) b (1 : A) m).symm.trans
      (congrArg (fun x => pureT (M := (leftUnit lr).toAModule) (N := M.toAModule) x m)
        (mul_one b))) t

theorem lu_right (M : LeftDMod lr) (m : M.carrier) :
    luFwd M (pureT (M := (leftUnit lr).toAModule) (1 : A) m) = m := one_smul A m

def lunitor (M : LeftDMod lr) : LeftDModIso (ltens (leftUnit lr) M) M :=
  lmkIso (luHom M) (fun m => pureT (M := (leftUnit lr).toAModule) (1 : A) m) (lu_left M)
    (lu_right M)

def ruFwd (M : LeftDMod lr) : ATensor M.toAModule (leftUnit lr).toAModule →+ M.carrier :=
  tlift (fun m (a : A) => a • m)
    (fun m₁ m₂ (a : A) => smul_add a m₁ m₂)
    (fun m (a₁ a₂ : A) => add_smul a₁ a₂ m)
    (fun (b : A) m (a : A) => by
      show a • b • m = (b * a) • m
      rw [mul_smul]
      exact smul_comm a b m)

def ruHom (M : LeftDMod lr) : LeftDModHom (ltens M (leftUnit lr)) M where
  toFun t := ruFwd M t
  map_add x y := map_add (ruFwd M) x y
  map_smul a t := thom_ext (F := (ruFwd M).comp (tsmulHom a)) (G := (smulH M.toAModule a).comp (ruFwd M))
    (fun m (b : A) => by
      show b • a • m = a • b • m
      exact smul_comm b a m) t
  map_act ξ t := thom_ext (F := (ruFwd M).comp (tactHom M (leftUnit lr) ξ))
    (G := (lactHom M ξ).comp (ruFwd M))
    (fun m (b : A) => by
      show b • M.act ξ m + lr.anchor ξ b • m = M.act ξ (b • m)
      rw [lact_smul_r]
      exact add_comm _ _) t

theorem ru_left (M : LeftDMod lr) (t : (ltens M (leftUnit lr)).carrier) :
    pureT (N := (leftUnit lr).toAModule) (ruFwd M t) (1 : A) = t :=
  thom_ext (F := (pureL (M := M.toAModule) (N := (leftUnit lr).toAModule) (1 : A)).comp (ruFwd M))
    (G := AddMonoidHom.id _)
    (fun m (b : A) => (pure_smul_l (N := (leftUnit lr).toAModule) b m (1 : A)).trans
      (congrArg (pureT (M := M.toAModule) (N := (leftUnit lr).toAModule) m) (mul_one b))) t

theorem ru_right (M : LeftDMod lr) (m : M.carrier) :
    ruFwd M (pureT (N := (leftUnit lr).toAModule) m (1 : A)) = m := one_smul A m

def runitor (M : LeftDMod lr) : LeftDModIso (ltens M (leftUnit lr)) M :=
  lmkIso (ruHom M) (fun m => pureT (N := (leftUnit lr).toAModule) m (1 : A)) (ru_left M)
    (ru_right M)

def lbraidHom (M N : LeftDMod lr) : LeftDModHom (ltens M N) (ltens N M) where
  toFun t := swapT M.toAModule N.toAModule t
  map_add x y := map_add (swapT M.toAModule N.toAModule) x y
  map_smul a t := thom_ext (F := (swapT M.toAModule N.toAModule).comp (tsmulHom a))
    (G := (tsmulHom a).comp (swapT M.toAModule N.toAModule))
    (fun m n => (pure_smul_l a n m).symm) t
  map_act ξ t := thom_ext (F := (swapT M.toAModule N.toAModule).comp (tactHom M N ξ))
    (G := (tactHom N M ξ).comp (swapT M.toAModule N.toAModule))
    (fun m n => by
      simp only [AddMonoidHom.comp_apply, tact_pure, map_add, swap_pure]
      abel) t

def lbraid (M N : LeftDMod lr) : LeftDModIso (ltens M N) (ltens N M) where
  toHom := lbraidHom M N
  invHom := lbraidHom N M
  inv_to x := swap_swap x
  to_inv x := swap_swap x

def lassocHom (M N P : LeftDMod lr) : LeftDModHom (ltens (ltens M N) P) (ltens M (ltens N P)) where
  toFun t := asFwd M.toAModule N.toAModule P.toAModule t
  map_add x y := map_add (asFwd M.toAModule N.toAModule P.toAModule) x y
  map_smul a t := thom_ext2 (F := (asFwd M.toAModule N.toAModule P.toAModule).comp (tsmulHom a))
    (G := (tsmulHom a).comp (asFwd M.toAModule N.toAModule P.toAModule))
    (fun _ _ _ => rfl) t
  map_act ξ t := thom_ext2
    (F := (asFwd M.toAModule N.toAModule P.toAModule).comp (tactHom (ltens M N) P ξ))
    (G := (tactHom M (ltens N P) ξ).comp (asFwd M.toAModule N.toAModule P.toAModule))
    (fun m n p => by
      show (pureT (N := tmod N.toAModule P.toAModule) (M.act ξ m) (pureT n p) +
          pureT (N := tmod N.toAModule P.toAModule) m (pureT (N.act ξ n) p)) +
          pureT (N := tmod N.toAModule P.toAModule) m (pureT n (P.act ξ p)) =
        pureT (N := tmod N.toAModule P.toAModule) (M.act ξ m) (pureT n p) +
          pureT (N := tmod N.toAModule P.toAModule) m (pureT (N.act ξ n) p + pureT n (P.act ξ p))
      rw [pure_add_r]
      exact add_assoc _ _ _) t

def lassoc (M N P : LeftDMod lr) : LeftDModIso (ltens (ltens M N) P) (ltens M (ltens N P)) :=
  lmkIso (lassocHom M N P) (fun t => asBwd M.toAModule N.toAModule P.toAModule t)
    (asBwd_asFwd M.toAModule N.toAModule P.toAModule)
    (asFwd_asBwd M.toAModule N.toAModule P.toAModule)

/-- The symmetric monoidal structure on left modules. -/
def myLT : LeftTensorStructure lr where
  tensorObj := ltens
  tensorCarrier _ _ := rfl
  tensorAct_pure _ _ _ _ _ := rfl
  tensorMap f g := ltensMap f g
  tensorMap_id M N x := ltensMap_id_of (leftId M) (leftId N) (fun _ => rfl) (fun _ => rfl) x
  tensorMap_comp f₂ f₁ g₂ g₁ x :=
    ltensMap_comp_of f₂ f₁ (leftComp f₂ f₁) g₂ g₁ (leftComp g₂ g₁) (fun _ => rfl) (fun _ => rfl) x
  assoc M N P := lassoc M N P
  leftUnitor M := lunitor M
  rightUnitor M := runitor M
  braiding M N := lbraid M N
  braiding_symm _ _ x := swap_swap x

-- Right modules

theorem ract_add_l (R : RightDMod lr) (r₁ r₂ : R.carrier) (ξ : lr.carrier) :
    R.ract (r₁ + r₂) ξ = R.ract r₁ ξ + R.ract r₂ ξ := R.ract_add_left r₁ r₂ ξ

theorem ract_add_r (R : RightDMod lr) (r : R.carrier) (ξ ζ : lr.carrier) :
    R.ract r (lr.add ξ ζ) = R.ract r ξ + R.ract r ζ := R.ract_add_right r ξ ζ

theorem ract_smul_r (R : RightDMod lr) (r : R.carrier) (a : A) (ξ : lr.carrier) :
    R.ract r (lr.smul a ξ) = R.ract (a • r) ξ := R.ract_smul_right r a ξ

theorem ract_smul_l (R : RightDMod lr) (a : A) (r : R.carrier) (ξ : lr.carrier) :
    R.ract (a • r) ξ = a • R.ract r ξ - lr.anchor ξ a • r := by
  rw [sub_eq_add_neg]
  exact R.ract_smul_left a r ξ

theorem ract_bracket' (R : RightDMod lr) (r : R.carrier) (ξ ζ : lr.carrier) :
    R.ract r (lr.bracket ξ ζ) = R.ract (R.ract r ξ) ζ - R.ract (R.ract r ζ) ξ := by
  rw [sub_eq_add_neg]
  exact R.ract_bracket r ξ ζ

def ractHom (R : RightDMod lr) (ξ : lr.carrier) : R.carrier →+ R.carrier :=
  AddMonoidHom.mk' (fun r => R.ract r ξ) (fun x y => ract_add_l R x y ξ)

theorem ractHom_apply (R : RightDMod lr) (ξ : lr.carrier) (r : R.carrier) :
    ractHom R ξ r = R.ract r ξ := rfl

theorem ract_sub_l (R : RightDMod lr) (r₁ r₂ : R.carrier) (ξ : lr.carrier) :
    R.ract (r₁ - r₂) ξ = R.ract r₁ ξ - R.ract r₂ ξ := map_sub (ractHom R ξ) r₁ r₂

def rmkIso {R₁ R₂ : RightDMod lr} (f : RightDModHom R₁ R₂) (g : R₂.carrier → R₁.carrier)
    (h₁ : ∀ x, g (f.toFun x) = x) (h₂ : ∀ y, f.toFun (g y) = y) : RightDModIso R₁ R₂ where
  toHom := f
  invHom :=
    { toFun := g
      map_add := fun x y => by
        have e : f.toFun (R₁.add (g x) (g y)) = R₂.add x y := by rw [f.map_add, h₂, h₂]
        rw [← e, h₁]
      map_smul := fun a x => by
        have e : f.toFun (R₁.smul a (g x)) = R₂.smul a x := by rw [f.map_smul, h₂]
        rw [← e, h₁]
      map_ract := fun y ξ => by
        have e : f.toFun (R₁.ract (g y) ξ) = R₂.ract y ξ := by rw [f.map_ract, h₂]
        rw [← e, h₁] }
  inv_to := h₁
  to_inv := h₂

def rsymm {R₁ R₂ : RightDMod lr} (e : RightDModIso R₁ R₂) : RightDModIso R₂ R₁ :=
  ⟨e.invHom, e.toHom, e.to_inv, e.inv_to⟩

def rtrans {R₁ R₂ R₃ : RightDMod lr} (e₁ : RightDModIso R₁ R₂) (e₂ : RightDModIso R₂ R₃) :
    RightDModIso R₁ R₃ where
  toHom := rightComp e₂.toHom e₁.toHom
  invHom := rightComp e₁.invHom e₂.invHom
  inv_to r := by
    show e₁.invHom.toFun (e₂.invHom.toFun (e₂.toHom.toFun (e₁.toHom.toFun r))) = r
    rw [e₂.inv_to, e₁.inv_to]
  to_inv r := by
    show e₂.toHom.toFun (e₁.toHom.toFun (e₁.invHom.toFun (e₂.invHom.toFun r))) = r
    rw [e₁.to_inv, e₂.to_inv]

-- Side changing

variable (cb : CanonicalBundle lr)

theorem ev_add_r (α : cb.omegaInv.carrier) (η₁ η₂ : cb.omega.carrier) :
    cb.ev α (η₁ + η₂) = cb.ev α η₁ + cb.ev α η₂ := cb.ev_add_right α η₁ η₂

theorem ev_smul_r (a : A) (α : cb.omegaInv.carrier) (η : cb.omega.carrier) :
    cb.ev α (a • η) = a * cb.ev α η := cb.ev_smul_right a α η

theorem rank_one' (α : cb.omegaInv.carrier) (η η' : cb.omega.carrier) :
    cb.ev α η' • η = cb.ev α η • η' := cb.rank_one α η η'

theorem reconstruct' (η : cb.omega.carrier) :
    (cb.dualBasis.map (fun p => cb.ev p.2 η • p.1)).sum = η :=
  (modSum_eq cb.omega.toAModule _).symm.trans (cb.reconstruct_omega η)

def rtactHom (M : LeftDMod lr) (ξ : lr.carrier) :
    ATensor cb.omega.toAModule M.toAModule →+ ATensor cb.omega.toAModule M.toAModule :=
  tlift (fun η m => pureT (cb.omega.ract η ξ) m - pureT η (M.act ξ m))
    (fun η₁ η₂ m => by simp only [ract_add_l, pure_add_l]; abel)
    (fun η m₁ m₂ => by simp only [lact_add_r, pure_add_r]; abel)
    (fun a η m => by
      simp only [ract_smul_l, lact_smul_r, pure_sub_l, pure_add_r, pure_smul_l]
      abel)

theorem rtact_pure (M : LeftDMod lr) (ξ : lr.carrier) (η : cb.omega.carrier) (m : M.carrier) :
    rtactHom cb M ξ (pureT η m) = pureT (cb.omega.ract η ξ) m - pureT η (M.act ξ m) := rfl

/-- Left to right: tensoring with the canonical bundle. -/
abbrev L2R (M : LeftDMod lr) : RightDMod lr where
  toAModule := tmod cb.omega.toAModule M.toAModule
  ract t ξ := rtactHom cb M ξ t
  ract_add_left x y ξ := map_add (rtactHom cb M ξ) x y
  ract_add_right t ξ ζ := thom_ext (F := rtactHom cb M (lr.add ξ ζ))
    (G := rtactHom cb M ξ + rtactHom cb M ζ)
    (fun η m => by
      simp only [AddMonoidHom.add_apply, rtact_pure, ract_add_r, lact_add_l, pure_add_l,
        pure_add_r]
      abel) t
  ract_smul_right t a ξ := thom_ext (F := rtactHom cb M (lr.smul a ξ))
    (G := (rtactHom cb M ξ).comp (tsmulHom a))
    (fun η m => by
      simp only [AddMonoidHom.comp_apply, rtact_pure, tsmul_pure, ract_smul_r, lact_smul_l,
        ract_smul_l, lact_smul_r, pure_sub_l, pure_add_r, pure_smul_l] <;>
      abel) t
  ract_smul_left a t ξ := thom_ext (F := (rtactHom cb M ξ).comp (tsmulHom a))
    (G := (tsmulHom a).comp (rtactHom cb M ξ) - tsmulHom (lr.anchor ξ a))
    (fun η m => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, rtact_pure, tsmul_pure, map_sub,
        ract_smul_l, pure_sub_l]
      abel) t
  ract_bracket t ξ ζ := thom_ext (F := rtactHom cb M (lr.bracket ξ ζ))
    (G := (rtactHom cb M ζ).comp (rtactHom cb M ξ) - (rtactHom cb M ξ).comp (rtactHom cb M ζ))
    (fun η m => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, rtact_pure, map_sub,
        ract_bracket', lact_bracket, pure_sub_l, pure_sub_r]
      abel) t

def L2RMapHom {M N : LeftDMod lr} (f : LeftDModHom M N) :
    ATensor cb.omega.toAModule M.toAModule →+ ATensor cb.omega.toAModule N.toAModule :=
  tmap (idLin cb.omega.toAModule) f.toALinearMap

theorem L2RMapHom_pure {M N : LeftDMod lr} (f : LeftDModHom M N) (η : cb.omega.carrier)
    (m : M.carrier) : L2RMapHom cb f (pureT η m) = pureT η (f.toFun m) := rfl

def L2RMap {M N : LeftDMod lr} (f : LeftDModHom M N) : RightDModHom (L2R cb M) (L2R cb N) where
  toFun t := L2RMapHom cb f t
  map_add x y := map_add (L2RMapHom cb f) x y
  map_smul a x := thom_ext (F := (L2RMapHom cb f).comp (tsmulHom a))
    (G := (tsmulHom a).comp (L2RMapHom cb f)) (fun η m => rfl) x
  map_ract x ξ := thom_ext (F := (L2RMapHom cb f).comp (rtactHom cb M ξ))
    (G := (rtactHom cb N ξ).comp (L2RMapHom cb f))
    (fun η m => by
      simp only [AddMonoidHom.comp_apply, rtact_pure, map_sub, L2RMapHom_pure, f.map_act]) x

theorem L2RMap_id_of {M : LeftDMod lr} (f : LeftDModHom M M) (hf : ∀ x, f.toFun x = x)
    (t : (L2R cb M).carrier) : (L2RMap cb f).toFun t = t :=
  thom_ext (F := L2RMapHom cb f) (G := AddMonoidHom.id _)
    (fun η m => congrArg (pureT η) (hf m)) t

theorem L2RMap_comp_of {M N P : LeftDMod lr} (g : LeftDModHom N P) (f : LeftDModHom M N)
    (h : LeftDModHom M P) (hh : ∀ x, h.toFun x = g.toFun (f.toFun x)) (t : (L2R cb M).carrier) :
    (L2RMap cb h).toFun t = (L2RMap cb g).toFun ((L2RMap cb f).toFun t) :=
  thom_ext (F := L2RMapHom cb h) (G := (L2RMapHom cb g).comp (L2RMapHom cb f))
    (fun η m => congrArg (pureT η) (hh m)) t

theorem L2RMap_inv {M N : LeftDMod lr} (f : LeftDModHom M N) (g : LeftDModHom N M)
    (h : ∀ x, g.toFun (f.toFun x) = x) (t : (L2R cb M).carrier) :
    (L2RMap cb g).toFun ((L2RMap cb f).toFun t) = t :=
  thom_ext (F := (L2RMapHom cb g).comp (L2RMapHom cb f)) (G := AddMonoidHom.id _)
    (fun η m => congrArg (pureT η) (h m)) t

def L2RIso {M N : LeftDMod lr} (e : LeftDModIso M N) : RightDModIso (L2R cb M) (L2R cb N) where
  toHom := L2RMap cb e.toHom
  invHom := L2RMap cb e.invHom
  inv_to := L2RMap_inv cb e.toHom e.invHom e.inv_to
  to_inv := L2RMap_inv cb e.invHom e.toHom e.to_inv

/-! Right to left: linear maps out of the canonical bundle. -/

def hzero (R : RightDMod lr) : ALinearMap cb.omega.toAModule R.toAModule where
  toFun _ := 0
  map_add x y := by simp only [am_add, add_zero]
  map_smul a x := by simp only [am_smul, smul_zero]

def hadd (R : RightDMod lr) (φ ψ : ALinearMap cb.omega.toAModule R.toAModule) :
    ALinearMap cb.omega.toAModule R.toAModule where
  toFun η := φ.toFun η + ψ.toFun η
  map_add x y := by simp only [am_add, alin_add]; abel
  map_smul a x := by simp only [am_smul, alin_smul, smul_add]

def hneg (R : RightDMod lr) (φ : ALinearMap cb.omega.toAModule R.toAModule) :
    ALinearMap cb.omega.toAModule R.toAModule where
  toFun η := -φ.toFun η
  map_add x y := by simp only [am_add, alin_add]; abel
  map_smul a x := by simp only [am_smul, alin_smul, smul_neg]

def hsmul (R : RightDMod lr) (a : A) (φ : ALinearMap cb.omega.toAModule R.toAModule) :
    ALinearMap cb.omega.toAModule R.toAModule where
  toFun η := a • φ.toFun η
  map_add x y := by simp only [am_add, alin_add, smul_add]
  map_smul b x := by
    simp only [am_smul, alin_smul]
    exact smul_comm a b _

abbrev homMod (R : RightDMod lr) : AModule A where
  carrier := ALinearMap cb.omega.toAModule R.toAModule
  zero := hzero cb R
  add := hadd cb R
  neg := hneg cb R
  smul := hsmul cb R
  add_assoc φ ψ χ := alin_ext (fun η => add_assoc (φ.toFun η) (ψ.toFun η) (χ.toFun η))
  zero_add φ := alin_ext (fun η => zero_add (φ.toFun η))
  add_zero φ := alin_ext (fun η => add_zero (φ.toFun η))
  add_left_neg φ := alin_ext (fun η => neg_add_cancel (φ.toFun η))
  add_comm φ ψ := alin_ext (fun η => add_comm (φ.toFun η) (ψ.toFun η))
  smul_add a φ ψ := alin_ext (fun η => smul_add a (φ.toFun η) (ψ.toFun η))
  add_smul a b φ := alin_ext (fun η => add_smul a b (φ.toFun η))
  mul_smul a b φ := alin_ext (fun η => mul_smul a b (φ.toFun η))
  one_smul φ := alin_ext (fun η => one_smul A (φ.toFun η))

theorem hadd_apply (R : RightDMod lr) (φ ψ : (homMod cb R).carrier) (η : cb.omega.carrier) :
    ALinearMap.toFun ((homMod cb R).add φ ψ) η = ALinearMap.toFun φ η + ALinearMap.toFun ψ η :=
  rfl

theorem hneg_apply (R : RightDMod lr) (φ : (homMod cb R).carrier) (η : cb.omega.carrier) :
    ALinearMap.toFun ((homMod cb R).neg φ) η = -ALinearMap.toFun φ η := rfl

theorem hsmul_apply (R : RightDMod lr) (a : A) (φ : (homMod cb R).carrier)
    (η : cb.omega.carrier) :
    ALinearMap.toFun ((homMod cb R).smul a φ) η = a • ALinearMap.toFun φ η := rfl

theorem hadd_apply' (R : RightDMod lr) (φ ψ : ALinearMap cb.omega.toAModule R.toAModule)
    (η : cb.omega.carrier) :
    ALinearMap.toFun (hadd cb R φ ψ) η = ALinearMap.toFun φ η + ALinearMap.toFun ψ η := rfl

theorem hneg_apply' (R : RightDMod lr) (φ : ALinearMap cb.omega.toAModule R.toAModule)
    (η : cb.omega.carrier) : ALinearMap.toFun (hneg cb R φ) η = -ALinearMap.toFun φ η := rfl

theorem hsmul_apply' (R : RightDMod lr) (a : A) (φ : ALinearMap cb.omega.toAModule R.toAModule)
    (η : cb.omega.carrier) : ALinearMap.toFun (hsmul cb R a φ) η = a • ALinearMap.toFun φ η := rfl

def homAct (R : RightDMod lr) (ξ : lr.carrier) (φ : ALinearMap cb.omega.toAModule R.toAModule) :
    ALinearMap cb.omega.toAModule R.toAModule where
  toFun η := φ.toFun (cb.omega.ract η ξ) - R.ract (φ.toFun η) ξ
  map_add x y := by
    simp only [am_add, ract_add_l, alin_add]
    abel
  map_smul a x := by
    simp only [am_smul, ract_smul_l, alin_smul, alin_sub, smul_sub]
    abel

theorem homAct_apply (R : RightDMod lr) (ξ : lr.carrier)
    (φ : ALinearMap cb.omega.toAModule R.toAModule) (η : cb.omega.carrier) :
    ALinearMap.toFun (homAct cb R ξ φ) η =
      ALinearMap.toFun φ (cb.omega.ract η ξ) - R.ract (ALinearMap.toFun φ η) ξ := rfl

/-- Right to left: the module of linear maps out of the canonical bundle. -/
abbrev R2L (R : RightDMod lr) : LeftDMod lr where
  toAModule := homMod cb R
  act := homAct cb R
  act_add_left ξ ζ φ := by
    refine alin_ext (fun η => ?_)
    simp only [homAct_apply, hadd_apply, hadd_apply', ract_add_r, alin_add]
    abel
  act_add_right ξ φ ψ := by
    refine alin_ext (fun η => ?_)
    simp only [homAct_apply, hadd_apply, hadd_apply', ract_add_l]
    abel
  act_smul_left a ξ φ := by
    refine alin_ext (fun η => ?_)
    simp only [homAct_apply, hsmul_apply, hsmul_apply', ract_smul_r, ract_smul_l, alin_sub, alin_smul, smul_sub]
    abel
  act_smul_right ξ a φ := by
    refine alin_ext (fun η => ?_)
    simp only [homAct_apply, hsmul_apply, hsmul_apply', hadd_apply, hadd_apply', ract_smul_l, smul_sub]
    abel
  act_bracket ξ ζ φ := by
    refine alin_ext (fun η => ?_)
    simp only [homAct_apply, hadd_apply, hadd_apply', hneg_apply, hneg_apply', ract_bracket', alin_sub, ract_sub_l]
    abel

def postComp {R₁ R₂ : RightDMod lr} (f : RightDModHom R₁ R₂)
    (φ : ALinearMap cb.omega.toAModule R₁.toAModule) : ALinearMap cb.omega.toAModule R₂.toAModule where
  toFun η := f.toFun (φ.toFun η)
  map_add x y := by simp only [φ.map_add, f.map_add]
  map_smul a x := by simp only [φ.map_smul, f.map_smul]

theorem postComp_apply {R₁ R₂ : RightDMod lr} (f : RightDModHom R₁ R₂)
    (φ : ALinearMap cb.omega.toAModule R₁.toAModule) (η : cb.omega.carrier) :
    ALinearMap.toFun (postComp cb f φ) η = f.toFun (ALinearMap.toFun φ η) := rfl

def R2LMap {R₁ R₂ : RightDMod lr} (f : RightDModHom R₁ R₂) :
    LeftDModHom (R2L cb R₁) (R2L cb R₂) where
  toFun φ := postComp cb f φ
  map_add φ ψ := by
    refine alin_ext (fun η => ?_)
    simp only [postComp_apply, hadd_apply, hadd_apply', alin_add]
  map_smul a φ := by
    refine alin_ext (fun η => ?_)
    simp only [postComp_apply, hsmul_apply, hsmul_apply', alin_smul]
  map_act ξ φ := by
    refine alin_ext (fun η => ?_)
    simp only [postComp_apply, homAct_apply, alin_sub, f.map_ract]

theorem R2LMap_id (R : RightDMod lr) (φ : (R2L cb R).carrier) :
    (R2LMap cb (rightId R)).toFun φ = φ :=
  alin_ext (fun η => rfl)

theorem R2LMap_comp {R₁ R₂ R₃ : RightDMod lr} (f₂ : RightDModHom R₂ R₃) (f₁ : RightDModHom R₁ R₂)
    (φ : (R2L cb R₁).carrier) :
    (R2LMap cb (rightComp f₂ f₁)).toFun φ = (R2LMap cb f₂).toFun ((R2LMap cb f₁).toFun φ) :=
  alin_ext (fun η => rfl)

def R2LIso {R₁ R₂ : RightDMod lr} (e : RightDModIso R₁ R₂) :
    LeftDModIso (R2L cb R₁) (R2L cb R₂) where
  toHom := R2LMap cb e.toHom
  invHom := R2LMap cb e.invHom
  inv_to φ := alin_ext (fun η => e.inv_to (ALinearMap.toFun φ η))
  to_inv φ := alin_ext (fun η => e.to_inv (ALinearMap.toFun φ η))

-- The unit of the side changing equivalence

def unitLin (M : LeftDMod lr) (m : M.carrier) : ALinearMap cb.omega.toAModule (L2R cb M).toAModule where
  toFun η := pureT η m
  map_add x y := pure_add_l x y m
  map_smul a x := rfl

theorem unitLin_apply (M : LeftDMod lr) (m : M.carrier) (η : cb.omega.carrier) :
    ALinearMap.toFun (unitLin cb M m) η = pureT η m := rfl

def unitHom (M : LeftDMod lr) : LeftDModHom M (R2L cb (L2R cb M)) where
  toFun m := unitLin cb M m
  map_add m₁ m₂ := alin_ext (fun η => pure_add_r η m₁ m₂)
  map_smul a m := alin_ext (fun η => (pure_smul_l a η m).symm)
  map_act ξ m := by
    refine alin_ext (fun η => ?_)
    simp only [unitLin_apply, homAct_apply, rtact_pure]
    abel

def cont (M : LeftDMod lr) (α : cb.omegaInv.carrier) :
    ATensor cb.omega.toAModule M.toAModule →+ M.carrier :=
  tlift (fun η m => cb.ev α η • m)
    (fun η₁ η₂ m => by simp only [ev_add_r, add_smul])
    (fun η m₁ m₂ => smul_add _ _ _)
    (fun a η m => by
      simp only [ev_smul_r, mul_smul]
      exact smul_comm _ _ _)

theorem pure_cont (M : LeftDMod lr) (α : cb.omegaInv.carrier) (η : cb.omega.carrier)
    (t : ATensor cb.omega.toAModule M.toAModule) :
    pureT η (cont cb M α t) = tsmulHom (cb.ev α η) t :=
  thom_ext (F := (pureR (N := M.toAModule) η).comp (cont cb M α)) (G := tsmulHom (cb.ev α η))
    (fun η' m => by
      show pureT η (cb.ev α η' • m) = pureT (cb.ev α η • η') m
      rw [← pure_smul_l, rank_one']) t

def unitInv (M : LeftDMod lr) (φ : (R2L cb (L2R cb M)).carrier) : M.carrier :=
  (cb.dualBasis.map (fun p => cont cb M p.2 (ALinearMap.toFun φ p.1))).sum

theorem unit_left (M : LeftDMod lr) (m : M.carrier) :
    unitInv cb M ((unitHom cb M).toFun m) = m := by
  have h := sum_smul_list cb.dualBasis (fun p => cb.ev p.2 p.1) m
  rw [cb.ev_sum_one, one_smul] at h
  exact h

theorem unit_right (M : LeftDMod lr) (φ : (R2L cb (L2R cb M)).carrier) :
    (unitHom cb M).toFun (unitInv cb M φ) = φ := by
  refine alin_ext (fun η => ?_)
  have h1 : ∀ p : cb.omega.carrier × cb.omegaInv.carrier,
      pureR (N := M.toAModule) η (cont cb M p.2 (ALinearMap.toFun φ p.1)) =
        ALinearMap.toFun φ (cb.ev p.2 η • p.1) := by
    intro p
    rw [alin_smul]
    exact pure_cont cb M p.2 η _
  have h2 := hom_list_sum (pureR (N := M.toAModule) η) cb.dualBasis
    (fun p => cont cb M p.2 (ALinearMap.toFun φ p.1)) _ h1
  have h3 := hom_list_sum (alin φ) cb.dualBasis (fun p => cb.ev p.2 η • p.1)
    (fun p => ALinearMap.toFun φ (cb.ev p.2 η • p.1)) (fun p => rfl)
  exact h2.trans (h3.symm.trans (congrArg (alin φ) (reconstruct' cb η)))

def unitIsoL (M : LeftDMod lr) : LeftDModIso (R2L cb (L2R cb M)) M :=
  lsymm (lmkIso (unitHom cb M) (unitInv cb M) (unit_left cb M) (unit_right cb M))

-- The counit of the side changing equivalence

def evalT (R : RightDMod lr) : ATensor cb.omega.toAModule (R2L cb R).toAModule →+ R.carrier :=
  tlift (fun η φ => ALinearMap.toFun φ η)
    (fun η₁ η₂ φ => alin_add φ η₁ η₂)
    (fun η φ ψ => rfl)
    (fun a η φ => alin_smul φ a η)

theorem evalT_pure (R : RightDMod lr) (η : cb.omega.carrier) (φ : (R2L cb R).carrier) :
    evalT cb R (pureT η φ) = ALinearMap.toFun φ η := rfl

def counitHom (R : RightDMod lr) : RightDModHom (L2R cb (R2L cb R)) R where
  toFun t := evalT cb R t
  map_add x y := map_add (evalT cb R) x y
  map_smul a t := thom_ext (F := (evalT cb R).comp (tsmulHom a))
    (G := (smulH R.toAModule a).comp (evalT cb R)) (fun η φ => alin_smul φ a η) t
  map_ract t ξ := thom_ext (F := (evalT cb R).comp (rtactHom cb (R2L cb R) ξ))
    (G := (ractHom R ξ).comp (evalT cb R))
    (fun η φ => by
      show ALinearMap.toFun φ (cb.omega.ract η ξ) -
          (ALinearMap.toFun φ (cb.omega.ract η ξ) - R.ract (ALinearMap.toFun φ η) ξ) =
        R.ract (ALinearMap.toFun φ η) ξ
      exact sub_sub_cancel _ _) t

def psi (R : RightDMod lr) (α : cb.omegaInv.carrier) (r : R.carrier) :
    ALinearMap cb.omega.toAModule R.toAModule where
  toFun η := cb.ev α η • r
  map_add x y := by simp only [am_add, ev_add_r, add_smul]
  map_smul a x := by simp only [am_smul, ev_smul_r, mul_smul]

theorem psi_add (R : RightDMod lr) (α : cb.omegaInv.carrier) (r s : R.carrier) :
    psi cb R α (r + s) = (homMod cb R).add (psi cb R α r) (psi cb R α s) :=
  alin_ext (fun η => smul_add _ _ _)

theorem psi_phi (R : RightDMod lr) (α : cb.omegaInv.carrier) (φ : (R2L cb R).carrier)
    (η : cb.omega.carrier) :
    psi cb R α (ALinearMap.toFun φ η) = (homMod cb R).smul (cb.ev α η) φ := by
  refine alin_ext (fun η' => ?_)
  show cb.ev α η' • ALinearMap.toFun φ η = cb.ev α η • ALinearMap.toFun φ η'
  rw [← alin_smul, ← alin_smul, rank_one']

def counitInvHom (R : RightDMod lr) : R.carrier →+ ATensor cb.omega.toAModule (R2L cb R).toAModule :=
  AddMonoidHom.mk'
    (fun r => (cb.dualBasis.map (fun p => pureT (N := (R2L cb R).toAModule) p.1 (psi cb R p.2 r))).sum)
    (fun r s => by
      have h : ∀ p : cb.omega.carrier × cb.omegaInv.carrier,
          pureT (N := (R2L cb R).toAModule) p.1 (psi cb R p.2 (r + s)) =
            pureT (N := (R2L cb R).toAModule) p.1 (psi cb R p.2 r) +
              pureT (N := (R2L cb R).toAModule) p.1 (psi cb R p.2 s) := fun p => by
        rw [psi_add]
        exact pure_add_r _ _ _
      simp only [h]
      exact list_sum_add _ _ _)

theorem counit_left (R : RightDMod lr) (t : (L2R cb (R2L cb R)).carrier) :
    counitInvHom cb R (evalT cb R t) = t :=
  thom_ext (F := (counitInvHom cb R).comp (evalT cb R)) (G := AddMonoidHom.id _)
    (fun η φ => by
      have hper : ∀ p : cb.omega.carrier × cb.omegaInv.carrier,
          pureL (M := cb.omega.toAModule) (N := (R2L cb R).toAModule) φ (cb.ev p.2 η • p.1) =
            pureT (N := (R2L cb R).toAModule) p.1 (psi cb R p.2 (ALinearMap.toFun φ η)) :=
        fun p => by
          rw [psi_phi]
          exact pure_smul_l _ _ _
      have h := hom_list_sum (pureL (M := cb.omega.toAModule) (N := (R2L cb R).toAModule) φ)
        cb.dualBasis (fun p => cb.ev p.2 η • p.1) _ hper
      rw [reconstruct' cb η] at h
      exact h.symm) t

theorem counit_right (R : RightDMod lr) (r : R.carrier) : evalT cb R (counitInvHom cb R r) = r := by
  have h := hom_list_sum (evalT cb R) cb.dualBasis
    (fun p => pureT (N := (R2L cb R).toAModule) p.1 (psi cb R p.2 r))
    (fun p => cb.ev p.2 p.1 • r) (fun p => rfl)
  rw [sum_smul_list, cb.ev_sum_one, one_smul] at h
  exact h

def counitIsoL (R : RightDMod lr) : RightDModIso (L2R cb (R2L cb R)) R :=
  rmkIso (counitHom cb R) (fun r => counitInvHom cb R r) (counit_left cb R) (counit_right cb R)

/-- The side changing equivalence. -/
def mySC : SideChangingEquiv cb where
  leftToRight := L2R cb
  leftToRightMap f := L2RMap cb f
  leftToRightCarrier _ := rfl
  leftToRightRact_pure _ _ _ _ := rfl
  rightToLeft := R2L cb
  rightToLeftMap f := R2LMap cb f
  rightToLeftCarrier _ := rfl
  rightToLeftAct_apply _ _ _ _ := rfl
  unitIso M := unitIsoL cb M
  counitIso R := counitIsoL cb R

-- The canonical bundle and the unit

def ouFwd : ATensor cb.omega.toAModule (leftUnit lr).toAModule →+ cb.omega.carrier :=
  tlift (fun η (a : A) => a • η)
    (fun η₁ η₂ (a : A) => smul_add a η₁ η₂)
    (fun η (a₁ a₂ : A) => add_smul a₁ a₂ η)
    (fun (b : A) η (a : A) => by
      show a • b • η = (b * a) • η
      rw [mul_smul]
      exact smul_comm a b η)

def ouHom : RightDModHom (L2R cb (leftUnit lr)) cb.omega where
  toFun t := ouFwd cb t
  map_add x y := map_add (ouFwd cb) x y
  map_smul a t := thom_ext (F := (ouFwd cb).comp (tsmulHom a))
    (G := (smulH cb.omega.toAModule a).comp (ouFwd cb))
    (fun η (b : A) => by
      show b • a • η = a • b • η
      exact smul_comm b a η) t
  map_ract t ξ := thom_ext (F := (ouFwd cb).comp (rtactHom cb (leftUnit lr) ξ))
    (G := (ractHom cb.omega ξ).comp (ouFwd cb))
    (fun η (b : A) => by
      show b • cb.omega.ract η ξ - lr.anchor ξ b • η = cb.omega.ract (b • η) ξ
      rw [ract_smul_l]) t

theorem ou_left (t : (L2R cb (leftUnit lr)).carrier) :
    pureT (N := (leftUnit lr).toAModule) (ouFwd cb t) (1 : A) = t :=
  thom_ext
    (F := (pureL (M := cb.omega.toAModule) (N := (leftUnit lr).toAModule) (1 : A)).comp (ouFwd cb))
    (G := AddMonoidHom.id _)
    (fun η (b : A) => (pure_smul_l (N := (leftUnit lr).toAModule) b η (1 : A)).trans
      (congrArg (pureT (M := cb.omega.toAModule) (N := (leftUnit lr).toAModule) η) (mul_one b))) t

theorem ou_right (η : cb.omega.carrier) :
    ouFwd cb (pureT (N := (leftUnit lr).toAModule) η (1 : A)) = η := one_smul A η

def ouIso : RightDModIso (L2R cb (leftUnit lr)) cb.omega :=
  rmkIso (ouHom cb) (fun η => pureT (N := (leftUnit lr).toAModule) η (1 : A)) (ou_left cb)
    (ou_right cb)

def unitE : LeftDModIso (R2L cb cb.omega) (leftUnit lr) :=
  ltrans (R2LIso cb (rsymm (ouIso cb))) (unitIsoL cb (leftUnit lr))

/-- The transported symmetric monoidal structure on right modules. -/
def myRT : RightTensorStructure cb myLT (mySC cb) where
  tensorObj R S := L2R cb (ltens (R2L cb R) (R2L cb S))
  tensorMap f g := L2RMap cb (ltensMap (R2LMap cb f) (R2LMap cb g))
  tensorMap_id R S x :=
    L2RMap_id_of cb _ (ltensMap_id_of _ _ (R2LMap_id cb R) (R2LMap_id cb S)) x
  tensorMap_comp f₂ f₁ g₂ g₁ x :=
    L2RMap_comp_of cb _ _ _
      (ltensMap_comp_of _ _ _ _ _ _ (R2LMap_comp cb f₂ f₁) (R2LMap_comp cb g₂ g₁)) x
  assoc R S T :=
    L2RIso cb (ltrans (ltensIso (unitIsoL cb (ltens (R2L cb R) (R2L cb S))) (lrefl (R2L cb T)))
      (ltrans (lassoc (R2L cb R) (R2L cb S) (R2L cb T))
        (ltensIso (lrefl (R2L cb R)) (lsymm (unitIsoL cb (ltens (R2L cb S) (R2L cb T)))))))
  leftUnitor R :=
    rtrans (L2RIso cb (ltrans (ltensIso (unitE cb) (lrefl (R2L cb R))) (lunitor (R2L cb R))))
      (counitIsoL cb R)
  rightUnitor R :=
    rtrans (L2RIso cb (ltrans (ltensIso (lrefl (R2L cb R)) (unitE cb)) (runitor (R2L cb R))))
      (counitIsoL cb R)
  braiding R S := L2RIso cb (lbraid (R2L cb R) (R2L cb S))
  braiding_symm R S x :=
    L2RMap_inv cb (lbraidHom (R2L cb R) (R2L cb S)) (lbraidHom (R2L cb S) (R2L cb R))
      (fun y => swap_swap y) x
  monoidalEquivMul M N := L2RIso cb (ltensIso (lsymm (unitIsoL cb M)) (lsymm (unitIsoL cb N)))
  monoidalEquivUnit := ouIso cb

end Left

-- The affine line

def omegaA1 : RightDMod affineLineLR where
  toAModule := affineLineLR.toAModule
  ract := fun (r ξ : Polynomial ℤ) => -(Polynomial.derivative (ξ * r))
  ract_add_left := fun (r₁ r₂ ξ : Polynomial ℤ) => by
    show -(Polynomial.derivative (ξ * (r₁ + r₂))) =
      -(Polynomial.derivative (ξ * r₁)) + -(Polynomial.derivative (ξ * r₂))
    rw [mul_add, Polynomial.derivative_add, neg_add]
  ract_add_right := fun (r ξ ζ : Polynomial ℤ) => by
    show -(Polynomial.derivative ((ξ + ζ) * r)) =
      -(Polynomial.derivative (ξ * r)) + -(Polynomial.derivative (ζ * r))
    rw [add_mul, Polynomial.derivative_add, neg_add]
  ract_smul_right := fun (r a ξ : Polynomial ℤ) => by
    show -(Polynomial.derivative (a * ξ * r)) = -(Polynomial.derivative (ξ * (a * r)))
    rw [show a * ξ * r = ξ * (a * r) by ring]
  ract_smul_left := fun (a r ξ : Polynomial ℤ) => by
    show -(Polynomial.derivative (ξ * (a * r))) =
      a * -(Polynomial.derivative (ξ * r)) + -(ξ * Polynomial.derivative a * r)
    simp only [Polynomial.derivative_mul]
    ring
  ract_bracket := fun (r ξ ζ : Polynomial ℤ) => by
    show -(Polynomial.derivative ((ξ * Polynomial.derivative ζ - ζ * Polynomial.derivative ξ) * r)) =
      -(Polynomial.derivative (ζ * -(Polynomial.derivative (ξ * r)))) +
        -(-(Polynomial.derivative (ξ * -(Polynomial.derivative (ζ * r)))))
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_add]
    ring

def cbA1 : CanonicalBundle affineLineLR where
  omega := omegaA1
  omegaInv := affineLineLR.toAModule
  ev := fun (α η : Polynomial ℤ) => α * η
  ev_add_left := fun (α₁ α₂ η : Polynomial ℤ) => by
    show (α₁ + α₂) * η = α₁ * η + α₂ * η
    ring
  ev_smul_left := fun (a α η : Polynomial ℤ) => by
    show (a * α) * η = a * (α * η)
    ring
  ev_add_right := fun (α η₁ η₂ : Polynomial ℤ) => by
    show α * (η₁ + η₂) = α * η₁ + α * η₂
    ring
  ev_smul_right := fun (a α η : Polynomial ℤ) => by
    show α * (a * η) = a * (α * η)
    ring
  dualBasis := [((1 : Polynomial ℤ), (1 : Polynomial ℤ))]
  reconstruct_omega := fun (η : Polynomial ℤ) => by
    show (1 * η) * 1 + 0 = η
    ring
  ev_sum_one := by
    show List.sum [(1 : Polynomial ℤ) * 1] = 1
    simp
  rank_one := fun (α η η' : Polynomial ℤ) => by
    show α * η' * η = α * η * η'
    ring

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_224066.main :=
  ⟨fun lr => ⟨Sol.myLT (lr := lr)⟩, fun lr cb => ⟨Sol.myLT (lr := lr), Sol.mySC cb, ⟨Sol.myRT cb⟩⟩,
    ⟨Sol.cbA1⟩⟩
