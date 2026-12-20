import OMAStatements.S_mo_196720
import Mathlib

namespace Sol

open OMA.S_mo_196720 hiding RingHom

/-! Basic algebra in a `CommRingData`, and the induced Mathlib ring. -/

theorem cr_mul_zero {R : Type} (CR : CommRingData R) (a : R) : CR.mul a CR.zero = CR.zero := by
  have h1 : CR.mul a CR.zero = CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) := by
    rw [← CR.left_distrib, CR.zero_add]
  have h2 := congrArg (CR.add (CR.neg (CR.mul a CR.zero))) h1
  rw [← CR.add_assoc, CR.add_left_neg, CR.zero_add] at h2
  exact h2.symm

def toCR {R : Type} (CR : CommRingData R) : CommRing R where
  add := CR.add
  add_assoc := CR.add_assoc
  zero := CR.zero
  zero_add := CR.zero_add
  add_zero := fun a => (CR.add_comm a CR.zero).trans (CR.zero_add a)
  add_comm := CR.add_comm
  nsmul := fun n x => ringNMul CR n x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  mul := CR.mul
  left_distrib := CR.left_distrib
  right_distrib := fun a b c => by
    show CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c)
    rw [CR.mul_comm (CR.add a b) c, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]
  zero_mul := fun a => (CR.mul_comm CR.zero a).trans (cr_mul_zero CR a)
  mul_zero := cr_mul_zero CR
  mul_assoc := CR.mul_assoc
  one := CR.one
  one_mul := CR.one_mul
  mul_one := fun a => (CR.mul_comm a CR.one).trans (CR.one_mul a)
  neg := CR.neg
  zsmul := fun z x => ringZMul CR z x
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := CR.add_left_neg
  mul_comm := CR.mul_comm

theorem cr_cancel {R : Type} (CR : CommRingData R) {x y v : R}
    (h : CR.add x v = CR.add y v) : x = y := by
  letI : CommRing R := toCR CR
  have h' : x + v = y + v := h
  exact add_right_cancel h'

/-! Lists of weighted objects and the relation `K0Rel`. -/

theorem kr_cons (C : CutPasteCategory) (a : Int × C.Obj) {l m : List (Int × C.Obj)}
    (h : K0Rel C l m) : K0Rel C (a :: l) (a :: m) := by
  have h' := K0Rel.append_cong (K0Rel.refl [a]) h
  exact h'

theorem kr_appL (C : CutPasteCategory) (A : List (Int × C.Obj)) {l m : List (Int × C.Obj)}
    (h : K0Rel C l m) : K0Rel C (A ++ l) (A ++ m) :=
  K0Rel.append_cong (K0Rel.refl A) h

theorem kr_appR (C : CutPasteCategory) (B : List (Int × C.Obj)) {l m : List (Int × C.Obj)}
    (h : K0Rel C l m) : K0Rel C (l ++ B) (m ++ B) :=
  K0Rel.append_cong h (K0Rel.refl B)

theorem kr_mid (C : CutPasteCategory) (x : Int × C.Obj) (A B : List (Int × C.Obj)) :
    K0Rel C (A ++ x :: B) (x :: (A ++ B)) := by
  induction A with
  | nil => exact K0Rel.refl _
  | cons a A ih => exact K0Rel.trans (kr_cons C a ih) (K0Rel.swap a x (A ++ B))

theorem kr_comm (C : CutPasteCategory) (A B : List (Int × C.Obj)) :
    K0Rel C (A ++ B) (B ++ A) := by
  induction A with
  | nil =>
    rw [List.nil_append, List.append_nil]
    exact K0Rel.refl _
  | cons a A ih => exact K0Rel.trans (kr_cons C a ih) (K0Rel.symm (kr_mid C a B A))

theorem kr_swap3 (C : CutPasteCategory) (A B D : List (Int × C.Obj)) :
    K0Rel C (A ++ (B ++ D)) (B ++ (A ++ D)) := by
  have h := kr_appR C D (kr_comm C A B)
  simp only [List.append_assoc] at h
  exact h

/-! Negation. -/

def negL (C : CutPasteCategory) : List (Int × C.Obj) → List (Int × C.Obj)
  | [] => []
  | a :: l => (-a.1, a.2) :: negL C l

theorem negL_append (C : CutPasteCategory) (A B : List (Int × C.Obj)) :
    negL C (A ++ B) = negL C A ++ negL C B := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    show (-a.1, a.2) :: negL C (A ++ B) = (-a.1, a.2) :: (negL C A ++ negL C B)
    rw [ih]

theorem kr_neg (C : CutPasteCategory) {l m : List (Int × C.Obj)} (h : K0Rel C l m) :
    K0Rel C (negL C l) (negL C m) := by
  induction h with
  | refl l => exact K0Rel.refl _
  | symm _ ih => exact K0Rel.symm ih
  | trans _ _ ih1 ih2 => exact K0Rel.trans ih1 ih2
  | append_cong _ _ ih1 ih2 =>
    rw [negL_append, negL_append]
    exact K0Rel.append_cong ih1 ih2
  | swap a b l => exact K0Rel.swap (-a.1, a.2) (-b.1, b.2) (negL C l)
  | coeff_add c₁ c₂ X l =>
    have h := K0Rel.coeff_add (C := C) (-c₁) (-c₂) X (negL C l)
    rw [show -c₁ + -c₂ = -(c₁ + c₂) by ring] at h
    exact h
  | coeff_zero X l =>
    show K0Rel C ((-0, X) :: negL C l) (negL C l)
    rw [neg_zero]
    exact K0Rel.coeff_zero X _
  | empty_zero c l => exact K0Rel.empty_zero (-c) (negL C l)
  | scissor c h l => exact K0Rel.scissor (-c) h (negL C l)

theorem kr_negcancel (C : CutPasteCategory) (l : List (Int × C.Obj)) :
    K0Rel C (negL C l ++ l) [] := by
  induction l with
  | nil => exact K0Rel.refl _
  | cons a l ih =>
    obtain ⟨c, X⟩ := a
    have h1 := kr_cons C (-c, X) (kr_mid C (c, X) (negL C l) l)
    have h2 := K0Rel.coeff_add (C := C) (-c) c X (negL C l ++ l)
    rw [neg_add_cancel] at h2
    exact K0Rel.trans h1 (K0Rel.trans h2 (K0Rel.trans (K0Rel.coeff_zero X _) ih))

/-! Multiplication of lists. -/

def smul1 (C : CutPasteCategory) (a : Int × C.Obj) :
    List (Int × C.Obj) → List (Int × C.Obj)
  | [] => []
  | b :: m => (a.1 * b.1, C.prod a.2 b.2) :: smul1 C a m

def lmul (C : CutPasteCategory) : List (Int × C.Obj) → List (Int × C.Obj) → List (Int × C.Obj)
  | [], _ => []
  | a :: l, m => smul1 C a m ++ lmul C l m

theorem lmul_append (C : CutPasteCategory) (A B m : List (Int × C.Obj)) :
    lmul C (A ++ B) m = lmul C A m ++ lmul C B m := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    show smul1 C a m ++ lmul C (A ++ B) m = (smul1 C a m ++ lmul C A m) ++ lmul C B m
    rw [ih, List.append_assoc]

theorem lmul_nil_right (C : CutPasteCategory) (l : List (Int × C.Obj)) : lmul C l [] = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show [] ++ lmul C l [] = []
    simp only [ih, List.nil_append]

theorem smul1_append (C : CutPasteCategory) (a : Int × C.Obj) (A B : List (Int × C.Obj)) :
    smul1 C a (A ++ B) = smul1 C a A ++ smul1 C a B := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    show (a.1 * b.1, C.prod a.2 b.2) :: smul1 C a (A ++ B)
      = (a.1 * b.1, C.prod a.2 b.2) :: (smul1 C a A ++ smul1 C a B)
    rw [ih]

theorem smul1_smul1 (C : CutPasteCategory) (a b : Int × C.Obj) (n : List (Int × C.Obj)) :
    smul1 C a (smul1 C b n) = smul1 C (a.1 * b.1, C.prod a.2 b.2) n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    show (a.1 * (b.1 * c.1), C.prod a.2 (C.prod b.2 c.2)) :: smul1 C a (smul1 C b n)
      = (a.1 * b.1 * c.1, C.prod (C.prod a.2 b.2) c.2) :: smul1 C (a.1 * b.1, C.prod a.2 b.2) n
    rw [ih, Int.mul_assoc, C.prod_assoc]

theorem lmul_smul1 (C : CutPasteCategory) (a : Int × C.Obj) (m n : List (Int × C.Obj)) :
    lmul C (smul1 C a m) n = smul1 C a (lmul C m n) := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    show smul1 C (a.1 * b.1, C.prod a.2 b.2) n ++ lmul C (smul1 C a m) n
      = smul1 C a (smul1 C b n ++ lmul C m n)
    rw [ih, smul1_append, smul1_smul1]

theorem lmul_assoc (C : CutPasteCategory) (l m n : List (Int × C.Obj)) :
    lmul C (lmul C l m) n = lmul C l (lmul C m n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show lmul C (smul1 C a m ++ lmul C l m) n = smul1 C a (lmul C m n) ++ lmul C l (lmul C m n)
    rw [lmul_append, lmul_smul1, ih]

theorem smul1_one (C : CutPasteCategory) (l : List (Int × C.Obj)) :
    smul1 C (1, C.pt) l = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨d, Y⟩ := b
    show (1 * d, C.prod C.pt Y) :: smul1 C (1, C.pt) l = (d, Y) :: l
    rw [Int.one_mul, C.pt_prod, ih]

theorem lmul_one (C : CutPasteCategory) (l : List (Int × C.Obj)) :
    lmul C [(1, C.pt)] l = l := by
  show smul1 C (1, C.pt) l ++ [] = l
  rw [smul1_one, List.append_nil]

theorem kr_smul_add (C : CutPasteCategory) (c₁ c₂ : Int) (X : C.Obj) (m : List (Int × C.Obj)) :
    ∀ T : List (Int × C.Obj), K0Rel C (smul1 C (c₁, X) m ++ (smul1 C (c₂, X) m ++ T))
      (smul1 C (c₁ + c₂, X) m ++ T) := by
  induction m with
  | nil => intro T; exact K0Rel.refl _
  | cons b m ih =>
    intro T
    have h1 := kr_cons C (c₁ * b.1, C.prod X b.2)
      (kr_mid C (c₂ * b.1, C.prod X b.2) (smul1 C (c₁, X) m) (smul1 C (c₂, X) m ++ T))
    have h2 := K0Rel.coeff_add (C := C) (c₁ * b.1) (c₂ * b.1) (C.prod X b.2)
      (smul1 C (c₁, X) m ++ (smul1 C (c₂, X) m ++ T))
    rw [← add_mul] at h2
    have h3 := kr_cons C ((c₁ + c₂) * b.1, C.prod X b.2) (ih T)
    exact K0Rel.trans h1 (K0Rel.trans h2 h3)

theorem kr_smul_zero (C : CutPasteCategory) (X : C.Obj) (m : List (Int × C.Obj)) :
    ∀ T : List (Int × C.Obj), K0Rel C (smul1 C (0, X) m ++ T) T := by
  induction m with
  | nil => intro T; exact K0Rel.refl _
  | cons b m ih =>
    intro T
    show K0Rel C ((0 * b.1, C.prod X b.2) :: (smul1 C (0, X) m ++ T)) T
    rw [Int.zero_mul]
    exact K0Rel.trans (K0Rel.coeff_zero _ _) (ih T)

theorem kr_smul_empty (C : CutPasteCategory) (c : Int) (m : List (Int × C.Obj)) :
    ∀ T : List (Int × C.Obj), K0Rel C (smul1 C (c, C.empty) m ++ T) T := by
  induction m with
  | nil => intro T; exact K0Rel.refl _
  | cons b m ih =>
    intro T
    show K0Rel C ((c * b.1, C.prod C.empty b.2) :: (smul1 C (c, C.empty) m ++ T)) T
    rw [C.empty_prod]
    exact K0Rel.trans (K0Rel.empty_zero _ _) (ih T)

theorem kr_smul_cut (C : CutPasteCategory) (c : Int) {X Z U : C.Obj} (h : C.CutRel X Z U)
    (m : List (Int × C.Obj)) :
    ∀ T : List (Int × C.Obj), K0Rel C (smul1 C (c, X) m ++ T)
      (smul1 C (c, Z) m ++ (smul1 C (c, U) m ++ T)) := by
  induction m with
  | nil => intro T; exact K0Rel.refl _
  | cons b m ih =>
    intro T
    have h1 := K0Rel.scissor (c * b.1) (C.cut_prod_left X Z U b.2 h) (smul1 C (c, X) m ++ T)
    have h2 := kr_cons C (c * b.1, C.prod Z b.2) (kr_cons C (c * b.1, C.prod U b.2) (ih T))
    have h3 := kr_cons C (c * b.1, C.prod Z b.2)
      (K0Rel.symm (kr_mid C (c * b.1, C.prod U b.2) (smul1 C (c, Z) m) (smul1 C (c, U) m ++ T)))
    exact K0Rel.trans h1 (K0Rel.trans h2 h3)

theorem kr_mulL (C : CutPasteCategory) (m : List (Int × C.Obj)) {l₁ l₂ : List (Int × C.Obj)}
    (h : K0Rel C l₁ l₂) : K0Rel C (lmul C l₁ m) (lmul C l₂ m) := by
  induction h with
  | refl l => exact K0Rel.refl _
  | symm _ ih => exact K0Rel.symm ih
  | trans _ _ ih1 ih2 => exact K0Rel.trans ih1 ih2
  | append_cong _ _ ih1 ih2 =>
    rw [lmul_append, lmul_append]
    exact K0Rel.append_cong ih1 ih2
  | swap a b l => exact kr_swap3 C (smul1 C a m) (smul1 C b m) (lmul C l m)
  | coeff_add c₁ c₂ X l => exact kr_smul_add C c₁ c₂ X m (lmul C l m)
  | coeff_zero X l => exact kr_smul_zero C X m (lmul C l m)
  | empty_zero c l => exact kr_smul_empty C c m (lmul C l m)
  | scissor c h l => exact kr_smul_cut C c h m (lmul C l m)

theorem lmul_cons_right (C : CutPasteCategory) (a : Int × C.Obj) (l : List (Int × C.Obj)) :
    ∀ m : List (Int × C.Obj), K0Rel C (lmul C m (a :: l)) (smul1 C a m ++ lmul C m l) := by
  intro m
  induction m with
  | nil => exact K0Rel.refl _
  | cons b m ih =>
    have h1 := kr_appL C (smul1 C b (a :: l)) ih
    have h2 := kr_cons C (b.1 * a.1, C.prod b.2 a.2)
      (kr_swap3 C (smul1 C b l) (smul1 C a m) (lmul C m l))
    have h3 := K0Rel.trans h1 h2
    show K0Rel C (smul1 C b (a :: l) ++ lmul C m (a :: l))
      (((a.1 * b.1, C.prod a.2 b.2) :: smul1 C a m) ++ (smul1 C b l ++ lmul C m l))
    rw [Int.mul_comm a.1 b.1, C.prod_comm a.2 b.2]
    exact h3

theorem lmul_comm (C : CutPasteCategory) (l m : List (Int × C.Obj)) :
    K0Rel C (lmul C l m) (lmul C m l) := by
  induction l with
  | nil =>
    rw [lmul_nil_right]
    exact K0Rel.refl _
  | cons a l ih =>
    exact K0Rel.trans (kr_appL C (smul1 C a m) ih) (K0Rel.symm (lmul_cons_right C a l m))

theorem kr_mulR (C : CutPasteCategory) (l : List (Int × C.Obj)) {m₁ m₂ : List (Int × C.Obj)}
    (h : K0Rel C m₁ m₂) : K0Rel C (lmul C l m₁) (lmul C l m₂) :=
  K0Rel.trans (lmul_comm C l m₁) (K0Rel.trans (kr_mulL C l h) (lmul_comm C m₂ l))

theorem kr_distrib (C : CutPasteCategory) (l m n : List (Int × C.Obj)) :
    K0Rel C (lmul C l (m ++ n)) (lmul C l m ++ lmul C l n) := by
  have h1 := lmul_comm C l (m ++ n)
  rw [lmul_append] at h1
  exact K0Rel.trans h1 (K0Rel.append_cong (lmul_comm C m l) (lmul_comm C n l))

/-! The ring `K₀(C)`. -/

def kAdd (C : CutPasteCategory) : K0 C → K0 C → K0 C :=
  Quot.map₂ (r := K0Rel C) (s := K0Rel C) (t := K0Rel C) (fun l m => l ++ m)
    (fun a _ _ h => kr_appL C a h) (fun _ _ b h => kr_appR C b h)

def kMul (C : CutPasteCategory) : K0 C → K0 C → K0 C :=
  Quot.map₂ (r := K0Rel C) (s := K0Rel C) (t := K0Rel C) (lmul C)
    (fun a _ _ h => kr_mulR C a h) (fun _ _ b h => kr_mulL C b h)

def kNeg (C : CutPasteCategory) : K0 C → K0 C :=
  Quot.lift (fun l => Quot.mk (K0Rel C) (negL C l)) (fun _ _ h => Quot.sound (kr_neg C h))

def k0Ring (C : CutPasteCategory) : CommRingData (K0 C) where
  zero := k0Class C.empty
  one := k0Class C.pt
  add := kAdd C
  neg := kNeg C
  mul := kMul C
  add_assoc := fun x y z => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    obtain ⟨m, rfl⟩ := Quot.exists_rep y
    obtain ⟨n, rfl⟩ := Quot.exists_rep z
    exact congrArg (Quot.mk (K0Rel C)) (List.append_assoc l m n)
  add_comm := fun x y => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    obtain ⟨m, rfl⟩ := Quot.exists_rep y
    exact Quot.sound (kr_comm C l m)
  zero_add := fun x => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    exact Quot.sound (K0Rel.empty_zero 1 l)
  add_left_neg := fun x => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    exact Quot.sound (K0Rel.trans (kr_negcancel C l) (K0Rel.symm (K0Rel.empty_zero 1 [])))
  mul_assoc := fun x y z => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    obtain ⟨m, rfl⟩ := Quot.exists_rep y
    obtain ⟨n, rfl⟩ := Quot.exists_rep z
    exact congrArg (Quot.mk (K0Rel C)) (lmul_assoc C l m n)
  mul_comm := fun x y => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    obtain ⟨m, rfl⟩ := Quot.exists_rep y
    exact Quot.sound (lmul_comm C l m)
  one_mul := fun x => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk (K0Rel C)) (lmul_one C l)
  left_distrib := fun x y z => by
    obtain ⟨l, rfl⟩ := Quot.exists_rep x
    obtain ⟨m, rfl⟩ := Quot.exists_rep y
    obtain ⟨n, rfl⟩ := Quot.exists_rep z
    exact Quot.sound (kr_distrib C l m n)

/-! The universal property. -/

def Ssum {R : Type} [CommRing R] (C : CutPasteCategory) (inv : C.Obj → R) :
    List (Int × C.Obj) → R
  | [] => 0
  | a :: l => (a.1 : R) * inv a.2 + Ssum C inv l

theorem Ssum_append {R : Type} [CommRing R] (C : CutPasteCategory) (inv : C.Obj → R)
    (l m : List (Int × C.Obj)) : Ssum C inv (l ++ m) = Ssum C inv l + Ssum C inv m := by
  induction l with
  | nil => simp [Ssum]
  | cons a l ih =>
    simp only [List.cons_append, Ssum, ih]
    ring

theorem Ssum_resp {R : Type} [CommRing R] (C : CutPasteCategory) (inv : C.Obj → R)
    (hE : inv C.empty = 0) (hcut : ∀ X Z U : C.Obj, C.CutRel X Z U → inv X = inv Z + inv U)
    {l m : List (Int × C.Obj)} (h : K0Rel C l m) : Ssum C inv l = Ssum C inv m := by
  induction h with
  | refl l => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_cong _ _ ih1 ih2 => rw [Ssum_append, Ssum_append, ih1, ih2]
  | swap a b l =>
    simp only [Ssum]
    ring
  | coeff_add c₁ c₂ X l =>
    simp only [Ssum, Int.cast_add]
    ring
  | coeff_zero X l => simp only [Ssum, Int.cast_zero, zero_mul, zero_add]
  | empty_zero c l => simp only [Ssum, hE, mul_zero, zero_add]
  | scissor c h l =>
    simp only [Ssum, hcut _ _ _ h]
    ring

theorem Ssum_smul1 {R : Type} [CommRing R] (C : CutPasteCategory) (inv : C.Obj → R)
    (hM : ∀ X Y : C.Obj, inv (C.prod X Y) = inv X * inv Y) (a : Int × C.Obj)
    (m : List (Int × C.Obj)) : Ssum C inv (smul1 C a m) = (a.1 : R) * inv a.2 * Ssum C inv m := by
  induction m with
  | nil => simp [smul1, Ssum]
  | cons b m ih =>
    simp only [smul1, Ssum, ih, hM, Int.cast_mul]
    ring

theorem Ssum_mul {R : Type} [CommRing R] (C : CutPasteCategory) (inv : C.Obj → R)
    (hM : ∀ X Y : C.Obj, inv (C.prod X Y) = inv X * inv Y) (l m : List (Int × C.Obj)) :
    Ssum C inv (lmul C l m) = Ssum C inv l * Ssum C inv m := by
  induction l with
  | nil => simp [lmul, Ssum]
  | cons a l ih =>
    simp only [lmul, Ssum_append, Ssum_smul1 C inv hM, ih, Ssum]
    ring

theorem univ_exists (C : CutPasteCategory) {R : Type} (CRR : CommRingData R) (inv : C.Obj → R)
    (hE : inv C.empty = CRR.zero) (hP : inv C.pt = CRR.one)
    (hM : ∀ X Y : C.Obj, inv (C.prod X Y) = CRR.mul (inv X) (inv Y))
    (hC : ∀ X Z U : C.Obj, C.CutRel X Z U → inv X = CRR.add (inv Z) (inv U)) :
    ∃ φ : OMA.S_mo_196720.RingHom (k0Ring C) CRR, ∀ X : C.Obj, φ.toFun (k0Class X) = inv X := by
  letI : CommRing R := toCR CRR
  have hE' : inv C.empty = 0 := hE
  have hP' : inv C.pt = 1 := hP
  have hM' : ∀ X Y : C.Obj, inv (C.prod X Y) = inv X * inv Y := hM
  have hC' : ∀ X Z U : C.Obj, C.CutRel X Z U → inv X = inv Z + inv U := hC
  refine ⟨⟨Quot.lift (Ssum C inv) (fun _ _ h => Ssum_resp C inv hE' hC' h), ?_, ?_, ?_, ?_⟩, ?_⟩
  · show Ssum C inv [(1, C.empty)] = 0
    simp only [Ssum, hE', mul_zero, add_zero]
  · show Ssum C inv [(1, C.pt)] = 1
    simp only [Ssum, hP', Int.cast_one, mul_one, add_zero]
  · intro a b
    obtain ⟨l, rfl⟩ := Quot.exists_rep a
    obtain ⟨m, rfl⟩ := Quot.exists_rep b
    exact Ssum_append C inv l m
  · intro a b
    obtain ⟨l, rfl⟩ := Quot.exists_rep a
    obtain ⟨m, rfl⟩ := Quot.exists_rep b
    exact Ssum_mul C inv hM' l m
  · intro X
    show Ssum C inv [(1, X)] = inv X
    simp only [Ssum, Int.cast_one, one_mul, add_zero]

def kmk (C : CutPasteCategory) (l : List (Int × C.Obj)) : K0 C := Quot.mk (K0Rel C) l

theorem uniq_k0 (C : CutPasteCategory) {R : Type} (CRR : CommRingData R)
    (φ₁ φ₂ : OMA.S_mo_196720.RingHom (k0Ring C) CRR)
    (h : ∀ X : C.Obj, φ₁.toFun (k0Class X) = φ₂.toFun (k0Class X)) :
    ∀ α : K0 C, φ₁.toFun α = φ₂.toFun α := by
  have hzero : kmk C [] = (k0Ring C).zero :=
    Quot.sound (K0Rel.symm (K0Rel.empty_zero 1 []))
  have hnat : ∀ (X : C.Obj) (n : ℕ), φ₁.toFun (kmk C [((n : ℤ), X)])
      = φ₂.toFun (kmk C [((n : ℤ), X)]) := by
    intro X n
    induction n with
    | zero =>
      have e : kmk C [(((0 : ℕ) : ℤ), X)] = (k0Ring C).zero :=
        (Quot.sound (K0Rel.coeff_zero X [])).trans hzero
      rw [e, φ₁.map_zero, φ₂.map_zero]
    | succ n ih =>
      have e : kmk C [(((n + 1 : ℕ) : ℤ), X)]
          = (k0Ring C).add (kmk C [((n : ℤ), X)]) (k0Class X) := by
        have h1 := K0Rel.coeff_add (C := C) (n : ℤ) 1 X []
        rw [Nat.cast_succ]
        exact Quot.sound (K0Rel.symm h1)
      rw [e, φ₁.map_add, φ₂.map_add, ih, h X]
  have hint : ∀ (X : C.Obj) (c : ℤ), φ₁.toFun (kmk C [(c, X)])
      = φ₂.toFun (kmk C [(c, X)]) := by
    intro X c
    cases c with
    | ofNat n => exact hnat X n
    | negSucc n =>
      have e : (k0Ring C).add (kmk C [(Int.negSucc n, X)]) (kmk C [(((n + 1 : ℕ) : ℤ), X)])
          = (k0Ring C).zero := by
        have h1 := K0Rel.coeff_add (C := C) (Int.negSucc n) ((n + 1 : ℕ) : ℤ) X []
        have h2 : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by
          rw [Int.negSucc_eq]
          omega
        rw [h2] at h1
        exact (Quot.sound (K0Rel.trans h1 (K0Rel.coeff_zero X []))).trans hzero
      have c1 := congrArg φ₁.toFun e
      have c2 := congrArg φ₂.toFun e
      rw [φ₁.map_add, φ₁.map_zero, hnat X (n + 1)] at c1
      rw [φ₂.map_add, φ₂.map_zero] at c2
      exact cr_cancel CRR (c1.trans c2.symm)
  have hall : ∀ l : List (Int × C.Obj), φ₁.toFun (kmk C l) = φ₂.toFun (kmk C l) := by
    intro l
    induction l with
    | nil => rw [hzero, φ₁.map_zero, φ₂.map_zero]
    | cons a l ih =>
      obtain ⟨c, X⟩ := a
      have e : kmk C ((c, X) :: l) = (k0Ring C).add (kmk C [(c, X)]) (kmk C l) := rfl
      rw [e, φ₁.map_add, φ₂.map_add, hint X c, ih]
  intro α
  obtain ⟨l, rfl⟩ := Quot.exists_rep α
  exact hall l

theorem pillar1 : Pillar1GrothendieckRingAndPointCounting := by
  intro C
  refine ⟨k0Ring C, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro X Y
    exact congrArg (Quot.mk (K0Rel C))
      (show lmul C [(1, X)] [(1, Y)] = [(1, C.prod X Y)] by simp [lmul, smul1])
  · intro X Z U h
    exact Quot.sound (K0Rel.scissor 1 h [])
  · intro R CRR inv hE hP hM hC
    exact ⟨univ_exists C CRR inv hE hP hM hC,
      fun φ₁ φ₂ h₁ h₂ α => uniq_k0 C CRR φ₁ φ₂ (fun X => (h₁ X).trans (h₂ X).symm) α⟩
  · exact univ_exists C pcfRing C.ptCount C.ptCount_empty C.ptCount_pt C.ptCount_prod
      C.ptCount_cut

/-! Point counts of polynomial expressions. -/

theorem chi_zero {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) : χ.toFun CR.zero q = 0 :=
  congrFun χ.map_zero q

theorem chi_one {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) : χ.toFun CR.one q = 1 :=
  congrFun χ.map_one q

theorem chi_add {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) (a b : R) : χ.toFun (CR.add a b) q = χ.toFun a q + χ.toFun b q :=
  congrFun (χ.map_add a b) q

theorem chi_mul {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) (a b : R) : χ.toFun (CR.mul a b) q = χ.toFun a q * χ.toFun b q :=
  congrFun (χ.map_mul a b) q

theorem chi_neg {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) (a : R) : χ.toFun (CR.neg a) q = -χ.toFun a q := by
  have h := chi_add χ q (CR.neg a) a
  rw [CR.add_left_neg, chi_zero χ q] at h
  omega

theorem chi_nmul {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) (n : ℕ) : χ.toFun (ringNMul CR n CR.one) q = (n : ℤ) := by
  induction n with
  | zero => exact chi_zero χ q
  | succ n ih =>
    have h1 : χ.toFun (ringNMul CR (n + 1) CR.one) q
        = χ.toFun (ringNMul CR n CR.one) q + χ.toFun CR.one q := chi_add χ q _ _
    have h2 := chi_one χ q
    omega

theorem chi_zmul {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) (c : ℤ) : χ.toFun (ringZMul CR c CR.one) q = c := by
  cases c with
  | ofNat n => exact chi_nmul χ q n
  | negSucc n =>
    have h1 : χ.toFun (ringZMul CR (Int.negSucc n) CR.one) q
        = χ.toFun (CR.neg (ringNMul CR (n + 1) CR.one)) q := rfl
    have h2 := chi_neg χ q (ringNMul CR (n + 1) CR.one)
    have h3 := chi_nmul χ q (n + 1)
    have h4 := Int.negSucc_eq n
    omega

theorem chi_eval {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (L : R) (q : PrimePower) (P : IntPoly) :
    χ.toFun (polyEvalRing CR P L) q = polyEval P (χ.toFun L q) := by
  induction P with
  | nil => exact chi_zero χ q
  | cons c cs ih =>
    have h1 : χ.toFun (polyEvalRing CR (c :: cs) L) q
        = χ.toFun (ringZMul CR c CR.one) q + χ.toFun (CR.mul L (polyEvalRing CR cs L)) q :=
      chi_add χ q _ _
    have h2 := chi_mul χ q L (polyEvalRing CR cs L)
    have h3 := chi_zmul χ q c
    show χ.toFun (polyEvalRing CR (c :: cs) L) q = c + χ.toFun L q * polyEval cs (χ.toFun L q)
    rw [h1, h2, h3, ih]

theorem chi_pow {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (q : PrimePower) (x : R) (n : ℕ) : χ.toFun (ringPow CR x n) q = (χ.toFun x q) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact chi_one χ q
  | succ n ih =>
    have h1 := chi_mul χ q x (ringPow CR x n)
    rw [pow_succ', ← ih]
    exact h1

theorem chi_proj_pos {R : Type} {CR : CommRingData R} (χ : OMA.S_mo_196720.RingHom CR pcfRing)
    (L : R) (q : PrimePower) (hL : 0 < χ.toFun L q) (n : ℕ) :
    0 < χ.toFun (projClass CR L n) q := by
  induction n with
  | zero =>
    have h := chi_one χ q
    show 0 < χ.toFun CR.one q
    omega
  | succ n ih =>
    have h1 : χ.toFun (projClass CR L (n + 1)) q
        = χ.toFun (projClass CR L n) q + χ.toFun (ringPow CR L (n + 1)) q := chi_add χ q _ _
    have h2 := chi_pow χ q L (n + 1)
    have h3 := pow_pos hL (n + 1)
    linarith

theorem qval_pos (q : PrimePower) : (0 : ℤ) < Int.ofNat q.val := by
  have h2 : 2 ≤ q.p := q.p_prime.1
  have h : 0 < q.val := pow_pos (by omega) q.r
  rw [Int.ofNat_eq_coe]
  exact_mod_cast h

/-! Polynomials over the integers. -/

theorem isPrimeNat_of_prime {n : ℕ} (h : Nat.Prime n) : IsPrimeNat n := by
  refine ⟨h.two_le, fun d hd hdn hmod => ?_⟩
  rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

def mkPP (n k : ℕ) (hn : Nat.Prime n) (hk : 1 ≤ k) : PrimePower :=
  ⟨n, k, isPrimeNat_of_prime hn, hk⟩

theorem mkPP_ofNat (n k : ℕ) (hn : Nat.Prime n) (hk : 1 ≤ k) :
    Int.ofNat (mkPP n k hn hk).val = (n : ℤ) ^ k := by
  show Int.ofNat (n ^ k) = (n : ℤ) ^ k
  rw [Int.ofNat_eq_coe, Nat.cast_pow]

noncomputable def toPoly : IntPoly → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * toPoly cs

theorem toPoly_eval (P : IntPoly) (x : ℤ) : (toPoly P).eval x = polyEval P x := by
  induction P with
  | nil => simp [toPoly, polyEval]
  | cons c cs ih => simp [toPoly, polyEval, ih]

theorem toPoly_coeff (P : IntPoly) (i : ℕ) : (toPoly P).coeff i = polyCoeff P i := by
  induction P generalizing i with
  | nil => simp [toPoly, polyCoeff]
  | cons c cs ih =>
    cases i with
    | zero => simp [toPoly, polyCoeff]
    | succ j =>
      show (Polynomial.C c + Polynomial.X * toPoly cs).coeff (j + 1) = polyCoeff cs j
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, ih, zero_add]

theorem poly_zero (p : Polynomial ℤ) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ n : ℕ, Nat.Prime n → 3 ≤ n → p.eval ((n : ℤ) ^ k) = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨n, hn, hnp⟩ := Nat.exists_infinite_primes (B.toNat + 3)
  have hroot : ((n : ℤ) ^ k) ∈ {x : ℤ | Polynomial.IsRoot p x} := h n hnp (by omega)
  have hle : (n : ℤ) ^ k ≤ B := hB hroot
  have h1 : (n : ℤ) ≤ (n : ℤ) ^ k := le_self_pow₀ (by omega) (by omega)
  have h3 : B ≤ (B.toNat : ℤ) := Int.self_le_toNat B
  have h4 : ((B.toNat + 3 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  push_cast at h4
  linarith

theorem polyEq_of_agree (P Q : IntPoly)
    (h : ∀ q : PrimePower, polyEval P (Int.ofNat q.val) = polyEval Q (Int.ofNat q.val)) :
    PolyEq P Q := by
  have hz : toPoly P - toPoly Q = 0 := by
    apply poly_zero _ 1 le_rfl
    intro n hn _
    have e := h (mkPP n 1 hn le_rfl)
    rw [mkPP_ofNat] at e
    rw [Polynomial.eval_sub, toPoly_eval, toPoly_eval, e, sub_self]
  intro i
  have e := congrArg (fun p => Polynomial.coeff p i) (sub_eq_zero.mp hz)
  simp only [toPoly_coeff] at e
  exact e

theorem no_gauss :
    ¬ ∃ P : IntPoly, ∀ q : PrimePower, polyEval P (Int.ofNat q.val) = gaussPtCount q := by
  rintro ⟨P, hP⟩
  have h12 : 1 ≤ 2 := by norm_num
  have hz : toPoly P - Polynomial.C 2 = 0 := by
    apply poly_zero _ 2 h12
    intro n hn h3
    have hodd : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      · exact h1
    have h4 : n ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod]
      have : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases this with h | h <;> simp [h]
    have h2 : ¬ (n ^ 2 % 2 = 0) := by
      generalize n ^ 2 = m at h4 ⊢
      omega
    have hg : gaussPtCount (mkPP n 2 hn h12) = 2 := by
      show (if n ^ 2 % 2 = 0 then (1 : ℤ) else if n ^ 2 % 4 = 1 then 2 else 0) = 2
      rw [if_neg h2, if_pos h4]
    have e := hP (mkPP n 2 hn h12)
    rw [hg, mkPP_ofNat] at e
    rw [Polynomial.eval_sub, Polynomial.eval_C, toPoly_eval, e, sub_self]
  have e := hP (mkPP 3 1 Nat.prime_three le_rfl)
  have hg : gaussPtCount (mkPP 3 1 Nat.prime_three le_rfl) = 0 := by decide
  rw [hg, mkPP_ofNat, ← toPoly_eval, sub_eq_zero.mp hz, Polynomial.eval_C] at e
  norm_num at e

/-! Evaluations in an abstract ring depend only on the coefficients. -/

theorem pev_zero {R : Type} (CR : CommRingData R) (L : R) (P : IntPoly) :
    PolyEq P [] → polyEvalRing CR P L = CR.zero := by
  induction P with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    have hc : c = 0 := h 0
    have hcs : PolyEq cs [] := fun i => h (i + 1)
    show CR.add (ringZMul CR c CR.one) (CR.mul L (polyEvalRing CR cs L)) = CR.zero
    rw [ih hcs, hc, cr_mul_zero]
    exact CR.zero_add CR.zero

theorem pev_ext {R : Type} (CR : CommRingData R) (L : R) (P : IntPoly) :
    ∀ Q : IntPoly, PolyEq P Q → polyEvalRing CR P L = polyEvalRing CR Q L := by
  induction P with
  | nil =>
    intro Q h
    exact (pev_zero CR L Q (fun i => (h i).symm)).symm
  | cons c cs ih =>
    intro Q h
    cases Q with
    | nil => exact pev_zero CR L (c :: cs) h
    | cons d ds =>
      have hcd : c = d := h 0
      have hrest : PolyEq cs ds := fun i => h (i + 1)
      show CR.add (ringZMul CR c CR.one) (CR.mul L (polyEvalRing CR cs L))
        = CR.add (ringZMul CR d CR.one) (CR.mul L (polyEvalRing CR ds L))
      rw [hcd, ih ds hrest]

theorem pillar2 : Pillar2TatePolynomialInjectivityAndArtinBoundary := by
  refine ⟨fun P h => polyEq_of_agree P [] h, ?_, no_gauss⟩
  intro R CR χ L hL P Q
  have hev : ∀ (S : IntPoly) (q : PrimePower),
      χ.toFun (polyEvalRing CR S L) q = polyEval S (Int.ofNat q.val) := by
    intro S q
    rw [chi_eval, hL q]
  have key : χ.toFun (polyEvalRing CR P L) = χ.toFun (polyEvalRing CR Q L) → PolyEq P Q := by
    intro he
    apply polyEq_of_agree
    intro q
    rw [← hev P q, ← hev Q q, he]
  exact ⟨⟨key, fun h => by rw [pev_ext CR L P Q h]⟩,
    ⟨fun h => key (by rw [h]), pev_ext CR L P Q⟩⟩

/-! Kernel inclusions. -/

theorem eval_nonneg (P : IntPoly) (x : ℤ) (hx : 0 ≤ x) :
    (∀ i, 0 ≤ polyCoeff P i) → 0 ≤ polyEval P x := by
  induction P with
  | nil => intro _; exact le_refl (0 : ℤ)
  | cons c cs ih =>
    intro hP
    have hc : 0 ≤ c := hP 0
    have hcs : 0 ≤ polyEval cs x := ih (fun i => hP (i + 1))
    show 0 ≤ c + x * polyEval cs x
    exact add_nonneg hc (mul_nonneg hx hcs)

theorem eval_pos (P : IntPoly) (x : ℤ) (hx : 0 < x) :
    (∀ i, 0 ≤ polyCoeff P i) → (∃ i, 0 < polyCoeff P i) → 0 < polyEval P x := by
  induction P with
  | nil =>
    intro _ hpos
    obtain ⟨i, hi⟩ := hpos
    exact absurd hi (lt_irrefl 0)
  | cons c cs ih =>
    intro hP hpos
    have hc : 0 ≤ c := hP 0
    have hcs' : ∀ i, 0 ≤ polyCoeff cs i := fun i => hP (i + 1)
    have hcs : 0 ≤ polyEval cs x := eval_nonneg cs x hx.le hcs'
    show 0 < c + x * polyEval cs x
    obtain ⟨i, hi⟩ := hpos
    cases i with
    | zero =>
      have hc' : 0 < c := hi
      exact add_pos_of_pos_of_nonneg hc' (mul_nonneg hx.le hcs)
    | succ j =>
      have hj : 0 < polyCoeff cs j := hi
      have hpos' := ih hcs' ⟨j, hj⟩
      exact add_pos_of_nonneg_of_pos hc (mul_pos hx hpos')

theorem pillar3 : Pillar3KernelNilradicalAndLefschetzTorsion := by
  intro R CR χ L hL
  have hLpos : ∀ q : PrimePower, 0 < χ.toFun L q := fun q => by
    rw [hL q]
    exact qval_pos q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α n h
    funext q
    have h1 := chi_pow χ q α n
    rw [h, chi_zero χ q] at h1
    show χ.toFun α q = 0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at h1
    · exact (pow_eq_zero_iff hn.ne').mp h1.symm
  · intro α n h
    funext q
    have h1 := chi_mul χ q (ringPow CR L n) α
    rw [h, chi_zero χ q, chi_pow χ q L n] at h1
    have h2 : (χ.toFun L q) ^ n ≠ 0 := pow_ne_zero n (hLpos q).ne'
    show χ.toFun α q = 0
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact absurd h3 h2
    · exact h3
  · intro α n h
    funext q
    have h1 := chi_mul χ q (projClass CR L n) α
    rw [h, chi_zero χ q] at h1
    have h2 := chi_proj_pos χ L q (hLpos q) n
    show χ.toFun α q = 0
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact absurd h3 h2.ne'
    · exact h3
  · intro P α hP h
    funext q
    have h1 := chi_mul χ q (polyEvalRing CR P L) α
    rw [h, chi_zero χ q, chi_eval χ L q P] at h1
    have h2 : 0 < polyEval P (χ.toFun L q) := eval_pos P _ (hLpos q) hP.1 hP.2
    show χ.toFun α q = 0
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact absurd h3 h2.ne'
    · exact h3

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_196720.main :=
  ⟨Sol.pillar1, Sol.pillar2, Sol.pillar3⟩
