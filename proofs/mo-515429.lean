import OMAStatements.S_mo_515429
import Mathlib

open OMA.S_mo_515429

namespace Sol

/-! Generic lemmas in a monoidal base `V` -/

section VLemmas

variable {V : VBase}

/-- The morphism induced by an equality of objects. -/
def eqH (V : VBase) {X Y : V.Obj} (h : X = Y) : V.Hom X Y :=
  Eq.rec (motive := fun Z _ => V.Hom X Z) (V.id X) h

theorem eqH_self {X : V.Obj} (h : X = X) : eqH V h = V.id X := rfl

theorem eqH_comp_eqH {X Y Z : V.Obj} (h1 : X = Y) (h2 : Y = Z) :
    V.comp (eqH V h2) (eqH V h1) = eqH V (h1.trans h2) := by
  subst h1; subst h2; exact V.id_comp _

theorem eqH_comp_eqH_assoc {W X Y Z : V.Obj} (h1 : X = Y) (h2 : Y = Z) (f : V.Hom W X) :
    V.comp (eqH V h2) (V.comp (eqH V h1) f) = V.comp (eqH V (h1.trans h2)) f := by
  rw [← V.comp_assoc, eqH_comp_eqH]

theorem eqH_tensor {X X' Y Y' : V.Obj} (h1 : X = X') (h2 : Y = Y') :
    V.tensorHom (eqH V h1) (eqH V h2) = eqH V (congrArg₂ V.tensor h1 h2) := by
  subst h1; subst h2; exact V.tensor_id _ _

theorem ndrec_tgt {α : Sort _} {T : α → V.Obj} {S : V.Obj} {a b : α} (m : V.Hom S (T a))
    (e : a = b) :
    (Eq.ndrec (motive := fun k => V.Hom S (T k)) m e) = V.comp (eqH V (congrArg T e)) m := by
  subst e; exact (V.id_comp m).symm

theorem ndrec_src {α : Sort _} {T : α → V.Obj} {Y : V.Obj} {a b : α} (m : V.Hom (T a) Y)
    (e : a = b) :
    (Eq.ndrec (motive := fun k => V.Hom (T k) Y) m e) = V.comp m (eqH V (congrArg T e.symm)) := by
  subst e; exact (V.comp_id m).symm

theorem ra {W X Y Z : V.Obj} {a : V.Hom Y Z} {b : V.Hom X Y} {c : V.Hom X Z}
    (h : V.comp a b = c) (k : V.Hom W X) : V.comp a (V.comp b k) = V.comp c k := by
  rw [← V.comp_assoc, h]

theorem tensor_id_comp {A X Y Z : V.Obj} (g : V.Hom Y Z) (f : V.Hom X Y) :
    V.tensorHom (V.id A) (V.comp g f) =
      V.comp (V.tensorHom (V.id A) g) (V.tensorHom (V.id A) f) := by
  rw [← V.tensor_comp, V.id_comp]

theorem tensor_comp_id {A X Y Z : V.Obj} (g : V.Hom Y Z) (f : V.Hom X Y) :
    V.tensorHom (V.comp g f) (V.id A) =
      V.comp (V.tensorHom g (V.id A)) (V.tensorHom f (V.id A)) := by
  rw [← V.tensor_comp, V.id_comp]

theorem tensor_split_l {X X' Y Y' : V.Obj} (f : V.Hom X X') (g : V.Hom Y Y') :
    V.tensorHom f g = V.comp (V.tensorHom f (V.id Y')) (V.tensorHom (V.id X) g) := by
  rw [← V.tensor_comp, V.comp_id, V.id_comp]

theorem tensor_split_r {X X' Y Y' : V.Obj} (f : V.Hom X X') (g : V.Hom Y Y') :
    V.tensorHom f g = V.comp (V.tensorHom (V.id X') g) (V.tensorHom f (V.id Y)) := by
  rw [← V.tensor_comp, V.comp_id, V.id_comp]

theorem tensor_id_comp_assoc {A X Y Z W : V.Obj} (g : V.Hom Y Z) (f : V.Hom X Y)
    (k : V.Hom W (V.tensor A X)) :
    V.comp (V.tensorHom (V.id A) g) (V.comp (V.tensorHom (V.id A) f) k) =
      V.comp (V.tensorHom (V.id A) (V.comp g f)) k := by
  rw [← V.comp_assoc, ← tensor_id_comp]

theorem tensor_id_comp_tail {A X Y Z : V.Obj} (g : V.Hom Y Z) (f : V.Hom X Y) :
    V.comp (V.tensorHom (V.id A) g) (V.tensorHom (V.id A) f) =
      V.tensorHom (V.id A) (V.comp g f) := (tensor_id_comp g f).symm

theorem runitInv_nat {X Y : V.Obj} (f : V.Hom X Y) :
    V.comp (V.runitInv Y) f = V.comp (V.tensorHom f (V.id V.unit)) (V.runitInv X) := by
  calc V.comp (V.runitInv Y) f
      = V.comp (V.runitInv Y) (V.comp f (V.comp (V.runit X) (V.runitInv X))) := by
        rw [V.runit_inv_hom, V.comp_id]
    _ = V.comp (V.runitInv Y) (V.comp (V.comp f (V.runit X)) (V.runitInv X)) := by
        rw [V.comp_assoc]
    _ = V.comp (V.runitInv Y)
          (V.comp (V.comp (V.runit Y) (V.tensorHom f (V.id V.unit))) (V.runitInv X)) := by
        rw [V.runit_nat]
    _ = V.comp (V.tensorHom f (V.id V.unit)) (V.runitInv X) := by
        rw [V.comp_assoc, ← V.comp_assoc (V.runitInv Y), V.runit_hom_inv, V.id_comp]

theorem lunit_runitInv_unit : V.comp (V.lunit V.unit) (V.runitInv V.unit) = V.id V.unit := by
  rw [V.lunit_unit, V.runit_inv_hom]

theorem assoc_runitInv (X Y : V.Obj) :
    V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y)) =
      V.tensorHom (V.id X) (V.runitInv Y) := by
  have h := V.runit_tensor X Y
  calc V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y))
      = V.comp (V.tensorHom (V.id X) (V.comp (V.runitInv Y) (V.runit Y)))
          (V.comp (V.assoc X Y V.unit) (V.runitInv (V.tensor X Y))) := by
        rw [V.runit_hom_inv, V.tensor_id, V.id_comp]
    _ = V.comp (V.tensorHom (V.id X) (V.runitInv Y))
          (V.comp (V.comp (V.tensorHom (V.id X) (V.runit Y)) (V.assoc X Y V.unit))
            (V.runitInv (V.tensor X Y))) := by
        simp only [tensor_id_comp, V.comp_assoc]
    _ = V.tensorHom (V.id X) (V.runitInv Y) := by
        rw [h, V.runit_inv_hom, V.comp_id]

end VLemmas

/-! The unit `V`-category and the empty graded fibration -/

abbrev unitVCat (V : VBase) : VCat V where
  Ob := PUnit
  hom _ _ := V.unit
  id _ := V.id V.unit
  comp _ _ _ := V.lunit V.unit
  id_comp _ _ := by rw [V.tensor_id, V.comp_id]
  comp_id _ _ := by rw [V.tensor_id, V.comp_id, V.lunit_unit]
  comp_assoc _ _ _ _ := by rw [V.comp_assoc, V.triangle, V.lunit_unit]

def emptyGF (V : VBase) (C : SmallCat) : GradedVFibration V C where
  FiberOb _ := Empty
  hom _ x _ := Empty.elim x
  id _ x := Empty.elim x
  comp _ _ x _ _ := Empty.elim x
  id_comp _ x _ := Empty.elim x
  comp_id _ x _ := Empty.elim x
  comp_assoc _ _ _ w _ _ _ := Empty.elim w
  pb _ y := y
  pb_id _ x := Empty.elim x
  pb_comp _ _ z := Empty.elim z
  cartIso _ x _ := Empty.elim x
  cartIso_id _ x _ := Empty.elim x
  cartIso_comp _ _ x _ _ := Empty.elim x

/-! Part 3: `F₂`-matrices -/

section F2

def b2z (b : Bool) : ZMod 2 := cond b 1 0

theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

theorem b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem b2z_xorSum : ∀ {n : Nat} (f : Fin n → Bool), b2z (xorSum f) = ∑ i, b2z (f i)
  | 0, _ => by simp [xorSum, b2z]
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← b2z_xorSum (fun i => f i.succ)]
    exact b2z_xor _ _

theorem mm_b2z {n m k : Nat} (A : Fin m → Fin k → Bool) (B : Fin n → Fin m → Bool)
    (i : Fin n) (j : Fin k) :
    b2z (f2MatMul A B i j) = ∑ r, b2z (B i r) * b2z (A r j) := by
  simp only [f2MatMul, b2z_xorSum, b2z_and]

theorem mat_ext {n m : Nat} {A B : Fin n → Fin m → Bool}
    (h : ∀ i j, b2z (A i j) = b2z (B i j)) : A = B :=
  funext fun i => funext fun j => b2z_inj (h i j)

theorem xorSum_single {n : Nat} (f : Fin n → Bool) (k : Fin n)
    (h : ∀ r, r ≠ k → f r = false) : xorSum f = f k := by
  apply b2z_inj
  rw [b2z_xorSum, Finset.sum_eq_single k (fun r _ hr => by rw [h r hr]; rfl)
    (fun hk => absurd (Finset.mem_univ k) hk)]

def valMat (n m : Nat) : Fin n → Fin m → Bool := fun i j => decide (i.val = j.val)

theorem mul_valMat_right {n m k : Nat} (A : Fin m → Fin k → Bool) (i : Fin n) (j : Fin k)
    (r : Fin m) (hr : r.val = i.val) : f2MatMul A (valMat n m) i j = A r j := by
  unfold f2MatMul
  rw [xorSum_single _ r]
  · simp [valMat, hr]
  · intro s hs
    have : i.val ≠ s.val := fun e => hs (Fin.ext (e.symm.trans hr.symm))
    simp [valMat, this]

theorem mul_valMat_left {n m k : Nat} (B : Fin n → Fin m → Bool) (i : Fin n) (j : Fin k)
    (r : Fin m) (hr : r.val = j.val) : f2MatMul (valMat m k) B i j = B i r := by
  unfold f2MatMul
  rw [xorSum_single _ r]
  · simp [valMat, hr]
  · intro s hs
    have : s.val ≠ j.val := fun e => hs (Fin.ext (e.trans hr.symm))
    simp [valMat, this]

theorem idMat_eq (n : Nat) : f2IdMat n = valMat n n := by
  funext i j; simp [f2IdMat, valMat, Fin.ext_iff]

theorem mul_id_left {n m : Nat} (B : Fin n → Fin m → Bool) : f2MatMul (f2IdMat m) B = B := by
  funext i j; rw [idMat_eq, mul_valMat_left B i j j rfl]

theorem mul_id_right {n m : Nat} (A : Fin n → Fin m → Bool) : f2MatMul A (f2IdMat n) = A := by
  funext i j; rw [idMat_eq, mul_valMat_right A i j i rfl]

theorem mm_assoc {n m k l : Nat} (h : Fin k → Fin l → Bool) (g : Fin m → Fin k → Bool)
    (f : Fin n → Fin m → Bool) : f2MatMul (f2MatMul h g) f = f2MatMul h (f2MatMul g f) := by
  apply mat_ext; intro i j
  simp only [mm_b2z, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem valMat_comp {n m k : Nat} (h : n = m) :
    f2MatMul (valMat m k) (valMat n m) = valMat n k := by
  funext i j
  rw [mul_valMat_right (m := m) (valMat m k) i j ⟨i.val, by omega⟩ rfl]
  rfl

theorem fpf_val {a b : Nat} (p : Fin a × Fin b) :
    (finProdFinEquiv p).val = p.2.val + b * p.1.val := rfl

theorem kron_fpf {n₁ m₁ n₂ m₂ : Nat} (A : Fin n₁ → Fin m₁ → Bool) (B : Fin n₂ → Fin m₂ → Bool)
    (p : Fin n₁ × Fin n₂) (q : Fin m₁ × Fin m₂) :
    f2Kron A B (finProdFinEquiv p) (finProdFinEquiv q) = (A p.1 q.1 && B p.2 q.2) := by
  have hn : n₂ ≠ 0 := by have := p.2.isLt; omega
  have hm : m₂ ≠ 0 := by have := q.2.isLt; omega
  have hdiv : ∀ {a b : Nat} (x : Fin a × Fin b), (finProdFinEquiv x).val / b = x.1.val := by
    intro a b x
    have hb : 0 < b := by have := x.2.isLt; omega
    rw [fpf_val, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt x.2.isLt, Nat.zero_add]
  have hmod : ∀ {a b : Nat} (x : Fin a × Fin b), (finProdFinEquiv x).val % b = x.2.val := by
    intro a b x
    rw [fpf_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]
  unfold f2Kron
  rw [dif_neg hn, dif_neg hm]
  have e1 : ∀ h, (⟨(finProdFinEquiv p).val / n₂, h⟩ : Fin n₁) = p.1 := fun h => Fin.ext (hdiv p)
  have e2 : ∀ h, (⟨(finProdFinEquiv q).val / m₂, h⟩ : Fin m₁) = q.1 := fun h => Fin.ext (hdiv q)
  have e3 : ∀ h, (⟨(finProdFinEquiv p).val % n₂, h⟩ : Fin n₂) = p.2 := fun h => Fin.ext (hmod p)
  have e4 : ∀ h, (⟨(finProdFinEquiv q).val % m₂, h⟩ : Fin m₂) = q.2 := fun h => Fin.ext (hmod q)
  simp only [e1, e2, e3, e4]

theorem kron_id (n m : Nat) : f2Kron (f2IdMat n) (f2IdMat m) = f2IdMat (n * m) := by
  funext i j
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective j
  rw [kron_fpf]
  simp [f2IdMat, Prod.ext_iff]

theorem kron_mul {n₁ m₁ k₁ n₂ m₂ k₂ : Nat} (A₁ : Fin m₁ → Fin k₁ → Bool)
    (B₁ : Fin n₁ → Fin m₁ → Bool) (A₂ : Fin m₂ → Fin k₂ → Bool) (B₂ : Fin n₂ → Fin m₂ → Bool) :
    f2Kron (f2MatMul A₁ B₁) (f2MatMul A₂ B₂) = f2MatMul (f2Kron A₁ A₂) (f2Kron B₁ B₂) := by
  apply mat_ext; intro i j
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective j
  rw [kron_fpf, b2z_and, mm_b2z, mm_b2z, mm_b2z, ← Equiv.sum_comp finProdFinEquiv,
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rw [kron_fpf, kron_fpf, b2z_and, b2z_and]
  ring

def FV : VBase where
  Obj := ULift.{1} Nat
  Hom X Y := Fin X.down → Fin Y.down → Bool
  id X := f2IdMat X.down
  comp g f := f2MatMul g f
  id_comp f := mul_id_left f
  comp_id f := mul_id_right f
  comp_assoc h g f := mm_assoc h g f
  unit := ULift.up 1
  tensor X Y := ULift.up (X.down * Y.down)
  tensorHom A B := f2Kron A B
  tensor_id X Y := kron_id X.down Y.down
  tensor_comp g₁ f₁ g₂ f₂ := kron_mul g₁ f₁ g₂ f₂
  lunit X := valMat (1 * X.down) X.down
  runit X := valMat (X.down * 1) X.down
  runitInv X := valMat X.down (X.down * 1)
  runit_inv_hom X := by
    show f2MatMul (valMat (X.down * 1) X.down) (valMat X.down (X.down * 1)) = f2IdMat X.down
    rw [valMat_comp (Nat.mul_one _).symm, idMat_eq]
  runit_hom_inv X := by
    show f2MatMul (valMat X.down (X.down * 1)) (valMat (X.down * 1) X.down) = f2IdMat (X.down * 1)
    rw [valMat_comp (Nat.mul_one _), idMat_eq]
  assoc X Y Z := valMat (X.down * Y.down * Z.down) (X.down * (Y.down * Z.down))
  assocInv X Y Z := valMat (X.down * (Y.down * Z.down)) (X.down * Y.down * Z.down)
  assoc_inv_hom X Y Z := by
    show f2MatMul (valMat (X.down * Y.down * Z.down) (X.down * (Y.down * Z.down)))
      (valMat (X.down * (Y.down * Z.down)) (X.down * Y.down * Z.down)) =
        f2IdMat (X.down * (Y.down * Z.down))
    rw [valMat_comp (Nat.mul_assoc _ _ _).symm, idMat_eq]
  assoc_hom_inv X Y Z := by
    show f2MatMul (valMat (X.down * (Y.down * Z.down)) (X.down * Y.down * Z.down))
      (valMat (X.down * Y.down * Z.down) (X.down * (Y.down * Z.down))) =
        f2IdMat (X.down * Y.down * Z.down)
    rw [valMat_comp (Nat.mul_assoc _ _ _), idMat_eq]
  lunit_nat {X Y} f := by
    show f2MatMul f (valMat (1 * X.down) X.down) =
      f2MatMul (valMat (1 * Y.down) Y.down) (f2Kron (f2IdMat 1) f)
    funext i j
    obtain ⟨⟨u, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    rw [mul_valMat_right f _ j b (by simp [fpf_val]),
      mul_valMat_left _ _ j (finProdFinEquiv ((0 : Fin 1), j)) (by simp [fpf_val]), kron_fpf]
    simp [f2IdMat]
  runit_nat {X Y} f := by
    show f2MatMul f (valMat (X.down * 1) X.down) =
      f2MatMul (valMat (Y.down * 1) Y.down) (f2Kron f (f2IdMat 1))
    funext i j
    obtain ⟨⟨b, u⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    rw [mul_valMat_right f _ j b (by simp [fpf_val]),
      mul_valMat_left _ _ j (finProdFinEquiv (j, (0 : Fin 1))) (by simp [fpf_val]), kron_fpf]
    simp [f2IdMat]
  assoc_nat {X₁ Y₁ X₂ Y₂ X₃ Y₃} f₁ f₂ f₃ := by
    show f2MatMul (f2Kron f₁ (f2Kron f₂ f₃))
        (valMat (X₁.down * X₂.down * X₃.down) (X₁.down * (X₂.down * X₃.down))) =
      f2MatMul (valMat (Y₁.down * Y₂.down * Y₃.down) (Y₁.down * (Y₂.down * Y₃.down)))
        (f2Kron (f2Kron f₁ f₂) f₃)
    funext i j
    obtain ⟨⟨i', c⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i'
    obtain ⟨⟨a', j'⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨b', c'⟩, rfl⟩ := finProdFinEquiv.surjective j'
    rw [mul_valMat_right _ _ _ (finProdFinEquiv (a, finProdFinEquiv (b, c)))
        (by simp only [fpf_val]; ring),
      mul_valMat_left _ _ _ (finProdFinEquiv (finProdFinEquiv (a', b'), c'))
        (by simp only [fpf_val]; ring),
      kron_fpf, kron_fpf, kron_fpf, kron_fpf]
    simp [Bool.and_assoc]
  lunit_unit := rfl
  triangle X Y := by
    show f2MatMul (f2Kron (f2IdMat X.down) (valMat (1 * Y.down) Y.down))
        (valMat (X.down * 1 * Y.down) (X.down * (1 * Y.down))) =
      f2Kron (valMat (X.down * 1) X.down) (f2IdMat Y.down)
    funext i j
    obtain ⟨⟨i', c⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective i'
    obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    rw [mul_valMat_right _ _ _ (finProdFinEquiv (a, finProdFinEquiv ((0 : Fin 1), c)))
        (by simp only [fpf_val]; simp),
      kron_fpf, kron_fpf]
    simp [f2IdMat, valMat, fpf_val, Fin.ext_iff]
  runit_tensor X Y := by
    show f2MatMul (f2Kron (f2IdMat X.down) (valMat (Y.down * 1) Y.down))
        (valMat (X.down * Y.down * 1) (X.down * (Y.down * 1))) =
      valMat (X.down * Y.down * 1) (X.down * Y.down)
    funext i j
    obtain ⟨⟨i', u⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i'
    obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    rw [mul_valMat_right _ _ _ (finProdFinEquiv (a, finProdFinEquiv (b, (0 : Fin 1))))
        (by simp only [fpf_val]; simp; try ring),
      kron_fpf]
    have key : (b.val + Y.down * a.val = b'.val + Y.down * a'.val) ↔ (a = a' ∧ b = b') := by
      have := (finProdFinEquiv (m := X.down) (n := Y.down)).injective.eq_iff (a := (a, b))
        (b := (a', b'))
      rw [← Fin.val_inj, fpf_val, fpf_val] at this
      simpa [Prod.ext_iff] using this
    simp [f2IdMat, valMat, fpf_val, key, Fin.val_inj]

theorem FV_isF2 : IsFinVectF2 FV :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def zeroVCat : VCat FV where
  Ob := PUnit
  hom _ _ := ULift.up 0
  id _ := fun _ j => Fin.elim0 j
  comp _ _ _ := fun _ j => Fin.elim0 j
  id_comp _ _ := funext fun _ => funext fun j => Fin.elim0 j
  comp_id _ _ := funext fun _ => funext fun j => Fin.elim0 j
  comp_assoc _ _ _ _ := funext fun _ => funext fun j => Fin.elim0 j

theorem part3 : IsTerminalUnit setVBase.toVBase ∧
      ∃ (V : VBase),
        IsFinVectF2 V ∧
        ¬ IsTerminalUnit V ∧
        ∃ (Z U : VCat V),
          Z.Ob = PUnit ∧ U.Ob = PUnit ∧
          (∀ x y, Z.hom x y ≠ V.unit) ∧
          (∀ x y, U.hom x y = V.unit) ∧
          Nonempty (GradedVFibration V unitSmallCat) ∧
          ¬ Nonempty (VFunctor Z U) := by
  refine ⟨fun X => ⟨⟨fun _ => PUnit.unit⟩, fun t₁ t₂ => funext fun _ => rfl⟩, FV, FV_isF2, ?_,
    zeroVCat, unitVCat FV, rfl, rfl, fun _ _ h => ?_, fun _ _ => rfl, ⟨emptyGF FV _⟩, ?_⟩
  · intro h
    have h2 := congrFun (congrFun ((h FV.unit).2 (f2IdMat 1) (fun _ _ => false))
      (⟨0, Nat.zero_lt_one⟩ : Fin 1)) (⟨0, Nat.zero_lt_one⟩ : Fin 1)
    exact Bool.noConfusion h2
  · have : (0 : Nat) = 1 := congrArg ULift.down h
    exact absurd this (by decide)
  · rintro ⟨G⟩
    have h := congrFun (congrFun (G.map_id PUnit.unit) (⟨0, Nat.zero_lt_one⟩ : Fin 1))
      (⟨0, Nat.zero_lt_one⟩ : Fin 1)
    have h2 : false = true := h
    exact Bool.noConfusion h2

end F2

/-! The Grothendieck construction of an indexed `V`-category -/

section Groth

variable {V : VBase} {C : SmallCat}

abbrev idF (K : VCat V) : VFunctor K K where
  obj x := x
  map x y := V.id (K.hom x y)
  map_id x := V.id_comp (K.id x)
  map_comp x y z := by rw [V.id_comp, V.tensor_id, V.comp_id]

abbrev compF {E D K : VCat V} (G : VFunctor D K) (F : VFunctor E D) : VFunctor E K where
  obj x := G.obj (F.obj x)
  map x y := V.comp (G.map (F.obj x) (F.obj y)) (F.map x y)
  map_id x := by rw [V.comp_assoc, F.map_id, G.map_id]
  map_comp x y z := by
    rw [V.comp_assoc, F.map_comp, ← V.comp_assoc, G.map_comp, V.comp_assoc, ← V.tensor_comp]

theorem vfunctor_ext {K L : VCat V} (G H : VFunctor K L) (hobj : ∀ x, G.obj x = H.obj x)
    (hmap : ∀ x y, V.comp (eqH V (congrArg₂ L.hom (hobj x) (hobj y))) (G.map x y) = H.map x y) :
    G = H := by
  obtain ⟨go, gm, _, _⟩ := G
  obtain ⟨ho, hm, _, _⟩ := H
  have e : go = ho := funext hobj
  subst e
  have e2 : gm = hm := by
    funext x y
    have := hmap x y
    rwa [eqH_self, V.id_comp] at this
  subst e2
  rfl

theorem rid_obj (F : IndexedVCat V C) (c : C.Obj) (x : (F.fiber c).Ob) :
    (F.reindex (C.id c)).obj x = x :=
  congrArg (fun G => VFunctor.obj G x) (F.reindex_id c)

theorem rcomp_obj (F : IndexedVCat V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (z : (F.fiber c).Ob) :
    (F.reindex (C.comp g f)).obj z = (F.reindex f).obj ((F.reindex g).obj z) :=
  congrArg (fun G => VFunctor.obj G z) (F.reindex_comp g f)

abbrev gHom (F : IndexedVCat V C) {c d : C.Obj} (f : C.Hom c d) (x : (F.fiber c).Ob)
    (y : (F.fiber d).Ob) : V.Obj :=
  (F.fiber c).hom x ((F.reindex f).obj y)

def gId (F : IndexedVCat V C) (c : C.Obj) (x : (F.fiber c).Ob) :
    V.Hom V.unit (gHom F (C.id c) x x) :=
  V.comp (eqH V (congrArg ((F.fiber c).hom x) (rid_obj F c x).symm)) ((F.fiber c).id x)

def gComp (F : IndexedVCat V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (z : (F.fiber c).Ob) :
    V.Hom (V.tensor (gHom F g y z) (gHom F f x y)) (gHom F (C.comp g f) x z) :=
  V.comp (eqH V (congrArg ((F.fiber a).hom x) (rcomp_obj F g f z).symm))
    (V.comp ((F.fiber a).comp x ((F.reindex f).obj y) ((F.reindex f).obj ((F.reindex g).obj z)))
      (V.tensorHom ((F.reindex f).map y ((F.reindex g).obj z)) (V.id _)))

theorem gHom_rid (F : IndexedVCat V C) {c d : C.Obj} (f : C.Hom c d) (x : (F.fiber c).Ob)
    (y : (F.fiber d).Ob) : gHom F (C.id c) x ((F.reindex f).obj y) = gHom F f x y :=
  congrArg ((F.fiber c).hom x) (rid_obj F c _)

def gIso (F : IndexedVCat V C) {c d : C.Obj} (f : C.Hom c d) (x : (F.fiber c).Ob)
    (y : (F.fiber d).Ob) :
    VIso V (gHom F (C.id c) x ((F.reindex f).obj y)) (gHom F f x y) where
  hom := eqH V (gHom_rid F f x y)
  inv := eqH V (gHom_rid F f x y).symm
  inv_hom := by rw [eqH_comp_eqH]; rfl
  hom_inv := by rw [eqH_comp_eqH]; rfl

theorem gen_id_comp (Ka Kb : VCat V) (R1 : VFunctor Kb Kb) (h1 : R1 = idF Kb)
    (Rf R1f : VFunctor Kb Ka) (h2 : R1f = compF Rf R1) (x : Ka.Ob) (y : Kb.Ob)
    (e1 : Ka.hom x (Rf.obj (R1.obj y)) = Ka.hom x (R1f.obj y))
    (e2 : Kb.hom y y = Kb.hom y (R1.obj y))
    (e3 : Ka.hom x (Rf.obj y) = Ka.hom x (R1f.obj y)) :
    V.comp (V.comp (eqH V e1) (V.comp (Ka.comp x (Rf.obj y) (Rf.obj (R1.obj y)))
        (V.tensorHom (Rf.map y (R1.obj y)) (V.id _))))
      (V.tensorHom (V.comp (eqH V e2) (Kb.id y)) (V.id (Ka.hom x (Rf.obj y)))) =
    V.comp (eqH V e3) (V.lunit _) := by
  subst h2 h1
  simp only [eqH_self, idF, compF, V.id_comp]
  rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, Rf.map_id, Ka.id_comp]

theorem gen_comp_id (Ka Kb : VCat V) (R1 : VFunctor Ka Ka) (h1 : R1 = idF Ka)
    (Rf Rf1 : VFunctor Kb Ka) (h2 : Rf1 = compF R1 Rf) (x : Ka.Ob) (y : Kb.Ob)
    (e1 : Ka.hom x (R1.obj (Rf.obj y)) = Ka.hom x (Rf1.obj y))
    (e2 : Ka.hom x x = Ka.hom x (R1.obj x))
    (e3 : Ka.hom x (Rf.obj y) = Ka.hom x (Rf1.obj y)) :
    V.comp (V.comp (eqH V e1) (V.comp (Ka.comp x (R1.obj x) (R1.obj (Rf.obj y)))
        (V.tensorHom (R1.map x (Rf.obj y)) (V.id _))))
      (V.tensorHom (V.id (Ka.hom x (Rf.obj y))) (V.comp (eqH V e2) (Ka.id x))) =
    V.comp (eqH V e3) (V.runit _) := by
  subst h2 h1
  simp only [eqH_self, idF, compF, V.id_comp, V.tensor_id, V.comp_id]
  exact Ka.comp_id x (Rf.obj y)

theorem assoc_core {A B D P Q R S T U : V.Obj}
    (m1 : V.Hom A P) (m2 : V.Hom B Q)
    (cA : V.Hom (V.tensor P R) T) (cB : V.Hom (V.tensor Q D) R)
    (cC : V.Hom (V.tensor S D) T) (cD : V.Hom (V.tensor P Q) S)
    (hassoc : V.comp (V.comp cA (V.tensorHom (V.id P) cB)) (V.assoc P Q D) =
      V.comp cC (V.tensorHom cD (V.id D)))
    (n : V.Hom U S) (k : V.Hom (V.tensor A B) U)
    (hk : V.comp n k = V.comp cD (V.tensorHom m1 m2)) :
    V.comp (V.comp (V.comp cA (V.tensorHom m1 (V.id R)))
        (V.tensorHom (V.id A) (V.comp cB (V.tensorHom m2 (V.id D))))) (V.assoc A B D) =
      V.comp (V.comp cC (V.tensorHom n (V.id D))) (V.tensorHom k (V.id D)) := by
  have h1 : V.comp (V.tensorHom m1 (V.id R))
      (V.tensorHom (V.id A) (V.comp cB (V.tensorHom m2 (V.id D)))) =
      V.comp (V.tensorHom (V.id P) cB) (V.tensorHom m1 (V.tensorHom m2 (V.id D))) := by
    rw [← V.tensor_comp, ← V.tensor_comp, V.comp_id, V.id_comp, V.id_comp]
  calc _ = V.comp cA (V.comp (V.tensorHom (V.id P) cB)
          (V.comp (V.tensorHom m1 (V.tensorHom m2 (V.id D))) (V.assoc A B D))) := by
        rw [V.comp_assoc, V.comp_assoc, ← V.comp_assoc (V.tensorHom m1 (V.id R)), h1,
          V.comp_assoc]
    _ = V.comp cA (V.comp (V.tensorHom (V.id P) cB)
          (V.comp (V.assoc P Q D) (V.tensorHom (V.tensorHom m1 m2) (V.id D)))) := by
        rw [V.assoc_nat]
    _ = V.comp (V.comp cC (V.tensorHom cD (V.id D))) (V.tensorHom (V.tensorHom m1 m2) (V.id D)) := by
        rw [← hassoc]; simp only [V.comp_assoc]
    _ = _ := by
        rw [V.comp_assoc, V.comp_assoc, ← V.tensor_comp, ← V.tensor_comp, hk, V.id_comp]

theorem gen_comp_assoc (Ka Kb Kc Kd : VCat V) (Rf : VFunctor Kb Ka) (Rg : VFunctor Kc Kb)
    (Rh : VFunctor Kd Kc) (Rgf : VFunctor Kc Ka) (hgf : Rgf = compF Rf Rg)
    (Rhg : VFunctor Kd Kb) (hhg : Rhg = compF Rg Rh)
    (R1 : VFunctor Kd Ka) (h1 : R1 = compF Rgf Rh)
    (R2 : VFunctor Kd Ka) (h2 : R2 = compF Rf Rhg)
    (w : Ka.Ob) (x : Kb.Ob) (y : Kc.Ob) (z : Kd.Ob)
    (ea : Ka.hom w (Rgf.obj (Rh.obj z)) = Ka.hom w (R1.obj z))
    (eb : Ka.hom w (Rf.obj (Rg.obj y)) = Ka.hom w (Rgf.obj y))
    (ec : Ka.hom w (Rf.obj (Rhg.obj z)) = Ka.hom w (R2.obj z))
    (ed : Kb.hom x (Rg.obj (Rh.obj z)) = Kb.hom x (Rhg.obj z))
    (ee : Ka.hom w (R2.obj z) = Ka.hom w (R1.obj z)) :
    V.comp (V.comp (V.comp (eqH V ea) (V.comp (Ka.comp w (Rgf.obj y) (Rgf.obj (Rh.obj z)))
          (V.tensorHom (Rgf.map y (Rh.obj z)) (V.id _))))
        (V.tensorHom (V.id (Kc.hom y (Rh.obj z)))
          (V.comp (eqH V eb) (V.comp (Ka.comp w (Rf.obj x) (Rf.obj (Rg.obj y)))
            (V.tensorHom (Rf.map x (Rg.obj y)) (V.id _))))))
      (V.assoc (Kc.hom y (Rh.obj z)) (Kb.hom x (Rg.obj y)) (Ka.hom w (Rf.obj x))) =
    V.comp (eqH V ee)
      (V.comp (V.comp (eqH V ec) (V.comp (Ka.comp w (Rf.obj x) (Rf.obj (Rhg.obj z)))
          (V.tensorHom (Rf.map x (Rhg.obj z)) (V.id _))))
        (V.tensorHom (V.comp (eqH V ed) (V.comp (Kb.comp x (Rg.obj y) (Rg.obj (Rh.obj z)))
            (V.tensorHom (Rg.map y (Rh.obj z)) (V.id _))))
          (V.id (Ka.hom w (Rf.obj x))))) := by
  subst h1 h2 hgf hhg
  simp only [eqH_self, compF, V.id_comp]
  refine assoc_core _ _ _ _ _ _ (Ka.comp_assoc w (Rf.obj x) (Rf.obj (Rg.obj y))
    (Rf.obj (Rg.obj (Rh.obj z)))) _ _ ?_
  rw [← V.comp_assoc, Rf.map_comp, V.comp_assoc, ← V.tensor_comp, V.comp_id]

theorem rmap_core {A P Q : V.Obj} (m : V.Hom A P) (c2 : V.Hom (V.tensor P Q) P)
    (i : V.Hom V.unit Q) (h : V.comp c2 (V.tensorHom (V.id P) i) = V.runit P) :
    V.comp c2 (V.comp (V.tensorHom m (V.id Q))
      (V.comp (V.tensorHom (V.id A) i) (V.runitInv A))) = m := by
  rw [← V.comp_assoc (V.tensorHom m (V.id Q)), ← V.tensor_comp, V.id_comp, V.comp_id,
    tensor_split_r m i, V.comp_assoc, ← V.comp_assoc c2, h, ← V.comp_assoc, ← V.runit_nat,
    V.comp_assoc, V.runit_inv_hom, V.comp_id]

theorem gen_cartIso_comp (Ka Kb Kc : VCat V) (Rf : VFunctor Kb Ka) (Rg : VFunctor Kc Kb)
    (Rgf : VFunctor Kc Ka) (hgf : Rgf = compF Rf Rg)
    (R1a : VFunctor Ka Ka) (h1a : R1a = idF Ka)
    (R1b : VFunctor Kb Kb) (h1b : R1b = idF Kb)
    (R11 : VFunctor Ka Ka) (h11 : R11 = compF R1a R1a)
    (R1f : VFunctor Kb Ka) (h1f : R1f = compF Rf R1b)
    (x : Ka.Ob) (y : Kb.Ob) (z : Kc.Ob)
    (p1 : Ka.hom x (Rf.obj (Rg.obj z)) = Ka.hom x (Rgf.obj z))
    (p2 : Kb.hom y (R1b.obj (Rg.obj z)) = Kb.hom y (Rg.obj z))
    (p3 : Ka.hom x (R1a.obj (Rf.obj y)) = Ka.hom x (Rf.obj y))
    (p4 : Ka.hom x (R1a.obj (Rgf.obj z)) = Ka.hom x (Rgf.obj z))
    (p5 : Ka.hom x (R1a.obj (Rf.obj (Rg.obj z))) = Ka.hom x (R1a.obj (Rgf.obj z)))
    (p6 : Ka.hom x (R11.obj (Rf.obj (Rg.obj z))) = Ka.hom x (R1a.obj (Rf.obj (Rg.obj z))))
    (p7 : Ka.hom x (R1a.obj (R1a.obj (Rf.obj (Rg.obj z)))) =
      Ka.hom x (R11.obj (Rf.obj (Rg.obj z))))
    (p8 : Ka.hom (Rf.obj y) (Rf.obj (Rg.obj z)) = Ka.hom (Rf.obj y) (R1a.obj (Rf.obj (Rg.obj z))))
    (p9 : Ka.hom (Rf.obj y) (R1f.obj (Rg.obj z)) = Ka.hom (Rf.obj y) (Rf.obj (Rg.obj z)))
    (p10 : Ka.hom (Rf.obj y) (Rf.obj (R1b.obj (Rg.obj z))) =
      Ka.hom (Rf.obj y) (R1f.obj (Rg.obj z)))
    (p11 : Ka.hom (Rf.obj y) (R1a.obj (Rf.obj y)) = Ka.hom (Rf.obj y) (Rf.obj y))
    (p12 : Ka.hom (Rf.obj y) (Rf.obj y) = Ka.hom (Rf.obj y) (R1a.obj (Rf.obj y))) :
    V.comp (V.comp (eqH V p1) (V.comp (Ka.comp x (Rf.obj y) (Rf.obj (Rg.obj z)))
        (V.tensorHom (Rf.map y (Rg.obj z)) (V.id _))))
      (V.tensorHom (eqH V p2) (eqH V p3)) =
    V.comp (eqH V p4) (V.comp (eqH V p5) (V.comp (V.comp (eqH V p6) (V.comp (eqH V p7)
      (V.comp (Ka.comp x (R1a.obj (Rf.obj y)) (R1a.obj (R1a.obj (Rf.obj (Rg.obj z)))))
        (V.tensorHom (R1a.map (Rf.obj y) (R1a.obj (Rf.obj (Rg.obj z)))) (V.id _)))))
      (V.tensorHom (V.comp (eqH V p8) (V.comp (V.comp (eqH V p9) (V.comp (eqH V p10)
          (V.comp (Ka.comp (Rf.obj y) (Rf.obj y) (Rf.obj (R1b.obj (Rg.obj z))))
            (V.tensorHom (Rf.map y (R1b.obj (Rg.obj z))) (V.id _)))))
        (V.comp (V.tensorHom (V.id (Kb.hom y (R1b.obj (Rg.obj z))))
            (V.comp (eqH V p11) (V.comp (eqH V p12) (Ka.id (Rf.obj y)))))
          (V.runitInv (Kb.hom y (R1b.obj (Rg.obj z)))))))
        (V.id (Ka.hom x (R1a.obj (Rf.obj y))))))) := by
  subst hgf h11 h1f h1a h1b
  simp only [eqH_self, idF, compF, V.id_comp, V.tensor_id, V.comp_id, V.comp_assoc]
  rw [rmap_core _ _ _ (Ka.comp_id (Rf.obj y) (Rf.obj (Rg.obj z)))]

theorem g_id_comp (F : IndexedVCat V C) {a b : C.Obj} (f : C.Hom a b) (x : (F.fiber a).Ob)
    (y : (F.fiber b).Ob) :
    V.comp (gComp F (C.id b) f x y y) (V.tensorHom (gId F b y) (V.id (gHom F f x y))) =
      Eq.ndrec (motive := fun h => V.Hom (V.tensor V.unit (gHom F f x y)) (gHom F h x y))
        (V.lunit (gHom F f x y)) (C.id_comp f).symm := by
  rw [ndrec_tgt (T := fun h => gHom F h x y)]
  exact gen_id_comp (F.fiber a) (F.fiber b) _ (F.reindex_id b) _ _ (F.reindex_comp (C.id b) f)
    x y _ _ _

theorem g_comp_id (F : IndexedVCat V C) {a b : C.Obj} (f : C.Hom a b) (x : (F.fiber a).Ob)
    (y : (F.fiber b).Ob) :
    V.comp (gComp F f (C.id a) x x y) (V.tensorHom (V.id (gHom F f x y)) (gId F a x)) =
      Eq.ndrec (motive := fun h => V.Hom (V.tensor (gHom F f x y) V.unit) (gHom F h x y))
        (V.runit (gHom F f x y)) (C.comp_id f).symm := by
  rw [ndrec_tgt (T := fun h => gHom F h x y)]
  exact gen_comp_id (F.fiber a) (F.fiber b) _ (F.reindex_id a) _ _ (F.reindex_comp f (C.id a))
    x y _ _ _

theorem g_comp_assoc (F : IndexedVCat V C) {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c)
    (f : C.Hom a b) (w : (F.fiber a).Ob) (x : (F.fiber b).Ob) (y : (F.fiber c).Ob)
    (z : (F.fiber d).Ob) :
    V.comp (V.comp (gComp F h (C.comp g f) w y z)
        (V.tensorHom (V.id (gHom F h y z)) (gComp F g f w x y)))
      (V.assoc (gHom F h y z) (gHom F g x y) (gHom F f w x)) =
      Eq.ndrec (motive := fun k => V.Hom (V.tensor (V.tensor (gHom F h y z) (gHom F g x y))
          (gHom F f w x)) (gHom F k w z))
        (V.comp (gComp F (C.comp h g) f w x z)
          (V.tensorHom (gComp F h g x y z) (V.id (gHom F f w x))))
        (C.comp_assoc h g f) := by
  rw [ndrec_tgt (T := fun k => gHom F k w z)]
  exact gen_comp_assoc (F.fiber a) (F.fiber b) (F.fiber c) (F.fiber d) (F.reindex f)
    (F.reindex g) (F.reindex h) _ (F.reindex_comp g f) _ (F.reindex_comp h g) _
    (F.reindex_comp h (C.comp g f)) _ (F.reindex_comp (C.comp h g) f) w x y z _ _ _ _ _

theorem g_cartIso_id (F : IndexedVCat V C) (c : C.Obj) (x y : (F.fiber c).Ob) :
    (gIso F (C.id c) x y).hom =
      Eq.ndrec (motive := fun z => V.Hom (gHom F (C.id c) x z) (gHom F (C.id c) x y))
        (V.id (gHom F (C.id c) x y)) (rid_obj F c y).symm := by
  simp only [ndrec_src, V.id_comp]
  rfl

theorem g_cartIso_comp (F : IndexedVCat V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (x : (F.fiber a).Ob) (y : (F.fiber b).Ob) (z : (F.fiber c).Ob) :
    V.comp (gComp F g f x y z)
      (V.tensorHom (gIso F g y z).hom (gIso F f x y).hom) =
    V.comp (gIso F (C.comp g f) x z).hom
      (Eq.ndrec
        (motive := fun w =>
          V.Hom (V.tensor (gHom F (C.id b) y ((F.reindex g).obj z))
            (gHom F (C.id a) x ((F.reindex f).obj y)))
            (gHom F (C.id a) x w))
        (V.comp
          (Eq.ndrec
            (motive := fun h =>
              V.Hom (V.tensor (gHom F (C.id a) ((F.reindex f).obj y)
                  ((F.reindex f).obj ((F.reindex g).obj z)))
                (gHom F (C.id a) x ((F.reindex f).obj y)))
                (gHom F h x ((F.reindex f).obj ((F.reindex g).obj z))))
            (gComp F (C.id a) (C.id a) x ((F.reindex f).obj y)
              ((F.reindex f).obj ((F.reindex g).obj z)))
            (C.id_comp (C.id a)))
          (V.tensorHom
            (V.comp (gIso F f ((F.reindex f).obj y) ((F.reindex g).obj z)).inv
              (V.comp (Eq.ndrec
                (motive := fun h =>
                  V.Hom (V.tensor (gHom F (C.id b) y ((F.reindex g).obj z))
                    (gHom F f ((F.reindex f).obj y) y))
                    (gHom F h ((F.reindex f).obj y) ((F.reindex g).obj z)))
                (gComp F (C.id b) f ((F.reindex f).obj y) y ((F.reindex g).obj z))
                (C.id_comp f))
                (V.comp
                  (V.tensorHom (V.id (gHom F (C.id b) y ((F.reindex g).obj z)))
                    (V.comp (gIso F f ((F.reindex f).obj y) y).hom
                      (gId F a ((F.reindex f).obj y))))
                  (V.runitInv (gHom F (C.id b) y ((F.reindex g).obj z))))))
            (V.id (gHom F (C.id a) x ((F.reindex f).obj y)))))
        (rcomp_obj F g f z).symm) := by
  rw [ndrec_tgt (T := fun w => gHom F (C.id a) x w),
    ndrec_tgt (T := fun h => gHom F h x ((F.reindex f).obj ((F.reindex g).obj z))),
    ndrec_tgt (T := fun h => gHom F h ((F.reindex f).obj y) ((F.reindex g).obj z))]
  exact gen_cartIso_comp (F.fiber a) (F.fiber b) (F.fiber c) (F.reindex f) (F.reindex g) _
    (F.reindex_comp g f) _ (F.reindex_id a) _ (F.reindex_id b) _
    (F.reindex_comp (C.id a) (C.id a)) _ (F.reindex_comp (C.id b) f) x y z
    _ _ _ _ _ _ _ _ _ _ _ _

abbrev groth (F : IndexedVCat V C) : GradedVFibration V C where
  FiberOb c := (F.fiber c).Ob
  hom f x y := gHom F f x y
  id c x := gId F c x
  comp g f x y z := gComp F g f x y z
  id_comp f x y := g_id_comp F f x y
  comp_id f x y := g_comp_id F f x y
  comp_assoc h g f w x y z := g_comp_assoc F h g f w x y z
  pb f y := (F.reindex f).obj y
  pb_id c x := rid_obj F c x
  pb_comp g f z := rcomp_obj F g f z
  cartIso f x y := gIso F f x y
  cartIso_id c x y := g_cartIso_id F c x y
  cartIso_comp g f x y z := g_cartIso_comp F g f x y z

end Groth

/-! Part 2: total and free `V`-categories -/

section Tot

variable {V : VBaseWithCoprod} {C : SmallCat}

theorem inj_ndrec {ι : Type} {X : ι → V.Obj} {S : V.Obj} {i j : ι} (e : i = j)
    (m : V.Hom S (X i)) :
    V.comp (V.inj j) (Eq.ndrec (motive := fun k => V.Hom S (X k)) m e) = V.comp (V.inj i) m := by
  subst e; rfl

abbrev totHom (E : GradedVFibration V.toVBase C) (p q : Σ c : C.Obj, E.FiberOb c) : V.Obj :=
  V.coprod (C.Hom p.1 q.1) (fun f => E.hom f p.2 q.2)

def totId (E : GradedVFibration V.toVBase C) (p : Σ c : C.Obj, E.FiberOb c) :
    V.Hom V.unit (totHom E p p) :=
  V.comp (V.inj (X := fun f => E.hom f p.2 p.2) (C.id p.1)) (E.id p.1 p.2)

def totComp (E : GradedVFibration V.toVBase C) (p q r : Σ c : C.Obj, E.FiberOb c) :
    V.Hom (V.tensor (totHom E q r) (totHom E p q)) (totHom E p r) :=
  V.tensorDesc (fun g f => V.comp (V.inj (X := fun h => E.hom h p.2 r.2) (C.comp g f))
    (E.comp g f p.2 q.2 r.2))

theorem totComp_inj (E : GradedVFibration V.toVBase C) (p q r : Σ c : C.Obj, E.FiberOb c)
    (g : C.Hom q.1 r.1) (f : C.Hom p.1 q.1) :
    V.comp (totComp E p q r) (V.tensorHom (V.inj (X := fun h => E.hom h q.2 r.2) g)
      (V.inj (X := fun h => E.hom h p.2 q.2) f)) =
      V.comp (V.inj (X := fun h => E.hom h p.2 r.2) (C.comp g f)) (E.comp g f p.2 q.2 r.2) :=
  V.tensorDesc_inj _ g f

theorem tensor_comp_r1 {V : VBase} {X Y Z W W' : V.Obj} (g : V.Hom Y Z) (f : V.Hom X Y)
    (h : V.Hom W W') :
    V.tensorHom (V.comp g f) h = V.comp (V.tensorHom g h) (V.tensorHom f (V.id W)) := by
  rw [← V.tensor_comp, V.comp_id]

theorem tensor_comp_r2 {V : VBase} {X Y Z W W' : V.Obj} (h : V.Hom W W') (g : V.Hom Y Z)
    (f : V.Hom X Y) :
    V.tensorHom h (V.comp g f) = V.comp (V.tensorHom h g) (V.tensorHom (V.id W) f) := by
  rw [← V.tensor_comp, V.comp_id]

theorem tot_id_comp (E : GradedVFibration V.toVBase C) (p q : Σ c : C.Obj, E.FiberOb c) :
    V.comp (totComp E p q q) (V.tensorHom (totId E q) (V.id (totHom E p q))) =
      V.lunit (totHom E p q) := by
  apply V.tensorLeft_uniq; intro f
  rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, totId, tensor_comp_r1,
    ← V.comp_assoc, totComp_inj, V.comp_assoc, E.id_comp, inj_ndrec, ← V.lunit_nat]

theorem tot_comp_id (E : GradedVFibration V.toVBase C) (p q : Σ c : C.Obj, E.FiberOb c) :
    V.comp (totComp E p p q) (V.tensorHom (V.id (totHom E p q)) (totId E p)) =
      V.runit (totHom E p q) := by
  apply V.tensorRight_uniq; intro f
  rw [V.comp_assoc, ← V.tensor_comp, V.comp_id, V.id_comp, totId, tensor_comp_r2,
    ← V.comp_assoc, totComp_inj, V.comp_assoc, E.comp_id, inj_ndrec, ← V.runit_nat]

theorem tot_comp_assoc (E : GradedVFibration V.toVBase C) (w x y z : Σ c : C.Obj, E.FiberOb c) :
    V.comp (V.comp (totComp E w y z) (V.tensorHom (V.id (totHom E y z)) (totComp E w x y)))
      (V.assoc (totHom E y z) (totHom E x y) (totHom E w x)) =
      V.comp (totComp E w x z) (V.tensorHom (totComp E x y z) (V.id (totHom E w x))) := by
  apply V.tensor3_uniq; intro i j k
  have hA := E.comp_assoc i j k w.2 x.2 y.2 z.2
  rw [V.comp_assoc] at hA
  calc _ = V.comp (totComp E w y z) (V.comp (V.tensorHom (V.id (totHom E y z)) (totComp E w x y))
          (V.comp (V.tensorHom (V.inj i) (V.tensorHom (V.inj j) (V.inj k)))
            (V.assoc _ _ _))) := by
        rw [V.comp_assoc, V.comp_assoc, ← V.assoc_nat]
    _ = V.comp (V.inj (C.comp i (C.comp j k)))
          (V.comp (E.comp i (C.comp j k) w.2 y.2 z.2)
            (V.comp (V.tensorHom (V.id _) (E.comp j k w.2 x.2 y.2)) (V.assoc _ _ _))) := by
        rw [← V.comp_assoc (V.tensorHom (V.id (totHom E y z)) (totComp E w x y)), ← V.tensor_comp,
          V.id_comp, totComp_inj, tensor_comp_r2, ← V.comp_assoc, ← V.comp_assoc, totComp_inj,
          V.comp_assoc, V.comp_assoc]
    _ = V.comp (V.inj (C.comp (C.comp i j) k))
          (V.comp (E.comp (C.comp i j) k w.2 x.2 z.2)
            (V.tensorHom (E.comp i j x.2 y.2 z.2) (V.id _))) := by
        rw [hA, inj_ndrec]
    _ = _ := by
        rw [V.comp_assoc, ← V.tensor_comp, V.id_comp, totComp_inj, tensor_comp_r1,
          ← V.comp_assoc (totComp E w x z), totComp_inj, V.comp_assoc]

abbrev tot (E : GradedVFibration V.toVBase C) : VCat V.toVBase where
  Ob := Σ c : C.Obj, E.FiberOb c
  hom p q := totHom E p q
  id p := totId E p
  comp p q r := totComp E p q r
  id_comp p q := tot_id_comp E p q
  comp_id p q := tot_comp_id E p q
  comp_assoc w x y z := tot_comp_assoc E w x y z

end Tot

abbrev unitIdx (V : VBase) (C : SmallCat) : IndexedVCat V C where
  fiber _ := unitVCat V
  reindex _ := VFunctor.id (unitVCat V)
  reindex_id _ := rfl
  reindex_comp _ _ := vfunctor_ext _ _ (fun _ => rfl) (fun _ _ => rfl)

section Proj

variable (V : VBaseWithCoprod) (C : SmallCat)

noncomputable def termMap (ht : IsTerminalUnit V.toVBase) (X : V.Obj) : V.Hom X V.unit :=
  Classical.choice (ht X).1

noncomputable def proj (F : IndexedVCat V.toVBase C) (ht : IsTerminalUnit V.toVBase) :
    VFunctor (tot (groth F)) (tot (groth (unitIdx V.toVBase C))) where
  obj p := ⟨p.1, PUnit.unit⟩
  map p q := V.desc (fun f => V.comp
    (V.inj (X := fun h => (groth (unitIdx V.toVBase C)).hom h PUnit.unit PUnit.unit) f)
    (termMap V ht _))
  map_id p := by
    show V.comp _ (V.comp (V.inj _) _) = V.comp (V.inj _) _
    rw [← V.comp_assoc, V.desc_inj, V.comp_assoc]
    exact congrArg (V.comp _) ((ht _).2 _ _)
  map_comp p q r := by
    apply V.tensorDesc_uniq; intro g f
    show V.comp (V.comp _ (totComp _ _ _ _)) _ = V.comp (V.comp (totComp _ _ _ _) _) _
    conv_lhs => rw [V.comp_assoc, totComp_inj, ← V.comp_assoc, V.desc_inj, V.comp_assoc]
    conv_rhs => rw [V.comp_assoc, ← V.tensor_comp, V.desc_inj, V.desc_inj, V.tensor_comp,
      ← V.comp_assoc, totComp_inj, V.comp_assoc]
    exact congrArg (V.comp _) ((ht _).2 _ _)

theorem part2 (F : IndexedVCat V.toVBase C) :
      ∃ (tot free : VCat V.toVBase)
        (eTot : TypeEquiv tot.Ob (Σ c : C.Obj, (F.fiber c).Ob))
        (eFree : TypeEquiv free.Ob C.Obj),
        (∀ p q : tot.Ob,
          tot.hom p q = V.coprod (C.Hom (eTot.toFun p).1 (eTot.toFun q).1)
            (fun f => (F.fiber (eTot.toFun p).1).hom (eTot.toFun p).2
              ((F.reindex f).obj (eTot.toFun q).2))) ∧
        (∀ a b : free.Ob,
          free.hom a b = V.coprod (C.Hom (eFree.toFun a) (eFree.toFun b)) (fun _ => V.unit)) ∧
        (IsTerminalUnit V.toVBase →
          ∃ π : VFunctor tot free, ∀ p : tot.Ob, eFree.toFun (π.obj p) = (eTot.toFun p).1) :=
  ⟨tot (groth F), tot (groth (unitIdx V.toVBase C)),
    ⟨fun p => p, fun p => p, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun p => p.1, fun c => ⟨c, PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun ht => ⟨proj V C F ht, fun _ => rfl⟩⟩

end Proj

/-! Fibres and reindexing of a graded fibration -/

section UnGroth

variable {V : VBase} {C : SmallCat}

theorem comp_idx_r (E : GradedVFibration V C) {a b c : C.Obj} (g : C.Hom b c) {f f' : C.Hom a b}
    (e : f = f') (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c) :
    V.comp (E.comp g f' x y z)
        (V.tensorHom (V.id _) (eqH V (congrArg (fun h => E.hom h x y) e))) =
      V.comp (eqH V (congrArg (fun h => E.hom (C.comp g h) x z) e)) (E.comp g f x y z) := by
  subst e; simp only [eqH_self, V.tensor_id, V.comp_id, V.id_comp]

theorem comp_idx_l (E : GradedVFibration V C) {a b c : C.Obj} {g g' : C.Hom b c} (f : C.Hom a b)
    (e : g = g') (x : E.FiberOb a) (y : E.FiberOb b) (z : E.FiberOb c) :
    V.comp (E.comp g' f x y z)
        (V.tensorHom (eqH V (congrArg (fun h => E.hom h y z) e)) (V.id _)) =
      V.comp (eqH V (congrArg (fun h => E.hom (C.comp h f) x z) e)) (E.comp g f x y z) := by
  subst e; simp only [eqH_self, V.tensor_id, V.comp_id, V.id_comp]

def uComp (E : GradedVFibration V C) (c : C.Obj) (x y z : E.FiberOb c) :
    V.Hom (V.tensor (E.hom (C.id c) y z) (E.hom (C.id c) x y)) (E.hom (C.id c) x z) :=
  V.comp (eqH V (congrArg (fun h => E.hom h x z) (C.id_comp (C.id c))))
    (E.comp (C.id c) (C.id c) x y z)

theorem u_id_comp (E : GradedVFibration V C) (c : C.Obj) (x y : E.FiberOb c) :
    V.comp (uComp E c x y y) (V.tensorHom (E.id c y) (V.id (E.hom (C.id c) x y))) =
      V.lunit (E.hom (C.id c) x y) := by
  rw [uComp, V.comp_assoc, E.id_comp, ndrec_tgt (T := fun h => E.hom h x y), eqH_comp_eqH_assoc,
    eqH_self, V.id_comp]

theorem u_comp_id (E : GradedVFibration V C) (c : C.Obj) (x y : E.FiberOb c) :
    V.comp (uComp E c x x y) (V.tensorHom (V.id (E.hom (C.id c) x y)) (E.id c x)) =
      V.runit (E.hom (C.id c) x y) := by
  rw [uComp, V.comp_assoc, E.comp_id, ndrec_tgt (T := fun h => E.hom h x y), eqH_comp_eqH_assoc,
    eqH_self, V.id_comp]

theorem u_comp_assoc (E : GradedVFibration V C) (c : C.Obj) (w x y z : E.FiberOb c) :
    V.comp (V.comp (uComp E c w y z) (V.tensorHom (V.id (E.hom (C.id c) y z)) (uComp E c w x y)))
      (V.assoc (E.hom (C.id c) y z) (E.hom (C.id c) x y) (E.hom (C.id c) w x)) =
      V.comp (uComp E c w x z) (V.tensorHom (uComp E c x y z) (V.id (E.hom (C.id c) w x))) := by
  have hA := E.comp_assoc (C.id c) (C.id c) (C.id c) w x y z
  rw [ndrec_tgt (T := fun k => E.hom k w z), V.comp_assoc] at hA
  simp only [uComp]
  rw [tensor_id_comp, tensor_comp_id]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp (C.id c) (C.id c) w y z), comp_idx_r E (C.id c) (C.id_comp (C.id c)),
    ← V.comp_assoc (E.comp (C.id c) (C.id c) w x z), comp_idx_l E (C.id c) (C.id_comp (C.id c))]
  simp only [V.comp_assoc]
  rw [hA]
  simp only [eqH_comp_eqH_assoc]

abbrev uFib (E : GradedVFibration V C) (c : C.Obj) : VCat V where
  Ob := E.FiberOb c
  hom x y := E.hom (C.id c) x y
  id x := E.id c x
  comp x y z := uComp E c x y z
  id_comp x y := u_id_comp E c x y
  comp_id x y := u_comp_id E c x y
  comp_assoc w x y z := u_comp_assoc E c w x y z

def uMap (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d) (y y' : E.FiberOb d) :
    V.Hom (E.hom (C.id d) y y') (E.hom (C.id c) (E.pb f y) (E.pb f y')) :=
  V.comp (E.cartIso f (E.pb f y) y').inv
    (V.comp (V.comp (eqH V (congrArg (fun h => E.hom h (E.pb f y) y') (C.id_comp f)))
        (E.comp (C.id d) f (E.pb f y) y y'))
      (V.comp (V.tensorHom (V.id (E.hom (C.id d) y y'))
          (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
        (V.runitInv (E.hom (C.id d) y y'))))

theorem uMap_fold (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d) (y y' : E.FiberOb d) :
    V.comp (E.cartIso f (E.pb f y) y').inv
      (V.comp (V.comp (eqH V (congrArg (fun h => E.hom h (E.pb f y) y') (C.id_comp f)))
          (E.comp (C.id d) f (E.pb f y) y y'))
        (V.comp (V.tensorHom (V.id (E.hom (C.id d) y y'))
            (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
          (V.runitInv (E.hom (C.id d) y y')))) = uMap E f y y' := rfl

theorem iota_uMap (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d) (y y' : E.FiberOb d) :
    V.comp (E.cartIso f (E.pb f y) y').hom (uMap E f y y') =
      V.comp (V.comp (eqH V (congrArg (fun h => E.hom h (E.pb f y) y') (C.id_comp f)))
          (E.comp (C.id d) f (E.pb f y) y y'))
        (V.comp (V.tensorHom (V.id (E.hom (C.id d) y y'))
            (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
          (V.runitInv (E.hom (C.id d) y y'))) := by
  rw [uMap, ← V.comp_assoc, (E.cartIso f (E.pb f y) y').hom_inv, V.id_comp]

theorem iso_cancel {X Y S : V.Obj} (i : V.Hom X Y) (j : V.Hom Y X) (hji : V.comp j i = V.id X)
    (m₁ m₂ : V.Hom S X) (h : V.comp i m₁ = V.comp i m₂) : m₁ = m₂ := by
  have h2 := congrArg (V.comp j) h
  rwa [← V.comp_assoc, ← V.comp_assoc, hji, V.id_comp, V.id_comp] at h2

theorem uMap_id (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d) (y : E.FiberOb d) :
    V.comp (uMap E f y y) (E.id d y) = E.id c (E.pb f y) := by
  apply iso_cancel _ _ (E.cartIso f (E.pb f y) y).inv_hom
  rw [← V.comp_assoc, iota_uMap]
  simp only [V.comp_assoc]
  rw [runitInv_nat (E.id d y), ← V.comp_assoc (V.tensorHom (V.id _) _), ← V.tensor_comp,
    V.id_comp, V.comp_id, tensor_split_l (E.id d y)]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp _ _ _ _ _), E.id_comp, ndrec_tgt (T := fun h => E.hom h (E.pb f y) y)]
  simp only [V.comp_assoc, eqH_comp_eqH_assoc, eqH_self, V.id_comp]
  rw [← V.comp_assoc (V.lunit _), ← V.lunit_nat, V.comp_assoc, lunit_runitInv_unit, V.comp_id]


theorem cartIso_id_eqH (E : GradedVFibration V C) (c : C.Obj) (x y : E.FiberOb c) :
    (E.cartIso (C.id c) x y).hom = eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c y)) := by
  rw [E.cartIso_id, ndrec_src (T := fun z => E.hom (C.id c) x z), V.id_comp]

theorem cartIso_id_inv (E : GradedVFibration V C) (c : C.Obj) (x y : E.FiberOb c) :
    (E.cartIso (C.id c) x y).inv = eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c y)).symm := by
  have h1 := (E.cartIso (C.id c) x y).inv_hom
  rw [cartIso_id_eqH] at h1
  calc (E.cartIso (C.id c) x y).inv
      = V.comp (E.cartIso (C.id c) x y).inv
          (V.comp (eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c y)))
            (eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c y)).symm)) := by
        rw [eqH_comp_eqH, eqH_self, V.comp_id]
    _ = _ := by rw [← V.comp_assoc, h1, V.id_comp]

theorem cartIso_idx (E : GradedVFibration V C) {c d : C.Obj} {f₁ f₂ : C.Hom c d} (e : f₁ = f₂)
    (x : E.FiberOb c) (y : E.FiberOb d) :
    (E.cartIso f₁ x y).hom = V.comp (eqH V (congrArg (fun h => E.hom h x y) e.symm))
      (V.comp (E.cartIso f₂ x y).hom
        (eqH V (congrArg (fun h => E.hom (C.id c) x (E.pb h y)) e))) := by
  subst e; simp only [eqH_self, V.id_comp, V.comp_id]

theorem comp_iota_core (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d)
    (x : E.FiberOb c) (y' y'' z₀ : E.FiberOb d) (hz : z₀ = y'')
    (P : E.hom (C.id d) y' z₀ = E.hom (C.id d) y' y'')
    (Q1 : E.hom f x y'' = E.hom (C.comp (C.id d) f) x y'')
    (Q2 : E.hom (C.id c) x (E.pb (C.comp (C.id d) f) y'') = E.hom (C.id c) x (E.pb f y''))
    (A : E.hom (C.id c) x (E.pb f z₀) = E.hom (C.id c) x (E.pb (C.comp (C.id d) f) y''))
    (B : E.hom (C.comp (C.id c) (C.id c)) x (E.pb f z₀) = E.hom (C.id c) x (E.pb f z₀))
    (H : V.comp (E.comp (C.id d) f x y' y'') (V.tensorHom (eqH V P) (E.cartIso f x y').hom) =
      V.comp (V.comp (eqH V Q1) (V.comp (E.cartIso f x y'').hom (eqH V Q2)))
        (V.comp (eqH V A)
          (V.comp (V.comp (eqH V B) (E.comp (C.id c) (C.id c) x (E.pb f y') (E.pb f z₀)))
            (V.tensorHom (uMap E f y' z₀) (V.id _))))) :
    V.comp (V.comp (eqH V (congrArg (fun h => E.hom h x y'') (C.id_comp f)))
        (E.comp (C.id d) f x y' y''))
        (V.tensorHom (V.id _) (E.cartIso f x y').hom) =
      V.comp (E.cartIso f x y'').hom
        (V.comp (uComp E c x (E.pb f y') (E.pb f y'')) (V.tensorHom (uMap E f y' y'') (V.id _))) := by
  subst hz
  rw [eqH_self] at H
  rw [V.comp_assoc, H]
  simp only [uComp, V.comp_assoc, eqH_comp_eqH_assoc, eqH_self, V.id_comp]

theorem comp_iota (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d)
    (x : E.FiberOb c) (y' y'' : E.FiberOb d) :
    V.comp (V.comp (eqH V (congrArg (fun h => E.hom h x y'') (C.id_comp f)))
        (E.comp (C.id d) f x y' y''))
        (V.tensorHom (V.id _) (E.cartIso f x y').hom) =
      V.comp (E.cartIso f x y'').hom
        (V.comp (uComp E c x (E.pb f y') (E.pb f y'')) (V.tensorHom (uMap E f y' y'') (V.id _))) := by
  have H := E.cartIso_comp (C.id d) f x y' y''
  rw [cartIso_id_eqH, cartIso_idx E (C.id_comp f),
    ndrec_tgt (T := fun w => E.hom (C.id c) x w),
    ndrec_tgt (T := fun h => E.hom h x (E.pb f (E.pb (C.id d) y''))),
    ndrec_tgt (T := fun h => E.hom h (E.pb f y') (E.pb (C.id d) y''))] at H
  exact comp_iota_core E f x y' y'' _ (E.pb_id d y'') _ _ _ _ _ H

theorem comp_iota_assoc (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d)
    (x : E.FiberOb c) (y' y'' : E.FiberOb d) {S : V.Obj}
    (k : V.Hom S (V.tensor (E.hom (C.id d) y' y'') (E.hom (C.id c) x (E.pb f y')))) :
    V.comp (eqH V (congrArg (fun h => E.hom h x y'') (C.id_comp f)))
      (V.comp (E.comp (C.id d) f x y' y'')
        (V.comp (V.tensorHom (V.id _) (E.cartIso f x y').hom) k)) =
      V.comp (E.cartIso f x y'').hom
        (V.comp (uComp E c x (E.pb f y') (E.pb f y''))
          (V.comp (V.tensorHom (uMap E f y' y'') (V.id _)) k)) := by
  have h := congrArg (fun m => V.comp m k) (comp_iota E f x y' y'')
  simp only [V.comp_assoc] at h
  exact h

theorem uMap_expand (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d)
    (y y' : E.FiberOb d) :
    V.comp (E.comp (C.id d) f (E.pb f y) y y')
        (V.comp (V.tensorHom (V.id (E.hom (C.id d) y y'))
            (V.comp (E.cartIso f (E.pb f y) y).hom (E.id c (E.pb f y))))
          (V.runitInv (E.hom (C.id d) y y'))) =
      V.comp (eqH V (congrArg (fun h => E.hom h (E.pb f y) y') (C.id_comp f)).symm)
        (V.comp (E.cartIso f (E.pb f y) y').hom (uMap E f y y')) := by
  rw [iota_uMap, V.comp_assoc, eqH_comp_eqH_assoc, eqH_self, V.id_comp]

theorem uMap_comp (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d)
    (y y' y'' : E.FiberOb d) :
    V.comp (uMap E f y y'') (uComp E d y y' y'') =
      V.comp (uComp E c (E.pb f y) (E.pb f y') (E.pb f y''))
        (V.tensorHom (uMap E f y' y'') (uMap E f y y')) := by
  have hA := E.comp_assoc (C.id d) (C.id d) f (E.pb f y) y y' y''
  rw [ndrec_tgt (T := fun k => E.hom k (E.pb f y) y'')] at hA
  have hA' : V.comp (E.comp (C.comp (C.id d) (C.id d)) f (E.pb f y) y y'')
      (V.tensorHom (E.comp (C.id d) (C.id d) y y' y'') (V.id _)) =
      V.comp (eqH V (congrArg (fun k => E.hom k (E.pb f y) y'')
          (C.comp_assoc (C.id d) (C.id d) f)).symm)
        (V.comp (V.comp (E.comp (C.id d) (C.comp (C.id d) f) (E.pb f y) y' y'')
          (V.tensorHom (V.id _) (E.comp (C.id d) f (E.pb f y) y y'))) (V.assoc _ _ _)) := by
    rw [hA, eqH_comp_eqH_assoc, eqH_self, V.id_comp]
  apply iso_cancel _ _ (E.cartIso f (E.pb f y) y'').inv_hom
  rw [← V.comp_assoc, iota_uMap]
  simp only [V.comp_assoc]
  rw [runitInv_nat (uComp E d y y' y''), ← V.comp_assoc (V.tensorHom (V.id _) _), ← V.tensor_comp,
    V.id_comp, V.comp_id, tensor_split_l (uComp E d y y' y''), uComp, tensor_comp_id]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp _ f _ _ _), comp_idx_l E f (C.id_comp (C.id d))]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp _ f _ _ _), hA']
  simp only [V.comp_assoc, eqH_comp_eqH_assoc]
  rw [← V.tensor_id (E.hom (C.id d) y' y'') (E.hom (C.id d) y y'), ← V.comp_assoc (V.assoc _ _ _),
    ← V.assoc_nat, V.comp_assoc, assoc_runitInv]
  simp only [tensor_id_comp_assoc, tensor_id_comp_tail, uMap_expand]
  simp only [tensor_id_comp, V.comp_assoc]
  rw [← V.comp_assoc (E.comp (C.id d) (C.comp (C.id d) f) _ _ _),
    comp_idx_r E (C.id d) (C.id_comp f).symm]
  simp only [V.comp_assoc, eqH_comp_eqH_assoc]
  rw [comp_iota_assoc]
  rw [← V.tensor_comp, V.comp_id, V.id_comp]

abbrev uFun (E : GradedVFibration V C) {c d : C.Obj} (f : C.Hom c d) :
    VFunctor (uFib E d) (uFib E c) where
  obj y := E.pb f y
  map y y' := uMap E f y y'
  map_id y := uMap_id E f y
  map_comp y y' y'' := uMap_comp E f y y' y''

theorem reindex_id_core (E : GradedVFibration V C) (c : C.Obj) (y y' x₀ z₀ : E.FiberOb c)
    (hx : x₀ = y) (hz : z₀ = y')
    (P0 : E.hom (C.id c) x₀ z₀ = E.hom (C.id c) y y')
    (P1 : E.hom (C.id c) x₀ y' = E.hom (C.id c) x₀ z₀)
    (P2 : E.hom (C.id c) x₀ x₀ = E.hom (C.id c) x₀ y)
    (P3 : E.hom (C.comp (C.id c) (C.id c)) x₀ y' = E.hom (C.id c) x₀ y') :
    V.comp (eqH V P0) (V.comp (eqH V P1) (V.comp (V.comp (eqH V P3)
        (E.comp (C.id c) (C.id c) x₀ y y'))
      (V.comp (V.tensorHom (V.id _) (V.comp (eqH V P2) (E.id c x₀))) (V.runitInv _)))) =
      V.id _ := by
  subst hx hz
  simp only [eqH_self, V.id_comp, V.comp_assoc]
  rw [← V.comp_assoc (E.comp _ _ _ _ _), E.comp_id, ndrec_tgt (T := fun h => E.hom h _ _)]
  simp only [V.comp_assoc, eqH_comp_eqH_assoc, eqH_self, V.id_comp, V.runit_inv_hom]

theorem uFun_id (E : GradedVFibration V C) (c : C.Obj) :
    uFun E (C.id c) = VFunctor.id (uFib E c) := by
  refine vfunctor_ext _ _ (fun y => E.pb_id c y) (fun y y' => ?_)
  show V.comp (eqH V _) (uMap E (C.id c) y y') = V.id _
  rw [uMap, cartIso_id_inv, cartIso_id_eqH]
  exact reindex_id_core E c y y' _ _ (E.pb_id c y) (E.pb_id c y') _ _ _ _

theorem u_src_cast (E : GradedVFibration V C) (a : C.Obj) (Y X Z : E.FiberOb a) (e : Y = X)
    (B : E.hom (C.comp (C.id a) (C.id a)) Y Z = E.hom (C.id a) Y Z)
    (q : E.hom (C.id a) Y Y = E.hom (C.id a) Y X) (r : E.hom (C.id a) X Z = E.hom (C.id a) Y Z)
    {S : V.Obj} (k : V.Hom S (E.hom (C.id a) X Z)) :
    V.comp (eqH V B) (V.comp (E.comp (C.id a) (C.id a) Y X Z)
      (V.comp (V.tensorHom (V.id _) (V.comp (eqH V q) (E.id a Y)))
        (V.comp (V.runitInv _) k))) = V.comp (eqH V r) k := by
  subst e
  simp only [eqH_self, V.id_comp]
  rw [← V.comp_assoc (E.comp _ _ _ _ _), E.comp_id, ndrec_tgt (T := fun h => E.hom h _ _)]
  simp only [V.comp_assoc, eqH_comp_eqH_assoc, eqH_self, V.id_comp]
  rw [← V.comp_assoc (V.runit _), V.runit_inv_hom, V.id_comp]

theorem tensor_comp_l1 {X Y Z W W' : V.Obj} (g : V.Hom Y Z) (f : V.Hom X Y)
    (h : V.Hom W W') :
    V.tensorHom (V.comp g f) h = V.comp (V.tensorHom g (V.id W')) (V.tensorHom f h) := by
  rw [← V.tensor_comp, V.id_comp]

theorem cart_K1 (E : GradedVFibration V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (y y' : E.FiberOb c) :
    V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) y) y').hom
      (V.comp (eqH V (congrArg₂ (E.hom (C.id a)) (E.pb_comp g f y) (E.pb_comp g f y')).symm)
        (uMap E f (E.pb g y) (E.pb g y'))) =
    V.comp (E.comp g f (E.pb (C.comp g f) y) (E.pb g y) y')
      (V.comp (V.tensorHom (E.cartIso g (E.pb g y) y').hom
          (V.comp (E.cartIso f (E.pb (C.comp g f) y) (E.pb g y)).hom
            (V.comp (eqH V (congrArg (E.hom (C.id a) (E.pb (C.comp g f) y)) (E.pb_comp g f y)))
              (E.id a (E.pb (C.comp g f) y)))))
        (V.runitInv _)) := by
  have H := E.cartIso_comp g f (E.pb (C.comp g f) y) (E.pb g y) y'
  rw [ndrec_tgt (T := fun w => E.hom (C.id a) (E.pb (C.comp g f) y) w),
    ndrec_tgt (T := fun h => E.hom h (E.pb (C.comp g f) y) (E.pb f (E.pb g y'))),
    ndrec_tgt (T := fun h => E.hom h (E.pb f (E.pb g y)) (E.pb g y')), uMap_fold] at H
  rw [tensor_comp_r2 (E.cartIso g (E.pb g y) y').hom]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp g f _ _ _), H]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (V.tensorHom (uMap E f _ _) (V.id _)), ← tensor_split_l,
    tensor_split_r (uMap E f (E.pb g y) (E.pb g y')), V.comp_assoc, ← runitInv_nat,
    u_src_cast E a _ _ _ (E.pb_comp g f y) _ _
      (congrArg (fun w => E.hom (C.id a) w (E.pb f (E.pb g y'))) (E.pb_comp g f y)).symm,
    eqH_comp_eqH_assoc]

theorem cart_K2 (E : GradedVFibration V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    (y : E.FiberOb c) :
    V.comp (E.comp g f (E.pb (C.comp g f) y) (E.pb g y) y)
      (V.comp (V.tensorHom (V.comp (E.cartIso g (E.pb g y) y).hom (E.id b (E.pb g y)))
          (V.comp (E.cartIso f (E.pb (C.comp g f) y) (E.pb g y)).hom
            (V.comp (eqH V (congrArg (E.hom (C.id a) (E.pb (C.comp g f) y)) (E.pb_comp g f y)))
              (E.id a (E.pb (C.comp g f) y)))))
        (V.runitInv V.unit)) =
    V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) y) y).hom
      (E.id a (E.pb (C.comp g f) y)) := by
  have H := E.cartIso_comp g f (E.pb (C.comp g f) y) (E.pb g y) y
  rw [ndrec_tgt (T := fun w => E.hom (C.id a) (E.pb (C.comp g f) y) w),
    ndrec_tgt (T := fun h => E.hom h (E.pb (C.comp g f) y) (E.pb f (E.pb g y))),
    ndrec_tgt (T := fun h => E.hom h (E.pb f (E.pb g y)) (E.pb g y)), uMap_fold] at H
  rw [V.tensor_comp]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp g f _ _ _), H]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (V.tensorHom (uMap E f _ _) (V.id _)), ← V.tensor_comp, uMap_id,
    V.id_comp (V.comp (eqH V _) _), tensor_split_l (E.id a (E.pb f (E.pb g y)))]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp (C.id a) (C.id a) _ _ _), E.id_comp,
    ndrec_tgt (T := fun h => E.hom h _ _)]
  simp only [V.comp_assoc, eqH_comp_eqH_assoc]
  rw [← V.comp_assoc (V.lunit _), ← V.lunit_nat]
  simp only [V.comp_assoc, lunit_runitInv_unit, V.comp_id, eqH_comp_eqH_assoc, eqH_self,
    V.id_comp]

theorem uFun_comp (E : GradedVFibration V C) {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    uFun E (C.comp g f) = VFunctor.comp (uFun E f) (uFun E g) := by
  refine vfunctor_ext _ _ (fun z => E.pb_comp g f z) (fun y y' => ?_)
  show V.comp (eqH V (congrArg₂ (E.hom (C.id a)) (E.pb_comp g f y) (E.pb_comp g f y')))
      (uMap E (C.comp g f) y y') = V.comp (uMap E f (E.pb g y) (E.pb g y')) (uMap E g y y')
  have hA := E.comp_assoc (C.id c) g f (E.pb (C.comp g f) y) (E.pb g y) y y'
  rw [ndrec_tgt (T := fun k => E.hom k (E.pb (C.comp g f) y) y')] at hA
  have hA' : V.comp (E.comp (C.comp (C.id c) g) f (E.pb (C.comp g f) y) (E.pb g y) y')
      (V.tensorHom (E.comp (C.id c) g (E.pb g y) y y') (V.id _)) =
      V.comp (eqH V (congrArg (fun k => E.hom k (E.pb (C.comp g f) y) y')
          (C.comp_assoc (C.id c) g f)).symm)
        (V.comp (V.comp (E.comp (C.id c) (C.comp g f) (E.pb (C.comp g f) y) y y')
          (V.tensorHom (V.id _) (E.comp g f (E.pb (C.comp g f) y) (E.pb g y) y))) (V.assoc _ _ _)) := by
    rw [hA, eqH_comp_eqH_assoc, eqH_self, V.id_comp]
  apply iso_cancel
    (V.comp (E.cartIso (C.comp g f) (E.pb (C.comp g f) y) y').hom
      (eqH V (congrArg₂ (E.hom (C.id a)) (E.pb_comp g f y) (E.pb_comp g f y')).symm))
    (V.comp (eqH V (congrArg₂ (E.hom (C.id a)) (E.pb_comp g f y) (E.pb_comp g f y')))
      (E.cartIso (C.comp g f) (E.pb (C.comp g f) y) y').inv)
    (by
      simp only [V.comp_assoc]
      rw [← V.comp_assoc (E.cartIso _ _ _).inv, (E.cartIso _ _ _).inv_hom, V.id_comp,
        eqH_comp_eqH, eqH_self])
  conv_lhs => rw [V.comp_assoc, eqH_comp_eqH_assoc, eqH_self, V.id_comp, iota_uMap]
  conv_rhs => rw [V.comp_assoc, ← V.comp_assoc (eqH V _) (uMap E f _ _),
    ← V.comp_assoc (E.cartIso _ _ _).hom, cart_K1]
  simp only [V.comp_assoc]
  rw [runitInv_nat (uMap E g y y'), ← V.comp_assoc (V.tensorHom (E.cartIso g _ _).hom _),
    ← V.tensor_comp, V.comp_id, iota_uMap, tensor_comp_l1, tensor_comp_id]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp g f _ _ _), comp_idx_l E f (C.id_comp g)]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (E.comp (C.comp (C.id c) g) f _ _ _), hA']
  simp only [V.comp_assoc, eqH_comp_eqH_assoc]
  rw [tensor_comp_r1 (V.tensorHom (V.id _) _)]
  simp only [V.comp_assoc]
  rw [← runitInv_nat (V.runitInv _), ← V.comp_assoc (V.assoc _ _ _), ← V.assoc_nat, V.comp_assoc,
    ← V.comp_assoc (V.assoc _ _ _), assoc_runitInv]
  simp only [tensor_id_comp_assoc, cart_K2]

end UnGroth

/-! Part 1: the two round trips -/

section Part1

variable {V : VBase} {C : SmallCat}

abbrev unGroth (E : GradedVFibration V C) : IndexedVCat V C where
  fiber c := uFib E c
  reindex f := uFun E f
  reindex_id c := uFun_id E c
  reindex_comp g f := uFun_comp E g f

def grothIso (E : GradedVFibration V C) : GradedVFibIso (groth (unGroth E)) E where
  obEq := rfl
  homIso f x y := E.cartIso f x y
  homIso_id c x := by
    show V.comp (E.cartIso (C.id c) x x).hom
      (V.comp (eqH V (congrArg (E.hom (C.id c) x) (E.pb_id c x).symm)) (E.id c x)) = E.id c x
    rw [cartIso_id_eqH, eqH_comp_eqH_assoc, eqH_self, V.id_comp]
  homIso_comp {a b c} g f x y z := by
    have H := E.cartIso_comp g f x y z
    rw [ndrec_tgt (T := fun w => E.hom (C.id a) x w),
      ndrec_tgt (T := fun h => E.hom h x (E.pb f (E.pb g z))),
      ndrec_tgt (T := fun h => E.hom h (E.pb f y) (E.pb g z)), uMap_fold] at H
    show V.comp (E.comp g f x y z)
        (V.tensorHom (E.cartIso g y z).hom (E.cartIso f x y).hom) =
      V.comp (E.cartIso (C.comp g f) x z).hom
        (V.comp (eqH V (congrArg (E.hom (C.id a) x) (E.pb_comp g f z).symm))
          (V.comp (uComp E a x (E.pb f y) (E.pb f (E.pb g z)))
            (V.tensorHom (uMap E f y (E.pb g z)) (V.id _))))
    rw [H, uComp]

theorem eqH_eqH_cancel {W X Y : V.Obj} (p : X = Y) (q : Y = X) (m : V.Hom W X) :
    V.comp (eqH V q) (V.comp (eqH V p) m) = m := by
  rw [eqH_comp_eqH_assoc, eqH_self, V.id_comp]

theorem vcat_eq (K L : VCat V) (hOb : K.Ob = L.Ob) (hh : HEq K.hom L.hom) (hi : HEq K.id L.id)
    (hc : HEq K.comp L.comp) : K = L := by
  obtain ⟨Ob1, hom1, id1, comp1, _, _, _⟩ := K
  obtain ⟨Ob2, hom2, id2, comp2, _, _, _⟩ := L
  subst hOb
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hc
  rfl

theorem heq_conj1 {α : Type} {B B' : α → V.Obj} (hB : B = B') (m : ∀ x, V.Hom V.unit (B x))
    (m' : ∀ x, V.Hom V.unit (B' x))
    (h : ∀ x, V.comp (eqH V (congrFun hB x)) (m x) = m' x) : HEq m m' := by
  subst hB
  exact heq_of_eq (funext fun x => (V.id_comp _).symm.trans (h x))

theorem heq_conj2 {α : Type} {A A' B B' : α → α → V.Obj} (hA : A = A') (hB : B = B')
    (m : ∀ x y, V.Hom (A x y) (B x y)) (m' : ∀ x y, V.Hom (A' x y) (B' x y))
    (h : ∀ x y, V.comp (eqH V (congrFun (congrFun hB x) y)) (m x y) =
      V.comp (m' x y) (eqH V (congrFun (congrFun hA x) y))) : HEq m m' := by
  subst hA hB
  exact heq_of_eq (funext fun x => funext fun y =>
    (V.id_comp _).symm.trans ((h x y).trans (V.comp_id _)))

theorem heq_conj3 {α : Type} {A A' B B' : α → α → α → V.Obj} (hA : A = A') (hB : B = B')
    (m : ∀ x y z, V.Hom (A x y z) (B x y z)) (m' : ∀ x y z, V.Hom (A' x y z) (B' x y z))
    (h : ∀ x y z, V.comp (eqH V (congrFun (congrFun (congrFun hB x) y) z)) (m x y z) =
      V.comp (m' x y z) (eqH V (congrFun (congrFun (congrFun hA x) y) z))) : HEq m m' := by
  subst hA hB
  exact heq_of_eq (funext fun x => funext fun y => funext fun z =>
    (V.id_comp _).symm.trans ((h x y z).trans (V.comp_id _)))

theorem comp_groth_gen (L : VCat V) (R1 : VFunctor L L) (h1 : R1 = idF L) (x y z w : L.Ob)
    (p1 : L.hom x (R1.obj (R1.obj z)) = L.hom x w)
    (p2 : L.hom x w = L.hom x (R1.obj z))
    (p3 : L.hom x (R1.obj z) = L.hom x z)
    (ps : V.tensor (L.hom y (R1.obj z)) (L.hom x (R1.obj y)) = V.tensor (L.hom y z) (L.hom x y)) :
    V.comp (eqH V p3) (V.comp (eqH V p2) (V.comp (eqH V p1)
      (V.comp (L.comp x (R1.obj y) (R1.obj (R1.obj z)))
        (V.tensorHom (R1.map y (R1.obj z)) (V.id (L.hom x (R1.obj y))))))) =
      V.comp (L.comp x y z) (eqH V ps) := by
  subst h1
  simp only [eqH_comp_eqH_assoc, eqH_self, idF, V.id_comp, V.comp_id, V.tensor_id]

theorem umap_groth_gen (K L : VCat V) (Rf Rcf : VFunctor K L) (R1c : VFunctor L L)
    (R1d : VFunctor K K) (hcf : Rcf = compF Rf R1d) (h1c : R1c = idF L) (h1d : R1d = idF K)
    (y y' : K.Ob)
    (P : L.hom (Rf.obj y) (R1c.obj (Rf.obj y')) = L.hom (Rf.obj y) (Rf.obj y'))
    (Q : K.hom y (R1d.obj y') = K.hom y y')
    (p1 : L.hom (Rf.obj y) (Rf.obj y') = L.hom (Rf.obj y) (R1c.obj (Rf.obj y')))
    (p2 : L.hom (Rf.obj y) (Rcf.obj y') = L.hom (Rf.obj y) (Rf.obj y'))
    (p3 : L.hom (Rf.obj y) (Rf.obj (R1d.obj y')) = L.hom (Rf.obj y) (Rcf.obj y'))
    (p4 : L.hom (Rf.obj y) (R1c.obj (Rf.obj y)) = L.hom (Rf.obj y) (Rf.obj y))
    (p5 : L.hom (Rf.obj y) (Rf.obj y) = L.hom (Rf.obj y) (R1c.obj (Rf.obj y))) :
    V.comp (eqH V P) (V.comp (eqH V p1)
      (V.comp (V.comp (eqH V p2) (V.comp (eqH V p3)
          (V.comp (L.comp (Rf.obj y) (Rf.obj y) (Rf.obj (R1d.obj y')))
            (V.tensorHom (Rf.map y (R1d.obj y')) (V.id (L.hom (Rf.obj y) (Rf.obj y)))))))
        (V.comp (V.tensorHom (V.id (K.hom y (R1d.obj y')))
            (V.comp (eqH V p4) (V.comp (eqH V p5) (L.id (Rf.obj y)))))
          (V.runitInv (K.hom y (R1d.obj y')))))) =
      V.comp (Rf.map y y') (eqH V Q) := by
  subst hcf h1c h1d
  simp only [eqH_self, idF, compF, V.id_comp, V.comp_id, V.tensor_id, V.comp_assoc]
  rw [← V.comp_assoc (V.tensorHom (Rf.map y y') _), ← tensor_split_l, tensor_split_r]
  simp only [V.comp_assoc]
  rw [← V.comp_assoc (L.comp _ _ _), L.comp_id, ← V.comp_assoc (V.runit _), ← V.runit_nat,
    V.comp_assoc, V.runit_inv_hom, V.comp_id]

theorem fiber_eq (F : IndexedVCat V C) (c : C.Obj) : uFib (groth F) c = F.fiber c := by
  refine vcat_eq _ _ rfl
    (heq_of_eq (funext fun x => funext fun y => congrArg ((F.fiber c).hom x) (rid_obj F c y)))
    (heq_conj1 (B := fun x => gHom F (C.id c) x x) (B' := fun x => (F.fiber c).hom x x)
      (funext fun x => congrArg ((F.fiber c).hom x) (rid_obj F c x)) _ _
      (fun x => eqH_eqH_cancel _ _ _))
    (heq_conj3 (A := fun x y z => V.tensor (gHom F (C.id c) y z) (gHom F (C.id c) x y))
      (A' := fun x y z => V.tensor ((F.fiber c).hom y z) ((F.fiber c).hom x y))
      (B := fun x y z => gHom F (C.id c) x z) (B' := fun x y z => (F.fiber c).hom x z)
      (funext fun x => funext fun y => funext fun z =>
        congrArg₂ V.tensor (congrArg ((F.fiber c).hom y) (rid_obj F c z))
          (congrArg ((F.fiber c).hom x) (rid_obj F c y)))
      (funext fun x => funext fun y => funext fun z =>
        congrArg ((F.fiber c).hom x) (rid_obj F c z)) _ _
      (fun x y z => comp_groth_gen (F.fiber c) (F.reindex (C.id c)) (F.reindex_id c) x y z
        _ _ _ _ _))

theorem vfunctor_heq {K K' L L' : VCat V} (hK : K = K') (hL : L = L') (G : VFunctor K L)
    (G' : VFunctor K' L') (hobj : HEq G.obj G'.obj) (hmap : HEq G.map G'.map) : HEq G G' := by
  subst hK hL
  obtain ⟨o, m, _, _⟩ := G
  obtain ⟨o', m', _, _⟩ := G'
  obtain rfl := eq_of_heq hobj
  obtain rfl := eq_of_heq hmap
  rfl

theorem ivc_eq (A B : IndexedVCat V C) (hf : A.fiber = B.fiber)
    (hr : ∀ (c d : C.Obj) (f : C.Hom c d), HEq (A.reindex f) (B.reindex f)) : A = B := by
  obtain ⟨fa, ra, _, _⟩ := A
  obtain ⟨fb, rb, _, _⟩ := B
  subst hf
  have e : @ra = @rb := by
    funext c d f
    exact eq_of_heq (hr c d f)
  subst e
  rfl

theorem roundtrip (F : IndexedVCat V C) : unGroth (groth F) = F := by
  refine ivc_eq _ _ (funext fun c => fiber_eq F c) (fun c d f => ?_)
  refine vfunctor_heq (fiber_eq F d) (fiber_eq F c) _ _ HEq.rfl ?_
  refine heq_conj2 (A := fun y y' => gHom F (C.id d) y y')
    (A' := fun y y' => (F.fiber d).hom y y')
    (B := fun y y' => gHom F (C.id c) ((F.reindex f).obj y) ((F.reindex f).obj y'))
    (B' := fun y y' => (F.fiber c).hom ((F.reindex f).obj y) ((F.reindex f).obj y'))
    (funext fun y => funext fun y' => congrArg ((F.fiber d).hom y) (rid_obj F d y'))
    (funext fun y => funext fun y' =>
      congrArg ((F.fiber c).hom ((F.reindex f).obj y)) (rid_obj F c _)) _ _
    (fun y y' => ?_)
  exact umap_groth_gen (F.fiber d) (F.fiber c) (F.reindex f) (F.reindex (C.comp (C.id d) f))
    (F.reindex (C.id c)) (F.reindex (C.id d)) (F.reindex_comp (C.id d) f) (F.reindex_id c)
    (F.reindex_id d) y y' _ _ _ _ _ _ _

theorem part1 (V : VBase) (C : SmallCat) :
    ∃ (grothV : IndexedVCat V C → GradedVFibration V C)
      (unGrothV : GradedVFibration V C → IndexedVCat V C),
      (∀ F : IndexedVCat V C, unGrothV (grothV F) = F) ∧
      (∀ E : GradedVFibration V C, Nonempty (GradedVFibIso (grothV (unGrothV E)) E)) :=
  ⟨fun F => groth F, fun E => unGroth E, fun F => roundtrip F, fun E => ⟨grothIso E⟩⟩

end Part1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_515429.main :=
  ⟨fun V C => Sol.part1 V C, fun V C F => Sol.part2 V C F, Sol.part3⟩
