import OMAStatements.S_mo_275245
import Mathlib

open OMA.S_mo_275245

namespace Sol

-- Scalar multiples and evaluation of formal sums

theorem nsmulGroup_eq {G : Type} [AddCommGroup G] (n : Nat) (g : G) :
    nsmulGroup n g = n • g := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    rfl

theorem zsmulGroup_eq {G : Type} [AddCommGroup G] (z : Int) (g : G) :
    zsmulGroup z g = z • g := by
  cases z with
  | ofNat n =>
    show nsmulGroup n g = _
    rw [nsmulGroup_eq, Int.ofNat_eq_natCast, natCast_zsmul]
  | negSucc n =>
    show -(nsmulGroup (n + 1) g) = _
    rw [nsmulGroup_eq, negSucc_zsmul]

theorem evalFree_nil {Ob G : Type} [AddCommGroup G] (φ : Ob → G) :
    evalFree φ [] = 0 := rfl

theorem evalFree_cons {Ob G : Type} [AddCommGroup G] (φ : Ob → G) (c : Int) (x : Ob)
    (l : List (Int × Ob)) :
    evalFree φ ((c, x) :: l) = c • φ x + evalFree φ l := by
  show zsmulGroup c (φ x) + evalFree φ l = _
  rw [zsmulGroup_eq]

theorem evalFree_append {Ob G : Type} [AddCommGroup G] (φ : Ob → G)
    (l1 l2 : List (Int × Ob)) :
    evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
  induction l1 with
  | nil => rw [List.nil_append, evalFree_nil, zero_add]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    rw [List.cons_append, evalFree_cons, evalFree_cons, ih, add_assoc]

theorem evalFree_negFree {Ob G : Type} [AddCommGroup G] (φ : Ob → G)
    (l : List (Int × Ob)) :
    evalFree φ (negFree l) = -evalFree φ l := by
  induction l with
  | nil =>
    show evalFree φ [] = -evalFree φ []
    rw [evalFree_nil, neg_zero]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    show evalFree φ ((-c, x) :: negFree l) = _
    rw [evalFree_cons, evalFree_cons, ih, neg_smul, neg_add]

theorem evalFree_fun_add {Ob G : Type} [AddCommGroup G] (φ ψ : Ob → G)
    (l : List (Int × Ob)) :
    evalFree (fun x => φ x + ψ x) l = evalFree φ l + evalFree ψ l := by
  induction l with
  | nil => simp only [evalFree_nil, add_zero]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [evalFree_cons, ih, smul_add]
    abel

theorem evalFree_fun_neg {Ob G : Type} [AddCommGroup G] (φ : Ob → G)
    (l : List (Int × Ob)) :
    evalFree (fun x => -φ x) l = -evalFree φ l := by
  induction l with
  | nil => simp only [evalFree_nil, neg_zero]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [evalFree_cons, ih, smul_neg, neg_add]

theorem evalFree_fun_zero {Ob G : Type} [AddCommGroup G] (l : List (Int × Ob)) :
    evalFree (fun _ => (0 : G)) l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [evalFree_cons, ih, smul_zero, add_zero]

theorem evalFree_eq_sum {Ob G : Type} [AddCommGroup G] (φ : Ob → G)
    (l : List (Int × Ob)) :
    evalFree φ l = (l.map (fun p => p.1 • φ p.2)).sum := by
  induction l with
  | nil => simp only [evalFree_nil, List.map_nil, List.sum_nil]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [evalFree_cons, ih, List.map_cons, List.sum_cons]

theorem evalFree_basis {O ι G : Type} [Fintype ι] [AddCommGroup G] (φ : O → G)
    (b : ι → O) (w : ι → ℤ) :
    evalFree φ ((Finset.univ : Finset ι).toList.map (fun i => (w i, b i))) =
      ∑ i, w i • φ (b i) := by
  rw [evalFree_eq_sum, List.map_map]
  exact Finset.sum_map_toList _ _

-- Small algebra helpers

theorem selfAdd_eq_zero {G : Type} [AddCommGroup G] (a : G) (h : a = a + a) : a = 0 := by
  have h2 : a + a = a + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem addMap_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A → B)
    (hg : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 := by
  have h := hg 0 0
  rw [add_zero] at h
  exact selfAdd_eq_zero _ h

theorem shift_val {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop} (φ : Ob → G)
    (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (Z A S : Ob) (hZ : Cone Z Z Z)
    (hA : Cone A S Z) : φ S = -φ A := by
  have h0 : φ Z = 0 := selfAdd_eq_zero _ (hφ Z Z Z hZ)
  have h1 : φ A + φ S = 0 := by rw [← hφ A S Z hA, h0]
  calc φ S = (φ A + φ S) - φ A := by abel
    _ = -φ A := by rw [h1, zero_sub]

-- Quotient helpers

theorem k0_sound {Ob : Type} {Cone : Ob → Ob → Ob → Prop} (l1 l2 : List (Int × Ob))
    (h : ∀ (G : Type) [AddCommGroup G] (φ : Ob → G),
      (∀ A B C, Cone A B C → φ C = φ A + φ B) → evalFree φ l1 = evalFree φ l2) :
    (Quot.mk (K0Rel Ob Cone) l1 : K0 Ob Cone) = Quot.mk (K0Rel Ob Cone) l2 :=
  Quot.sound h

theorem k0Lift_class {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (x : Ob) :
    k0Lift φ hφ (k0Class x) = φ x := by
  show evalFree φ [(1, x)] = φ x
  rw [evalFree_cons, evalFree_nil, add_zero, one_smul]

theorem k0Lift_zero {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop}
    (φ : Ob → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) :
    k0Lift φ hφ (k0Zero : K0 Ob Cone) = 0 := rfl

theorem k0_unique {Ob G : Type} [AddCommGroup G] {Cone : Ob → Ob → Ob → Prop} (φ : Ob → G)
    (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (ψ : K0 Ob Cone → G)
    (h1 : ∀ x : Ob, ψ (k0Class x) = φ x)
    (h2 : ∀ x y, ψ (k0Add x y) = ψ x + ψ y)
    (h4 : ψ k0Zero = 0) (u : K0 Ob Cone) : ψ u = k0Lift φ hφ u := by
  have hstep : ∀ (x : Ob) (c : Int), ψ (Quot.mk (K0Rel Ob Cone) [(c + 1, x)]) =
      ψ (Quot.mk (K0Rel Ob Cone) [(c, x)]) + φ x := by
    intro x c
    have e : (Quot.mk (K0Rel Ob Cone) [(c + 1, x)] : K0 Ob Cone) =
        k0Add (Quot.mk (K0Rel Ob Cone) [(c, x)]) (k0Class x) := by
      show (Quot.mk _ [(c + 1, x)] : K0 Ob Cone) = Quot.mk _ ([(c, x)] ++ [(1, x)])
      apply k0_sound
      intro G' _ φ' _
      simp only [evalFree_append, evalFree_cons, evalFree_nil, add_zero, add_smul, one_smul]
    rw [e]
    exact (h2 _ _).trans (congrArg (fun t => ψ (Quot.mk (K0Rel Ob Cone) [(c, x)]) + t) (h1 x))
  have hzero : ∀ x : Ob, ψ (Quot.mk (K0Rel Ob Cone) [((0 : Int), x)]) = 0 := by
    intro x
    have e : (Quot.mk (K0Rel Ob Cone) [((0 : Int), x)] : K0 Ob Cone) =
        Quot.mk (K0Rel Ob Cone) [] := by
      apply k0_sound
      intro G' _ φ' _
      simp only [evalFree_cons, evalFree_nil, zero_smul, add_zero]
    rw [e]
    exact h4
  have hsingle : ∀ (x : Ob) (c : Int), ψ (Quot.mk (K0Rel Ob Cone) [(c, x)]) = c • φ x := by
    intro x c
    induction c with
    | zero => rw [hzero, zero_smul]
    | succ i ih => rw [hstep, ih, add_smul, one_smul]
    | pred i ih =>
      have h := hstep x (-(i : Int) - 1)
      rw [sub_add_cancel, ih] at h
      rw [sub_smul, one_smul, h, add_sub_cancel_right]
  obtain ⟨l⟩ := u
  show ψ (Quot.mk _ l) = evalFree φ l
  induction l with
  | nil => exact h4
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    have e : ψ (Quot.mk (K0Rel Ob Cone) ((c, x) :: l)) =
        ψ (Quot.mk (K0Rel Ob Cone) [(c, x)]) + ψ (Quot.mk (K0Rel Ob Cone) l) :=
      h2 (Quot.mk _ [(c, x)]) (Quot.mk _ l)
    rw [e, ih, hsingle, evalFree_cons]

-- Bilinear products of formal sums

def prodList {O1 O2 O3 : Type} (op : O1 → O2 → O3) (a : List (Int × O1))
    (x : List (Int × O2)) : List (Int × O3) :=
  a.flatMap (fun p => x.map (fun q => (p.1 * q.1, op p.2 q.2)))

theorem prodList_cons {O1 O2 O3 : Type} (op : O1 → O2 → O3) (c : Int) (F : O1)
    (a : List (Int × O1)) (x : List (Int × O2)) :
    prodList op ((c, F) :: a) x = x.map (fun q => (c * q.1, op F q.2)) ++ prodList op a x :=
  rfl

theorem prodList_single {O1 O2 O3 : Type} (op : O1 → O2 → O3) (F : O1) (X : O2) :
    prodList op [((1 : Int), F)] [((1 : Int), X)] = [((1 : Int), op F X)] := by
  first
  | rfl
  | simp [prodList]

theorem evalFree_map_scale {O1 O2 O3 G : Type} [AddCommGroup G] (φ : O3 → G)
    (op : O1 → O2 → O3) (c : Int) (F : O1) (x : List (Int × O2)) :
    evalFree φ (x.map (fun q => (c * q.1, op F q.2))) =
      c • evalFree (fun X => φ (op F X)) x := by
  induction x with
  | nil => simp only [List.map_nil, evalFree_nil, smul_zero]
  | cons p l ih =>
    obtain ⟨d, X⟩ := p
    simp only [List.map_cons, evalFree_cons, ih, smul_add, mul_smul]

theorem evalFree_prodList {O1 O2 O3 G : Type} [AddCommGroup G] (φ : O3 → G)
    (op : O1 → O2 → O3) (a : List (Int × O1)) (x : List (Int × O2)) :
    evalFree φ (prodList op a x) = evalFree (fun F => evalFree (fun X => φ (op F X)) x) a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨c, F⟩ := p
    rw [prodList_cons, evalFree_append, ih, evalFree_map_scale, evalFree_cons]

def bilin {O1 O2 O3 : Type} {C1 : O1 → O1 → O1 → Prop} {C2 : O2 → O2 → O2 → Prop}
    {C3 : O3 → O3 → O3 → Prop} (op : O1 → O2 → O3)
    (h1 : ∀ F A B C, C2 A B C → C3 (op F A) (op F B) (op F C))
    (h2 : ∀ F G H, C1 F G H → ∀ X, C3 (op F X) (op G X) (op H X)) :
    K0 O1 C1 → K0 O2 C2 → K0 O3 C3 :=
  Quot.lift₂ (r := K0Rel O1 C1) (s := K0Rel O2 C2)
    (fun a x => (Quot.mk (K0Rel O3 C3) (prodList op a x) : K0 O3 C3))
    (fun a x y hxy => k0_sound _ _ (fun G _ φ hφ => by
      rw [evalFree_prodList, evalFree_prodList]
      exact congrArg (fun ψ => evalFree ψ a) (funext fun F =>
        hxy G (fun X => φ (op F X)) (fun A B C h => hφ _ _ _ (h1 F A B C h)))))
    (fun a b x hab => k0_sound _ _ (fun G _ φ hφ => by
      rw [evalFree_prodList, evalFree_prodList]
      exact hab G (fun F => evalFree (fun X => φ (op F X)) x) (fun F F' F'' h =>
        (congrArg (fun ψ => evalFree ψ x)
          (funext fun X => hφ _ _ _ (h2 F F' F'' h X))).trans
          (evalFree_fun_add (fun X => φ (op F X)) (fun X => φ (op F' X)) x))))

section BilinLemmas

variable {O1 O2 O3 : Type} {C1 : O1 → O1 → O1 → Prop} {C2 : O2 → O2 → O2 → Prop}
    {C3 : O3 → O3 → O3 → Prop} (op : O1 → O2 → O3)
    (h1 : ∀ F A B C, C2 A B C → C3 (op F A) (op F B) (op F C))
    (h2 : ∀ F G H, C1 F G H → ∀ X, C3 (op F X) (op G X) (op H X))

theorem bilin_class (F : O1) (X : O2) :
    bilin op h1 h2 (k0Class F) (k0Class X) = k0Class (op F X) := by
  show (Quot.mk _ (prodList op [(1, F)] [(1, X)]) : K0 O3 C3) = Quot.mk _ [(1, op F X)]
  rw [prodList_single]

theorem bilin_add_right (α : K0 O1 C1) (x y : K0 O2 C2) :
    bilin op h1 h2 α (k0Add x y) = k0Add (bilin op h1 h2 α x) (bilin op h1 h2 α y) := by
  obtain ⟨a⟩ := α
  obtain ⟨lx⟩ := x
  obtain ⟨ly⟩ := y
  show (Quot.mk _ (prodList op a (lx ++ ly)) : K0 O3 C3) =
    Quot.mk _ (prodList op a lx ++ prodList op a ly)
  apply k0_sound
  intro G _ φ _
  simp only [evalFree_append, evalFree_prodList]
  exact evalFree_fun_add _ _ a

theorem bilin_add_left (α β : K0 O1 C1) (x : K0 O2 C2) :
    bilin op h1 h2 (k0Add α β) x = k0Add (bilin op h1 h2 α x) (bilin op h1 h2 β x) := by
  obtain ⟨a⟩ := α
  obtain ⟨b⟩ := β
  obtain ⟨lx⟩ := x
  show (Quot.mk _ (prodList op (a ++ b) lx) : K0 O3 C3) =
    Quot.mk _ (prodList op a lx ++ prodList op b lx)
  apply k0_sound
  intro G _ φ _
  simp only [evalFree_append, evalFree_prodList]

theorem bilin_zero_left (x : K0 O2 C2) :
    bilin op h1 h2 (k0Zero : K0 O1 C1) x = k0Zero := by
  obtain ⟨lx⟩ := x
  rfl

theorem bilin_nsmul_left (n : Nat) (α : K0 O1 C1) (x : K0 O2 C2) :
    bilin op h1 h2 (k0Nsmul n α) x = k0Nsmul n (bilin op h1 h2 α x) := by
  induction n with
  | zero => exact bilin_zero_left op h1 h2 x
  | succ n ih =>
    show bilin op h1 h2 (k0Add (k0Nsmul n α) α) x =
      k0Add (k0Nsmul n (bilin op h1 h2 α x)) (bilin op h1 h2 α x)
    rw [bilin_add_left, ih]

end BilinLemmas

-- Coordinates and bases

theorem sumFinNat_eq (n : Nat) : ∀ (f : Fin n → Nat), sumFinNat n f = ∑ i, f i := by
  induction n with
  | zero => intro f; simp [sumFinNat]
  | succ n ih =>
    intro f
    have h := ih (fun i => f (Fin.castSucc i))
    calc sumFinNat (n + 1) f
        = sumFinNat n (fun i => f (Fin.castSucc i)) + f (Fin.last n) := rfl
      _ = (∑ i, f (Fin.castSucc i)) + f (Fin.last n) := by rw [h]
      _ = ∑ i, f i := (Fin.sum_univ_castSucc f).symm

theorem sumFinInt_eq (n : Nat) : ∀ (f : Fin n → Int), sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => intro f; simp [sumFinInt]
  | succ n ih =>
    intro f
    have h := ih (fun i => f (Fin.castSucc i))
    calc sumFinInt (n + 1) f
        = sumFinInt n (fun i => f (Fin.castSucc i)) + f (Fin.last n) := rfl
      _ = (∑ i, f (Fin.castSucc i)) + f (Fin.last n) := by rw [h]
      _ = ∑ i, f i := (Fin.sum_univ_castSucc f).symm

def crdLift {O ι : Type} {Cone : O → O → O → Prop} (c : O → ι → ℕ)
    (hc : ∀ A B C, Cone A B C → ∀ i, c C i = c A i + c B i) : K0 O Cone → (ι → ℤ) :=
  k0Lift (fun v i => (c v i : ℤ)) (fun A B C h => funext fun i => by
    show ((c C i : ℕ) : ℤ) = (c A i : ℤ) + (c B i : ℤ)
    rw [hc A B C h i, Nat.cast_add])

noncomputable def basisSum {O ι : Type} [Fintype ι] {Cone : O → O → O → Prop} (b : ι → O)
    (w : ι → ℤ) : K0 O Cone :=
  Quot.mk (K0Rel O Cone) ((Finset.univ : Finset ι).toList.map (fun i => (w i, b i)))

theorem crdLift_mk {O ι : Type} {Cone : O → O → O → Prop} (c : O → ι → ℕ)
    (hc : ∀ A B C, Cone A B C → ∀ i, c C i = c A i + c B i) (l : List (Int × O)) :
    crdLift c hc (Quot.mk (K0Rel O Cone) l) = evalFree (fun v i => (c v i : ℤ)) l := rfl

theorem crdLift_class {O ι : Type} {Cone : O → O → O → Prop} (c : O → ι → ℕ)
    (hc : ∀ A B C, Cone A B C → ∀ i, c C i = c A i + c B i) (v : O) :
    crdLift c hc (k0Class v) = fun i => (c v i : ℤ) := by
  unfold crdLift
  exact k0Lift_class _ _ v

theorem additive_expand {O ι G : Type} [AddCommMonoid O] [Fintype ι] [AddCommGroup G]
    {Cone : O → O → O → Prop} (hCone : ∀ A B, Cone A B (A + B))
    (b : ι → O) (c : O → ι → ℕ) (hspan : ∀ v, v = ∑ i, c v i • b i)
    (φ : O → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B) (v : O) :
    φ v = ∑ i, (c v i : ℤ) • φ (b i) := by
  have hadd : ∀ A B, φ (A + B) = φ A + φ B := fun A B => hφ A B (A + B) (hCone A B)
  have h0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact selfAdd_eq_zero _ h
  let f : O →+ G := { toFun := φ, map_zero' := h0, map_add' := hadd }
  have hf : ∀ x, f x = φ x := fun x => rfl
  calc φ v = f v := rfl
    _ = f (∑ i, c v i • b i) := congrArg f (hspan v)
    _ = ∑ i, (c v i : ℤ) • φ (b i) := by
      rw [map_sum]
      simp only [map_nsmul]
      simp only [hf, natCast_zsmul]

theorem basis_left {O ι : Type} [Fintype ι] {Cone : O → O → O → Prop}
    (b : ι → O) (c : O → ι → ℕ) (hc : ∀ A B C, Cone A B C → ∀ i, c C i = c A i + c B i)
    (hexp : ∀ (G : Type) [AddCommGroup G] (φ : O → G),
      (∀ A B C, Cone A B C → φ C = φ A + φ B) → ∀ v, φ v = ∑ i, (c v i : ℤ) • φ (b i))
    (x : K0 O Cone) : basisSum b (crdLift c hc x) = x := by
  obtain ⟨l⟩ := x
  rw [crdLift_mk]
  apply k0_sound
  intro G _ φ hφ
  rw [evalFree_basis]
  symm
  induction l with
  | nil => simp only [evalFree_nil, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    rw [evalFree_cons, evalFree_cons, ih, hexp G φ hφ v]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]

theorem basis_right {O ι : Type} [Fintype ι] [DecidableEq ι] {Cone : O → O → O → Prop}
    (b : ι → O) (c : O → ι → ℕ) (hc : ∀ A B C, Cone A B C → ∀ i, c C i = c A i + c B i)
    (hcb : ∀ i j, c (b i) j = if j = i then 1 else 0) (w : ι → ℤ) :
    crdLift c hc (basisSum (Cone := Cone) b w) = w := by
  show evalFree (fun v i => (c v i : ℤ))
    ((Finset.univ : Finset ι).toList.map (fun i => (w i, b i))) = w
  rw [evalFree_basis]
  funext j
  simp [Finset.sum_apply, hcb]

-- The semisimple model

def cV (r : Nat) (v : Fin r → Nat) (i : Fin r) : Nat := v i

def bV (r : Nat) (i : Fin r) (j : Fin r) : Nat := if j = i then 1 else 0

def cM (r : Nat) (M : Fin r → Fin r → Nat) (p : Fin r × Fin r) : Nat := M p.1 p.2

def bM (r : Nat) (p : Fin r × Fin r) (i j : Fin r) : Nat := if (i, j) = p then 1 else 0

theorem hcV (r : Nat) (A B C : Fin r → Nat) (h : VecCone r A B C) (i : Fin r) :
    cV r C i = cV r A i + cV r B i := h i

theorem hcM (r : Nat) (A B C : Fin r → Fin r → Nat) (h : MatCone r A B C)
    (p : Fin r × Fin r) : cM r C p = cM r A p + cM r B p := h p.1 p.2

theorem hcbV (r : Nat) (i j : Fin r) : cV r (bV r i) j = if j = i then 1 else 0 := rfl

theorem hcbM (r : Nat) (p q : Fin r × Fin r) : cM r (bM r p) q = if q = p then 1 else 0 := by
  simp only [cM, bM, Prod.mk.eta]

theorem hspanV (r : Nat) (v : Fin r → Nat) : v = ∑ i, cV r v i • bV r i := by
  funext j
  simp [Finset.sum_apply, cV, bV]

theorem hspanM (r : Nat) (M : Fin r → Fin r → Nat) :
    M = ∑ p : Fin r × Fin r, cM r M p • bM r p := by
  funext a d
  simp [Finset.sum_apply, cM, bM]

theorem hexpV (r : Nat) (G : Type) [AddCommGroup G] (φ : (Fin r → Nat) → G)
    (hφ : ∀ A B C, VecCone r A B C → φ C = φ A + φ B) (v : Fin r → Nat) :
    φ v = ∑ i, (cV r v i : ℤ) • φ (bV r i) :=
  additive_expand (Cone := VecCone r) (fun A B i => rfl) (bV r) (cV r) (hspanV r) φ hφ v

theorem hexpM (r : Nat) (G : Type) [AddCommGroup G] (φ : (Fin r → Fin r → Nat) → G)
    (hφ : ∀ A B C, MatCone r A B C → φ C = φ A + φ B) (M : Fin r → Fin r → Nat) :
    φ M = ∑ p : Fin r × Fin r, (cM r M p : ℤ) • φ (bM r p) :=
  additive_expand (Cone := MatCone r) (fun A B i j => rfl) (bM r) (cM r) (hspanM r) φ hφ M

def toVecD (r : Nat) : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int) :=
  crdLift (cV r) (hcV r)

noncomputable def fromVecD (r : Nat) : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r) :=
  basisSum (bV r)

def toMatD (r : Nat) (α : K0 (Fin r → Fin r → Nat) (MatCone r)) (i j : Fin r) : Int :=
  crdLift (cM r) (hcM r) α (i, j)

noncomputable def fromMatD (r : Nat) (M : Fin r → Fin r → Int) :
    K0 (Fin r → Fin r → Nat) (MatCone r) :=
  basisSum (bM r) (fun p => M p.1 p.2)

theorem toVecD_class (r : Nat) (v : Fin r → Nat) :
    toVecD r (k0Class v) = fun i => (v i : ℤ) :=
  crdLift_class (cV r) (hcV r) v

theorem toMatD_class (r : Nat) (M : Fin r → Fin r → Nat) :
    toMatD r (k0Class M) = fun i j => (M i j : ℤ) := by
  funext i j
  exact congrFun (crdLift_class (cM r) (hcM r) M) (i, j)

theorem exact_mat (r : Nat) :
    IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M A B C h i
    have h' : ∀ j, C j = A j + B j := h
    simp only [matApply, sumFinNat_eq, h', mul_add, Finset.sum_add_distrib]
  · intro M N P h v i
    have h' : ∀ i j, P i j = M i j + N i j := h
    simp only [matApply, sumFinNat_eq, h', add_mul, Finset.sum_add_distrib]
  · intro v
    funext i
    simp [matApply, sumFinNat_eq, matId, ite_mul]
  · intro M N v
    funext i
    simp only [matApply, matComp, sumFinNat_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · intro F1 F2 F3 G h i j
    have h' : ∀ i j, F3 i j = F1 i j + F2 i j := h
    simp only [matComp, sumFinNat_eq, h', add_mul, Finset.sum_add_distrib]
  · intro F G1 G2 G3 h i j
    have h' : ∀ i j, G3 i j = G1 i j + G2 i j := h
    simp only [matComp, sumFinNat_eq, h', mul_add, Finset.sum_add_distrib]

-- The five parts

theorem part1a : ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
        (dA : A → A) (dB : B → B) (f : A → B),
        (∀ x y, dA (x + y) = dA x + dA y) →
        (∀ x y, dB (x + y) = dB x + dB y) →
        (∀ x y, f (x + y) = f x + f y) →
        ((∀ p : A × B, coneDiff dA dB f (coneDiff dA dB f p) = (0, 0)) ↔
          ((∀ a, dA (dA a) = 0) ∧ (∀ b, dB (dB b) = 0) ∧ (∀ a, f (dA a) + dB (f a) = 0))) := by
  intro A B _ _ dA dB f hdA hdB hf
  have z1 := addMap_zero dA hdA
  have z2 := addMap_zero dB hdB
  have z3 := addMap_zero f hf
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ?_, fun a => ?_⟩
    · exact congrArg Prod.fst (h (a, 0))
    · have h2 : f (dA 0) + dB (f 0 + dB b) = 0 := congrArg Prod.snd (h (0, b))
      simp only [z1, z3, zero_add] at h2
      exact h2
    · have h3 : f (dA a) + dB (f a + dB 0) = 0 := congrArg Prod.snd (h (a, 0))
      simp only [z2, add_zero] at h3
      exact h3
  · rintro ⟨h1, h2, h3⟩ ⟨a, b⟩
    show (dA (dA a), f (dA a) + dB (f a + dB b)) = (0, 0)
    rw [hdB, h1, h2, add_zero, h3]

theorem part1b : ∀ (A : Type) [AddCommGroup A] (dA : A → A),
        (∀ x y, dA (x + y) = dA x + dA y) →
        ∀ p : A × A,
          let δ := coneDiff (fun a => -dA a) dA (fun a => a)
          (δ (coneIdHomotopy p)).1 + (coneIdHomotopy (δ p)).1 = p.1 ∧
          (δ (coneIdHomotopy p)).2 + (coneIdHomotopy (δ p)).2 = p.2 := by
  intro A _ dA hdA p
  obtain ⟨a, b⟩ := p
  have z := addMap_zero dA hdA
  refine ⟨?_, ?_⟩
  · show -dA b + (a + dA b) = a
    abel
  · show (b + dA 0) + 0 = b
    rw [z, add_zero, add_zero]

theorem part2 : ∀ (Ob : Type) (Cone : Ob → Ob → Ob → Prop),
      (∀ x y z : K0 Ob Cone, k0Add (k0Add x y) z = k0Add x (k0Add y z)) ∧
      (∀ x y : K0 Ob Cone, k0Add x y = k0Add y x) ∧
      (∀ x : K0 Ob Cone, k0Add k0Zero x = x ∧ k0Add (k0Neg x) x = k0Zero) ∧
      (∀ A B C : Ob, Cone A B C → k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B)) ∧
      (∀ (shift : Ob → Ob) (Z : Ob),
        Cone Z Z Z → (∀ A, Cone A (shift A) Z) →
        ∀ A, k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A)) ∧
      (∀ (G : Type) [AddCommGroup G] (φ : Ob → G)
        (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B),
        (∀ x : Ob, k0Lift φ hφ (k0Class x) = φ x) ∧
        (∀ x y : K0 Ob Cone, k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y) ∧
        (∀ (ψ : K0 Ob Cone → G),
          (∀ x : Ob, ψ (k0Class x) = φ x) →
          (∀ x y, ψ (k0Add x y) = ψ x + ψ y) →
          (∀ x, ψ (k0Neg x) = -ψ x) →
          ψ k0Zero = 0 →
          ∀ u, ψ u = k0Lift φ hφ u)) := by
  intro Ob Cone
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨l1⟩ := x
    obtain ⟨l2⟩ := y
    obtain ⟨l3⟩ := z
    show (Quot.mk _ (l1 ++ l2 ++ l3) : K0 Ob Cone) = Quot.mk _ (l1 ++ (l2 ++ l3))
    rw [List.append_assoc]
  · intro x y
    obtain ⟨l1⟩ := x
    obtain ⟨l2⟩ := y
    show (Quot.mk _ (l1 ++ l2) : K0 Ob Cone) = Quot.mk _ (l2 ++ l1)
    apply k0_sound
    intro G _ φ _
    rw [evalFree_append, evalFree_append]
    exact add_comm _ _
  · intro x
    obtain ⟨l⟩ := x
    constructor
    · rfl
    · show (Quot.mk _ (negFree l ++ l) : K0 Ob Cone) = Quot.mk _ []
      apply k0_sound
      intro G _ φ _
      rw [evalFree_append, evalFree_negFree, evalFree_nil, neg_add_cancel]
  · intro A B C h
    show (Quot.mk _ [(1, C)] : K0 Ob Cone) = Quot.mk _ ([(1, A)] ++ [(1, B)])
    apply k0_sound
    intro G _ φ hφ
    simp only [evalFree_append, evalFree_cons, evalFree_nil, one_smul, add_zero]
    exact hφ A B C h
  · intro shift Z hZ hA A
    show (Quot.mk _ [(1, shift A)] : K0 Ob Cone) = Quot.mk _ (negFree [(1, A)])
    apply k0_sound
    intro G _ φ hφ
    rw [evalFree_negFree]
    simp only [evalFree_cons, evalFree_nil, one_smul, add_zero]
    exact shift_val φ hφ Z A (shift A) hZ (hA A)
  · intro G _ φ hφ
    refine ⟨fun x => k0Lift_class φ hφ x, ?_, ?_⟩
    · intro x y
      obtain ⟨l1⟩ := x
      obtain ⟨l2⟩ := y
      exact evalFree_append φ l1 l2
    · intro ψ h1 h2 _ h4 u
      exact k0_unique φ hφ ψ h1 h2 h4 u

theorem part3 : ∀ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop)
      (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp →
      ∃ (act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone)
        (k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone),
        (∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X)) ∧
        (∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G)) ∧
        (∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y)) ∧
        (∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x)) ∧
        (∀ x, act (k0Class idFun) x = x) ∧
        (∀ α β x, act (k0Comp α β) x = act α (act β x)) ∧
        (∀ (shiftFun : FunOb) (Z : Ob),
          Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
          ∀ x, act (k0Class shiftFun) x = k0Neg x) ∧
        (∀ x : K0 Ob Cone,
          (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
          ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero) := by
  intro Ob FunOb Cone FunCone ap idFun comp hE
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hE
  have hid : ∀ x : K0 Ob Cone, bilin ap e1 e2 (k0Class idFun) x = x := by
    intro x
    obtain ⟨lx⟩ := x
    show (Quot.mk _ (prodList ap [(1, idFun)] lx) : K0 Ob Cone) = Quot.mk _ lx
    apply k0_sound
    intro G _ φ _
    rw [evalFree_prodList, evalFree_cons, evalFree_nil, add_zero, one_smul]
    exact congrArg (fun ψ => evalFree ψ lx) (funext fun X => congrArg φ (e3 X))
  refine ⟨bilin ap e1 e2, bilin comp e6 (fun F G H h X => e5 F G H X h),
    ?_, ?_, ?_, ?_, hid, ?_, ?_, ?_⟩
  · intro F X
    exact bilin_class ap e1 e2 F X
  · intro F G
    exact bilin_class comp _ _ F G
  · intro α x y
    exact bilin_add_right ap e1 e2 α x y
  · intro α β x
    exact bilin_add_left ap e1 e2 α β x
  · intro α β x
    obtain ⟨a⟩ := α
    obtain ⟨b⟩ := β
    obtain ⟨lx⟩ := x
    show (Quot.mk _ (prodList ap (prodList comp a b) lx) : K0 Ob Cone) =
      Quot.mk _ (prodList ap a (prodList ap b lx))
    apply k0_sound
    intro G _ φ _
    simp only [evalFree_prodList, e4]
  · intro shiftFun Z hZ hX x
    obtain ⟨lx⟩ := x
    show (Quot.mk _ (prodList ap [(1, shiftFun)] lx) : K0 Ob Cone) = Quot.mk _ (negFree lx)
    apply k0_sound
    intro G _ φ hφ
    rw [evalFree_prodList, evalFree_cons, evalFree_nil, add_zero, one_smul, evalFree_negFree,
      ← evalFree_fun_neg]
    exact congrArg (fun ψ => evalFree ψ lx)
      (funext fun X => shift_val φ hφ Z X (ap shiftFun X) hZ (hX X))
  · intro x hx n hn hzero
    have h := bilin_nsmul_left ap e1 e2 n (k0Class idFun) x
    rw [hzero, bilin_zero_left, hid] at h
    exact hx n hn h.symm

theorem part4 : ∀ r : Nat,
      IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) ∧
      ∃ (toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int))
        (fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r))
        (toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int))
        (fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r)),
        (∀ x, fromVec (toVec x) = x) ∧
        (∀ v, toVec (fromVec v) = v) ∧
        (∀ α, fromMat (toMat α) = α) ∧
        (∀ M, toMat (fromMat M) = M) ∧
        (∀ (M : Fin r → Fin r → Nat) (v : Fin r → Nat),
          toVec (k0Class (Cone := VecCone r) (matApply r M v)) =
            matVecInt r (toMat (k0Class (Cone := MatCone r) M))
              (toVec (k0Class (Cone := VecCone r) v))) ∧
        (∀ (M N : Fin r → Fin r → Nat),
          toMat (k0Class (Cone := MatCone r) (matComp r M N)) =
            matMulInt r (toMat (k0Class (Cone := MatCone r) M))
              (toMat (k0Class (Cone := MatCone r) N))) := by
  intro r
  refine ⟨exact_mat r, toVecD r, fromVecD r, toMatD r, fromMatD r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact basis_left (bV r) (cV r) (hcV r) (hexpV r) x
  · intro v
    exact basis_right (bV r) (cV r) (hcV r) (hcbV r) v
  · intro α
    show basisSum (bM r) (fun p : Fin r × Fin r => toMatD r α p.1 p.2) = α
    have e : (fun p : Fin r × Fin r => toMatD r α p.1 p.2) = crdLift (cM r) (hcM r) α :=
      funext fun p => rfl
    rw [e]
    exact basis_left (bM r) (cM r) (hcM r) (hexpM r) α
  · intro M
    funext i j
    exact congrFun (basis_right (bM r) (cM r) (hcM r) (hcbM r) (fun p => M p.1 p.2)) (i, j)
  · intro M v
    rw [toVecD_class, toVecD_class, toMatD_class]
    funext i
    simp only [matApply, matVecInt, sumFinNat_eq, sumFinInt_eq, Nat.cast_sum, Nat.cast_mul]
  · intro M N
    rw [toMatD_class, toMatD_class, toMatD_class]
    funext i j
    simp only [matComp, matMulInt, sumFinNat_eq, sumFinInt_eq, Nat.cast_sum, Nat.cast_mul]

theorem part5 : ∃ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop)
      (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp ∧
      (∀ x : K0 Ob Cone, x = k0Zero) ∧
      (k0Class (Cone := FunCone) idFun ≠ k0Zero) := by
  refine ⟨Unit, Unit, fun _ _ _ => True, fun _ _ _ => False, fun _ _ => (), (),
    fun _ _ => (), ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ _ _ => trivial, fun _ _ _ h => False.elim h, fun _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
  · intro x
    obtain ⟨l⟩ := x
    apply k0_sound
    intro G _ φ hφ
    have h0 : φ () = 0 := selfAdd_eq_zero _ (hφ () () () trivial)
    have hφ0 : φ = fun _ => 0 := funext fun _ => h0
    rw [hφ0]
    exact evalFree_fun_zero l
  · intro h
    have h1 := congrArg (k0Lift (Cone := fun (_ _ _ : Unit) => False)
      (fun _ : Unit => (1 : ℤ)) (fun _ _ _ h => False.elim h)) h
    rw [k0Lift_class, k0Lift_zero] at h1
    exact one_ne_zero h1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_275245.main :=
  ⟨⟨Sol.part1a, Sol.part1b⟩, Sol.part2, Sol.part3, Sol.part4, Sol.part5⟩
