import OMAStatements.S_mo_297983
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace Sol

open OMA.S_mo_297983

/-! The abelian group behind `AbGroupData` -/

/-- The Mathlib abelian group structure of an `AbGroupData`, whose integer scalar
multiplication is `intSmul` itself. -/
abbrev acg (A : AbGroupData) : AddCommGroup A.carrier where
  add := A.add
  add_assoc := A.add_assoc
  zero := A.zero
  zero_add := A.zero_add
  add_zero := A.add_zero
  nsmul := natSmul A
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun n x => A.add_comm x (natSmul A n x)
  neg := A.neg
  zsmul := intSmul A
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun n x => A.add_comm x (natSmul A n x)
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm

theorem intSmul_add (A : AbGroupData) (m : Int) (a b : A.carrier) :
    intSmul A m (A.add a b) = A.add (intSmul A m a) (intSmul A m b) := by
  letI := acg A
  show m • (a + b) = m • a + m • b
  rw [zsmul_add]

theorem intSmul_zero (A : AbGroupData) (m : Int) : intSmul A m A.zero = A.zero := by
  letI := acg A
  show m • (0 : A.carrier) = 0
  rw [zsmul_zero]

theorem intSmul_mul (A : AbGroupData) (m n : Int) (a : A.carrier) :
    intSmul A (m * n) a = intSmul A m (intSmul A n a) := by
  letI := acg A
  show (m * n) • a = m • (n • a)
  rw [mul_zsmul]

theorem intSmul_neg (A : AbGroupData) (m : Int) (a : A.carrier) :
    intSmul A (-m) a = A.neg (intSmul A m a) := by
  letI := acg A
  show (-m) • a = -(m • a)
  rw [neg_zsmul]

theorem intSmul_one (A : AbGroupData) (a : A.carrier) : intSmul A 1 a = a :=
  A.add_zero a

theorem intSmul_neg_one (A : AbGroupData) (a : A.carrier) : intSmul A (-1) a = A.neg a := by
  show A.neg (A.add a A.zero) = A.neg a
  rw [A.add_zero]

theorem add_neg' (A : AbGroupData) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]
  exact A.add_left_neg a

theorem neg_add' (A : AbGroupData) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  letI := acg A
  show -(a + b) = -a + -b
  abel

theorem neg_zero' (A : AbGroupData) : A.neg A.zero = A.zero := by
  letI := acg A
  show -(0 : A.carrier) = 0
  exact neg_zero

theorem tel_true (A : AbGroupData) (X Y Z W R : A.carrier) :
    A.add (A.add X (A.add (A.neg Y) Z)) (A.add (A.add Y (A.neg W)) R) =
      A.add (A.add X (A.neg W)) (A.add Z R) := by
  letI := acg A
  show X + (-Y + Z) + (Y + -W + R) = X + -W + (Z + R)
  abel

theorem tel_false (A : AbGroupData) (P X Z W R : A.carrier) :
    A.add (A.neg (A.add P (A.add (A.neg X) Z))) (A.add (A.add P (A.neg W)) R) =
      A.add (A.add X (A.neg W)) (A.add (A.neg Z) R) := by
  letI := acg A
  show -(P + (-X + Z)) + (P + -W + R) = X + -W + (-Z + R)
  abel

/-! Linearity of `evalChain` -/

theorem evalChain_append (A : AbGroupData) {X : Type} (α : X → A.carrier) (c₁ c₂ : Chain X) :
    evalChain A α (c₁ ++ c₂) = A.add (evalChain A α c₁) (evalChain A α c₂) := by
  induction c₁ with
  | nil => exact (A.zero_add _).symm
  | cons p c ih =>
    obtain ⟨m, x⟩ := p
    show A.add (intSmul A m (α x)) (evalChain A α (c ++ c₂)) =
      A.add (A.add (intSmul A m (α x)) (evalChain A α c)) (evalChain A α c₂)
    rw [ih, A.add_assoc]

theorem evalChain_chainAdd (A : AbGroupData) {X : Type} (α : X → A.carrier) (c₁ c₂ : Chain X) :
    evalChain A α (chainAdd c₁ c₂) = A.add (evalChain A α c₁) (evalChain A α c₂) :=
  evalChain_append A α c₁ c₂

theorem evalChain_scale (A : AbGroupData) {X : Type} (α : X → A.carrier) (m : Int)
    (c : Chain X) :
    evalChain A α (c.map (fun p => (m * p.1, p.2))) = intSmul A m (evalChain A α c) := by
  induction c with
  | nil => exact (intSmul_zero A m).symm
  | cons p c ih =>
    obtain ⟨n, x⟩ := p
    show A.add (intSmul A (m * n) (α x)) (evalChain A α (c.map (fun p => (m * p.1, p.2)))) =
      intSmul A m (A.add (intSmul A n (α x)) (evalChain A α c))
    rw [ih, intSmul_mul, intSmul_add]

theorem evalChain_bind (A : AbGroupData) {X Y : Type} (α : Y → A.carrier) (F : X → Chain Y)
    (c : Chain X) :
    evalChain A α (chainBind F c) = evalChain A (fun x => evalChain A α (F x)) c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨m, x⟩ := p
    show evalChain A α (chainAdd ((F x).map (fun p => (m * p.1, p.2))) (chainBind F c)) =
      A.add (intSmul A m (evalChain A α (F x))) (evalChain A (fun x => evalChain A α (F x)) c)
    rw [evalChain_chainAdd, evalChain_scale, ih]

theorem evalChain_chainNeg (A : AbGroupData) {X : Type} (α : X → A.carrier) (c : Chain X) :
    evalChain A α (chainNeg c) = A.neg (evalChain A α c) := by
  induction c with
  | nil => exact (neg_zero' A).symm
  | cons p c ih =>
    obtain ⟨m, x⟩ := p
    show A.add (intSmul A (-m) (α x)) (evalChain A α (chainNeg c)) =
      A.neg (A.add (intSmul A m (α x)) (evalChain A α c))
    rw [ih, intSmul_neg, neg_add']

theorem evalChain_chainSub (A : AbGroupData) {X : Type} (α : X → A.carrier) (c₁ c₂ : Chain X) :
    evalChain A α (chainSub c₁ c₂) = A.add (evalChain A α c₁) (A.neg (evalChain A α c₂)) := by
  show evalChain A α (chainAdd c₁ (chainNeg c₂)) = _
  rw [evalChain_chainAdd, evalChain_chainNeg]

theorem evalChain_eq_zero (A : AbGroupData) {X : Type} (α : X → A.carrier)
    (h : ∀ x, α x = A.zero) (c : Chain X) : evalChain A α c = A.zero := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨m, x⟩ := p
    show A.add (intSmul A m (α x)) (evalChain A α c) = A.zero
    rw [ih, h x, intSmul_zero, A.zero_add]

theorem evalChain_congr (A : AbGroupData) {X : Type} (α β : X → A.carrier)
    (h : ∀ x, α x = β x) (c : Chain X) : evalChain A α c = evalChain A β c := by
  rw [funext h]

theorem evalChain_single (A : AbGroupData) {X : Type} (α : X → A.carrier) (x : X) :
    evalChain A α [(1, x)] = α x := by
  show A.add (intSmul A 1 (α x)) A.zero = α x
  rw [intSmul_one, A.add_zero]

/-! Low-degree bar boundaries -/

theorem bd0_eval (G : GroupData) (A : AbGroupData) (α : BarTuple G 0 → A.carrier)
    (t : BarTuple G 1) : evalChain A α (barBoundary G 0 t) = A.zero := by
  have hα : ∀ u : BarTuple G 0, α u = α (fun j => Fin.elim0 j) := by
    intro u
    exact congrArg α (funext fun j => Fin.elim0 j)
  rw [evalChain_congr A α (fun _ => α (fun j => Fin.elim0 j)) hα]
  show A.add (intSmul A (-1) (α (fun j => Fin.elim0 j)))
      (A.add (intSmul A 1 (α (fun j => Fin.elim0 j))) A.zero) = A.zero
  rw [intSmul_neg_one, intSmul_one, A.add_zero, A.add_left_neg]

theorem bd1_eval (G : GroupData) (A : AbGroupData) (α : BarTuple G 1 → A.carrier)
    (a b : G.carrier) :
    evalChain A α (barBoundary G 1 (pair2 a b)) =
      A.add (α (single1 a)) (A.add (A.neg (α (single1 (G.mul a b)))) (α (single1 b))) := by
  have h2 : ∀ h, barFace G ⟨2, h⟩ (pair2 a b) = single1 a := by
    intro h
    funext j
    obtain ⟨v, hv⟩ := j
    obtain rfl : v = 0 := by omega
    rfl
  have h1 : ∀ h, barFace G ⟨1, h⟩ (pair2 a b) = single1 (G.mul a b) := by
    intro h
    funext j
    obtain ⟨v, hv⟩ := j
    obtain rfl : v = 0 := by omega
    rfl
  have h0 : ∀ h, barFace G ⟨0, h⟩ (pair2 a b) = single1 b := by
    intro h
    funext j
    obtain ⟨v, hv⟩ := j
    obtain rfl : v = 0 := by omega
    rfl
  show A.add (intSmul A 1 (α (barFace G ⟨2, by omega⟩ (pair2 a b))))
      (A.add (intSmul A (-1) (α (barFace G ⟨1, by omega⟩ (pair2 a b))))
        (A.add (intSmul A 1 (α (barFace G ⟨0, by omega⟩ (pair2 a b)))) A.zero)) = _
  rw [h2, h1, h0, intSmul_one, intSmul_neg_one, intSmul_one, A.add_zero]

/-! Telescoping of `fill2Aux` -/

theorem fill2Aux_tel (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier) (A : AbGroupData)
    (β : BarTuple G 2 → A.carrier) (a : G.carrier → A.carrier)
    (hβ : ∀ x y, β (pair2 x y) = A.add (a x) (A.add (A.neg (a (G.mul x y))) (a y)))
    (w : List (Bool × H₁)) : ∀ acc : G.carrier,
    evalChain A β (fill2Aux G φ acc w) =
      A.add (A.add (a acc) (A.neg (a (G.mul acc (wordHolonomy G φ w)))))
        (evalChain A (fun u => a (φ u)) (wordToChain w)) := by
  induction w with
  | nil =>
    intro acc
    show A.zero = A.add (A.add (a acc) (A.neg (a (G.mul acc G.one)))) A.zero
    rw [G.mul_one, add_neg' A, A.add_zero]
  | cons p rest ih =>
    intro acc
    obtain ⟨b, e⟩ := p
    cases b with
    | true =>
      show A.add (intSmul A 1 (β (pair2 acc (φ e))))
          (evalChain A β (fill2Aux G φ (G.mul acc (φ e)) rest)) =
        A.add (A.add (a acc) (A.neg (a (G.mul acc (G.mul (φ e) (wordHolonomy G φ rest))))))
          (A.add (intSmul A 1 (a (φ e))) (evalChain A (fun u => a (φ u)) (wordToChain rest)))
      rw [ih, hβ, intSmul_one, intSmul_one, G.mul_assoc acc (φ e) (wordHolonomy G φ rest)]
      exact tel_true A _ _ _ _ _
    | false =>
      show A.add (intSmul A (-1) (β (pair2 (G.mul acc (G.inv (φ e))) (φ e))))
          (evalChain A β (fill2Aux G φ (G.mul acc (G.inv (φ e))) rest)) =
        A.add (A.add (a acc)
            (A.neg (a (G.mul acc (G.mul (G.inv (φ e)) (wordHolonomy G φ rest))))))
          (A.add (intSmul A (-1) (a (φ e))) (evalChain A (fun u => a (φ u)) (wordToChain rest)))
      rw [ih, hβ, intSmul_neg_one, intSmul_neg_one, G.mul_assoc acc (G.inv (φ e)) (φ e),
        G.mul_left_inv (φ e), G.mul_one acc,
        G.mul_assoc acc (G.inv (φ e)) (wordHolonomy G φ rest)]
      exact tel_false A _ _ _ _ _

/-! The four parts -/

theorem part3_chain (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁))
    (hw : wordHolonomy G φ w = G.one) :
    ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
      (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) := by
  intro A α
  have key : evalChain A (fun t => evalChain A α (barBoundary G 1 t)) (fill2 G φ w) =
      A.add (A.add (α (single1 G.one)) (A.neg (α (single1 (G.mul G.one (wordHolonomy G φ w))))))
        (evalChain A (fun u => α (single1 (φ u))) (wordToChain w)) :=
    fill2Aux_tel G φ A (fun t => evalChain A α (barBoundary G 1 t)) (fun g => α (single1 g))
      (fun x y => bd1_eval G A α x y) w G.one
  rw [evalChain_bind, evalChain_bind, key, hw, G.mul_one, add_neg' A, A.zero_add]
  exact evalChain_congr A (fun u => α (single1 (φ u)))
    (fun x => evalChain A α [(1, single1 (φ x))])
    (fun u => (evalChain_single A α (single1 (φ u))).symm) (wordToChain w)

theorem part3_eval (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁))
    (hw : wordHolonomy G φ w = G.one) (A : AbGroupData) (η : BarTuple G 1 → A.carrier) :
    pullback2Handle G A φ (barCoboundary G A 1 η) w =
      evalChain A (fun e => η (single1 (φ e))) (wordToChain w) := by
  have h := part3_chain G H₁ φ w hw A η
  rw [evalChain_bind, evalChain_bind] at h
  exact h.trans (evalChain_congr A (fun x => evalChain A η [(1, single1 (φ x))])
    (fun e => η (single1 (φ e))) (fun e => evalChain_single A η (single1 (φ e))) (wordToChain w))

theorem part1 : ∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f : BarChainMap M G) (k : Nat),
      (∀ ω : BarTuple G k → A.carrier,
        IsGroupCocycle G A k ω →
        IsMorseCocycle M A k (pullbackCochain A f k ω)) ∧
      (∀ ω : BarTuple G (k + 1) → A.carrier,
        IsGroupCoboundary G A k ω →
        IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω)) := by
  intro M G A f k
  refine ⟨?_, ?_⟩
  · intro ω hω c
    have e1 := evalChain_bind A ω (f.map k) (M.bdry k c)
    have e2 := f.comm k c A ω
    have e3 := evalChain_bind A ω (barBoundary G k) (f.map (k + 1) c)
    have e4 := evalChain_eq_zero A (fun t => evalChain A ω (barBoundary G k t)) hω (f.map (k + 1) c)
    exact e1.symm.trans (e2.symm.trans (e3.trans e4))
  · intro ω hω
    obtain ⟨η, hη⟩ := hω
    refine ⟨pullbackCochain A f k η, fun c => ?_⟩
    have e0 := evalChain_congr A ω (fun t => evalChain A η (barBoundary G k t)) hη (f.map (k + 1) c)
    have e1 := evalChain_bind A η (barBoundary G k) (f.map (k + 1) c)
    have e2 := f.comm k c A η
    have e3 := evalChain_bind A η (f.map k) (M.bdry k c)
    exact e0.trans (e1.symm.trans (e2.trans e3))

theorem part2 : ∀ (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f f' : BarChainMap M G) (_s : BarChainHomotopy f f')
        (k : Nat) (ω : BarTuple G (k + 1) → A.carrier),
      IsGroupCocycle G A (k + 1) ω →
      IsMorseCoboundary M A k
        (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
                        (A.neg (pullbackCochain A f (k + 1) ω c))) := by
  intro M G A f f' s k ω hω
  refine ⟨fun x => evalChain A ω (s.hom k x), fun c => ?_⟩
  have e1 := evalChain_chainSub A ω (f'.map (k + 1) c) (f.map (k + 1) c)
  have e2 := s.cond_succ k c A ω
  have e3 := evalChain_chainAdd A ω (chainBind (barBoundary G (k + 1)) (s.hom (k + 1) c))
    (chainBind (s.hom k) (M.bdry k c))
  have e4 := evalChain_bind A ω (barBoundary G (k + 1)) (s.hom (k + 1) c)
  have e5 := evalChain_eq_zero A (fun t => evalChain A ω (barBoundary G (k + 1) t)) hω
    (s.hom (k + 1) c)
  have e6 := evalChain_bind A ω (s.hom k) (M.bdry k c)
  rw [e4, e5, e6, A.zero_add] at e3
  exact e1.symm.trans (e2.trans e3)

theorem part3 : ∀ (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁)),
      wordHolonomy G φ w = G.one →
      ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
              (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) ∧
      (∀ (A : AbGroupData) (η : BarTuple G 1 → A.carrier),
        pullback2Handle G A φ (barCoboundary G A 1 η) w =
          evalChain A (fun e => η (single1 (φ e))) (wordToChain w)) :=
  fun G H₁ φ w hw => ⟨part3_chain G H₁ φ w hw, fun A η => part3_eval G H₁ φ w hw A η⟩

/-! The torus witness -/

theorem torus_hol : wordHolonomy v4Group torusPhi torusWord = v4Group.one := rfl

theorem v4_cocycle : IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle := by
  have key : ∀ a b c : Bool × Bool,
      barCoboundary v4Group z2AbGroup 2 v4CupCocycle
        (fun i => if i.val = 0 then a else if i.val = 1 then b else c) = false := by
    intro a b c
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  intro t
  have ht : t = fun i => if i.val = 0 then t 0 else if i.val = 1 then t 1 else t 2 := by
    funext i
    obtain ⟨v, hv⟩ := i
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, h => exact absurd h (by omega)
  rw [ht]
  exact key (t 0) (t 1) (t 2)

/-- The cellular lift on the torus: the 1-handles go to their labels, the 2-handle
to the filling chain of the attaching word. -/
def torusMap : (k : Nat) → torusHandleComplex.cell k → Chain (BarTuple v4Group k)
  | 0, _ => []
  | 1, e => [(1, single1 (torusPhi e))]
  | 2, _ => fill2 v4Group torusPhi torusWord
  | _ + 3, _ => []

theorem torusMap_comm : ∀ (k : Nat) (c : torusHandleComplex.cell (k + 1)),
    ChainEq (chainBind (barBoundary v4Group k) (torusMap (k + 1) c))
      (chainBind (torusMap k) (torusHandleComplex.bdry k c)) := by
  intro k c
  cases k with
  | zero =>
    intro A α
    exact (evalChain_bind A α (barBoundary v4Group 0) (torusMap 1 c)).trans
      (evalChain_eq_zero A _ (fun t => bd0_eval v4Group A α t) _)
  | succ k =>
    cases k with
    | zero => exact part3_chain v4Group Bool torusPhi torusWord torus_hol
    | succ k => exact Empty.elim c

/-- The torus lift as a cellular chain map. -/
def torusF : BarChainMap torusHandleComplex v4Group where
  map := torusMap
  comm := torusMap_comm

theorem torus_val : pullbackCochain z2AbGroup torusF 2 v4CupCocycle () = true := rfl

theorem torus_bdry (β : Bool → Bool) :
    evalChain z2AbGroup β (wordToChain torusWord) = false := by
  have hβ : β = fun b => cond b (β true) (β false) := by
    funext b
    cases b <;> rfl
  rw [hβ]
  generalize β true = y
  generalize β false = x
  cases x <;> cases y <;> rfl

theorem part4 : wordHolonomy v4Group torusPhi torusWord = v4Group.one ∧
      IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle ∧
      ∃ f : BarChainMap torusHandleComplex v4Group,
        (∀ e : Bool, f.map 1 e = [(1, single1 (torusPhi e))]) ∧
        pullbackCochain z2AbGroup f 2 v4CupCocycle () = true ∧
        ¬ IsMorseCoboundary torusHandleComplex z2AbGroup 1
            (pullbackCochain z2AbGroup f 2 v4CupCocycle) := by
  refine ⟨torus_hol, v4_cocycle, torusF, fun e => rfl, torus_val, ?_⟩
  rintro ⟨β, hβ⟩
  have h := torus_val.symm.trans ((hβ ()).trans (torus_bdry β))
  exact Bool.noConfusion h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_297983.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
