import OMAStatements.S_mo_282027
import Mathlib

namespace Sol

open OMA.S_mo_282027

-- The commutative ring structure on `K.carrier`.

theorem K_zero_mul (K : CharZeroDomain) (a : K.carrier) : K.mul K.zero a = K.zero := by
  have h1 := K.right_distrib K.zero K.zero a
  rw [K.zero_add] at h1
  have h2 := congrArg (K.add (K.neg (K.mul K.zero a))) h1
  rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2.symm

theorem K_mul_zero (K : CharZeroDomain) (a : K.carrier) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm]
  exact K_zero_mul K a

instance instCR (K : CharZeroDomain) : CommRing K.carrier where
  add := K.add
  add_assoc := K.add_assoc
  zero := K.zero
  zero_add := K.zero_add
  add_zero := K.add_zero
  nsmul := @nsmulRec K.carrier ⟨K.zero⟩ ⟨K.add⟩
  neg := K.neg
  zsmul := @zsmulRec K.carrier ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec K.carrier ⟨K.zero⟩ ⟨K.add⟩)
  neg_add_cancel := K.add_left_neg
  add_comm := K.add_comm
  mul := K.mul
  left_distrib := K.left_distrib
  right_distrib := K.right_distrib
  zero_mul := K_zero_mul K
  mul_zero := K_mul_zero K
  mul_assoc := K.mul_assoc
  one := K.one
  one_mul := K.one_mul
  mul_one := K.mul_one
  natCast := ringNatCast K.zero K.one K.add
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  mul_comm := K.mul_comm

instance instNontrivial (K : CharZeroDomain) : Nontrivial K.carrier :=
  ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩

instance instNZD (K : CharZeroDomain) : NoZeroDivisors K.carrier :=
  ⟨fun {a b} h => K.mul_eq_zero a b h⟩

instance instDomain (K : CharZeroDomain) : IsDomain K.carrier :=
  NoZeroDivisors.to_isDomain _

instance instCharZero (K : CharZeroDomain) : CharZero K.carrier :=
  charZero_of_inj_zero fun n h => by
    by_contra hn
    exact K.natCast_ne_zero n (Nat.pos_of_ne_zero hn) h

instance instInfinite (K : CharZeroDomain) : Infinite K.carrier :=
  Infinite.of_injective Nat.cast Nat.cast_injective

-- Translating the first-principles sums and evaluations.

theorem finSum_eq (K : CharZeroDomain) :
    ∀ {n : ℕ} (f : Fin n → K.carrier), finSum K f = ∑ i, f i
  | 0, f => by
      rw [Fin.sum_univ_zero]
      rfl
  | n + 1, f => by
      show K.add (finSum K (fun i => f i.castSucc)) (f (Fin.last n)) = _
      rw [finSum_eq K (fun i => f i.castSucc), Fin.sum_univ_castSucc]
      rfl

theorem eval_finPolySum (K : CharZeroDomain) {d : ℕ} (x : Fin d → K.carrier) :
    ∀ {n : ℕ} (f : Fin n → PolyExpr K d),
      evalPoly K (finPolySum K f) x = ∑ i, evalPoly K (f i) x
  | 0, f => by
      rw [Fin.sum_univ_zero]
      rfl
  | n + 1, f => by
      show K.add (evalPoly K (finPolySum K (fun i => f i.castSucc)) x)
        (evalPoly K (f (Fin.last n)) x) = _
      rw [eval_finPolySum K x (fun i => f i.castSucc), Fin.sum_univ_castSucc]
      rfl

/-- Finite product of polynomial expressions over `Fin n`. -/
def finPolyProd (K : CharZeroDomain) {d : ℕ} :
    {n : ℕ} → (Fin n → PolyExpr K d) → PolyExpr K d
  | 0, _ => PolyExpr.const K.one
  | _ + 1, f => PolyExpr.mul (finPolyProd K (fun i => f i.castSucc)) (f (Fin.last _))

theorem eval_finPolyProd (K : CharZeroDomain) {d : ℕ} (x : Fin d → K.carrier) :
    ∀ {n : ℕ} (f : Fin n → PolyExpr K d),
      evalPoly K (finPolyProd K f) x = ∏ i, evalPoly K (f i) x
  | 0, f => by
      rw [Fin.prod_univ_zero]
      rfl
  | n + 1, f => by
      show K.mul (evalPoly K (finPolyProd K (fun i => f i.castSucc)) x)
        (evalPoly K (f (Fin.last n)) x) = _
      rw [eval_finPolyProd K x (fun i => f i.castSucc), Fin.prod_univ_castSucc]
      rfl

theorem eval_pullback (K : CharZeroDomain) {d : ℕ} (M : Fin d → Fin d → K.carrier) :
    ∀ (p : PolyExpr K d) (x : Fin d → K.carrier),
      evalPoly K (polyPullback K M p) x = evalPoly K p (linAct K M x)
  | PolyExpr.const c, x => rfl
  | PolyExpr.coord i, x => by
      show evalPoly K (finPolySum K
          (fun j => PolyExpr.mul (PolyExpr.const (M i j)) (PolyExpr.coord j))) x =
        finSum K (fun j => K.mul (M i j) (x j))
      rw [eval_finPolySum, finSum_eq]
      rfl
  | PolyExpr.add p q, x => by
      show K.add (evalPoly K (polyPullback K M p) x) (evalPoly K (polyPullback K M q) x) =
        K.add (evalPoly K p (linAct K M x)) (evalPoly K q (linAct K M x))
      rw [eval_pullback K M p x, eval_pullback K M q x]
  | PolyExpr.neg p, x => by
      show K.neg (evalPoly K (polyPullback K M p) x) = K.neg (evalPoly K p (linAct K M x))
      rw [eval_pullback K M p x]
  | PolyExpr.mul p q, x => by
      show K.mul (evalPoly K (polyPullback K M p) x) (evalPoly K (polyPullback K M q) x) =
        K.mul (evalPoly K p (linAct K M x)) (evalPoly K q (linAct K M x))
      rw [eval_pullback K M p x, eval_pullback K M q x]

/-- Right multiplication by `w` as a permutation of the group. -/
def rightMulEquiv {K : CharZeroDomain} {d : ℕ} (A : FinWeylAction K d) (w : Fin A.order) :
    Fin A.order ≃ Fin A.order where
  toFun u := A.mul u w
  invFun u := A.mul u (A.inv w)
  left_inv u := by
    show A.mul (A.mul u w) (A.inv w) = u
    rw [A.mul_assoc, A.mul_inv, A.mul_one]
  right_inv u := by
    show A.mul (A.mul u (A.inv w)) w = u
    rw [A.mul_assoc, A.inv_mul, A.mul_one]

-- Part 1: Reynolds averaging.

theorem part1 (K : CharZeroDomain) (d : ℕ) (A : FinWeylAction K d) (p : PolyExpr K d) :
    IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  unfold reynoldsPoly weylAct
  rw [eval_finPolySum, eval_finPolySum]
  simp only [eval_pullback, ← A.act_mul]
  exact (rightMulEquiv A w).sum_comp (fun v => evalPoly K p (linAct K (A.mat v) x))

-- Part 2: separation of orbits.

theorem exists_sep (K : CharZeroDomain) {d m : ℕ} (a : Fin m → Fin d → K.carrier)
    (ha : ∀ u, a u ≠ 0) : ∃ t : K.carrier, ∀ u, ∑ i, a u i * t ^ (i : ℕ) ≠ 0 := by
  classical
  let P : Fin m → Polynomial K.carrier := fun u =>
    ∑ i : Fin d, Polynomial.C (a u i) * Polynomial.X ^ (i : ℕ)
  have hP : ∀ u, P u ≠ 0 := by
    intro u hu
    apply ha u
    funext i
    have h := congrArg (fun q => Polynomial.coeff q (i : ℕ)) hu
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      rw [if_neg]
      intro hij
      exact hj (Fin.ext hij).symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hQ : (∏ u, P u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => hP u
  have hex : ∃ t, Polynomial.eval t (∏ u, P u) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hQ (Polynomial.zero_of_eval_zero _ hcon)
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, fun u => ?_⟩
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at ht
  have h := ht u (Finset.mem_univ u)
  simpa [P, Polynomial.eval_finsetSum] using h

/-- The linear form `z ↦ ∑ i, z i * t ^ i`. -/
def ell (K : CharZeroDomain) {d : ℕ} (t : K.carrier) (z : Fin d → K.carrier) : K.carrier :=
  ∑ i, z i * t ^ (i : ℕ)

def linExpr (K : CharZeroDomain) {d : ℕ} (t : K.carrier) : PolyExpr K d :=
  finPolySum K (fun i : Fin d => PolyExpr.mul (PolyExpr.coord i) (PolyExpr.const (t ^ (i : ℕ))))

theorem eval_linExpr (K : CharZeroDomain) {d : ℕ} (t : K.carrier) (z : Fin d → K.carrier) :
    evalPoly K (linExpr K t) z = ell K t z := by
  unfold linExpr ell
  rw [eval_finPolySum]
  rfl

theorem ell_sub (K : CharZeroDomain) {d : ℕ} (t : K.carrier) (a b : Fin d → K.carrier) :
    ell K t a - ell K t b = ∑ i, (a i - b i) * t ^ (i : ℕ) := by
  unfold ell
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The invariant `z ↦ ∏_u (ℓ(u z) - ℓ(y))`. -/
def sepPoly {K : CharZeroDomain} {d : ℕ} (A : FinWeylAction K d) (t : K.carrier)
    (y : Fin d → K.carrier) : PolyExpr K d :=
  finPolyProd K (fun u : Fin A.order =>
    PolyExpr.add (polyPullback K (A.mat u) (linExpr K t))
      (PolyExpr.neg (PolyExpr.const (ell K t y))))

theorem eval_sepPoly {K : CharZeroDomain} {d : ℕ} (A : FinWeylAction K d) (t : K.carrier)
    (y z : Fin d → K.carrier) :
    evalPoly K (sepPoly A t y) z = ∏ u, (ell K t (linAct K (A.mat u) z) - ell K t y) := by
  unfold sepPoly
  rw [eval_finPolyProd]
  refine Finset.prod_congr rfl fun u _ => ?_
  show K.add (evalPoly K (polyPullback K (A.mat u) (linExpr K t)) z) (K.neg (ell K t y)) = _
  rw [eval_pullback, eval_linExpr, sub_eq_add_neg]
  rfl

theorem sepPoly_inv {K : CharZeroDomain} {d : ℕ} (A : FinWeylAction K d) (t : K.carrier)
    (y : Fin d → K.carrier) : IsWeylInvariant A (sepPoly A t y) := by
  intro w z
  rw [eval_sepPoly, eval_sepPoly]
  unfold weylAct
  simp only [← A.act_mul]
  exact (rightMulEquiv A w).prod_comp (fun u => ell K t (linAct K (A.mat u) z) - ell K t y)

theorem part2 (K : CharZeroDomain) (d : ℕ) (A : FinWeylAction K d) (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
      WeylOrbitRel A x y := by
  constructor
  · intro h
    by_contra hne
    have hne' : ∀ u : Fin A.order, (fun i => linAct K (A.mat u) x i - y i) ≠ 0 := by
      intro u hu
      apply hne
      refine ⟨u, funext fun i => ?_⟩
      have h1 : linAct K (A.mat u) x i - y i = 0 := congr_fun hu i
      exact sub_eq_zero.1 h1
    obtain ⟨t, ht⟩ := exists_sep K (fun u i => linAct K (A.mat u) x i - y i) hne'
    have h1 := h (sepPoly A t y) (sepPoly_inv A t y)
    rw [eval_sepPoly, eval_sepPoly] at h1
    have hy0 : ∏ u, (ell K t (linAct K (A.mat u) y) - ell K t y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ A.one) (by rw [A.act_one, sub_self])
    have hx0 : ∏ u, (ell K t (linAct K (A.mat u) x) - ell K t y) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun u _ => ?_
      rw [ell_sub]
      exact ht u
    exact hx0 (h1.trans hy0)
  · rintro ⟨w, rfl⟩ p hp
    exact (hp w x).symm

-- Part 3: the spherical dual.

theorem part3 (K : CharZeroDomain) (d : ℕ) (A : FinWeylAction K d) (S : SphericalSystem K d A) :
    (∃ e : WeylQuot A → S.SphDual,
      IsBijective e ∧ ∀ x : Fin d → K.carrier, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x) ∧
    (∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y) := by
  have key : ∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
    intro x y
    constructor
    · intro hxy
      apply (part2 K d A x y).1
      intro p hp
      obtain ⟨δ, hδ⟩ := S.hcImg_surj p hp
      have h1 : S.hcChar (S.sphRep x) δ = S.hcChar (S.sphRep y) δ := by rw [hxy]
      rw [S.hcChar_sphRep, S.hcChar_sphRep, hδ, hδ] at h1
      exact h1
    · rintro ⟨w, rfl⟩
      apply S.hcChar_inj
      funext δ
      rw [S.hcChar_sphRep, S.hcChar_sphRep, S.hcImg_inv δ w x]
  let e : Quot (WeylOrbitRel A) → S.SphDual :=
    Quot.lift S.sphRep (fun x y h => (key x y).2 h)
  refine ⟨⟨e, ⟨?_, ?_⟩, fun x => rfl⟩, key⟩
  · intro a b
    refine Quot.inductionOn a (fun x => ?_)
    refine Quot.inductionOn b (fun y => ?_)
    intro hab
    exact Quot.sound ((key x y).1 hab)
  · intro π
    obtain ⟨x, hx⟩ := S.subrep_surj π
    refine ⟨Quot.mk _ x, ?_⟩
    show S.sphRep x = π
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep, hx δ]

-- Part 4: rank one.

theorem sl2_eval (K : CharZeroDomain) (ρ : K.carrier) (z : Fin 1 → K.carrier) :
    evalPoly K (sl2CasimirPoly K ρ) z = z 0 * z 0 - ρ * ρ := by
  rw [sub_eq_add_neg]
  rfl

theorem sl2_act0 (K : CharZeroDomain) (w : Fin (sl2WeylAction K).order)
    (x : Fin 1 → K.carrier) (hw : w.val = 0) : weylAct (sl2WeylAction K) w x = x := by
  have h : w = (sl2WeylAction K).one := Fin.ext hw
  rw [h]
  exact (sl2WeylAction K).act_one x

theorem sl2_act1 (K : CharZeroDomain) (w : Fin (sl2WeylAction K).order)
    (x : Fin 1 → K.carrier) (hw : w.val = 1) :
    weylAct (sl2WeylAction K) w x = fun _ => -(x 0) := by
  funext i
  show finSum K (fun j => K.mul ((sl2WeylAction K).mat w i j) (x j)) = -(x 0)
  rw [finSum_eq, Fin.sum_univ_one]
  show (if w.val == 0 then K.one else K.neg K.one) * x 0 = -(x 0)
  rw [hw]
  show K.neg K.one * x 0 = -(x 0)
  exact neg_one_mul (x 0)

theorem part4 (K : CharZeroDomain) (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
    (∀ x y : Fin 1 → K.carrier,
      evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
        WeylOrbitRel (sl2WeylAction K) x y) := by
  have hcases : ∀ w : Fin (sl2WeylAction K).order, w.val = 0 ∨ w.val = 1 := by
    intro w
    have h : w.val < 2 := w.isLt
    omega
  have hinv : IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
    intro w x
    rcases hcases w with hw | hw
    · rw [sl2_act0 K w x hw]
    · rw [sl2_act1 K w x hw, sl2_eval, sl2_eval]
      ring
  refine ⟨hinv, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [sl2_eval, sl2_eval, sub_left_inj] at h
    rcases mul_self_eq_mul_self_iff.1 h with h0 | h0
    · refine ⟨⟨0, (sl2WeylAction K).order_pos⟩, ?_⟩
      rw [sl2_act0 K ⟨0, (sl2WeylAction K).order_pos⟩ x rfl]
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, h0]
    · refine ⟨⟨1, Nat.lt_succ_self 1⟩, ?_⟩
      rw [sl2_act1 K ⟨1, Nat.lt_succ_self 1⟩ x rfl]
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, h0, neg_neg]
  · obtain ⟨w, rfl⟩ := h
    exact (hinv w x).symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_282027.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
