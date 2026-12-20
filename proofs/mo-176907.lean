import OMAStatements.S_mo_176907
import Mathlib

namespace Sol

open OMA.S_mo_176907

/-! The hand-rolled abelian group as a Mathlib commutative additive group. -/

instance acg (G : AbGrp) : AddCommGroup G.car where
  add := G.add
  zero := G.zero
  neg := G.neg
  sub := G.sub
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  nsmul := G.nsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := G.zsmul
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl
  neg_add_cancel := fun x => (G.add_comm (G.neg x) x).trans (G.add_neg_cancel x)
  add_comm := G.add_comm

theorem ag_add (G : AbGrp) (x y : G.car) : G.add x y = x + y := rfl

theorem ag_zero (G : AbGrp) : G.zero = (0 : G.car) := rfl

theorem ag_sub (G : AbGrp) (x y : G.car) : G.sub x y = x - y := rfl

theorem ag_zsmul (G : AbGrp) (k : ℤ) (x : G.car) : G.zsmul k x = k • x := rfl

/-! Part 1: the chain complex identities and the trace description of degree zero. -/

theorem b1_b2 (A : AssocAlg) (M : Bimodule A) (d : C2 A M) : b1 (b2 d) = M.ab.zero := by
  induction d with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a, b⟩ := x
    simp only [b2, b1]
    rw [ih, ← M.rsmul_mul m a b, M.bimod_assoc b m a, M.lsmul_mul a b m]
    simp only [ag_add, ag_zsmul, ag_sub, ag_zero, neg_zsmul, zsmul_sub]
    abel

theorem b2_b3 (A : AssocAlg) (M : Bimodule A) (e : C3 A M) (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car) : eval1 N f (b2 (b3 e)) = N.zero := by
  induction e with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a, b, c⟩ := x
    simp only [b3, b2, eval1]
    rw [ih, ← M.rsmul_mul m a b, M.bimod_assoc c m a, A.mul_assoc a b c, M.lsmul_mul b c m]
    simp only [ag_add, ag_zsmul, ag_zero, neg_zsmul, neg_neg]
    abel

theorem hh0_iff (A : AssocAlg) (M : Bimodule A) (N : AbGrp) (phi : M.ab.car → N.car)
    (hphi : IsAddHom M.ab N phi) :
    (∀ c : C1 A M, phi (b1 c) = N.zero) ↔ IsTrace N phi := by
  let F : M.ab.car →+ N.car := AddMonoidHom.mk' phi hphi
  have hF : ∀ x, F x = phi x := fun _ => rfl
  constructor
  · intro h
    refine ⟨hphi, fun m a => ?_⟩
    have h1 := h [(1, m, a)]
    simp only [b1, ag_add, ag_zsmul, ag_sub, ag_zero, one_zsmul, add_zero] at h1
    rw [← hF, map_sub, hF, hF] at h1
    exact sub_eq_zero.mp h1
  · rintro ⟨_, htr⟩ c
    induction c with
    | nil => exact map_zero F
    | cons x rest ih =>
      obtain ⟨k, m, a⟩ := x
      simp only [b1, ag_add, ag_zsmul, ag_sub, ag_zero] at ih ⊢
      rw [← hF, map_add, map_zsmul, map_sub, hF, hF, hF, ih, htr m a, sub_self, zsmul_zero,
        add_zero]

theorem part1 : part1_complex_and_hh0 :=
  ⟨fun A M d => b1_b2 A M d, fun A M e N f => b2_b3 A M e N f,
    fun A M N phi h => hh0_iff A M N phi h⟩

/-! Part 2: commutative algebra with symmetric bimodule. -/

theorem b1_sym (A : AssocAlg) (M : Bimodule A) (hM : M.IsSym) (c : C1 A M) :
    b1 c = M.ab.zero := by
  induction c with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a⟩ := x
    simp only [b1]
    rw [ih, hM a m]
    simp only [ag_add, ag_zsmul, ag_sub, ag_zero, sub_self, zsmul_zero, add_zero]

theorem kahler1_iff (A : AssocAlg) (M : Bimodule A) (hM : M.IsSym) (N : AbGrp)
    (omega : M.ab.car → A.ab.car → N.car) (hb : IsBiAdd N omega) :
    (∀ d : C2 A M, eval1 N omega (b2 d) = N.zero) ↔ IsKahler1Form N omega := by
  constructor
  · intro h
    refine ⟨hb, fun m a b => ?_⟩
    have h1 := h [(1, m, a, b)]
    simp only [b2, eval1] at h1
    rw [hM b m] at h1
    simp only [ag_add, ag_zsmul, ag_zero, one_zsmul, neg_zsmul, add_zero] at h1
    simp only [ag_add]
    rw [eq_comm, ← sub_eq_zero, ← h1]
    abel
  · rintro ⟨_, hL⟩ d
    induction d with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨k, m, a, b⟩ := x
      simp only [b2, eval1]
      rw [ih, hL m a b, hM b m]
      simp only [ag_add, ag_zsmul, ag_zero, neg_zsmul, zsmul_add]
      abel

theorem kahler2_b3 (A : AssocAlg) (M : Bimodule A) (hM : M.IsSym) (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) (he : IsKahler2Form N eta) (e : C3 A M) :
    eval2 N eta (b3 e) = N.zero := by
  obtain ⟨_, _, hL1, hL2⟩ := he
  induction e with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a, b, c⟩ := x
    simp only [b3, eval2]
    rw [ih, hL1 m a b c, hL2 m a b c, hM c m]
    simp only [ag_add, ag_zsmul, ag_zero, neg_zsmul, zsmul_add]
    abel

theorem sh2_z2 (A : AssocAlg) (M : Bimodule A) (hA : A.IsComm) (hM : M.IsSym)
    (m : M.ab.car) (a b : A.ab.car) : InZ2 (sh2 (A := A) (M := M) m a b) := by
  intro N f _
  simp only [sh2, b2, eval1]
  rw [hA b a, hM b m, hM a m]
  simp only [ag_add, ag_zsmul, ag_zero, neg_zsmul, neg_neg, one_zsmul]
  abel

theorem sh2_eval (A : AssocAlg) (M : Bimodule A) (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) (he : IsKahler2Form N eta)
    (m : M.ab.car) (a b : A.ab.car) :
    eval2 N eta (sh2 (A := A) (M := M) m a b) = N.add (eta m a b) (eta m a b) := by
  obtain ⟨⟨_, hT2, hT3⟩, hAlt, _, _⟩ := he
  have hanti : eta m b a = -(eta m a b) := by
    have h := hAlt m (A.ab.add a b)
    rw [hT2 m a b (A.ab.add a b), hT3 m a a b, hT3 m b a b, hAlt m a, hAlt m b] at h
    simp only [ag_add, ag_zero, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  simp only [sh2, eval2]
  rw [hanti]
  simp only [ag_add, ag_zsmul, ag_zero, one_zsmul, neg_zsmul, neg_neg, add_zero]

theorem part2 : part2_hh1_hh2_hkr := fun A M hA hM =>
  ⟨b1_sym A M hM, fun N omega hb => kahler1_iff A M hM N omega hb,
    fun N eta he e => kahler2_b3 A M hM N eta he e,
    fun m a b => ⟨sh2_z2 A M hA hM m a b, fun N eta he => sh2_eval A M N eta he m a b⟩⟩

/-! Part 3: the concrete witnesses. -/

theorem p2_comm : poly2Alg.IsComm := by
  intro p q
  show Poly2.mk (Poly2.a p * Poly2.a q) (Poly2.a p * Poly2.b q + Poly2.b p * Poly2.a q)
      (Poly2.a p * Poly2.c q + Poly2.c p * Poly2.a q)
      (Poly2.a p * Poly2.d q + Poly2.b p * Poly2.c q + Poly2.c p * Poly2.b q +
        Poly2.d p * Poly2.a q) =
    Poly2.mk (Poly2.a q * Poly2.a p) (Poly2.a q * Poly2.b p + Poly2.b q * Poly2.a p)
      (Poly2.a q * Poly2.c p + Poly2.c q * Poly2.a p)
      (Poly2.a q * Poly2.d p + Poly2.b q * Poly2.c p + Poly2.c q * Poly2.b p +
        Poly2.d q * Poly2.a p)
  rw [Poly2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem p2_sym : (regularBimod poly2Alg).IsSym := fun a m => p2_comm a m

theorem omegaX_biadd : IsBiAdd (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
  refine ⟨fun m1 m2 a => ?_, fun m a1 a2 => ?_⟩
  · show (Poly2.a m1 + Poly2.a m2) * Poly2.b a = Poly2.a m1 * Poly2.b a + Poly2.a m2 * Poly2.b a
    ring
  · show Poly2.a m * (Poly2.b a1 + Poly2.b a2) = Poly2.a m * Poly2.b a1 + Poly2.a m * Poly2.b a2
    ring

theorem omegaX_k1 : IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
  refine ⟨omegaX_biadd, fun m a b => ?_⟩
  show Poly2.a m * (Poly2.a a * Poly2.b b + Poly2.b a * Poly2.a b) =
    Poly2.a m * Poly2.a a * Poly2.b b + Poly2.a m * Poly2.a b * Poly2.b a
  ring

theorem etaXY_tri : IsTriAdd (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
  refine ⟨fun m1 m2 a b => ?_, fun m a1 a2 b => ?_, fun m a b1 b2 => ?_⟩
  · show (Poly2.a m1 + Poly2.a m2) * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b) =
      Poly2.a m1 * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b) +
      Poly2.a m2 * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b)
    ring
  · show Poly2.a m * ((Poly2.b a1 + Poly2.b a2) * Poly2.c b -
        (Poly2.c a1 + Poly2.c a2) * Poly2.b b) =
      Poly2.a m * (Poly2.b a1 * Poly2.c b - Poly2.c a1 * Poly2.b b) +
      Poly2.a m * (Poly2.b a2 * Poly2.c b - Poly2.c a2 * Poly2.b b)
    ring
  · show Poly2.a m * (Poly2.b a * (Poly2.c b1 + Poly2.c b2) -
        Poly2.c a * (Poly2.b b1 + Poly2.b b2)) =
      Poly2.a m * (Poly2.b a * Poly2.c b1 - Poly2.c a * Poly2.b b1) +
      Poly2.a m * (Poly2.b a * Poly2.c b2 - Poly2.c a * Poly2.b b2)
    ring

theorem etaXY_k2 : IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
  refine ⟨etaXY_tri, fun m a => ?_, fun m a b c => ?_, fun m a b c => ?_⟩
  · show Poly2.a m * (Poly2.b a * Poly2.c a - Poly2.c a * Poly2.b a) = 0
    ring
  · show Poly2.a m * ((Poly2.a a * Poly2.b b + Poly2.b a * Poly2.a b) * Poly2.c c -
        (Poly2.a a * Poly2.c b + Poly2.c a * Poly2.a b) * Poly2.b c) =
      Poly2.a m * Poly2.a a * (Poly2.b b * Poly2.c c - Poly2.c b * Poly2.b c) +
      Poly2.a m * Poly2.a b * (Poly2.b a * Poly2.c c - Poly2.c a * Poly2.b c)
    ring
  · show Poly2.a m * (Poly2.b a * (Poly2.a b * Poly2.c c + Poly2.c b * Poly2.a c) -
        Poly2.c a * (Poly2.a b * Poly2.b c + Poly2.b b * Poly2.a c)) =
      Poly2.a m * Poly2.a b * (Poly2.b a * Poly2.c c - Poly2.c a * Poly2.b c) +
      Poly2.a m * Poly2.a c * (Poly2.b a * Poly2.c b - Poly2.c a * Poly2.b b)
    ring

theorem hX1 : eval1 (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX
    [(1, poly2Alg.one, polyX)] = (1 : Int) := rfl

theorem notB1 : ¬ InB1 (A := poly2Alg) (M := regularBimod poly2Alg)
    [(1, poly2Alg.one, polyX)] := by
  rintro ⟨d, hd⟩
  have h := hd intAbGrp omegaX omegaX_biadd
  have h0 := (kahler1_iff poly2Alg (regularBimod poly2Alg) p2_sym intAbGrp omegaX
    omegaX_biadd).2 omegaX_k1 d
  have h2 : (1 : Int) = 0 := hX1.symm.trans (h.trans h0)
  exact absurd h2 (by decide)

theorem p3_val : eval2 (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY
    (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) = (2 : Int) :=
  rfl

theorem notB2 : ¬ InB2 (A := poly2Alg) (M := regularBimod poly2Alg)
    (sh2 (A := poly2Alg) (M := regularBimod poly2Alg) poly2Alg.one polyX polyY) := by
  rintro ⟨e, he⟩
  have h := he intAbGrp etaXY etaXY_tri
  have h0 := kahler2_b3 poly2Alg (regularBimod poly2Alg) p2_sym intAbGrp etaXY etaXY_k2 e
  have h2 : (2 : Int) = 0 := p3_val.symm.trans (h.trans h0)
  exact absurd h2 (by decide)

theorem mat_not_comm : ¬ mat2Alg.IsComm := by
  intro h
  have h1 := congrArg Mat2.m11 (h matE12 matE21)
  exact absurd h1 (by decide)

theorem mat_b1_ne : b1 (A := mat2Alg) (M := regularBimod mat2Alg) [(1, matE12, matE21)] ≠
    mat2Alg.ab.zero := by
  intro h
  have h1 := congrArg Mat2.m11 h
  exact absurd h1 (by decide)

theorem trace_add : IsAddHom (regularBimod mat2Alg).ab intAbGrp matTrace := by
  intro x y
  show Mat2.m11 x + Mat2.m11 y + (Mat2.m22 x + Mat2.m22 y) =
    Mat2.m11 x + Mat2.m22 x + (Mat2.m11 y + Mat2.m22 y)
  ring

theorem trace_isTrace : IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace := by
  refine ⟨trace_add, fun m a => ?_⟩
  show Mat2.m11 m * Mat2.m11 a + Mat2.m12 m * Mat2.m21 a +
      (Mat2.m21 m * Mat2.m12 a + Mat2.m22 m * Mat2.m22 a) =
    Mat2.m11 a * Mat2.m11 m + Mat2.m12 a * Mat2.m21 m +
      (Mat2.m21 a * Mat2.m12 m + Mat2.m22 a * Mat2.m22 m)
  ring

theorem mat_b1_ne_one : ∀ c : C1 mat2Alg (regularBimod mat2Alg), b1 c ≠ mat2Alg.one := by
  intro c h
  have h1 := (hh0_iff mat2Alg (regularBimod mat2Alg) intAbGrp matTrace trace_add).2
    trace_isTrace c
  have h2 : (2 : Int) = 0 := (congrArg matTrace h).symm.trans h1
  exact absurd h2 (by decide)

theorem part3 : part3_witnesses :=
  ⟨p2_comm, p2_sym, omegaX_k1, b1_sym _ _ p2_sym _, notB1, etaXY_k2,
    sh2_z2 _ _ p2_comm p2_sym _ _ _, p3_val, notB2, mat_not_comm, mat_b1_ne, trace_isTrace,
    mat_b1_ne_one⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_176907.main := ⟨Sol.part1, Sol.part2, Sol.part3⟩
