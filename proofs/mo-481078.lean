import OMAStatements.S_mo_481078
import Mathlib.Tactic.Abel

namespace Sol

open OMA.S_mo_481078


def addInst (G : MultGrp) : AddCommGroup G.carrier where
  add := G.mul
  add_assoc := G.mul_assoc
  zero := G.one
  zero_add := G.one_mul
  add_zero a := by
    show G.mul a G.one = a
    rw [G.mul_comm]
    exact G.one_mul a
  nsmul n x := G.mpow x n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := G.inv
  zsmul z x := match z with
    | Int.ofNat n => G.mpow x n
    | Int.negSucc n => G.inv (G.mpow x (n + 1))
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    show G.mul (G.inv a) a = G.one
    rw [G.mul_comm]
    exact G.mul_inv a
  add_comm := G.mul_comm

theorem M_mul_one (G : MultGrp) (a : G.carrier) : G.mul a G.one = a := by
  rw [G.mul_comm]
  exact G.one_mul a

theorem M_inv_one (G : MultGrp) : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rw [G.one_mul] at h
  exact h

theorem M_comm4 (G : MultGrp) (a b c d : G.carrier) :
    G.mul (G.mul a b) (G.mul c d) = G.mul (G.mul a c) (G.mul b d) := by
  letI := addInst G
  exact (show (a + b) + (c + d) = (a + c) + (b + d) by abel)

theorem M_inv_mul (G : MultGrp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv a) (G.inv b) := by
  letI := addInst G
  exact (show -(a + b) = -a + -b by abel)

theorem M_mul_inv_cancel (G : MultGrp) (a x : G.carrier) :
    G.mul (G.mul a (G.inv x)) x = a := by
  letI := addInst G
  exact (show (a + -x) + x = a by abel)

theorem M_eq_of_mul_inv (G : MultGrp) (a b : G.carrier) (h : G.mul a (G.inv b) = G.one) :
    a = b := by
  letI := addInst G
  have h' : a + -b = 0 := h
  calc a = (a + -b) + b := by abel
    _ = 0 + b := by rw [h']
    _ = b := by abel

theorem M_eq_one_of_inv (G : MultGrp) (a : G.carrier) (h : G.inv a = G.one) : a = G.one := by
  letI := addInst G
  have h' : -a = 0 := h
  have h2 : a = 0 := by
    calc a = -(-a) := by abel
      _ = -(0 : G.carrier) := by rw [h']
      _ = 0 := by abel
  exact h2

theorem G_2b (G : MultGrp) (a b c d e : G.carrier) :
    G.mul (G.mul (G.mul a b) (G.mul c d)) (G.inv (G.mul (G.mul e c) (G.mul b d))) =
      G.mul a (G.inv e) := by
  letI := addInst G
  exact (show (a + b) + (c + d) + -((e + c) + (b + d)) = a + -e by abel)

theorem G_2c (G : MultGrp) (a b c d : G.carrier) :
    G.mul (G.mul a b) (G.inv (G.mul c d)) = G.mul (G.mul a (G.inv c)) (G.mul b (G.inv d)) := by
  letI := addInst G
  exact (show (a + b) + -(c + d) = (a + -c) + (b + -d) by abel)

theorem M_mpow_mul (G : MultGrp) (a b : G.carrier) (n : ℕ) :
    G.mpow (G.mul a b) n = G.mul (G.mpow a n) (G.mpow b n) := by
  induction n with
  | zero => exact (G.one_mul G.one).symm
  | succ n ih =>
    show G.mul (G.mpow (G.mul a b) n) (G.mul a b) =
      G.mul (G.mul (G.mpow a n) a) (G.mul (G.mpow b n) b)
    rw [ih]
    exact M_comm4 G _ _ _ _

theorem M_mpow_inv (G : MultGrp) (a : G.carrier) (n : ℕ) :
    G.mpow (G.inv a) n = G.inv (G.mpow a n) := by
  induction n with
  | zero => exact (M_inv_one G).symm
  | succ n ih =>
    show G.mul (G.mpow (G.inv a) n) (G.inv a) = G.inv (G.mul (G.mpow a n) a)
    rw [ih, M_inv_mul]

theorem M_mpow_add (G : MultGrp) (x : G.carrier) (a b : ℕ) :
    G.mpow x (a + b) = G.mul (G.mpow x a) (G.mpow x b) := by
  induction b with
  | zero => exact (M_mul_one G (G.mpow x a)).symm
  | succ b ih =>
    first
    | (show G.mul (G.mpow x (a + b)) x = G.mul (G.mpow x a) (G.mul (G.mpow x b) x)
       rw [ih, G.mul_assoc])
    | (rw [← Nat.add_assoc]
       show G.mul (G.mpow x (a + b)) x = G.mul (G.mpow x a) (G.mul (G.mpow x b) x)
       rw [ih, G.mul_assoc])

theorem M_mpow_mpow (G : MultGrp) (x : G.carrier) (a b : ℕ) :
    G.mpow (G.mpow x a) b = G.mpow x (b * a) := by
  induction b with
  | zero =>
    rw [Nat.zero_mul] <;> rfl
  | succ b ih =>
    rw [Nat.add_mul, Nat.one_mul, M_mpow_add G x (b * a) a, ← ih] <;> rfl


theorem hom_nsmul {A : AbGrp} {G : MultGrp} (f : AbHom A G) (a : A.carrier) (n : ℕ) :
    f.toFun (A.nsmul n a) = G.mpow (f.toFun a) n := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    show f.toFun (A.add (A.nsmul n a) a) = G.mul (G.mpow (f.toFun a) n) (f.toFun a)
    rw [f.map_add, ih]

def qL (D : UniformizationDatum) (l : D.L.carrier) : AbHom D.M D.G where
  toFun m := D.q m l
  map_zero := D.q_zero_left l
  map_add m1 m2 := D.q_add_left m1 m2 l

def qR (D : UniformizationDatum) (m : D.M.carrier) : AbHom D.L D.G where
  toFun l := D.q m l
  map_zero := D.q_zero_right m
  map_add l1 l2 := D.q_add_right m l1 l2

theorem q_nsmul_right (D : UniformizationDatum) (m : D.M.carrier) (l : D.L.carrier) (n : ℕ) :
    D.q m (D.L.nsmul n l) = D.G.mpow (D.q m l) n :=
  hom_nsmul (qR D m) l n

theorem q_nsmul_left (D : UniformizationDatum) (m : D.M.carrier) (l : D.L.carrier) (n : ℕ) :
    D.q (D.M.nsmul n m) l = D.G.mpow (D.q m l) n :=
  hom_nsmul (qL D l) m n

def twistT (D : UniformizationDatum) (t : AbHom D.M D.G) (c : D.L.carrier) : AbHom D.M D.G where
  toFun m := D.G.mul (t.toFun m) (D.G.inv (D.q m c))
  map_zero := by
    show D.G.mul (t.toFun D.M.zero) (D.G.inv (D.q D.M.zero c)) = D.G.one
    rw [t.map_zero, D.q_zero_left, M_inv_one, D.G.one_mul]
  map_add m1 m2 := by
    show D.G.mul (t.toFun (D.M.add m1 m2)) (D.G.inv (D.q (D.M.add m1 m2) c)) =
      D.G.mul (D.G.mul (t.toFun m1) (D.G.inv (D.q m1 c)))
        (D.G.mul (t.toFun m2) (D.G.inv (D.q m2 c)))
    rw [t.map_add, D.q_add_left, M_inv_mul]
    exact M_comm4 D.G _ _ _ _


theorem lam_shift (D : UniformizationDatum) (N : ℕ) (t1 t2 : D.M.carrier → D.G.carrier)
    (lam1 lam2 l0 : D.L.carrier)
    (h1 : ∀ m, D.G.mpow (t1 m) N = D.q m lam1) (h2 : ∀ m, D.G.mpow (t2 m) N = D.q m lam2)
    (h : ∀ m, t2 m = D.G.mul (t1 m) (D.q m l0)) :
    lam2 = D.L.add lam1 (D.L.nsmul N l0) := by
  apply D.iota_inj
  intro m
  rw [← h2 m, h m, M_mpow_mul, h1 m, D.q_add_right, q_nsmul_right]

theorem ch_shift (D : UniformizationDatum) (N : ℕ) (s1 s2 : D.L.carrier → D.G.carrier)
    (c1 c2 m0 : D.M.carrier)
    (h1 : ∀ l, D.G.mpow (s1 l) N = D.q c1 l) (h2 : ∀ l, D.G.mpow (s2 l) N = D.q c2 l)
    (h : ∀ l, s2 l = D.G.mul (s1 l) (D.q m0 l)) :
    c2 = D.M.add c1 (D.M.nsmul N m0) := by
  apply D.iotaDual_inj
  intro l
  rw [← h2 l, h l, M_mpow_mul, h1 l, D.q_add_left, q_nsmul_left]

theorem weil_core (D : UniformizationDatum) (N : ℕ) (s1 : AbHom D.L D.G) (t1 : AbHom D.M D.G)
    (c1 c2 m0 : D.M.carrier) (lam1 lam2 l0 : D.L.carrier)
    (hs1 : ∀ l, D.G.mpow (s1.toFun l) N = D.q c1 l)
    (ht1 : ∀ m, D.G.mpow (t1.toFun m) N = D.q m lam1)
    (hc : c2 = D.M.add c1 (D.M.nsmul N m0)) (hl : lam2 = D.L.add lam1 (D.L.nsmul N l0)) :
    D.G.mul (D.G.mul (s1.toFun lam2) (D.q m0 lam2))
        (D.G.inv (D.G.mul (t1.toFun c2) (D.q c2 l0))) =
      D.G.mul (s1.toFun lam1) (D.G.inv (t1.toFun c1)) := by
  subst hc
  subst hl
  rw [s1.map_add, hom_nsmul s1, hs1 l0, D.q_add_right, q_nsmul_right, t1.map_add,
    hom_nsmul t1, ht1 m0, D.q_add_left, q_nsmul_left]
  exact G_2b D.G _ _ _ _ _

theorem tate_lam (D : UniformizationDatum) (ell N : ℕ) (t' t : AbHom D.M D.G)
    (lam' lam l0 : D.L.carrier)
    (ht' : ∀ m, D.G.mpow (t'.toFun m) (N * ell) = D.q m lam')
    (ht : ∀ m, D.G.mpow (t.toFun m) N = D.q m lam)
    (htc : ∀ m, D.G.mpow (t'.toFun m) ell = D.G.mul (t.toFun m) (D.q m l0)) :
    lam' = D.L.add lam (D.L.nsmul N l0) :=
  lam_shift D N t.toFun (fun m => D.G.mpow (t'.toFun m) ell) lam lam' l0 ht
    (fun m => by
      show D.G.mpow (D.G.mpow (t'.toFun m) ell) N = D.q m lam'
      rw [M_mpow_mpow]
      exact ht' m) htc

theorem tate_ch (D : UniformizationDatum) (ell N : ℕ) (s' s : AbHom D.L D.G)
    (c' c m0 : D.M.carrier)
    (hs' : ∀ l, D.G.mpow (s'.toFun l) (N * ell) = D.q c' l)
    (hs : ∀ l, D.G.mpow (s.toFun l) N = D.q c l)
    (hsc : ∀ l, D.G.mpow (s'.toFun l) ell = D.G.mul (s.toFun l) (D.q m0 l)) :
    c' = D.M.add c (D.M.nsmul N m0) :=
  ch_shift D N s.toFun (fun l => D.G.mpow (s'.toFun l) ell) c c' m0 hs
    (fun l => by
      show D.G.mpow (D.G.mpow (s'.toFun l) ell) N = D.q c' l
      rw [M_mpow_mpow]
      exact hs' l) hsc


theorem p1a (D : UniformizationDatum) (n : Nat) :
    ∀ r1 r2 : TorsionRep D n, TorsionEq D n r1 r2 → ModNEq D.L n r1.lam r2.lam := by
  intro r1 r2 h
  obtain ⟨l0, hl0⟩ := h
  exact ⟨l0, lam_shift D n r1.t.toFun r2.t.toFun r1.lam r2.lam l0 r1.pow_eq r2.pow_eq hl0⟩

theorem p1b (D : UniformizationDatum) (n : Nat) :
    ∀ r : TorsionRep D n,
      ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r := by
  intro r
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    refine ⟨⟨twistT D r.t c, ?_⟩, c, ?_⟩
    · intro m
      show D.G.mpow (D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))) n = D.G.one
      rw [M_mpow_mul, M_mpow_inv, r.pow_eq m, ← q_nsmul_right, hc, D.q_add_right,
        D.q_zero_right, D.G.one_mul, D.G.mul_inv]
    · intro m
      show r.t.toFun m = D.G.mul (D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))) (D.q m c)
      exact (M_mul_inv_cancel D.G _ _).symm
  · intro h
    obtain ⟨t, l0, hl0⟩ := h
    exact ⟨l0, lam_shift D n t.t.toFun r.t.toFun D.L.zero r.lam l0
      (inclT D n t).pow_eq r.pow_eq hl0⟩

theorem p2a (D : UniformizationDatum) (n : Nat) :
    ∀ u : DualTorsionRep D n, ∀ r : TorsionRep D n,
      D.G.mpow (weilRep D n u r) n = D.G.one := by
  intro u r
  show D.G.mpow (D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch))) n = D.G.one
  rw [M_mpow_mul, M_mpow_inv, u.pow_eq, r.pow_eq, D.G.mul_inv]

theorem p2b (D : UniformizationDatum) (n : Nat) :
    ∀ u1 u2 : DualTorsionRep D n, ∀ r1 r2 : TorsionRep D n,
      DualTorsionEq D n u1 u2 → TorsionEq D n r1 r2 →
        weilRep D n u1 r1 = weilRep D n u2 r2 := by
  intro u1 u2 r1 r2 hu hr
  obtain ⟨m0, hm0⟩ := hu
  obtain ⟨l0, hl0⟩ := hr
  have hc := ch_shift D n u1.s.toFun u2.s.toFun u1.ch u2.ch m0 u1.pow_eq u2.pow_eq hm0
  have hl := lam_shift D n r1.t.toFun r2.t.toFun r1.lam r2.lam l0 r1.pow_eq r2.pow_eq hl0
  show D.G.mul (u1.s.toFun r1.lam) (D.G.inv (r1.t.toFun u1.ch)) =
    D.G.mul (u2.s.toFun r2.lam) (D.G.inv (r2.t.toFun u2.ch))
  rw [hm0, hl0]
  exact (weil_core D n u1.s r1.t u1.ch u2.ch m0 r1.lam r2.lam l0 u1.pow_eq r1.pow_eq hc hl).symm

theorem p2c (D : UniformizationDatum) (n : Nat) :
    ∀ u1 u2 u3 : DualTorsionRep D n, ∀ r : TorsionRep D n,
      DualTorsionProd D n u1 u2 u3 →
        weilRep D n u3 r = D.G.mul (weilRep D n u1 r) (weilRep D n u2 r) := by
  intro u1 u2 u3 r h
  obtain ⟨hs, hch⟩ := h
  show D.G.mul (u3.s.toFun r.lam) (D.G.inv (r.t.toFun u3.ch)) =
    D.G.mul (D.G.mul (u1.s.toFun r.lam) (D.G.inv (r.t.toFun u1.ch)))
      (D.G.mul (u2.s.toFun r.lam) (D.G.inv (r.t.toFun u2.ch)))
  rw [hs, hch, r.t.map_add]
  exact G_2c D.G _ _ _ _

theorem p2d (D : UniformizationDatum) (n : Nat) :
    ∀ u : DualTorsionRep D n, ∀ r1 r2 r3 : TorsionRep D n,
      TorsionProd D n r1 r2 r3 →
        weilRep D n u r3 = D.G.mul (weilRep D n u r1) (weilRep D n u r2) := by
  intro u r1 r2 r3 h
  obtain ⟨ht, hl⟩ := h
  show D.G.mul (u.s.toFun r3.lam) (D.G.inv (r3.t.toFun u.ch)) =
    D.G.mul (D.G.mul (u.s.toFun r1.lam) (D.G.inv (r1.t.toFun u.ch)))
      (D.G.mul (u.s.toFun r2.lam) (D.G.inv (r2.t.toFun u.ch)))
  rw [ht, hl, u.s.map_add]
  exact G_2c D.G _ _ _ _

theorem p3a (D : UniformizationDatum) (n : Nat) :
    ∀ s : TDualTors D n, ∀ r : TorsionRep D n,
      weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  intro s r
  show D.G.mul (s.s.toFun r.lam) (D.G.inv (r.t.toFun D.M.zero)) = s.s.toFun r.lam
  rw [r.t.map_zero, M_inv_one, M_mul_one]

theorem p3b (D : UniformizationDatum) (n : Nat) :
    ∀ s : TDualTors D n, ∀ l1 l2 : D.L.carrier,
      ModNEq D.L n l1 l2 → evalPairing D n s l1 = evalPairing D n s l2 := by
  intro s l1 l2 h
  obtain ⟨c, hc⟩ := h
  show s.s.toFun l1 = s.s.toFun l2
  rw [hc, s.s.map_add, hom_nsmul, s.is_tors, M_mul_one]

theorem p3c (D : UniformizationDatum) (n : Nat) :
    ∀ s : TDualTors D n, ∀ t : TTors D n,
      weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one := by
  intro s t
  show D.G.mul (s.s.toFun D.L.zero) (D.G.inv (t.t.toFun D.M.zero)) = D.G.one
  rw [s.s.map_zero, t.t.map_zero, M_inv_one, D.G.one_mul]

theorem p3d (D : UniformizationDatum) (n : Nat) :
    ∀ u : DualTorsionRep D n, ∀ t : TTors D n,
      weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch) := by
  intro u t
  show D.G.mul (u.s.toFun D.L.zero) (D.G.inv (t.t.toFun u.ch)) = D.G.inv (t.t.toFun u.ch)
  rw [u.s.map_zero, D.G.one_mul]

theorem p4 (D : UniformizationDatum) (n : Nat) :
    HasNRoots D n → TorsionSeparates D n →
      (∀ u : DualTorsionRep D n,
        (∀ r : TorsionRep D n, weilRep D n u r = D.G.one) →
          ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l) ∧
      (∀ r : TorsionRep D n,
        (∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) →
          ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0) := by
  intro hroots hsep
  obtain ⟨hrL, hrM⟩ := hroots
  obtain ⟨hsM, hsL⟩ := hsep
  constructor
  · intro u hu
    have h1 : ∀ t : TTors D n, t.t.toFun u.ch = D.G.one := by
      intro t
      have h := hu (inclT D n t)
      rw [p3d D n u t] at h
      exact M_eq_one_of_inv D.G _ h
    obtain ⟨c, hc⟩ := hsM u.ch h1
    refine ⟨c, fun l => ?_⟩
    obtain ⟨r, hr⟩ := hrL l
    have h := hu r
    have h2 : r.t.toFun u.ch = D.q c r.lam := by
      rw [hc, r.t.map_add, r.t.map_zero, D.G.one_mul, hom_nsmul, r.pow_eq]
    have h3 : D.G.mul (u.s.toFun r.lam) (D.G.inv (D.q c r.lam)) = D.G.one := by
      rw [← h2]
      exact h
    subst hr
    exact M_eq_of_mul_inv D.G _ _ h3
  · intro r hr
    have h1 : ∀ s : TDualTors D n, s.s.toFun r.lam = D.G.one := by
      intro s
      have h := hr (inclTDual D n s)
      rw [p3a D n s r] at h
      exact h
    obtain ⟨c, hc⟩ := hsL r.lam h1
    refine ⟨c, fun m => ?_⟩
    obtain ⟨u, hu⟩ := hrM m
    have h := hr u
    have h2 : u.s.toFun r.lam = D.q u.ch c := by
      rw [hc, u.s.map_add, u.s.map_zero, D.G.one_mul, hom_nsmul, u.pow_eq]
    have h3 : D.G.mul (D.q u.ch c) (D.G.inv (r.t.toFun u.ch)) = D.G.one := by
      rw [← h2]
      exact h
    subst hu
    exact (M_eq_of_mul_inv D.G _ _ h3).symm

theorem p5a (D : UniformizationDatum) (ell : Nat) :
    ∀ u : DualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
      D.G.mpow (weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1))) ell =
        weilRep D (ell ^ k) (u.level k) (a.level k) := by
  intro u a k
  obtain ⟨m0, hm0⟩ := u.compat k
  obtain ⟨l0, hl0⟩ := a.compat k
  have hs' : ∀ l, D.G.mpow ((u.level (k + 1)).s.toFun l) (ell ^ k * ell) =
      D.q (u.level (k + 1)).ch l := by
    intro l
    first
    | exact (u.level (k + 1)).pow_eq l
    | (rw [← Nat.pow_succ]; exact (u.level (k + 1)).pow_eq l)
  have ht' : ∀ m, D.G.mpow ((a.level (k + 1)).t.toFun m) (ell ^ k * ell) =
      D.q m (a.level (k + 1)).lam := by
    intro m
    first
    | exact (a.level (k + 1)).pow_eq m
    | (rw [← Nat.pow_succ]; exact (a.level (k + 1)).pow_eq m)
  have hc := tate_ch D ell (ell ^ k) (u.level (k + 1)).s (u.level k).s
    (u.level (k + 1)).ch (u.level k).ch m0 hs' (u.level k).pow_eq hm0
  have hl := tate_lam D ell (ell ^ k) (a.level (k + 1)).t (a.level k).t
    (a.level (k + 1)).lam (a.level k).lam l0 ht' (a.level k).pow_eq hl0
  show D.G.mpow (D.G.mul ((u.level (k + 1)).s.toFun (a.level (k + 1)).lam)
      (D.G.inv ((a.level (k + 1)).t.toFun (u.level (k + 1)).ch))) ell =
    D.G.mul ((u.level k).s.toFun (a.level k).lam)
      (D.G.inv ((a.level k).t.toFun (u.level k).ch))
  rw [M_mpow_mul, M_mpow_inv, hm0, hl0]
  exact weil_core D (ell ^ k) (u.level k).s (a.level k).t (u.level k).ch (u.level (k + 1)).ch
    m0 (a.level k).lam (a.level (k + 1)).lam l0 (u.level k).pow_eq (a.level k).pow_eq hc hl

theorem p5b (D : UniformizationDatum) (ell : Nat) :
    ∀ s : ToricDualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
      weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k) (a.level k) =
        evalPairing D (ell ^ k) (s.level k) (a.level k).lam ∧
      ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam := by
  intro s a k
  refine ⟨p3a D (ell ^ k) (s.level k) (a.level k), ?_⟩
  obtain ⟨l0, hl0⟩ := a.compat k
  have ht' : ∀ m, D.G.mpow ((a.level (k + 1)).t.toFun m) (ell ^ k * ell) =
      D.q m (a.level (k + 1)).lam := by
    intro m
    first
    | exact (a.level (k + 1)).pow_eq m
    | (rw [← Nat.pow_succ]; exact (a.level (k + 1)).pow_eq m)
  exact ⟨l0, tate_lam D ell (ell ^ k) (a.level (k + 1)).t (a.level k).t
    (a.level (k + 1)).lam (a.level k).lam l0 ht' (a.level k).pow_eq hl0⟩

theorem p5c (D : UniformizationDatum) (ell : Nat) :
    ∀ s : ToricDualTateSeq D ell, ∀ t : ToricTateSeq D ell, ∀ k : Nat,
      weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k)
        ((inclToricTate D ell t).level k) = D.G.one := by
  intro s t k
  exact p3c D (ell ^ k) (s.level k) (t.level k)

theorem p6 : ∀ (D : UniformizationDatum) (hML : D.M = D.L) (n : Nat),
    (∀ m1 m2 : D.M.carrier, D.q m1 (hML ▸ m2) = D.q m2 (hML ▸ m1)) →
    ∀ (r : TorsionRep D n) (u : DualTorsionRep D n),
      (∀ m : D.M.carrier, u.s.toFun (hML ▸ m) = r.t.toFun m) →
      hML ▸ u.ch = r.lam →
      weilRep D n u r = D.G.one := by
  intro D hML n _ r u hu hch
  have h1 : u.s.toFun r.lam = r.t.toFun u.ch := by
    rw [← hch]
    exact hu u.ch
  show D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch)) = D.G.one
  rw [h1]
  exact D.G.mul_inv _

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_481078.main :=
  ⟨fun D n => ⟨⟨Sol.p1a D n, Sol.p1b D n⟩,
      ⟨Sol.p2a D n, Sol.p2b D n, Sol.p2c D n, Sol.p2d D n⟩,
      ⟨Sol.p3a D n, Sol.p3b D n, Sol.p3c D n, Sol.p3d D n⟩, Sol.p4 D n⟩,
    fun D ell => ⟨Sol.p5a D ell, Sol.p5b D ell, Sol.p5c D ell⟩, Sol.p6⟩
