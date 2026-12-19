import OMAStatements.S_mo_198968
import Mathlib.Tactic.Ring

namespace Sol

open OMA.S_mo_198968

/-! Additive group laws for raw data -/

/-- The five additive group laws for raw data `(z, ad, ng)`. -/
structure AGLaws {α : Type} (z : α) (ad : α → α → α) (ng : α → α) : Prop where
  assoc : ∀ a b c, ad (ad a b) c = ad a (ad b c)
  comm : ∀ a b, ad a b = ad b a
  zero_ad : ∀ a, ad z a = a
  ad_zero : ∀ a, ad a z = a
  ad_ng : ∀ a, ad a (ng a) = z

theorem lawsL {R : Type} [CommRing R] (L : LieAlg R) : AGLaws L.zero L.add L.neg :=
  ⟨L.add_assoc, L.add_comm, L.zero_add, L.add_zero, L.add_neg_cancel⟩

theorem lawsM {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) :
    AGLaws M.zero M.add M.neg :=
  ⟨M.add_assoc, M.add_comm, M.zero_add, M.add_zero, M.add_neg_cancel⟩

theorem ag_idem {α : Type} {z : α} {ad : α → α → α} {ng : α → α} (h : AGLaws z ad ng)
    {a : α} (ha : ad a a = a) : a = z := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  calc a = ad a z := (h4 a).symm
    _ = ad a (ad a (ng a)) := by rw [h5]
    _ = ad (ad a a) (ng a) := (h1 a a (ng a)).symm
    _ = ad a (ng a) := by rw [ha]
    _ = z := h5 a

theorem ag_eq_ng {α : Type} {z : α} {ad : α → α → α} {ng : α → α} (h : AGLaws z ad ng)
    {a c : α} (hac : ad a c = z) : a = ng c := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  calc a = ad a z := (h4 a).symm
    _ = ad a (ad c (ng c)) := by rw [h5]
    _ = ad (ad a c) (ng c) := (h1 a c (ng c)).symm
    _ = ad z (ng c) := by rw [hac]
    _ = ng c := h3 (ng c)

theorem ag_eq_of_sub {α : Type} {z : α} {ad : α → α → α} {ng : α → α} (h : AGLaws z ad ng)
    {u w : α} (huw : ad u (ng w) = z) : u = w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  calc u = ad u z := (h4 u).symm
    _ = ad u (ad (ng w) w) := by rw [h2 (ng w) w, h5]
    _ = ad (ad u (ng w)) w := (h1 u (ng w) w).symm
    _ = ad z w := by rw [huw]
    _ = w := h3 w

theorem ag_sub_add_cancel {α : Type} {z : α} {ad : α → α → α} {ng : α → α}
    (h : AGLaws z ad ng) (x a : α) : ad (ad x (ng a)) a = x := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  rw [h1, h2 (ng a) a, h5, h4]

theorem ag_ng_z {α : Type} {z : α} {ad : α → α → α} {ng : α → α} (h : AGLaws z ad ng) :
    ng z = z := by
  obtain ⟨-, -, h3, -, h5⟩ := h
  calc ng z = ad z (ng z) := (h3 (ng z)).symm
    _ = z := h5 z

theorem ag_neg_add {α : Type} {z : α} {ad : α → α → α} {ng : α → α} (h : AGLaws z ad ng)
    (q c : α) : ng (ad q c) = ad (ng q) (ng c) := by
  symm
  apply ag_eq_ng h
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  calc ad (ad (ng q) (ng c)) (ad q c) = ad (ng q) (ad (ng c) (ad c q)) := by
        rw [h1, h2 q c]
    _ = ad (ng q) (ad (ad (ng c) c) q) := by rw [h1 (ng c) c q]
    _ = ad (ng q) q := by rw [h2 (ng c) c, h5, h3]
    _ = z := by rw [h2, h5]

theorem ag_add_sub_add {α : Type} {z : α} {ad : α → α → α} {ng : α → α}
    (h : AGLaws z ad ng) (p c q : α) : ad (ad p c) (ng (ad q c)) = ad p (ng q) := by
  rw [ag_neg_add h q c]
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  calc ad (ad p c) (ad (ng q) (ng c)) = ad p (ad c (ad (ng c) (ng q))) := by
        rw [h1, h2 (ng q) (ng c)]
    _ = ad p (ad (ad c (ng c)) (ng q)) := by rw [h1 c (ng c) (ng q)]
    _ = ad p (ng q) := by rw [h5, h3]

theorem ag_map_z {α β : Type} {zA : α} {adA : α → α → α} {ngA : α → α} {zB : β}
    {adB : β → β → β} {ngB : β → β} (hA : AGLaws zA adA ngA) (hB : AGLaws zB adB ngB)
    (f : α → β) (hf : ∀ x y, f (adA x y) = adB (f x) (f y)) : f zA = zB := by
  apply ag_idem hB
  rw [← hf, hA.zero_ad]

theorem ag_map_ng {α β : Type} {zA : α} {adA : α → α → α} {ngA : α → α} {zB : β}
    {adB : β → β → β} {ngB : β → β} (hA : AGLaws zA adA ngA) (hB : AGLaws zB adB ngB)
    (f : α → β) (hf : ∀ x y, f (adA x y) = adB (f x) (f y)) (x : α) :
    f (ngA x) = ngB (f x) := by
  apply ag_eq_ng hB
  rw [← hf, hA.comm (ngA x) x, hA.ad_ng x, ag_map_z hA hB f hf]

/-! Elementary facts about Lie modules -/

theorem act_zero_L {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (m : M.carrier) :
    M.act L.zero m = M.zero :=
  ag_map_z (lawsL L) (lawsM M) (fun y => M.act y m) (fun x y => M.act_add_L x y m)

theorem act_zero_R {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (x : L.carrier) :
    M.act x M.zero = M.zero :=
  ag_map_z (lawsM M) (lawsM M) (M.act x) (M.act_add_R x)

theorem act_neg_L {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (x : L.carrier)
    (m : M.carrier) : M.act (L.neg x) m = M.neg (M.act x m) :=
  ag_map_ng (lawsL L) (lawsM M) (fun y => M.act y m) (fun a b => M.act_add_L a b m) x

theorem smul_zero_M {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) (r : R) :
    M.smul r M.zero = M.zero :=
  ag_map_z (lawsM M) (lawsM M) (M.smul r) (M.smul_add r)

/-! Induction over a generating set -/

theorem gen_ind {R : Type} [CommRing R] (L : LieAlg R) (S : L.carrier → Prop)
    (hS : LieGen L S) (P : L.carrier → Prop) (h0 : P L.zero)
    (hadd : ∀ x y, P x → P y → P (L.add x y)) (hneg : ∀ x, P x → P (L.neg x))
    (hsmul : ∀ (r : R) x, P x → P (L.smul r x))
    (hbr : ∀ x y, P x → P y → P (L.bracket x y)) (hSP : ∀ s, S s → P s) : ∀ x, P x :=
  hS ⟨P, h0, fun {x y} hx hy => hadd x y hx hy, fun {x} hx => hneg x hx,
    fun r {x} hx => hsmul r x hx, fun {x y} hx hy => hbr x y hx hy⟩ hSP

/-! Part 1: rigidity of Lie homomorphisms -/

theorem part1 {R : Type} [CommRing R] (L1 L2 : LieAlg R) (S : L1.carrier → Prop)
    (hS : LieGen L1 S) (φ ψ : L1.carrier → L2.carrier) (hφ : IsLieHom L1 L2 φ)
    (hψ : IsLieHom L1 L2 ψ) (h : ∀ s, S s → φ s = ψ s) : ∀ x, φ x = ψ x := by
  obtain ⟨φa, φs, φb⟩ := hφ
  obtain ⟨ψa, ψs, ψb⟩ := hψ
  refine gen_ind L1 S hS (fun x => φ x = ψ x) ?_ ?_ ?_ ?_ ?_ h
  · show φ L1.zero = ψ L1.zero
    rw [ag_map_z (lawsL L1) (lawsL L2) φ φa, ag_map_z (lawsL L1) (lawsL L2) ψ ψa]
  · intro x y hx hy
    have hx' : φ x = ψ x := hx
    have hy' : φ y = ψ y := hy
    show φ (L1.add x y) = ψ (L1.add x y)
    rw [φa, ψa, hx', hy']
  · intro x hx
    have hx' : φ x = ψ x := hx
    show φ (L1.neg x) = ψ (L1.neg x)
    rw [ag_map_ng (lawsL L1) (lawsL L2) φ φa, ag_map_ng (lawsL L1) (lawsL L2) ψ ψa, hx']
  · intro r x hx
    have hx' : φ x = ψ x := hx
    show φ (L1.smul r x) = ψ (L1.smul r x)
    rw [φs, ψs, hx']
  · intro x y hx hy
    have hx' : φ x = ψ x := hx
    have hy' : φ y = ψ y := hy
    show φ (L1.bracket x y) = ψ (L1.bracket x y)
    rw [φb, ψb, hx', hy']

/-! Part 2: invariants and cocycles are determined on generators -/

theorem part2 {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (S : L.carrier → Prop)
    (hS : LieGen L S) :
    (∀ m, (∀ s, S s → M.act s m = M.zero) → IsCE0 M m) ∧
    (∀ d1 d2, IsCE1 M d1 → IsCE1 M d2 → (∀ s, S s → d1 s = d2 s) → ∀ x, d1 x = d2 x) := by
  refine ⟨fun m hm => ?_, fun d1 d2 hd1 hd2 h => ?_⟩
  · refine gen_ind L S hS (fun x => M.act x m = M.zero) ?_ ?_ ?_ ?_ ?_ hm
    · exact act_zero_L M m
    · intro x y hx hy
      have hx' : M.act x m = M.zero := hx
      have hy' : M.act y m = M.zero := hy
      show M.act (L.add x y) m = M.zero
      rw [M.act_add_L, hx', hy', M.zero_add]
    · intro x hx
      have hx' : M.act x m = M.zero := hx
      show M.act (L.neg x) m = M.zero
      rw [act_neg_L, hx', ag_ng_z (lawsM M)]
    · intro r x hx
      have hx' : M.act x m = M.zero := hx
      show M.act (L.smul r x) m = M.zero
      rw [M.act_smul_L, hx', smul_zero_M]
    · intro x y hx hy
      have hx' : M.act x m = M.zero := hx
      have hy' : M.act y m = M.zero := hy
      show M.act (L.bracket x y) m = M.zero
      rw [M.act_bracket, hx', hy', act_zero_R, act_zero_R, ag_ng_z (lawsM M), M.zero_add]
  · obtain ⟨a1, s1, b1⟩ := hd1
    obtain ⟨a2, s2, b2⟩ := hd2
    refine gen_ind L S hS (fun x => d1 x = d2 x) ?_ ?_ ?_ ?_ ?_ h
    · show d1 L.zero = d2 L.zero
      rw [ag_map_z (lawsL L) (lawsM M) d1 a1, ag_map_z (lawsL L) (lawsM M) d2 a2]
    · intro x y hx hy
      have hx' : d1 x = d2 x := hx
      have hy' : d1 y = d2 y := hy
      show d1 (L.add x y) = d2 (L.add x y)
      rw [a1, a2, hx', hy']
    · intro x hx
      have hx' : d1 x = d2 x := hx
      show d1 (L.neg x) = d2 (L.neg x)
      rw [ag_map_ng (lawsL L) (lawsM M) d1 a1, ag_map_ng (lawsL L) (lawsM M) d2 a2, hx']
    · intro r x hx
      have hx' : d1 x = d2 x := hx
      show d1 (L.smul r x) = d2 (L.smul r x)
      rw [s1, s2, hx']
    · intro x y hx hy
      have hx' : d1 x = d2 x := hx
      have hy' : d1 y = d2 y := hy
      show d1 (L.bracket x y) = d2 (L.bracket x y)
      rw [b1, b2, hx', hy']

/-! Part 3: coboundaries are cocycles -/

theorem part3 {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L)
    (d : L.carrier → M.carrier) (hd : IsCE1Coboundary M d) : IsCE1 M d := by
  obtain ⟨m, hm⟩ := hd
  refine ⟨fun x y => ?_, fun r x => ?_, fun x y => ?_⟩
  · rw [hm, hm, hm, M.act_add_L]
  · rw [hm, hm, M.act_smul_L]
  · rw [hm, hm, hm, M.act_bracket]

/-! Part 4: `so(3)` over `ℤ` -/

/-- Zero of `ℤ³`. -/
def tzero : ℤ × ℤ × ℤ := (0, 0, 0)

/-- Addition on `ℤ³`. -/
def tadd (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Negation on `ℤ³`. -/
def tneg (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-a.1, -a.2.1, -a.2.2)

/-- Scalar multiplication on `ℤ³`. -/
def tsmul (r : ℤ) (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (r * a.1, r * a.2.1, r * a.2.2)

/-- The cross product on `ℤ³`. -/
def tcr (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

theorem tadd_assoc (a b c : ℤ × ℤ × ℤ) : tadd (tadd a b) c = tadd a (tadd b c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd] <;> ring

theorem tadd_comm (a b : ℤ × ℤ × ℤ) : tadd a b = tadd b a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd] <;> ring

theorem tzero_add (a : ℤ × ℤ × ℤ) : tadd tzero a = a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tzero] <;> ring

theorem tadd_zero (a : ℤ × ℤ × ℤ) : tadd a tzero = a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tzero] <;> ring

theorem tadd_neg (a : ℤ × ℤ × ℤ) : tadd a (tneg a) = tzero := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tneg, tzero] <;> ring

theorem tsmul_add (r : ℤ) (a b : ℤ × ℤ × ℤ) :
    tsmul r (tadd a b) = tadd (tsmul r a) (tsmul r b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tsmul] <;> ring

theorem tadd_smul (r s : ℤ) (a : ℤ × ℤ × ℤ) :
    tsmul (r + s) a = tadd (tsmul r a) (tsmul s a) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tsmul] <;> ring

theorem tmul_smul (r s : ℤ) (a : ℤ × ℤ × ℤ) : tsmul (r * s) a = tsmul r (tsmul s a) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tsmul] <;> ring

theorem tone_smul (a : ℤ × ℤ × ℤ) : tsmul 1 a = a := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tsmul] <;> ring

theorem tcr_add_L (a1 a2 b : ℤ × ℤ × ℤ) : tcr (tadd a1 a2) b = tadd (tcr a1 b) (tcr a2 b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tcr] <;> ring

theorem tcr_add_R (a b1 b2 : ℤ × ℤ × ℤ) : tcr a (tadd b1 b2) = tadd (tcr a b1) (tcr a b2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tcr] <;> ring

theorem tcr_smul_L (r : ℤ) (a b : ℤ × ℤ × ℤ) : tcr (tsmul r a) b = tsmul r (tcr a b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tsmul, tcr] <;> ring

theorem tcr_smul_R (r : ℤ) (a b : ℤ × ℤ × ℤ) : tcr a (tsmul r b) = tsmul r (tcr a b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tsmul, tcr] <;> ring

theorem tcr_self (a : ℤ × ℤ × ℤ) : tcr a a = tzero := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tcr, tzero] <;> ring

theorem tcr_jacobi (x y z : ℤ × ℤ × ℤ) :
    tadd (tadd (tcr x (tcr y z)) (tcr y (tcr z x))) (tcr z (tcr x y)) = tzero := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tcr, tzero] <;> ring

theorem tcr_act (x y m : ℤ × ℤ × ℤ) :
    tcr (tcr x y) m = tadd (tcr x (tcr y m)) (tneg (tcr y (tcr x m))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tneg, tcr] <;> ring

theorem tcr12 : tcr (1, 0, 0) (0, 1, 0) = ((0, 0, 1) : ℤ × ℤ × ℤ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tcr] <;> ring

theorem tcr23 : tcr (0, 1, 0) (0, 0, 1) = ((1, 0, 0) : ℤ × ℤ × ℤ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tcr] <;> ring

theorem tcr31 : tcr (0, 0, 1) (1, 0, 0) = ((0, 1, 0) : ℤ × ℤ × ℤ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tcr] <;> ring

/-- `so(3)` over `ℤ`: `ℤ³` with the cross product. -/
def so3L : LieAlg ℤ where
  carrier := ℤ × ℤ × ℤ
  zero := tzero
  add := tadd
  neg := tneg
  smul := tsmul
  bracket := tcr
  add_assoc := tadd_assoc
  add_comm := tadd_comm
  zero_add := tzero_add
  add_zero := tadd_zero
  add_neg_cancel := tadd_neg
  smul_add := tsmul_add
  add_smul := tadd_smul
  mul_smul := tmul_smul
  one_smul := tone_smul
  bracket_add_L := tcr_add_L
  bracket_add_R := tcr_add_R
  bracket_smul_L := tcr_smul_L
  bracket_smul_R := tcr_smul_R
  bracket_self := tcr_self
  jacobi := tcr_jacobi

/-- The adjoint module of `so(3)` over `ℤ`. -/
def so3M : LieMod so3L where
  carrier := ℤ × ℤ × ℤ
  zero := tzero
  add := tadd
  neg := tneg
  smul := tsmul
  act := tcr
  add_assoc := tadd_assoc
  add_comm := tadd_comm
  zero_add := tzero_add
  add_zero := tadd_zero
  add_neg_cancel := tadd_neg
  smul_add := tsmul_add
  add_smul := tadd_smul
  mul_smul := tmul_smul
  one_smul := tone_smul
  act_add_L := tcr_add_L
  act_add_R := tcr_add_R
  act_smul_L := tcr_smul_L
  act_smul_R := tcr_smul_R
  act_bracket := tcr_act

/-- Every derivation of `(ℤ³, ×)` is inner. -/
theorem so3_H1 (d : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (hadd : ∀ x y, d (tadd x y) = tadd (d x) (d y))
    (hsmul : ∀ (r : ℤ) x, d (tsmul r x) = tsmul r (d x))
    (hbr : ∀ x y, d (tcr x y) = tadd (tcr x (d y)) (tneg (tcr y (d x)))) :
    ∃ m, ∀ x, d x = tcr x m := by
  obtain ⟨⟨a11, a12, a13⟩, hp⟩ : ∃ p, d (1, 0, 0) = p := ⟨_, rfl⟩
  obtain ⟨⟨a21, a22, a23⟩, hq⟩ : ∃ q, d (0, 1, 0) = q := ⟨_, rfl⟩
  obtain ⟨⟨a31, a32, a33⟩, hr⟩ : ∃ r, d (0, 0, 1) = r := ⟨_, rfl⟩
  have hlin : ∀ x1 x2 x3 : ℤ, d (x1, x2, x3) =
      tadd (tadd (tsmul x1 (a11, a12, a13)) (tsmul x2 (a21, a22, a23)))
        (tsmul x3 (a31, a32, a33)) := by
    intro x1 x2 x3
    rw [← hp, ← hq, ← hr, ← hsmul, ← hsmul, ← hsmul, ← hadd, ← hadd]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tsmul] <;> ring
  have E3 := hbr (1, 0, 0) (0, 1, 0)
  have E1 := hbr (0, 1, 0) (0, 0, 1)
  have E2 := hbr (0, 0, 1) (1, 0, 0)
  rw [tcr12, hp, hq, hr] at E3
  rw [tcr23, hp, hq, hr] at E1
  rw [tcr31, hp, hq, hr] at E2
  simp only [tadd, tneg, tcr, Prod.mk.injEq] at E1 E2 E3
  obtain ⟨E1a, E1b, E1c⟩ := E1
  obtain ⟨E2a, E2b, E2c⟩ := E2
  obtain ⟨E3a, E3b, E3c⟩ := E3
  have s22 : a22 = 0 := by omega
  have s11 : a11 = 0 := by omega
  have s33 : a33 = 0 := by omega
  have s21 : a21 = -a12 := by omega
  have s31 : a31 = -a13 := by omega
  have s32 : a32 = -a23 := by omega
  refine ⟨(-a23, a13, -a12), ?_⟩
  rintro ⟨x1, x2, x3⟩
  rw [hlin]
  subst s11 s22 s33 s21 s31 s32
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [tadd, tsmul, tcr] <;> ring

theorem part4 : ∃ (L : LieAlg Int) (M : LieMod L) (e1 e2 e3 : L.carrier)
      (ι : L.carrier → M.carrier) (κ : M.carrier → L.carrier),
      e1 ≠ L.zero ∧
      L.bracket e1 e2 = e3 ∧ L.bracket e2 e3 = e1 ∧ L.bracket e3 e1 = e2 ∧
      (∀ x, κ (ι x) = x) ∧ (∀ m, ι (κ m) = m) ∧
      (∀ x y, ι (L.bracket x y) = M.act x (ι y)) ∧
      (∀ d : L.carrier → M.carrier, IsCE1 M d → IsCE1Coboundary M d) := by
  refine ⟨so3L, so3M, ((1, 0, 0) : ℤ × ℤ × ℤ), ((0, 1, 0) : ℤ × ℤ × ℤ),
    ((0, 0, 1) : ℤ × ℤ × ℤ), fun x => x, fun x => x, ?_, tcr12, tcr23, tcr31,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  · show ((1, 0, 0) : ℤ × ℤ × ℤ) ≠ ((0, 0, 0) : ℤ × ℤ × ℤ)
    intro hc
    have h1 : (1 : ℤ) = 0 := congrArg Prod.fst hc
    omega
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := hd
    exact so3_H1 d h1 h2 h3

/-! Part 5: continuous additive maps are determined on dense sets -/

theorem part5 {R : Type} [CommRing R] (L1 L2 : LieAlg R) (F1 : SeparatedFilt L1)
    (F2 : SeparatedFilt L2) (S : L1.carrier → Prop) (hD : IsDense F1 S)
    (φ ψ : L1.carrier → L2.carrier) (hφ : ∀ x y, φ (L1.add x y) = L2.add (φ x) (φ y))
    (hψ : ∀ x y, ψ (L1.add x y) = L2.add (ψ x) (ψ y)) (cφ : IsCont F1 F2 φ)
    (cψ : IsCont F1 F2 ψ) (h : ∀ s, S s → φ s = ψ s) : ∀ x, φ x = ψ x := by
  intro x
  apply ag_eq_of_sub (lawsL L2)
  apply F2.separated
  intro k
  obtain ⟨m1, hm1⟩ := cφ k
  obtain ⟨m2, hm2⟩ := cψ k
  obtain ⟨a, haS, ha⟩ := hD x (max m1 m2)
  have e1 : φ x = L2.add (φ (L1.add x (L1.neg a))) (φ a) := by
    rw [← hφ, ag_sub_add_cancel (lawsL L1)]
  have e2 : ψ x = L2.add (ψ (L1.add x (L1.neg a))) (ψ a) := by
    rw [← hψ, ag_sub_add_cancel (lawsL L1)]
  rw [e1, e2, ← h a haS, ag_add_sub_add (lawsL L2)]
  exact F2.add_inBall k (hm1 _ (F1.mono (Nat.le_max_left m1 m2) ha))
    (F2.neg_inBall k (hm2 _ (F1.mono (Nat.le_max_right m1 m2) ha)))

/-! Part 6: an explicit separating example -/

/-- Integer sequences vanishing below index `k`. -/
abbrev sqBall (k : ℕ) (x : ℕ → ℤ) : Prop := ∀ i, i < k → x i = 0

/-- Finitely supported integer sequences. -/
abbrev sqFin (x : ℕ → ℤ) : Prop := ∃ N, ∀ i, N ≤ i → x i = 0

/-- Truncation of a sequence to the indices below `k`. -/
def sqTrunc (x : ℕ → ℤ) (k i : ℕ) : ℤ := if i < k then x i else 0

/-- The `n`-th unit sequence. -/
def eSeq (n i : ℕ) : ℤ := if i = n then 1 else 0

/-- The constant sequence `1`. -/
def sqOne (_ : ℕ) : ℤ := 1

/-- The abelian Lie algebra `ℤ^ℕ`. -/
def seqL : LieAlg ℤ where
  carrier := ℕ → ℤ
  zero := fun _ => 0
  add := fun a b i => a i + b i
  neg := fun a i => -a i
  smul := fun r a i => r * a i
  bracket := fun _ _ _ => 0
  add_assoc := fun a b c => funext fun i => add_assoc (a i) (b i) (c i)
  add_comm := fun a b => funext fun i => add_comm (a i) (b i)
  zero_add := fun a => funext fun i => zero_add (a i)
  add_zero := fun a => funext fun i => add_zero (a i)
  add_neg_cancel := fun a => funext fun i => add_neg_cancel (a i)
  smul_add := fun r a b => funext fun i => mul_add r (a i) (b i)
  add_smul := fun r s a => funext fun i => add_mul r s (a i)
  mul_smul := fun r s a => funext fun i => mul_assoc r s (a i)
  one_smul := fun a => funext fun i => one_mul (a i)
  bracket_add_L := fun _ _ _ => funext fun _ => (add_zero 0).symm
  bracket_add_R := fun _ _ _ => funext fun _ => (add_zero 0).symm
  bracket_smul_L := fun r _ _ => funext fun _ => (mul_zero r).symm
  bracket_smul_R := fun r _ _ => funext fun _ => (mul_zero r).symm
  bracket_self := fun _ => rfl
  jacobi := fun _ _ _ => funext fun _ => by simp only [add_zero]

/-- The abelian Lie algebra `ℤ`. -/
def intL : LieAlg ℤ where
  carrier := ℤ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r * a
  bracket := fun _ _ => 0
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_zero := fun a => add_zero a
  add_neg_cancel := fun a => add_neg_cancel a
  smul_add := fun r a b => mul_add r a b
  add_smul := fun r s a => add_mul r s a
  mul_smul := fun r s a => mul_assoc r s a
  one_smul := fun a => one_mul a
  bracket_add_L := fun _ _ _ => (add_zero 0).symm
  bracket_add_R := fun _ _ _ => (add_zero 0).symm
  bracket_smul_L := fun r _ _ => (mul_zero r).symm
  bracket_smul_R := fun r _ _ => (mul_zero r).symm
  bracket_self := fun _ => rfl
  jacobi := fun _ _ _ => by simp only [add_zero]

/-- The product filtration on `ℤ^ℕ`. -/
def seqF : SeparatedFilt seqL where
  inBall := sqBall
  zero_inBall := by
    intro k i _
    rfl
  neg_inBall := by
    intro k x hx i hi
    show -x i = 0
    rw [hx i hi, neg_zero]
  add_inBall := by
    intro k x y hx hy i hi
    show x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  mono := by
    intro j k x hjk hx i hi
    exact hx i (by omega)
  separated := by
    intro x hx
    funext i
    exact hx (i + 1) i (by omega)

/-- The discrete filtration on `ℤ`. -/
def intF : SeparatedFilt intL where
  inBall := fun k (x : ℤ) => k = 0 ∨ x = 0
  zero_inBall := fun _ => Or.inr rfl
  neg_inBall := by
    intro k x hx
    rcases hx with hk | hx
    · exact Or.inl hk
    · right
      rw [hx]
      exact neg_zero
  add_inBall := by
    intro k x y hx hy
    rcases hx with hk | hx
    · exact Or.inl hk
    rcases hy with hk | hy
    · exact Or.inl hk
    right
    rw [hx, hy]
    exact add_zero 0
  mono := by
    intro j k x hjk hx
    rcases hx with hk | hx
    · left
      omega
    · exact Or.inr hx
  separated := by
    intro x hx
    rcases hx 1 with h | h
    · omega
    · exact h

/-- Finitely supported sequences: a dense proper Lie subalgebra. -/
def Asub : LieSubalg seqL where
  mem := sqFin
  zero_mem := ⟨0, fun _ _ => rfl⟩
  add_mem := by
    intro x y hx hy
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N2, hN2⟩ := hy
    refine ⟨max N N2, fun i hi => ?_⟩
    show x i + y i = 0
    rw [hN i (by omega), hN2 i (by omega), add_zero]
  neg_mem := by
    intro x hx
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun i hi => ?_⟩
    show -x i = 0
    rw [hN i hi, neg_zero]
  smul_mem := by
    intro r x hx
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun i hi => ?_⟩
    show r * x i = 0
    rw [hN i hi, mul_zero]
  bracket_mem := by
    intro x y _ _
    exact ⟨0, fun _ _ => rfl⟩

theorem part6 : ∃ (L1 L2 : LieAlg Int) (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2)
      (A : LieSubalg L1) (e : Nat → L1.carrier) (u : L2.carrier),
      IsDense F1 A.mem ∧ (∃ x, ¬ A.mem x) ∧ u ≠ L2.zero ∧ (∀ n, A.mem (e n)) ∧
      ¬ ∃ ψ : L1.carrier → L2.carrier, IsCont F1 F2 ψ ∧ ∀ n, ψ (e n) = u := by
  refine ⟨seqL, intL, seqF, intF, Asub, eSeq, (1 : ℤ), ?_, ⟨sqOne, ?_⟩, ?_, ?_, ?_⟩
  · intro x k
    refine ⟨sqTrunc x k, ⟨k, fun i hi => ?_⟩, fun i hi => ?_⟩
    · have hn : ¬ i < k := by omega
      show (if i < k then x i else 0) = 0
      rw [if_neg hn]
    · show x i + -(if i < k then x i else 0) = 0
      rw [if_pos hi, add_neg_cancel]
  · rintro ⟨N, hN⟩
    have h : (1 : ℤ) = 0 := hN N (Nat.le_refl N)
    omega
  · show (1 : ℤ) ≠ 0
    omega
  · intro n
    refine ⟨n + 1, fun i hi => ?_⟩
    have hne : ¬ i = n := by omega
    show (if i = n then (1 : ℤ) else 0) = 0
    rw [if_neg hne]
  · rintro ⟨ψ, hc, he⟩
    obtain ⟨m, hm⟩ := hc 1
    have hball : sqBall m (eSeq m) := by
      intro i hi
      have hne : ¬ i = m := by omega
      show (if i = m then (1 : ℤ) else 0) = 0
      rw [if_neg hne]
    have h1 := hm (eSeq m) hball
    rw [he m] at h1
    rcases h1 with h | h
    · omega
    · omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_198968.main :=
  ⟨@Sol.part1, @Sol.part2, @Sol.part3, Sol.part4, @Sol.part5, Sol.part6⟩
