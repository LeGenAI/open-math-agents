import OMAStatements.S_mo_480954
import Mathlib

namespace Sol

open OMA.S_mo_480954

/-! The structure `AbGrp` as a Mathlib additive commutative group -/

def abInst (G : AbGrp) : AddCommGroup G.Carrier :=
  letI iZ : Zero G.Carrier := ⟨G.zero⟩
  letI iA : Add G.Carrier := ⟨G.add⟩
  letI iN : Neg G.Carrier := ⟨G.neg⟩
  { add := G.add
    zero := G.zero
    neg := G.neg
    add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := G.add_left_neg
    add_comm := G.add_comm }

lemma ab_sub_self (G : AbGrp) (a : G.Carrier) : abSub G a a = G.zero := by
  letI := abInst G
  show a - a = 0
  exact sub_self a

lemma ab_eq_of_sub {G : AbGrp} {a b : G.Carrier} (h : abSub G a b = G.zero) : a = b := by
  letI := abInst G
  exact sub_eq_zero.mp (show a - b = 0 from h)

lemma ab_sub_add_cancel (G : AbGrp) (a b : G.Carrier) : G.add (abSub G a b) b = a := by
  letI := abInst G
  show a - b + b = a
  exact sub_add_cancel a b

lemma ab_sub_zero (G : AbGrp) (a : G.Carrier) : abSub G a G.zero = a := by
  letI := abInst G
  show a - 0 = a
  exact sub_zero a

lemma ab_neg_sub (G : AbGrp) (a b : G.Carrier) : G.neg (abSub G a b) = abSub G b a := by
  letI := abInst G
  show -(a - b) = b - a
  first
    | exact neg_sub a b
    | abel

lemma ab_sub_add_sub (G : AbGrp) (a b c : G.Carrier) :
    G.add (abSub G a b) (abSub G b c) = abSub G a c := by
  letI := abInst G
  show a - b + (b - c) = a - c
  first
    | exact sub_add_sub_cancel a b c
    | abel

lemma ab_nsmul_zero (G : AbGrp) (n : ℕ) : abNsmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show G.add (abNsmul G k G.zero) G.zero = G.zero
    rw [ih]
    exact G.zero_add G.zero

lemma ab_nsmul_sub (G : AbGrp) (n : ℕ) (a b : G.Carrier) :
    abNsmul G n (abSub G a b) = abSub G (abNsmul G n a) (abNsmul G n b) := by
  letI := abInst G
  have e : ∀ x : G.Carrier, abNsmul G n x = n • x := by
    intro x
    induction n with
    | zero => rfl
    | succ k ih =>
      show G.add (abNsmul G k x) x = (k + 1) • x
      rw [ih, succ_nsmul]
      try rfl
  rw [e, e, e]
  show n • (a - b) = n • a - n • b
  first
    | exact nsmul_sub a b n
    | simp [nsmul_sub]

lemma hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  letI := abInst A
  letI := abInst B
  exact (AddMonoidHom.mk' f.toFun f.map_add).map_zero

lemma hom_sub {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (abSub A a b) = abSub B (f.toFun a) (f.toFun b) := by
  letI := abInst A
  letI := abInst B
  exact map_sub (AddMonoidHom.mk' f.toFun f.map_add) a b

lemma hom_nsmul {A B : AbGrp} (f : AbHom A B) (n : ℕ) (x : A.Carrier) :
    f.toFun (abNsmul A n x) = abNsmul B n (f.toFun x) := by
  induction n with
  | zero => exact hom_zero f
  | succ k ih =>
    show f.toFun (A.add (abNsmul A k x) x) = B.add (abNsmul B k (f.toFun x)) (f.toFun x)
    rw [f.map_add, ih]

lemma inj_zero {A B : AbGrp} {f : AbHom A B} (hf : IsInj f) {x : A.Carrier}
    (h : f.toFun x = B.zero) : x = A.zero :=
  hf x A.zero (by rw [h, hom_zero])

/-! Part 1: the five lemma -/

theorem five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGrp}
    {a1 : AbHom A1 A2} {a2 : AbHom A2 A3} {a3 : AbHom A3 A4} {a4 : AbHom A4 A5}
    {b1 : AbHom B1 B2} {b2 : AbHom B2 B3} {b3 : AbHom B3 B4} {b4 : AbHom B4 B5}
    {f1 : AbHom A1 B1} {f2 : AbHom A2 B2} {f3 : AbHom A3 B3} {f4 : AbHom A4 B4}
    {f5 : AbHom A5 B5}
    (ea1 : IsExactAt a1 a2) (ea2 : IsExactAt a2 a3) (ea3 : IsExactAt a3 a4)
    (eb1 : IsExactAt b1 b2) (eb2 : IsExactAt b2 b3) (eb3 : IsExactAt b3 b4)
    (s1 : ∀ x, f2.toFun (a1.toFun x) = b1.toFun (f1.toFun x))
    (s2 : ∀ x, f3.toFun (a2.toFun x) = b2.toFun (f2.toFun x))
    (s3 : ∀ x, f4.toFun (a3.toFun x) = b3.toFun (f3.toFun x))
    (s4 : ∀ x, f5.toFun (a4.toFun x) = b4.toFun (f4.toFun x))
    (h1 : IsSurj f1) (h2 : IsBij f2) (h4 : IsBij f4) (h5 : IsInj f5) : IsBij f3 := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply ab_eq_of_sub
    have hfd : f3.toFun (abSub A3 x y) = B3.zero := by
      rw [hom_sub, hxy, ab_sub_self]
    have h4d : a3.toFun (abSub A3 x y) = A4.zero := by
      apply inj_zero h4.1
      rw [s3, hfd, hom_zero]
    obtain ⟨c, hc⟩ := ea2.2 _ h4d
    have hb : b2.toFun (f2.toFun c) = B3.zero := by
      rw [← s2, hc, hfd]
    obtain ⟨e, he⟩ := eb1.2 _ hb
    obtain ⟨e', he'⟩ := h1 e
    have hce : a1.toFun e' = c := by
      apply h2.1
      rw [s1, he', he]
    rw [← hc, ← hce]
    exact ea1.1 e'
  · intro b
    obtain ⟨c, hc⟩ := h4.2 (b3.toFun b)
    have h5c : a4.toFun c = A5.zero := by
      apply inj_zero h5
      rw [s4, hc]
      exact eb3.1 b
    obtain ⟨a, ha⟩ := ea3.2 c h5c
    have hk : b3.toFun (abSub B3 b (f3.toFun a)) = B4.zero := by
      rw [hom_sub, ← s3, ha, hc, ab_sub_self]
    obtain ⟨e, he⟩ := eb2.2 _ hk
    obtain ⟨e', he'⟩ := h2.2 e
    refine ⟨A3.add (a2.toFun e') a, ?_⟩
    rw [f3.map_add, s2, he', he, ab_sub_add_cancel]

theorem torsBij_of_bij {A B : AbGrp} {f : AbHom A B} (hf : IsBij f) : IsTorsBij f := by
  refine ⟨fun x y _ _ h => hf.1 x y h, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := hf.2 y
  obtain ⟨n, hn, hny⟩ := hy
  refine ⟨x, ⟨n, hn, ?_⟩, hx⟩
  apply inj_zero hf.1
  rw [hom_nsmul, hx, hny]

/-! Part 2: graded pieces and the cuspidal example -/

theorem gr0_equiv (V : FilteredAbGrp) : Equivalence (Gr0Rel V) where
  refl a := by
    show V.F1 (abSub V.ambient a a)
    rw [ab_sub_self]
    exact V.F1_zero
  symm {a b} h := by
    show V.F1 (abSub V.ambient b a)
    rw [← ab_neg_sub]
    exact V.F1_neg _ h
  trans {a b c} h1 h2 := by
    show V.F1 (abSub V.ambient a c)
    rw [← ab_sub_add_sub V.ambient a b c]
    exact V.F1_add _ _ h1 h2

theorem gr0_lift (W V : FilteredAbGrp) (T : StrictFilteredHom W V) (hT : IsBij T.map) :
    ∃ (grMap : Gr0 W → Gr0 V),
      (∀ w, grMap (Quot.mk _ w) = Quot.mk _ (T.map.toFun w)) ∧
      (∀ x y, grMap x = grMap y → x = y) ∧
      (∀ y, ∃ x, grMap x = y) := by
  have resp : ∀ a b : W.ambient.Carrier, Gr0Rel W a b →
      Quot.mk (Gr0Rel V) (T.map.toFun a) = Quot.mk (Gr0Rel V) (T.map.toFun b) := by
    intro a b hab
    apply Quot.sound
    show V.F1 (abSub V.ambient (T.map.toFun a) (T.map.toFun b))
    rw [← hom_sub]
    exact T.pres_F1 _ hab
  refine ⟨Quot.lift (fun w => Quot.mk (Gr0Rel V) (T.map.toFun w)) resp,
    fun w => rfl, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    have h1 : Quot.mk (Gr0Rel V) (T.map.toFun a) = Quot.mk (Gr0Rel V) (T.map.toFun b) := hxy
    have h2 : Gr0Rel V (T.map.toFun a) (T.map.toFun b) :=
      (gr0_equiv V).eqvGen_iff.mp (Quot.eqvGen_exact h1)
    have h3 : V.F1 (T.map.toFun (abSub W.ambient a b)) := by
      rw [hom_sub]
      exact h2
    obtain ⟨w', hw', hTw⟩ := T.strict_F1 _ h3
    have hw : w' = abSub W.ambient a b := hT.1 _ _ hTw
    apply Quot.sound
    show W.F1 (abSub W.ambient a b)
    rw [← hw]
    exact hw'
  · intro y
    obtain ⟨v, rfl⟩ := Quot.exists_rep y
    obtain ⟨w, rfl⟩ := hT.2 v
    exact ⟨Quot.mk _ w, rfl⟩

def unitG : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

def zeroHom (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm

def idHom (A : AbGrp) : AbHom A A where
  toFun := fun a => a
  map_add := fun _ _ => rfl

theorem exact_unit : IsExactAt (zeroHom unitG unitG) (zeroHom unitG unitG) :=
  ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩

theorem bij_unit : IsBij (zeroHom unitG unitG) :=
  ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩

def counterE : ExpSeqMor where
  H1Z_Y := unitG
  H1O_Y := intAbGrp
  Pic_Y := intAbGrp
  H2Z_Y := unitG
  H2O_Y := unitG
  H2Os_Y := unitG
  H3Z_Y := unitG
  H3O_Y := unitG
  H1Z_X := unitG
  H1O_X := unitG
  Pic_X := unitG
  H2Z_X := unitG
  H2O_X := unitG
  H2Os_X := unitG
  H3Z_X := unitG
  H3O_X := unitG
  y1 := zeroHom unitG intAbGrp
  y2 := idHom intAbGrp
  y3 := zeroHom intAbGrp unitG
  y4 := zeroHom unitG unitG
  y5 := zeroHom unitG unitG
  y6 := zeroHom unitG unitG
  y7 := zeroHom unitG unitG
  x1 := zeroHom unitG unitG
  x2 := zeroHom unitG unitG
  x3 := zeroHom unitG unitG
  x4 := zeroHom unitG unitG
  x5 := zeroHom unitG unitG
  x6 := zeroHom unitG unitG
  x7 := zeroHom unitG unitG
  exY1 := ⟨fun _ => rfl, fun y hy => ⟨(), hy.symm⟩⟩
  exY2 := ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  exY3 := ⟨fun _ => rfl, fun _ _ => ⟨(0 : ℤ), rfl⟩⟩
  exY4 := exact_unit
  exY5 := exact_unit
  exY6 := exact_unit
  exX1 := exact_unit
  exX2 := exact_unit
  exX3 := exact_unit
  exX4 := exact_unit
  exX5 := exact_unit
  exX6 := exact_unit
  fH1Z := zeroHom unitG unitG
  fH1O := zeroHom intAbGrp unitG
  fPic := zeroHom intAbGrp unitG
  fH2Z := zeroHom unitG unitG
  fH2O := zeroHom unitG unitG
  fH2Os := zeroHom unitG unitG
  fH3Z := zeroHom unitG unitG
  fH3O := zeroHom unitG unitG
  sq1 := fun _ => rfl
  sq2 := fun _ => rfl
  sq3 := fun _ => rfl
  sq4 := fun _ => rfl
  sq5 := fun _ => rfl
  sq6 := fun _ => rfl
  sq7 := fun _ => rfl

theorem counterexample : ∃ E : ExpSeqMor,
    IsBij E.fH1Z ∧ IsBij E.fH2Z ∧ IsBij E.fH3Z ∧ ¬ IsInj E.fH1O ∧ ¬ IsInj E.fPic := by
  refine ⟨counterE, bij_unit, bij_unit, bij_unit, ?_, ?_⟩
  · intro h
    have h01 : (0 : ℤ) = 1 := h (0 : ℤ) (1 : ℤ) rfl
    exact absurd h01 (by norm_num)
  · intro h
    have h01 : (0 : ℤ) = 1 := h (0 : ℤ) (1 : ℤ) rfl
    exact absurd h01 (by norm_num)

/-! Part 3: mod-`n` bijectivity and the Kummer sequences -/

theorem modN_to_div {A B : AbGrp} (φ : AbHom A B) (n : ℕ) (h : IsModNBij φ n) :
    HasUniqNDivKerCoker φ n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hn => h1 x hn hx, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := h3 x ⟨B.zero, by rw [ab_nsmul_zero, hx]⟩
    have hny : abNsmul B n (φ.toFun y) = B.zero := by
      rw [← hom_nsmul, hy, hx]
    obtain ⟨z, hz, hzy⟩ := h2 _ hny
    refine ⟨abSub A y z, ?_, ?_⟩
    · rw [hom_sub, hzy, ab_sub_self]
    · rw [ab_nsmul_sub, hy, hz, ab_sub_zero]
  · rintro y ⟨a, ha⟩
    obtain ⟨a', ha'⟩ := h3 a ⟨y, ha.symm⟩
    have hk : abNsmul B n (abSub B y (φ.toFun a')) = B.zero := by
      rw [ab_nsmul_sub, ← hom_nsmul, ha', ha, ab_sub_self]
    obtain ⟨z, _, hz⟩ := h2 _ hk
    refine ⟨A.add z a', ?_⟩
    rw [φ.map_add, hz, ab_sub_add_cancel]
  · intro y
    obtain ⟨x, y', hy'⟩ := h4 y
    exact ⟨y', x, by rw [hy', ab_sub_add_cancel]⟩

theorem kummer {n : ℕ} (K : KummerMor n) (h1 : IsBij K.fUmod) (h2 : IsBij K.fH1mu)
    (h3 : IsBij K.fH2mu) (h4 : IsInj K.fBrTors) : IsModNBij K.fPic n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hfx
    obtain ⟨h, rfl⟩ := K.k1Y_surj_tors x hx
    have hq : K.qX1.toFun (K.fH1mu.toFun h) = K.Pic_X.zero := by
      rw [← K.sq1b]
      exact hfx
    obtain ⟨u', hu'⟩ := K.k1X_exact.2 _ hq
    obtain ⟨u, rfl⟩ := h1.2 u'
    have hu : K.iY1.toFun u = h := by
      apply h2.1
      rw [K.sq1a, hu']
    rw [← hu]
    exact K.k1Y_exact.1 u
  · intro y hy
    obtain ⟨h', rfl⟩ := K.k1X_surj_tors y hy
    obtain ⟨h, rfl⟩ := h2.2 h'
    exact ⟨K.qY1.toFun h, K.k1Y_im_tors h, K.sq1b h⟩
  · intro x hx
    apply (K.k2Y_ker x).mp
    apply inj_zero h3.1
    rw [K.sq2a]
    exact (K.k2X_ker _).mpr hx
  · intro b
    obtain ⟨h, hh⟩ := h3.2 (K.iX2.toFun b)
    have hq : K.qY2.toFun h = K.BrTors_Y.zero := by
      apply inj_zero h4
      rw [K.sq2b, hh]
      exact K.k2X_exact.1 b
    obtain ⟨a, ha⟩ := K.k2Y_exact.2 h hq
    refine ⟨a, (K.k2X_ker _).mp ?_⟩
    rw [hom_sub, ← K.sq2a, ha, hh, ab_sub_self]

/-! Part 4: the two characteristic-`p` examples -/

lemma int_nsmul (n : ℕ) (x : ℤ) : abNsmul intAbGrp n x = (n : ℤ) * x := by
  induction n with
  | zero =>
    show (0 : ℤ) = ((0 : ℕ) : ℤ) * x
    simp
  | succ k ih =>
    have e : abNsmul intAbGrp (k + 1) x = Int.add (abNsmul intAbGrp k x) x := rfl
    rw [e, ih]
    show (k : ℤ) * x + x = ((k + 1 : ℕ) : ℤ) * x
    push_cast
    ring

lemma prod_nsmul (A B : AbGrp) (n : ℕ) (z : A.Carrier × B.Carrier) :
    abNsmul (prodAbGrp A B) n z =
      ((abNsmul A n (Prod.fst z), abNsmul B n (Prod.snd z)) : A.Carrier × B.Carrier) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show (prodAbGrp A B).add (abNsmul (prodAbGrp A B) k z) z = _
    rw [ih]
    try rfl

lemma zmod_nsmul_val (p : ℕ) (hp : p ≥ 2) (n : ℕ) (x : Fin p) :
    Fin.val (abNsmul (zmodAbGrp p hp) n x) = (n * x.val) % p := by
  induction n with
  | zero =>
    show 0 = (0 * x.val) % p
    simp
  | succ k ih =>
    show (Fin.val (abNsmul (zmodAbGrp p hp) k x) + x.val) % p = ((k + 1) * x.val) % p
    rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

lemma zmod_tors (p n : ℕ) (hc : Nat.gcd n p = 1) (x : Fin p) (h : (n * x.val) % p = 0) :
    x.val = 0 := by
  have hd : p ∣ n * x.val := Nat.dvd_of_mod_eq_zero h
  have hc' : Nat.Coprime n p := hc
  have hcp : Nat.Coprime p n := Nat.Coprime.symm hc'
  exact Nat.eq_zero_of_dvd_of_lt (Nat.Coprime.dvd_of_dvd_mul_left hcp hd) x.isLt

lemma zmod_div (p n : ℕ) (hp : p ≥ 2) (hc : Nat.gcd n p = 1) (x : Fin p) :
    ∃ x' : Fin p, (n * x'.val) % p = x.val := by
  haveI : NeZero p := ⟨by omega⟩
  have hc' : Nat.Coprime n p := hc
  refine ⟨⟨(((n : ZMod p))⁻¹ * ((x.val : ℕ) : ZMod p)).val, ZMod.val_lt _⟩, ?_⟩
  show (n * (((n : ZMod p))⁻¹ * ((x.val : ℕ) : ZMod p)).val) % p = x.val
  have h1 : ((n * (((n : ZMod p))⁻¹ * ((x.val : ℕ) : ZMod p)).val : ℕ) : ZMod p) =
      ((x.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one n hc',
      one_mul]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt] at h2
  exact h2

lemma int_tors (n : ℕ) (hn : n > 0) (y : ℤ) (hy : abNsmul intAbGrp n y = intAbGrp.zero) :
    y = 0 := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hy' : (n : ℤ) * y = 0 := (int_nsmul n y).symm.trans hy
  exact (mul_eq_zero.mp hy').resolve_left hn0

theorem frob_modN (p : ℕ) :
    ∀ n : ℕ, n > 0 → Nat.gcd n p = 1 → IsModNBij (frobPicHom p) n := by
  intro n hn hc
  have hcop : IsCoprime (n : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x : ℤ) hx -
    exact int_tors n hn x hx
  · rintro (y : ℤ) hy
    have hy0 : y = 0 := int_tors n hn y hy
    refine ⟨(0 : ℤ), ab_nsmul_zero intAbGrp n, ?_⟩
    show (p : ℤ) * 0 = y
    rw [hy0]
    ring
  · rintro (x : ℤ) ⟨(y : ℤ), hy⟩
    have hy' : (n : ℤ) * y = (p : ℤ) * x := (int_nsmul n y).symm.trans hy
    have hd : (n : ℤ) ∣ (p : ℤ) * x := ⟨y, hy'.symm⟩
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left hd
    exact ⟨k, (int_nsmul n k).trans hk.symm⟩
  · rintro (y : ℤ)
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨v * y, u * y, ?_⟩
    refine (int_nsmul n (u * y)).trans ?_
    show (n : ℤ) * (u * y) = y - (p : ℤ) * (v * y)
    linear_combination y * huv

theorem frob_not_surj (p : ℕ) (hp : p ≥ 2) : ¬ IsSurj (frobPicHom p) := by
  intro h
  obtain ⟨(x : ℤ), hx⟩ := h (1 : ℤ)
  have hx' : (p : ℤ) * x = 1 := hx
  have hp' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hcase : x ≤ 0 ∨ 0 < x := by omega
  rcases hcase with h0 | h0
  · nlinarith
  · nlinarith

theorem cusp_modN (p : ℕ) (hp : p ≥ 2) :
    ∀ n : ℕ, n > 0 → Nat.gcd n p = 1 → IsModNBij (cuspPicHom p hp) n := by
  intro n hn hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz hm
    have hz' := (prod_nsmul intAbGrp (zmodAbGrp p hp) n z).symm.trans hz
    have h2 : Fin.val (abNsmul (zmodAbGrp p hp) n (Prod.snd z)) = 0 :=
      congrArg (fun w : ℤ × Fin p => Fin.val (Prod.snd w)) hz'
    have h3 : (n * Fin.val (Prod.snd z)) % p = 0 :=
      (zmod_nsmul_val p hp n (Prod.snd z)).symm.trans h2
    have hx0 := zmod_tors p n hc (Prod.snd z) h3
    apply Prod.ext
    · exact hm
    · exact Fin.ext hx0
  · rintro (y : ℤ) hy
    have hy0 : y = 0 := int_tors n hn y hy
    refine ⟨(prodAbGrp intAbGrp (zmodAbGrp p hp)).zero, ab_nsmul_zero _ _, ?_⟩
    show (0 : ℤ) = y
    exact hy0.symm
  · intro z hz
    obtain ⟨(k : ℤ), hk⟩ := hz
    have hk' : (n : ℤ) * k = Prod.fst z := (int_nsmul n k).symm.trans hk
    obtain ⟨x', hx'⟩ := zmod_div p n hp hc (Prod.snd z)
    refine ⟨((k, x') : ℤ × Fin p), ?_⟩
    refine (prod_nsmul intAbGrp (zmodAbGrp p hp) n ((k, x') : ℤ × Fin p)).trans ?_
    apply Prod.ext
    · exact (int_nsmul n k).trans hk'
    · apply Fin.ext
      exact (zmod_nsmul_val p hp n x').trans hx'
  · rintro (y : ℤ)
    refine ⟨((y, (zmodAbGrp p hp).zero) : ℤ × Fin p), intAbGrp.zero, ?_⟩
    exact (ab_nsmul_zero intAbGrp n).trans (ab_sub_self intAbGrp y).symm

theorem cusp_not_inj (p : ℕ) (hp : p ≥ 2) : ¬ IsInj (cuspPicHom p hp) := by
  intro h
  have h1 := h (((0 : ℤ), (⟨0, by omega⟩ : Fin p)) : ℤ × Fin p)
    (((0 : ℤ), (⟨1, by omega⟩ : Fin p)) : ℤ × Fin p) rfl
  have h2 : (0 : ℕ) = 1 := congrArg (fun w : ℤ × Fin p => Fin.val (Prod.snd w)) h1
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_480954.main := by
  refine ⟨fun E => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h1 h2 h4 h5
    exact Sol.five E.exY1 E.exY2 E.exY3 E.exX1 E.exX2 E.exX3 E.sq1 E.sq2 E.sq3 E.sq4
      h1 h2 h4 h5
  · intro h1 h2 h4 h5
    have hb := Sol.five E.exY4 E.exY5 E.exY6 E.exX4 E.exX5 E.exX6 E.sq4 E.sq5 E.sq6 E.sq7
      h1 h2 h4 h5
    exact ⟨hb, Sol.torsBij_of_bij hb⟩
  · intro W V T hT
    exact Sol.gr0_lift W V T hT
  · exact Sol.counterexample
  · intro A B φ n h
    exact Sol.modN_to_div φ n h
  · intro n K h1 h2 h3 h4
    have hm := Sol.kummer K h1 h2 h3 h4
    exact ⟨hm, Sol.modN_to_div _ n hm⟩
  · intro p hp
    exact ⟨Sol.frob_modN p, Sol.frob_not_surj p hp, Sol.cusp_modN p hp,
      Sol.cusp_not_inj p hp⟩
