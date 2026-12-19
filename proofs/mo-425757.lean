import OMAStatements.S_mo_425757
import Mathlib

namespace Sol

open OMA.S_mo_425757

-- The group W2

theorem W2ext {u v : W2} (h0 : u.1 = v.1) (h1 : u.2.1 = v.2.1) (h2 : u.2.2 = v.2.2) : u = v :=
  Prod.ext h0 (Prod.ext h1 h2)

theorem mulW2_assoc (u v w : W2) : mulW2 (mulW2 u v) w = mulW2 u (mulW2 v w) := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;> rcases w with ⟨_ | _, e, f⟩ <;>
    refine W2ext rfl ?_ ?_ <;> simp only [mulW2] <;> omega

theorem one_mulW2 (u : W2) : mulW2 (piW2 0 0) u = u := by
  rcases u with ⟨_ | _, a, b⟩ <;> refine W2ext rfl ?_ ?_ <;> simp only [mulW2, piW2] <;> omega

theorem mulW2_one (u : W2) : mulW2 u (piW2 0 0) = u := by
  rcases u with ⟨_ | _, a, b⟩ <;> refine W2ext rfl ?_ ?_ <;> simp only [mulW2, piW2] <;> omega

theorem invW2_mul (u : W2) : mulW2 (invW2 u) u = piW2 0 0 := by
  rcases u with ⟨_ | _, a, b⟩ <;> refine W2ext rfl ?_ ?_ <;>
    simp only [mulW2, invW2, piW2] <;> omega

theorem mul_invW2 (u : W2) : mulW2 u (invW2 u) = piW2 0 0 := by
  rcases u with ⟨_ | _, a, b⟩ <;> refine W2ext rfl ?_ ?_ <;>
    simp only [mulW2, invW2, piW2] <;> omega

theorem invW2_mulW2 (u v : W2) : invW2 (mulW2 u v) = mulW2 (invW2 v) (invW2 u) := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;>
    refine W2ext rfl ?_ ?_ <;> simp only [mulW2, invW2] <;> omega

theorem inv_mul_cancel_left' (u v : W2) : mulW2 (invW2 u) (mulW2 u v) = v := by
  rw [← mulW2_assoc, invW2_mul, one_mulW2]

theorem mul_inv_cancel_left' (u v : W2) : mulW2 u (mulW2 (invW2 u) v) = v := by
  rw [← mulW2_assoc, mul_invW2, one_mulW2]

theorem len_mul_le (u v : W2) : lenW2 (mulW2 u v) ≤ lenW2 u + lenW2 v := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;> simp only [mulW2, lenW2] <;> omega

theorem len_inv (u : W2) : lenW2 (invW2 u) = lenW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp only [invW2, lenW2] <;> omega

theorem len0_mul {w : W2} (hw : lenW2 w = 0) (u : W2) : lenW2 (mulW2 w u) = lenW2 u := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases u with ⟨_ | _, c, d⟩ <;>
    simp only [mulW2, lenW2] at hw ⊢ <;> omega

theorem detVal_mul (u v : W2) : detValW2 (mulW2 u v) = detValW2 u + detValW2 v := by
  rcases u with ⟨_ | _, a, b⟩ <;> rcases v with ⟨_ | _, c, d⟩ <;>
    simp only [mulW2, detValW2] <;> omega

theorem detVal_inv (u : W2) : detValW2 (invW2 u) = -detValW2 u := by
  rcases u with ⟨_ | _, a, b⟩ <;> simp only [invW2, detValW2] <;> omega

theorem desc_exists (w : W2) (h : lenW2 w ≠ 0) :
    lenW2 (mulW2 s1W2 w) < lenW2 w ∨ lenW2 (mulW2 s0W2 w) < lenW2 w := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp only [mulW2, lenW2, s1W2, s0W2] at h ⊢ <;> omega

theorem desc_excl (w : W2) (h1 : lenW2 (mulW2 s1W2 w) < lenW2 w)
    (h0 : lenW2 (mulW2 s0W2 w) < lenW2 w) : False := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp only [mulW2, lenW2, s1W2, s0W2] at h1 h0 <;> omega

abbrev IsS (s : W2) : Prop := s = s1W2 ∨ s = s0W2

theorem isS_s1 : IsS s1W2 := Or.inl rfl

theorem isS_s0 : IsS s0W2 := Or.inr rfl

theorem IsS.mul_self {s : W2} (hs : IsS s) : mulW2 s s = piW2 0 0 := by
  rcases hs with rfl | rfl <;> decide

theorem IsS.inv {s : W2} (hs : IsS s) : invW2 s = s := by
  rcases hs with rfl | rfl <;> decide

theorem IsS.len {s : W2} (hs : IsS s) : lenW2 s = 1 := by
  rcases hs with rfl | rfl <;> decide

theorem IsS.detVal {s : W2} (hs : IsS s) : detValW2 s = 0 := by
  rcases hs with rfl | rfl <;> decide

theorem IsS.mul_mul {s : W2} (hs : IsS s) (u : W2) : mulW2 s (mulW2 s u) = u := by
  rw [← mulW2_assoc, hs.mul_self, one_mulW2]

theorem IsS.len_left {s : W2} (hs : IsS s) (u : W2) :
    lenW2 (mulW2 s u) = lenW2 u + 1 ∨ lenW2 u = lenW2 (mulW2 s u) + 1 := by
  rcases hs with rfl | rfl <;> rcases u with ⟨_ | _, a, b⟩ <;>
    simp only [mulW2, lenW2, s1W2, s0W2] <;> omega

theorem IsS.len_right {s : W2} (hs : IsS s) (u : W2) :
    lenW2 (mulW2 u s) = lenW2 u + 1 ∨ lenW2 u = lenW2 (mulW2 u s) + 1 := by
  rcases hs with rfl | rfl <;> rcases u with ⟨_ | _, a, b⟩ <;>
    simp only [mulW2, lenW2, s1W2, s0W2] <;> omega

theorem IsS.ne_left {s : W2} (hs : IsS s) (u : W2) : mulW2 s u ≠ u := by
  intro h
  have h2 := hs.len_left u
  rw [h] at h2
  omega

theorem desc_choice (v : W2) (h : lenW2 v ≠ 0) : ∃ s, IsS s ∧ lenW2 (mulW2 s v) < lenW2 v := by
  rcases desc_exists v h with hd | hd
  · exact ⟨s1W2, isS_s1, hd⟩
  · exact ⟨s0W2, isS_s0, hd⟩

theorem len0_conj {w s : W2} (hw : lenW2 w = 0) (hs : IsS s) :
    IsS (mulW2 (mulW2 w s) (invW2 w)) := by
  rcases hs with rfl | rfl <;> rcases w with ⟨_ | _, a, b⟩ <;> simp only [lenW2] at hw
  · left
    refine W2ext rfl ?_ ?_ <;> simp only [mulW2, invW2, s1W2, s0W2] <;> omega
  · right
    refine W2ext rfl ?_ ?_ <;> simp only [mulW2, invW2, s1W2, s0W2] <;> omega
  · right
    refine W2ext rfl ?_ ?_ <;> simp only [mulW2, invW2, s1W2, s0W2] <;> omega
  · left
    refine W2ext rfl ?_ ?_ <;> simp only [mulW2, invW2, s1W2, s0W2] <;> omega

theorem conj_mul (w s v : W2) :
    mulW2 (mulW2 (mulW2 w s) (invW2 w)) (mulW2 w v) = mulW2 w (mulW2 s v) := by
  simp only [mulW2_assoc, inv_mul_cancel_left']

theorem inv_iff {s w x : W2} (hs : IsS s) : invW2 w = mulW2 x s ↔ invW2 (mulW2 s w) = x := by
  rw [invW2_mulW2, hs.inv]
  constructor
  · intro h
    rw [h, mulW2_assoc, hs.mul_self, mulW2_one]
  · intro h
    rw [← h, mulW2_assoc, hs.mul_self, mulW2_one]

theorem piW2_eq {a b c d : ℤ} (h1 : a = c) (h2 : b = d) : piW2 a b = piW2 c d := by
  rw [h1, h2]

-- Abstract monoid facts

theorem mon_step {M : Type*} [Monoid M] {S L X Y : M} (h1 : L * X = 1) (h2 : X * L = 1)
    (h3 : S * Y = 1) (h4 : Y * S = 1) : S * L * (X * Y) = 1 ∧ X * Y * (S * L) = 1 := by
  constructor
  · calc S * L * (X * Y) = S * (L * X) * Y := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h3]
  · calc X * Y * (S * L) = X * (Y * S) * L := by simp only [mul_assoc]
      _ = 1 := by rw [h4, mul_one, h2]

theorem key_wd {M : Type*} [Monoid M] {x y b bi d di : M} (hb1 : b * bi = 1) (hb2 : bi * b = 1)
    (hd1 : d * di = 1) (hd2 : di * d = 1) (hbd : b * d = d * b) (hxy : x * d = y * b) :
    x * bi = y * di := by
  have hc : b * di = di * b := by
    calc b * di = (di * d) * b * di := by rw [hd2, one_mul]
      _ = di * (d * b) * di := by simp only [mul_assoc]
      _ = di * (b * d) * di := by rw [hbd]
      _ = di * b * (d * di) := by simp only [mul_assoc]
      _ = di * b := by rw [hd1, mul_one]
  calc x * bi = x * (d * di) * bi := by rw [hd1, mul_one]
    _ = (x * d) * (di * bi) := by simp only [mul_assoc]
    _ = (y * b) * (di * bi) := by rw [hxy]
    _ = y * (b * di) * bi := by simp only [mul_assoc]
    _ = y * (di * b) * bi := by rw [hc]
    _ = y * di * (b * bi) := by simp only [mul_assoc]
    _ = y * di := by rw [hb1, mul_one]

theorem key_hom {M : Type*} [Monoid M] {x1 x2 x12 b1 bi1 b2 bi2 b12 bi12 : M}
    (h1 : b1 * bi1 = 1) (h1' : bi1 * b1 = 1) (h2' : bi2 * b2 = 1) (h12 : b12 * bi12 = 1)
    (hc : x2 * b1 = b1 * x2) (hx : x1 * x2 = x12) (hb : b2 * b1 = b12) :
    x1 * bi1 * (x2 * bi2) = x12 * bi12 := by
  have hc' : bi1 * x2 = x2 * bi1 := by
    calc bi1 * x2 = bi1 * x2 * (b1 * bi1) := by rw [h1, mul_one]
      _ = bi1 * (x2 * b1) * bi1 := by simp only [mul_assoc]
      _ = bi1 * (b1 * x2) * bi1 := by rw [hc]
      _ = (bi1 * b1) * x2 * bi1 := by simp only [mul_assoc]
      _ = x2 * bi1 := by rw [h1', one_mul]
  have hi : bi1 * bi2 = bi12 := by
    calc bi1 * bi2 = bi1 * bi2 * (b12 * bi12) := by rw [h12, mul_one]
      _ = bi1 * (bi2 * b2) * b1 * bi12 := by rw [← hb]; simp only [mul_assoc]
      _ = bi12 := by rw [h2', mul_one, h1', one_mul]
  calc x1 * bi1 * (x2 * bi2) = x1 * (bi1 * x2) * bi2 := by simp only [mul_assoc]
    _ = x1 * (x2 * bi1) * bi2 := by rw [hc']
    _ = (x1 * x2) * (bi1 * bi2) := by simp only [mul_assoc]
    _ = x12 * bi12 := by rw [hx, hi]

theorem mon_aux1 {M : Type*} [Monoid M] {a ai P Q : M} (h : a * ai = 1) (hPQ : P * Q = 1) :
    a * P * (Q * ai) = 1 := by
  calc a * P * (Q * ai) = a * (P * Q) * ai := by simp only [mul_assoc]
    _ = 1 := by rw [hPQ, mul_one, h]

theorem mon_aux2 {M : Type*} [Monoid M] {a ai P Q : M} (h : ai * a = 1) (hQP : Q * P = 1) :
    Q * ai * (a * P) = 1 := by
  calc Q * ai * (a * P) = Q * (ai * a) * P := by simp only [mul_assoc]
    _ = 1 := by rw [h, mul_one, hQP]

theorem mon_aux3 {M : Type*} [Monoid M] {P Q O Oi : M} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hO : O * Oi = 1) (hO' : Oi * O = 1) :
    1 * P * O * (Oi * Q) = 1 ∧ Oi * Q * (1 * P * O) = 1 := by
  constructor
  · calc 1 * P * O * (Oi * Q) = P * (O * Oi) * Q := by simp only [one_mul, mul_assoc]
      _ = 1 := by rw [hO, mul_one, hPQ]
  · calc Oi * Q * (1 * P * O) = Oi * (Q * P) * O := by simp only [one_mul, mul_assoc]
      _ = 1 := by rw [hQP, mul_one, hO']

theorem pow_mul_pow_eq_one {M : Type*} [Monoid M] {a b : M} (h : a * b = 1) :
    ∀ m : ℕ, a ^ m * b ^ m = 1
  | 0 => by simp
  | m + 1 => by
    calc a ^ (m + 1) * b ^ (m + 1) = a ^ m * (a * b) * b ^ m := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
      _ = 1 := by rw [h, mul_one, pow_mul_pow_eq_one h m]

-- Operators on functions W2 → R

variable {R : Type} [CommRing R]

def dlt (R : Type) [CommRing R] (x : W2) : W2 → R := fun u => if u = x then 1 else 0

def Ls (q : R) (s : W2) : Module.End R (W2 → R) where
  toFun := fun f u =>
    if lenW2 (mulW2 s u) < lenW2 u then (q - 1) * f u + f (mulW2 s u) else q * f (mulW2 s u)
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem Ls_apply (q : R) (s : W2) (f : W2 → R) (u : W2) :
    Ls q s f u = if lenW2 (mulW2 s u) < lenW2 u then (q - 1) * f u + f (mulW2 s u)
      else q * f (mulW2 s u) := rfl

theorem Ls_sq (q : R) {s : W2} (hs : IsS s) :
    Ls q s * Ls q s = (q - 1) • Ls q s + q • (1 : Module.End R (W2 → R)) := by
  apply LinearMap.ext
  intro f
  funext u
  have hl := hs.len_left u
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ls_apply, hs.mul_mul]
  split_ifs <;> first | ring1 | omega

theorem Ls_sq' (q : R) {s : W2} (hs : IsS s) (X : Module.End R (W2 → R)) :
    Ls q s * (Ls q s * X) = (q - 1) • (Ls q s * X) + q • X := by
  rw [← mul_assoc, Ls_sq q hs, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

theorem Ls_dlt_up (q : R) {s x : W2} (hs : IsS s) (hx : lenW2 x < lenW2 (mulW2 s x)) :
    Ls q s (dlt R x) = dlt R (mulW2 s x) := by
  funext u
  rw [Ls_apply]
  simp only [dlt]
  by_cases hu : u = mulW2 s x
  · subst hu
    have hne : mulW2 s x ≠ x := hs.ne_left x
    rw [hs.mul_mul, if_pos hx, if_neg hne, if_pos rfl, if_pos rfl]
    ring
  · have h1 : ¬ mulW2 s u = x := fun h => hu (by rw [← h, hs.mul_mul])
    rw [if_neg hu, if_neg h1]
    by_cases hux : u = x
    · have hc : ¬ lenW2 (mulW2 s u) < lenW2 u := by rw [hux]; omega
      rw [if_neg hc, mul_zero]
    · rw [if_neg hux]
      split_ifs <;> ring

def Lop (q : R) (w : W2) : Module.End R (W2 → R) :=
  if lenW2 w = 0 then LinearMap.funLeft R R (mulW2 (invW2 w))
  else if _ : lenW2 (mulW2 s1W2 w) < lenW2 w then Ls q s1W2 * Lop q (mulW2 s1W2 w)
  else if _ : lenW2 (mulW2 s0W2 w) < lenW2 w then Ls q s0W2 * Lop q (mulW2 s0W2 w)
  else 1
termination_by lenW2 w

theorem Lop_len0 (q : R) {w : W2} (hw : lenW2 w = 0) :
    Lop q w = LinearMap.funLeft R R (mulW2 (invW2 w)) := by
  rw [Lop, if_pos hw]

theorem Lop_desc (q : R) {s w : W2} (hs : IsS s) (hd : lenW2 (mulW2 s w) < lenW2 w) :
    Lop q w = Ls q s * Lop q (mulW2 s w) := by
  have hw : lenW2 w ≠ 0 := by omega
  rcases hs with rfl | rfl
  · rw [Lop, if_neg hw, dif_pos hd]
  · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => desc_excl w h hd
    rw [Lop, if_neg hw, dif_neg h1, dif_pos hd]

theorem Lop_one (q : R) : Lop q (piW2 0 0) = 1 := by
  have h : lenW2 (piW2 0 0) = 0 := by decide
  have h' : invW2 (piW2 0 0) = piW2 0 0 := by decide
  rw [Lop_len0 q h]
  apply LinearMap.ext
  intro f
  funext u
  simp only [LinearMap.funLeft_apply, Module.End.one_apply]
  rw [h', one_mulW2]

theorem Lop_s (q : R) {s : W2} (hs : IsS s) : Lop q s = Ls q s := by
  have hd : lenW2 (mulW2 s s) < lenW2 s := by
    rw [hs.mul_self, hs.len]
    decide
  rw [Lop_desc q hs hd, hs.mul_self, Lop_one, mul_one]

theorem conj_Ls (q : R) {w s : W2} (hw : lenW2 w = 0) (hs : IsS s) :
    Ls q (mulW2 (mulW2 w s) (invW2 w)) * Lop q w = Lop q w * Ls q s := by
  have hwi : lenW2 (invW2 w) = 0 := by rw [len_inv]; exact hw
  apply LinearMap.ext
  intro f
  funext u
  simp only [Module.End.mul_apply, Lop_len0 q hw, Ls_apply, LinearMap.funLeft_apply]
  have e1 : mulW2 (invW2 w) (mulW2 (mulW2 (mulW2 w s) (invW2 w)) u)
      = mulW2 s (mulW2 (invW2 w) u) := by
    simp only [mulW2_assoc, inv_mul_cancel_left']
  have e2 : lenW2 (mulW2 (mulW2 (mulW2 w s) (invW2 w)) u)
      = lenW2 (mulW2 s (mulW2 (invW2 w) u)) := by
    simp only [mulW2_assoc, len0_mul hw]
  have e3 : lenW2 u = lenW2 (mulW2 (invW2 w) u) := (len0_mul hwi u).symm
  rw [e1, e2, ← e3]

theorem Lop_len0_len0 (q : R) {w v : W2} (hw : lenW2 w = 0) (hv : lenW2 v = 0) :
    Lop q (mulW2 w v) = Lop q w * Lop q v := by
  have hwv : lenW2 (mulW2 w v) = 0 := by rw [len0_mul hw]; exact hv
  rw [Lop_len0 q hwv, Lop_len0 q hw, Lop_len0 q hv]
  apply LinearMap.ext
  intro f
  funext u
  simp only [Module.End.mul_apply, LinearMap.funLeft_apply, invW2_mulW2, mulW2_assoc]

theorem Lop_len0_mul_aux (q : R) {w : W2} (hw : lenW2 w = 0) :
    ∀ n : ℕ, ∀ v : W2, lenW2 v ≤ n → Lop q (mulW2 w v) = Lop q w * Lop q v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    exact Lop_len0_len0 q hw (by omega)
  | succ n ih =>
    intro v hv
    by_cases h0 : lenW2 v = 0
    · exact Lop_len0_len0 q hw h0
    · obtain ⟨s, hs, hd⟩ := desc_choice v h0
      have hs' : IsS (mulW2 (mulW2 w s) (invW2 w)) := len0_conj hw hs
      have e : mulW2 (mulW2 (mulW2 w s) (invW2 w)) (mulW2 w v) = mulW2 w (mulW2 s v) :=
        conj_mul w s v
      have hd' : lenW2 (mulW2 (mulW2 (mulW2 w s) (invW2 w)) (mulW2 w v)) < lenW2 (mulW2 w v) := by
        rw [e, len0_mul hw, len0_mul hw]
        exact hd
      have hsv : lenW2 (mulW2 s v) ≤ n := by omega
      rw [Lop_desc q hs' hd', e, ih (mulW2 s v) hsv, Lop_desc q hs hd, ← mul_assoc,
        conj_Ls q hw hs, mul_assoc]

theorem Lop_len0_mul (q : R) {w : W2} (hw : lenW2 w = 0) (v : W2) :
    Lop q (mulW2 w v) = Lop q w * Lop q v :=
  Lop_len0_mul_aux q hw _ v le_rfl

theorem Lop_mul_aux (q : R) : ∀ n : ℕ, ∀ u v : W2, lenW2 u ≤ n →
    lenW2 (mulW2 u v) = lenW2 u + lenW2 v → Lop q (mulW2 u v) = Lop q u * Lop q v := by
  intro n
  induction n with
  | zero =>
    intro u v hu _
    exact Lop_len0_mul q (by omega) v
  | succ n ih =>
    intro u v hu hl
    by_cases h0 : lenW2 u = 0
    · exact Lop_len0_mul q h0 v
    · obtain ⟨s, hs, hd⟩ := desc_choice u h0
      have h1 : lenW2 (mulW2 s u) + 1 = lenW2 u := by
        rcases hs.len_left u with h | h <;> omega
      have e : mulW2 s (mulW2 u v) = mulW2 (mulW2 s u) v := (mulW2_assoc s u v).symm
      have h2 := hs.len_left (mulW2 u v)
      rw [e] at h2
      have hle := len_mul_le (mulW2 s u) v
      have hl' : lenW2 (mulW2 (mulW2 s u) v) = lenW2 (mulW2 s u) + lenW2 v := by omega
      have hd' : lenW2 (mulW2 s (mulW2 u v)) < lenW2 (mulW2 u v) := by
        rw [e]
        omega
      have hsu : lenW2 (mulW2 s u) ≤ n := by omega
      rw [Lop_desc q hs hd', e, ih (mulW2 s u) v hsu hl', Lop_desc q hs hd, mul_assoc]

theorem Lop_mul (q : R) {u v : W2} (h : lenW2 (mulW2 u v) = lenW2 u + lenW2 v) :
    Lop q (mulW2 u v) = Lop q u * Lop q v :=
  Lop_mul_aux q _ u v le_rfl h

theorem Lop_dlt_len0 (q : R) {v : W2} (h0 : lenW2 v = 0) :
    Lop q v (dlt R (piW2 0 0)) = dlt R v := by
  rw [Lop_len0 q h0]
  funext u
  simp only [LinearMap.funLeft_apply, dlt]
  by_cases h : u = v
  · have h2 : mulW2 (invW2 v) u = piW2 0 0 := by rw [h, invW2_mul]
    rw [if_pos h2, if_pos h]
  · have h2 : ¬ mulW2 (invW2 v) u = piW2 0 0 := by
      intro h'
      apply h
      calc u = mulW2 v (mulW2 (invW2 v) u) := (mul_inv_cancel_left' v u).symm
        _ = v := by rw [h', mulW2_one]
    rw [if_neg h2, if_neg h]

theorem Lop_dlt_one_aux (q : R) :
    ∀ n : ℕ, ∀ v : W2, lenW2 v ≤ n → Lop q v (dlt R (piW2 0 0)) = dlt R v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    exact Lop_dlt_len0 q (by omega)
  | succ n ih =>
    intro v hv
    by_cases h0 : lenW2 v = 0
    · exact Lop_dlt_len0 q h0
    · obtain ⟨s, hs, hd⟩ := desc_choice v h0
      have hx : lenW2 (mulW2 s v) < lenW2 (mulW2 s (mulW2 s v)) := by
        rw [hs.mul_mul]
        exact hd
      have hsv : lenW2 (mulW2 s v) ≤ n := by omega
      rw [Lop_desc q hs hd, Module.End.mul_apply, ih (mulW2 s v) hsv, Ls_dlt_up q hs hx,
        hs.mul_mul]

theorem Lop_dlt_one (q : R) (v : W2) : Lop q v (dlt R (piW2 0 0)) = dlt R v :=
  Lop_dlt_one_aux q _ v le_rfl

theorem Lop_s_mul_desc (q : R) {s v : W2} (hs : IsS s) (hd : lenW2 (mulW2 s v) < lenW2 v) :
    Lop q s * Lop q v = (q - 1) • Lop q v + q • Lop q (mulW2 s v) := by
  rw [Lop_s q hs, Lop_desc q hs hd, Ls_sq' q hs]

theorem Lop_s_mul_asc (q : R) {s v : W2} (hs : IsS s) (hd : ¬ lenW2 (mulW2 s v) < lenW2 v) :
    Lop q s * Lop q v = Lop q (mulW2 s v) := by
  have hl : lenW2 (mulW2 s v) = lenW2 s + lenW2 v := by
    rw [hs.len]
    rcases hs.len_left v with h | h <;> omega
  exact (Lop_mul q hl).symm

theorem Lop_mul_Ls_asc (q : R) {s v : W2} (hs : IsS s) (h : lenW2 (mulW2 v s) = lenW2 v + 1) :
    Lop q v * Ls q s = Lop q (mulW2 v s) := by
  have hl : lenW2 (mulW2 v s) = lenW2 v + lenW2 s := by
    rw [hs.len]
    exact h
  rw [← Lop_s q hs, Lop_mul q hl]

theorem Lop_mul_Ls_desc (q : R) {s v : W2} (hs : IsS s) (hd : lenW2 (mulW2 v s) < lenW2 v) :
    Lop q v * Ls q s = (q - 1) • Lop q v + q • Lop q (mulW2 v s) := by
  have e : mulW2 (mulW2 v s) s = v := by rw [mulW2_assoc, hs.mul_self, mulW2_one]
  have hl : lenW2 (mulW2 (mulW2 v s) s) = lenW2 (mulW2 v s) + lenW2 s := by
    rw [e, hs.len]
    rcases hs.len_right v with h | h <;> omega
  have hv : Lop q v = Lop q (mulW2 v s) * Ls q s := by
    rw [← Lop_s q hs, ← Lop_mul q hl, e]
  rw [hv, mul_assoc, Ls_sq q hs, mul_add, mul_smul_comm, mul_smul_comm, mul_one]

theorem Lop_dom (q : R) {a1 b1 a2 b2 : ℤ} (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    Lop q (piW2 a1 b1) * Lop q (piW2 a2 b2) = Lop q (piW2 (a1 + a2) (b1 + b2)) := by
  have hl : lenW2 (mulW2 (piW2 a1 b1) (piW2 a2 b2)) = lenW2 (piW2 a1 b1) + lenW2 (piW2 a2 b2) := by
    simp only [mulW2, piW2, lenW2]
    omega
  have e : mulW2 (piW2 a1 b1) (piW2 a2 b2) = piW2 (a1 + a2) (b1 + b2) := rfl
  rw [← e, Lop_mul q hl]

theorem Ts_core (q qInv : R) (hq : q * qInv = 1) {s : W2} (hs : IsS s) :
    qInv • (Ls q s * Ls q s) + (-(qInv * (q - 1))) • Ls q s = 1 := by
  rw [Ls_sq q hs]
  apply LinearMap.ext
  intro f
  funext u
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (f u) * hq

theorem Ts_inv' (q qInv : R) (hq : q * qInv = 1) {s : W2} (hs : IsS s) :
    Ls q s * (qInv • Ls q s + (-(qInv * (q - 1))) • 1) = 1 ∧
    (qInv • Ls q s + (-(qInv * (q - 1))) • 1) * Ls q s = 1 := by
  constructor
  · rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    exact Ts_core q qInv hq hs
  · rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    exact Ts_core q qInv hq hs

-- Lists as operators

def Phi (q : R) (A : List (W2 × R)) : Module.End R (W2 → R) :=
  (A.map (fun wc => wc.2 • Lop q wc.1)).sum

theorem Phi_nil (q : R) : Phi q ([] : List (W2 × R)) = 0 := by
  simp only [Phi, List.map_nil, List.sum_nil]

theorem Phi_cons (q : R) (x : W2 × R) (A : List (W2 × R)) :
    Phi q (x :: A) = x.2 • Lop q x.1 + Phi q A := by
  simp only [Phi, List.map_cons, List.sum_cons]

theorem Phi_append (q : R) (A B : List (W2 × R)) : Phi q (A ++ B) = Phi q A + Phi q B := by
  induction A with
  | nil => simp only [List.nil_append, Phi_nil, zero_add]
  | cons x A ih => rw [List.cons_append, Phi_cons, Phi_cons, ih, add_assoc]

theorem Phi_Y (q qInv : R) {s : W2} (hs : IsS s) :
    Phi q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] = qInv • Ls q s + (-(qInv * (q - 1))) • 1 := by
  simp only [Phi_cons, Phi_nil, add_zero, Lop_one, Lop_s q hs]

theorem heckeEval_nil (u : W2) : heckeEval ([] : List (W2 × R)) u = 0 := by
  simp only [heckeEval, List.map_nil, List.sum_nil]

theorem heckeEval_cons (x : W2 × R) (A : List (W2 × R)) (u : W2) :
    heckeEval (x :: A) u = (if u = x.1 then x.2 else 0) + heckeEval A u := by
  simp only [heckeEval, List.map_cons, List.sum_cons]

theorem dlt_smul_apply (c : R) (x u : W2) : (c • dlt R x) u = if u = x then c else 0 := by
  simp only [Pi.smul_apply, dlt, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem heckeEval_eq_Phi (q : R) (A : List (W2 × R)) (u : W2) :
    heckeEval A u = Phi q A (dlt R (piW2 0 0)) u := by
  induction A with
  | nil =>
    rw [heckeEval_nil, Phi_nil, LinearMap.zero_apply, Pi.zero_apply]
  | cons x A ih =>
    rw [heckeEval_cons, ih, Phi_cons, LinearMap.add_apply, LinearMap.smul_apply, Lop_dlt_one,
      Pi.add_apply, dlt_smul_apply]

theorem heckeEval_eq_Phi_fun (q : R) (A : List (W2 × R)) :
    heckeEval A = Phi q A (dlt R (piW2 0 0)) := by
  funext u
  exact heckeEval_eq_Phi q A u

theorem heckeEval_congr (q : R) {A B : List (W2 × R)} (h : Phi q A = Phi q B) :
    heckeEval A = heckeEval B := by
  funext u
  rw [heckeEval_eq_Phi q A u, heckeEval_eq_Phi q B u, h]

theorem Phi_mapLeft (q : R) {w : W2} (hw : lenW2 w = 0) (B : List (W2 × R)) :
    Phi q (B.map (fun wc => (mulW2 w wc.1, wc.2))) = Lop q w * Phi q B := by
  induction B with
  | nil => simp only [List.map_nil, Phi_nil, mul_zero]
  | cons x B ih =>
    simp only [List.map_cons, Phi_cons, ih, Lop_len0_mul q hw, mul_add, mul_smul_comm]

theorem Phi_scale (q c : R) (B : List (W2 × R)) :
    Phi q (B.map (fun ud => (ud.1, c * ud.2))) = c • Phi q B := by
  induction B with
  | nil => simp only [List.map_nil, Phi_nil, smul_zero]
  | cons x B ih => simp only [List.map_cons, Phi_cons, ih, smul_add, mul_smul]

theorem Phi_mulS (q : R) {s : W2} (hs : IsS s) (B : List (W2 × R)) :
    Phi q (B.flatMap (fun wc =>
      if lenW2 (mulW2 s wc.1) < lenW2 wc.1 then
        [(wc.1, wc.2 * (q - 1)), (mulW2 s wc.1, wc.2 * q)]
      else [(mulW2 s wc.1, wc.2)])) = Lop q s * Phi q B := by
  induction B with
  | nil => simp only [List.flatMap_nil, Phi_nil, mul_zero]
  | cons x B ih =>
    simp only [List.flatMap_cons, Phi_append, ih, Phi_cons, mul_add, mul_smul_comm]
    by_cases hd : lenW2 (mulW2 s x.1) < lenW2 x.1
    · simp only [if_pos hd, Lop_s_mul_desc q hs hd, Phi_cons, Phi_nil, add_zero, smul_add,
        mul_smul]
    · simp only [if_neg hd, Lop_s_mul_asc q hs hd, Phi_cons, Phi_nil, add_zero]

theorem Phi_S1 (q : R) (B : List (W2 × R)) :
    Phi q (heckeMulS1 q B) = Lop q s1W2 * Phi q B :=
  Phi_mulS q isS_s1 B

theorem Phi_S0 (q : R) (B : List (W2 × R)) :
    Phi q (heckeMulS0 q B) = Lop q s0W2 * Phi q B :=
  Phi_mulS q isS_s0 B

theorem Phi_mulBasis_aux (q : R) : ∀ n : ℕ, ∀ (w : W2) (B : List (W2 × R)), lenW2 w ≤ n →
    Phi q (heckeMulBasis q w B) = Lop q w * Phi q B := by
  intro n
  induction n with
  | zero =>
    intro w B hw
    have h0 : lenW2 w = 0 := by omega
    rw [heckeMulBasis, if_pos h0]
    exact Phi_mapLeft q h0 B
  | succ n ih =>
    intro w B hw
    by_cases h0 : lenW2 w = 0
    · rw [heckeMulBasis, if_pos h0]
      exact Phi_mapLeft q h0 B
    · rcases desc_exists w h0 with hd | hd
      · have hn : lenW2 (mulW2 s1W2 w) ≤ n := by omega
        rw [heckeMulBasis, if_neg h0, dif_pos hd, Phi_S1, ih (mulW2 s1W2 w) B hn,
          Lop_desc q isS_s1 hd, Lop_s q isS_s1, mul_assoc]
      · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => desc_excl w h hd
        have hn : lenW2 (mulW2 s0W2 w) ≤ n := by omega
        rw [heckeMulBasis, if_neg h0, dif_neg h1, dif_pos hd, Phi_S0, ih (mulW2 s0W2 w) B hn,
          Lop_desc q isS_s0 hd, Lop_s q isS_s0, mul_assoc]

theorem Phi_mulBasis (q : R) (w : W2) (B : List (W2 × R)) :
    Phi q (heckeMulBasis q w B) = Lop q w * Phi q B :=
  Phi_mulBasis_aux q _ w B le_rfl

theorem Phi_heckeMul (q : R) (A B : List (W2 × R)) :
    Phi q (heckeMul q A B) = Phi q A * Phi q B := by
  induction A with
  | nil => simp only [heckeMul, List.flatMap_nil, Phi_nil, zero_mul]
  | cons x A ih =>
    have e : heckeMul q (x :: A) B =
        (heckeMulBasis q x.1 B).map (fun ud => (ud.1, x.2 * ud.2)) ++ heckeMul q A B := by
      simp only [heckeMul, List.flatMap_cons]
    rw [e, Phi_append, ih, Phi_scale, Phi_mulBasis q x.1 B, Phi_cons, add_mul, smul_mul_assoc]

-- Inverses

theorem inv_len0 (q qInv : R) {w : W2} (h0 : lenW2 w = 0) :
    Lop q w * Phi q (invBasis q qInv w) = 1 ∧ Phi q (invBasis q qInv w) * Lop q w = 1 := by
  rw [invBasis, if_pos h0]
  simp only [Phi_cons, Phi_nil, add_zero, one_smul]
  have hi : lenW2 (invW2 w) = 0 := by rw [len_inv]; exact h0
  constructor
  · rw [← Lop_len0_mul q h0, mul_invW2, Lop_one]
  · rw [← Lop_len0_mul q hi, invW2_mul, Lop_one]

theorem inv_step (q qInv : R) (hq : q * qInv = 1) {s w : W2} (hs : IsS s)
    (hd : lenW2 (mulW2 s w) < lenW2 w)
    (ih : Lop q (mulW2 s w) * Phi q (invBasis q qInv (mulW2 s w)) = 1 ∧
      Phi q (invBasis q qInv (mulW2 s w)) * Lop q (mulW2 s w) = 1) :
    Lop q w * Phi q (heckeMul q (invBasis q qInv (mulW2 s w))
      [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))]) = 1 ∧
    Phi q (heckeMul q (invBasis q qInv (mulW2 s w))
      [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))]) * Lop q w = 1 := by
  rw [Phi_heckeMul, Phi_Y q qInv hs, Lop_desc q hs hd]
  have hT := Ts_inv' q qInv hq hs
  exact mon_step ih.1 ih.2 hT.1 hT.2

theorem inv_aux (q qInv : R) (hq : q * qInv = 1) : ∀ n : ℕ, ∀ w : W2, lenW2 w ≤ n →
    Lop q w * Phi q (invBasis q qInv w) = 1 ∧ Phi q (invBasis q qInv w) * Lop q w = 1 := by
  intro n
  induction n with
  | zero =>
    intro w hw
    exact inv_len0 q qInv (by omega)
  | succ n ih =>
    intro w hw
    by_cases h0 : lenW2 w = 0
    · exact inv_len0 q qInv h0
    · rcases desc_exists w h0 with hd | hd
      · have hn : lenW2 (mulW2 s1W2 w) ≤ n := by omega
        rw [invBasis, if_neg h0, dif_pos hd]
        exact inv_step q qInv hq isS_s1 hd (ih (mulW2 s1W2 w) hn)
      · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => desc_excl w h hd
        have hn : lenW2 (mulW2 s0W2 w) ≤ n := by omega
        rw [invBasis, if_neg h0, dif_neg h1, dif_pos hd]
        exact inv_step q qInv hq isS_s0 hd (ih (mulW2 s0W2 w) hn)

theorem inv_full (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    Lop q w * Phi q (invBasis q qInv w) = 1 ∧ Phi q (invBasis q qInv w) * Lop q w = 1 :=
  inv_aux q qInv hq _ w le_rfl

-- Supports

theorem heckeEval_ne_zero {A : List (W2 × R)} {u : W2} (h : heckeEval A u ≠ 0) :
    ∃ x ∈ A, x.1 = u := by
  induction A with
  | nil => exact (h (heckeEval_nil u)).elim
  | cons x A ih =>
    rw [heckeEval_cons] at h
    by_cases hx : u = x.1
    · exact ⟨x, by simp, hx.symm⟩
    · rw [if_neg hx, zero_add] at h
      obtain ⟨y, hy, hyu⟩ := ih h
      exact ⟨y, by simp [hy], hyu⟩

theorem mem_mulS_support {q : R} {s : W2} (hs : IsS s) {B : List (W2 × R)} {x : W2 × R}
    (hx : x ∈ B.flatMap (fun wc =>
      if lenW2 (mulW2 s wc.1) < lenW2 wc.1 then
        [(wc.1, wc.2 * (q - 1)), (mulW2 s wc.1, wc.2 * q)]
      else [(mulW2 s wc.1, wc.2)])) :
    ∃ y ∈ B, lenW2 x.1 ≤ lenW2 y.1 + 1 ∧ detValW2 x.1 = detValW2 y.1 := by
  rw [List.mem_flatMap] at hx
  obtain ⟨y, hy, hx⟩ := hx
  refine ⟨y, hy, ?_⟩
  have h1 : lenW2 (mulW2 s y.1) ≤ lenW2 y.1 + 1 := by
    rcases hs.len_left y.1 with h | h <;> omega
  have h2 : detValW2 (mulW2 s y.1) = detValW2 y.1 := by
    rw [detVal_mul, hs.detVal, zero_add]
  split_ifs at hx
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨Nat.le_succ _, rfl⟩
    · exact ⟨h1, h2⟩
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨h1, h2⟩

theorem mulBasis_support_len0 (q : R) {w : W2} {B : List (W2 × R)} (h0 : lenW2 w = 0)
    {x : W2 × R} (hx : x ∈ heckeMulBasis q w B) :
    ∃ y ∈ B, lenW2 x.1 ≤ lenW2 w + lenW2 y.1 ∧ detValW2 x.1 = detValW2 w + detValW2 y.1 := by
  rw [heckeMulBasis, if_pos h0, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, len_mul_le _ _, detVal_mul _ _⟩

theorem mulBasis_support_step (q : R) {s w : W2} {B : List (W2 × R)} (hs : IsS s)
    (hd : lenW2 (mulW2 s w) < lenW2 w)
    (ih : ∀ x ∈ heckeMulBasis q (mulW2 s w) B, ∃ y ∈ B,
      lenW2 x.1 ≤ lenW2 (mulW2 s w) + lenW2 y.1 ∧
        detValW2 x.1 = detValW2 (mulW2 s w) + detValW2 y.1)
    {x : W2 × R} (hx : x ∈ (heckeMulBasis q (mulW2 s w) B).flatMap (fun wc =>
      if lenW2 (mulW2 s wc.1) < lenW2 wc.1 then
        [(wc.1, wc.2 * (q - 1)), (mulW2 s wc.1, wc.2 * q)]
      else [(mulW2 s wc.1, wc.2)])) :
    ∃ y ∈ B, lenW2 x.1 ≤ lenW2 w + lenW2 y.1 ∧ detValW2 x.1 = detValW2 w + detValW2 y.1 := by
  obtain ⟨z, hz, hzl, hzd⟩ := mem_mulS_support hs hx
  obtain ⟨y, hy, hyl, hyd⟩ := ih z hz
  have hl : lenW2 (mulW2 s w) + 1 = lenW2 w := by
    rcases hs.len_left w with h | h <;> omega
  have hdv : detValW2 (mulW2 s w) = detValW2 w := by
    rw [detVal_mul, hs.detVal, zero_add]
  exact ⟨y, hy, by omega, by omega⟩

theorem mulBasis_support (q : R) : ∀ n : ℕ, ∀ (w : W2) (B : List (W2 × R)), lenW2 w ≤ n →
    ∀ x ∈ heckeMulBasis q w B, ∃ y ∈ B,
      lenW2 x.1 ≤ lenW2 w + lenW2 y.1 ∧ detValW2 x.1 = detValW2 w + detValW2 y.1 := by
  intro n
  induction n with
  | zero =>
    intro w B hw x hx
    have h0 : lenW2 w = 0 := by omega
    exact mulBasis_support_len0 q h0 hx
  | succ n ih =>
    intro w B hw x hx
    by_cases h0 : lenW2 w = 0
    · exact mulBasis_support_len0 q h0 hx
    · rcases desc_exists w h0 with hd | hd
      · have hn : lenW2 (mulW2 s1W2 w) ≤ n := by omega
        rw [heckeMulBasis, if_neg h0, dif_pos hd] at hx
        exact mulBasis_support_step q isS_s1 hd (ih (mulW2 s1W2 w) B hn) hx
      · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => desc_excl w h hd
        have hn : lenW2 (mulW2 s0W2 w) ≤ n := by omega
        rw [heckeMulBasis, if_neg h0, dif_neg h1, dif_pos hd] at hx
        exact mulBasis_support_step q isS_s0 hd (ih (mulW2 s0W2 w) B hn) hx

theorem heckeMul_support (q : R) {A B : List (W2 × R)} {x : W2 × R} (hx : x ∈ heckeMul q A B) :
    ∃ a ∈ A, ∃ b ∈ B,
      lenW2 x.1 ≤ lenW2 a.1 + lenW2 b.1 ∧ detValW2 x.1 = detValW2 a.1 + detValW2 b.1 := by
  simp only [heckeMul, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨a, ha, z, hz, rfl⟩ := hx
  obtain ⟨b, hb, h1, h2⟩ := mulBasis_support q _ a.1 B le_rfl z hz
  exact ⟨a, ha, b, hb, h1, h2⟩

theorem len_one_le : lenW2 (piW2 0 0) ≤ 1 := by decide

theorem detVal_one : detValW2 (piW2 0 0) = 0 := by decide

theorem inv_support_len0 (q qInv : R) {w : W2} (h0 : lenW2 w = 0) {x : W2 × R}
    (hx : x ∈ invBasis q qInv w) : lenW2 x.1 ≤ lenW2 w ∧ detValW2 x.1 = -detValW2 w := by
  rw [invBasis, if_pos h0, List.mem_singleton] at hx
  subst hx
  exact ⟨(len_inv w).le, detVal_inv w⟩

theorem inv_support_step (q qInv : R) {s w : W2} (hs : IsS s) (hd : lenW2 (mulW2 s w) < lenW2 w)
    (ih : ∀ x ∈ invBasis q qInv (mulW2 s w),
      lenW2 x.1 ≤ lenW2 (mulW2 s w) ∧ detValW2 x.1 = -detValW2 (mulW2 s w))
    {x : W2 × R} (hx : x ∈ heckeMul q (invBasis q qInv (mulW2 s w))
      [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))]) :
    lenW2 x.1 ≤ lenW2 w ∧ detValW2 x.1 = -detValW2 w := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := heckeMul_support q hx
  obtain ⟨ha1, ha2⟩ := ih a ha
  have hb' : lenW2 b.1 ≤ 1 ∧ detValW2 b.1 = 0 := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hs.len.le, hs.detVal⟩
    · exact ⟨len_one_le, detVal_one⟩
  have hl : lenW2 (mulW2 s w) + 1 = lenW2 w := by
    rcases hs.len_left w with h | h <;> omega
  have hdv : detValW2 (mulW2 s w) = detValW2 w := by
    rw [detVal_mul, hs.detVal, zero_add]
  constructor <;> omega

theorem inv_support (q qInv : R) : ∀ n : ℕ, ∀ w : W2, lenW2 w ≤ n →
    ∀ x ∈ invBasis q qInv w, lenW2 x.1 ≤ lenW2 w ∧ detValW2 x.1 = -detValW2 w := by
  intro n
  induction n with
  | zero =>
    intro w hw x hx
    have h0 : lenW2 w = 0 := by omega
    exact inv_support_len0 q qInv h0 hx
  | succ n ih =>
    intro w hw x hx
    by_cases h0 : lenW2 w = 0
    · exact inv_support_len0 q qInv h0 hx
    · rcases desc_exists w h0 with hd | hd
      · have hn : lenW2 (mulW2 s1W2 w) ≤ n := by omega
        rw [invBasis, if_neg h0, dif_pos hd] at hx
        exact inv_support_step q qInv isS_s1 hd (ih (mulW2 s1W2 w) hn) hx
      · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => desc_excl w h hd
        have hn : lenW2 (mulW2 s0W2 w) ≤ n := by omega
        rw [invBasis, if_neg h0, dif_neg h1, dif_pos hd] at hx
        exact inv_support_step q qInv isS_s0 hd (ih (mulW2 s0W2 w) hn) hx

theorem support (q qInv : R) (w u : W2) (h : heckeEval (invBasis q qInv w) u ≠ 0) :
    lenW2 u ≤ lenW2 w ∧ detValW2 u = -detValW2 w := by
  obtain ⟨x, hx, rfl⟩ := heckeEval_ne_zero h
  exact inv_support q qInv _ w le_rfl x hx

-- Leading coefficient

theorem heckeEval_heckeMul_apply (q : R) (X Y : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q X Y) u =
      (X.map (fun x => x.2 * ((Lop q x.1 * Phi q Y) (dlt R (piW2 0 0))) u)).sum := by
  rw [heckeEval_eq_Phi q _ u, Phi_heckeMul]
  induction X with
  | nil =>
    simp only [Phi_nil, zero_mul, LinearMap.zero_apply, Pi.zero_apply, List.map_nil, List.sum_nil]
  | cons x X ih =>
    rw [Phi_cons, add_mul, smul_mul_assoc, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, List.map_cons, List.sum_cons]

theorem lead_term (q qInv : R) {s v t : W2} (hs : IsS s) (hvt : lenW2 v < lenW2 t) :
    ((Lop q v * Phi q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (dlt R (piW2 0 0))) t =
      if t = mulW2 v s then qInv else 0 := by
  have htv : ¬ t = v := by
    intro h
    rw [h] at hvt
    exact lt_irrefl _ hvt
  simp only [Phi_Y q qInv hs, mul_add, mul_smul_comm, mul_one, LinearMap.add_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Lop_dlt_one]
  rcases hs.len_right v with h | h
  · rw [Lop_mul_Ls_asc q hs h, Lop_dlt_one]
    simp only [dlt, if_neg htv, mul_ite, mul_one, mul_zero, add_zero]
  · have hd : lenW2 (mulW2 v s) < lenW2 v := by omega
    have hts : ¬ t = mulW2 v s := by
      intro h'
      rw [h'] at hvt
      omega
    rw [Lop_mul_Ls_desc q hs hd]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Lop_dlt_one, dlt, if_neg htv, if_neg hts, mul_zero, add_zero]

theorem lead_len0 (q qInv : R) {w : W2} (h0 : lenW2 w = 0) :
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w := by
  rw [invBasis, if_pos h0, h0, pow_zero]
  simp [heckeEval]

theorem lead_step (q qInv : R) {s w : W2} (hs : IsS s)
    (hd : lenW2 (mulW2 s w) < lenW2 w)
    (ih : heckeEval (invBasis q qInv (mulW2 s w)) (invW2 (mulW2 s w)) = qInv ^ lenW2 (mulW2 s w))
    (hsupp : ∀ x ∈ invBasis q qInv (mulW2 s w), lenW2 x.1 ≤ lenW2 (mulW2 s w)) :
    heckeEval (heckeMul q (invBasis q qInv (mulW2 s w))
      [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))]) (invW2 w) = qInv ^ lenW2 w := by
  rw [heckeEval_heckeMul_apply]
  have key : ∀ x ∈ invBasis q qInv (mulW2 s w),
      x.2 * ((Lop q x.1 * Phi q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))])
        (dlt R (piW2 0 0))) (invW2 w)
        = qInv * (if invW2 (mulW2 s w) = x.1 then x.2 else 0) := by
    intro x hx
    have hlt : lenW2 x.1 < lenW2 (invW2 w) := by
      rw [len_inv]
      exact lt_of_le_of_lt (hsupp x hx) hd
    rw [lead_term q qInv hs hlt]
    by_cases hc : invW2 (mulW2 s w) = x.1
    · rw [if_pos hc, if_pos ((inv_iff hs).2 hc)]
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((inv_iff hs).1 h))]
      ring
  rw [List.map_congr_left key, List.sum_map_mul_left]
  have e : (List.map (fun b : W2 × R => if invW2 (mulW2 s w) = b.1 then b.2 else 0)
      (invBasis q qInv (mulW2 s w))).sum = qInv ^ lenW2 (mulW2 s w) := ih
  have hl : lenW2 w = lenW2 (mulW2 s w) + 1 := by
    rcases hs.len_left w with h | h <;> omega
  rw [e, hl, pow_succ']

theorem lead_aux (q qInv : R) : ∀ n : ℕ, ∀ w : W2, lenW2 w ≤ n →
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have h0 : lenW2 w = 0 := by omega
    exact lead_len0 q qInv h0
  | succ n ih =>
    intro w hw
    by_cases h0 : lenW2 w = 0
    · exact lead_len0 q qInv h0
    · rcases desc_exists w h0 with hd | hd
      · have hn : lenW2 (mulW2 s1W2 w) ≤ n := by omega
        have hsupp : ∀ x ∈ invBasis q qInv (mulW2 s1W2 w), lenW2 x.1 ≤ lenW2 (mulW2 s1W2 w) :=
          fun x hx => (inv_support q qInv _ _ le_rfl x hx).1
        rw [invBasis, if_neg h0, dif_pos hd]
        exact lead_step q qInv isS_s1 hd (ih (mulW2 s1W2 w) hn) hsupp
      · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => desc_excl w h hd
        have hn : lenW2 (mulW2 s0W2 w) ≤ n := by omega
        have hsupp : ∀ x ∈ invBasis q qInv (mulW2 s0W2 w), lenW2 x.1 ≤ lenW2 (mulW2 s0W2 w) :=
          fun x hx => (inv_support q qInv _ _ le_rfl x hx).1
        rw [invBasis, if_neg h0, dif_neg h1, dif_pos hd]
        exact lead_step q qInv isS_s0 hd (ih (mulW2 s0W2 w) hn) hsupp

theorem lead (q qInv : R) (w : W2) :
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w :=
  lead_aux q qInv _ w le_rfl

-- The pieces of the main statement

theorem quad (q : R) {s : W2} (hs : IsS s) :
    heckeEval (heckeMul q [(s, 1)] [(s, 1)]) = heckeEval [(s, q - 1), (piW2 0 0, q)] := by
  apply heckeEval_congr q
  simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul, Lop_one, Lop_s q hs]
  exact Ls_sq q hs

theorem conjS (q : R) (s t : W2) (hs : IsS s) (ht : IsS t)
    (hst : mulW2 (mulW2 omW2 s) omInvW2 = t) :
    heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s, 1)]) [(omInvW2, 1)]) =
      heckeEval [(t, 1)] := by
  apply heckeEval_congr q
  simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul]
  have hw : lenW2 omW2 = 0 := by decide
  have hwi : lenW2 omInvW2 = 0 := by decide
  have hl : lenW2 (mulW2 (mulW2 omW2 s) omInvW2) = lenW2 (mulW2 omW2 s) + lenW2 omInvW2 := by
    rw [hst, ht.len, len0_mul hw, hs.len, hwi]
  rw [← Lop_len0_mul q hw, ← Lop_mul q hl, hst]

theorem lenAdd (q : R) {w1 w2 : W2} (h : lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2) :
    heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, 1)] := by
  apply heckeEval_congr q
  simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul]
  exact (Lop_mul q h).symm

theorem inv_eval (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    heckeEval (heckeMul q [(w, 1)] (invBasis q qInv w)) = heckeEval [(piW2 0 0, 1)] ∧
    heckeEval (heckeMul q (invBasis q qInv w) [(w, 1)]) = heckeEval [(piW2 0 0, 1)] := by
  have h := inv_full q qInv hq w
  constructor
  · apply heckeEval_congr q
    simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul, Lop_one]
    exact h.1
  · apply heckeEval_congr q
    simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul, Lop_one]
    exact h.2

theorem dom_eval (q : R) {a1 b1 a2 b2 : ℤ} (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)]) =
      heckeEval [(piW2 (a1 + a2) (b1 + b2), 1)] := by
  apply heckeEval_congr q
  simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul]
  exact Lop_dom q h1 h2

theorem part3b (q qInv : R) (hq : q * qInv = 1) {a1 b1 c1 d1 a2 b2 c2 d2 : ℤ}
    (h1 : b1 ≤ a1) (hd1 : d1 ≤ c1) (h2 : b2 ≤ a2) (hd2 : d2 ≤ c2)
    (e1 : a1 - c1 = a2 - c2) (e2 : b1 - d1 = b2 - d2) :
    heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) =
      heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))) := by
  apply heckeEval_congr q
  simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul]
  have i1 := inv_full q qInv hq (piW2 c1 d1)
  have i2 := inv_full q qInv hq (piW2 c2 d2)
  refine key_wd i1.1 i1.2 i2.1 i2.2 ?_ ?_
  · rw [Lop_dom q hd1 hd2, Lop_dom q hd2 hd1, add_comm c1 c2, add_comm d1 d2]
  · rw [Lop_dom q h1 hd2, Lop_dom q h2 hd1,
      piW2_eq (show a1 + c2 = a2 + c1 by omega) (show b1 + d2 = b2 + d1 by omega)]

theorem part3c (q qInv : R) (hq : q * qInv = 1) {a1 b1 c1 d1 a2 b2 c2 d2 : ℤ}
    (h1 : b1 ≤ a1) (hd1 : d1 ≤ c1) (h2 : b2 ≤ a2) (hd2 : d2 ≤ c2) :
    heckeEval
      (heckeMul q
        (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
        (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) =
      heckeEval
        (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
          (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))) := by
  apply heckeEval_congr q
  simp only [Phi_heckeMul, Phi_cons, Phi_nil, add_zero, one_smul]
  have i1 := inv_full q qInv hq (piW2 c1 d1)
  have i2 := inv_full q qInv hq (piW2 c2 d2)
  have i12 := inv_full q qInv hq (piW2 (c1 + c2) (d1 + d2))
  refine key_hom i1.1 i1.2 i2.2 i12.1 ?_ ?_ ?_
  · rw [Lop_dom q h2 hd1, Lop_dom q hd1 h2, add_comm a2 c1, add_comm b2 d1]
  · exact Lop_dom q h1 h2
  · rw [Lop_dom q hd2 hd1, add_comm c2 c1, add_comm d2 d1]

theorem part4b_op (q qInv : R) (hq : q * qInv = 1) :
    Lop q (piW2 1 0) * Phi q [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] = 1 := by
  have hw : lenW2 omW2 = 0 := by decide
  have e0 : mulW2 s1W2 (piW2 1 0) = omW2 := by decide
  have hd : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0) := by decide
  have e1 : mulW2 omW2 (piW2 (-1) 0) = s1W2 := by decide
  have e2 : mulW2 omW2 omInvW2 = piW2 0 0 := by decide
  have hc : -(1 - qInv) = -(qInv * (q - 1)) := by linear_combination hq
  rw [Lop_desc q isS_s1 hd, e0]
  simp only [Phi_cons, Phi_nil, add_zero, mul_add, mul_smul_comm, mul_assoc]
  rw [← Lop_len0_mul q hw, ← Lop_len0_mul q hw, e1, e2, Lop_one, mul_one, Lop_s q isS_s1, hc]
  exact Ts_core q qInv hq isS_s1

theorem part4a (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (invBasis q qInv (piW2 1 0)) =
      heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
  apply heckeEval_congr q
  have hT := part4b_op q qInv hq
  have hI := (inv_full q qInv hq (piW2 1 0)).2
  calc Phi q (invBasis q qInv (piW2 1 0))
      = Phi q (invBasis q qInv (piW2 1 0)) *
          (Lop q (piW2 1 0) * Phi q [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) := by
        rw [hT, mul_one]
    _ = Phi q (invBasis q qInv (piW2 1 0)) * Lop q (piW2 1 0) *
          Phi q [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
        rw [mul_assoc]
    _ = Phi q [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
        rw [hI, one_mul]

theorem part4b (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
      heckeEval [(piW2 0 0, (1 : R))] := by
  apply heckeEval_congr q
  have e : Phi q [(piW2 1 0, (1 : R))] = Lop q (piW2 1 0) := by
    simp only [Phi_cons, Phi_nil, add_zero, one_smul]
  have e' : Phi q [(piW2 0 0, (1 : R))] = 1 := by
    simp only [Phi_cons, Phi_nil, add_zero, one_smul, Lop_one]
  rw [Phi_heckeMul, e, e']
  exact part4b_op q qInv hq

theorem part4c (q qInv : R) (hq : q * qInv = 1) (c : R) :
    heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 = 1 - qInv := by
  have hw : lenW2 omW2 = 0 := by decide
  have e0 : mulW2 s1W2 (piW2 1 0) = omW2 := by decide
  have hd : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0) := by decide
  have hc1 : lenW2 (mulW2 s1W2 s1W2) < lenW2 s1W2 := by decide
  have e1 : mulW2 (invW2 omW2) s1W2 = piW2 (-1) 0 := by decide
  have e2 : mulW2 (invW2 omW2) (mulW2 s1W2 s1W2) = omInvW2 := by decide
  have n1 : ¬ (piW2 (-1) 0 = s1W2) := by decide
  have n2 : ¬ (omInvW2 = piW2 (-1) 0) := by decide
  have n3 : ¬ (omInvW2 = s1W2) := by decide
  have e : Phi q [(piW2 1 0, (1 : R))] = Lop q (piW2 1 0) := by
    simp only [Phi_cons, Phi_nil, add_zero, one_smul]
  rw [heckeEval_eq_Phi q _ s1W2, Phi_heckeMul, e, Module.End.mul_apply,
    ← heckeEval_eq_Phi_fun q, Lop_desc q isS_s1 hd, e0, Module.End.mul_apply, Ls_apply,
    if_pos hc1, Lop_len0 q hw]
  simp only [LinearMap.funLeft_apply]
  rw [e1, e2]
  simp only [heckeEval_cons, heckeEval_nil, n1, n2, n3, if_true, if_false, eq_self_iff_true,
    add_zero]
  linear_combination hq

theorem part4d (q qInv : R) (hq : q * qInv = 1) (hq1 : q ≠ 1) (c : R) :
    heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) ≠
      heckeEval [(piW2 0 0, (1 : R))] := by
  intro h
  have h1 := congrFun h s1W2
  rw [part4c q qInv hq c] at h1
  have n4 : ¬ (s1W2 = piW2 0 0) := by decide
  simp only [heckeEval_cons, heckeEval_nil, n4, if_false, add_zero] at h1
  exact hq1 (by linear_combination hq + q * h1)

-- General n and general rings

theorem domLenSum_add : ∀ (n : ℕ) (lam mu : Fin n → ℤ),
    domLenSum n (fun i => lam i + mu i) = domLenSum n lam + domLenSum n mu
  | 0, _, _ => by simp only [domLenSum, add_zero]
  | n + 1, lam, mu => by
    have ih := domLenSum_add n (fun i => lam i.succ) (fun i => mu i.succ)
    simp only [domLenSum, List.sum_ofFn]
    rw [ih]
    have h : ∀ i : Fin n, lam 0 + mu 0 - (lam i.succ + mu i.succ) =
        (lam 0 - lam i.succ) + (mu 0 - mu i.succ) := fun i => by ring
    simp only [h, Finset.sum_add_distrib]
    ring

theorem foldl_mul_eq {A : Type} [Ring A] (f : ℕ → A) :
    ∀ (l : List ℕ) (a : A), l.foldl (fun acc i => acc * f i) a = a * (l.map f).prod
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_mul_eq f l, List.map_cons, List.prod_cons, mul_assoc]

theorem word_inv {A : Type} [Ring A] (g gi : ℕ → A) (h1 : ∀ i, g i * gi i = 1)
    (h2 : ∀ i, gi i * g i = 1) :
    ∀ l : List ℕ, (l.map g).prod * (l.reverse.map gi).prod = 1 ∧
      (l.reverse.map gi).prod * (l.map g).prod = 1
  | [] => by simp
  | x :: l => by
    obtain ⟨ih1, ih2⟩ := word_inv g gi h1 h2 l
    have e1 : ((x :: l).map g).prod = g x * (l.map g).prod := by simp
    have e2 : ((x :: l).reverse.map gi).prod = (l.reverse.map gi).prod * gi x := by simp
    rw [e1, e2]
    exact ⟨mon_aux1 (h1 x) ih1, mon_aux2 (h2 x) ih2⟩

theorem word_main {A : Type} [Ring A] (q qInv : A) (gen : ℕ → A) (om omInv : A)
    (hq1 : ∀ x : A, q * x = x * q) (hq2 : ∀ x : A, qInv * x = x * qInv) (hq : q * qInv = 1)
    (ho1 : om * omInv = 1) (ho2 : omInv * om = 1)
    (hg : ∀ i : ℕ, gen i * gen i = (q - 1) * gen i + q) (word : List ℕ) (k : ℤ) :
    heckeWordProd gen om omInv word k * heckeWordInv q qInv gen om omInv word k = 1 ∧
    heckeWordInv q qInv gen om omInv word k * heckeWordProd gen om omInv word k = 1 := by
  have hqi : qInv * q = 1 := by
    rw [hq2]
    exact hq
  have hgq : ∀ i, gen i * (q - 1) = (q - 1) * gen i := by
    intro i
    rw [mul_sub, sub_mul, mul_one, one_mul, hq1]
  have g1 : ∀ i, gen i * (qInv * (gen i - (q - 1))) = 1 := by
    intro i
    rw [← mul_assoc, ← hq2 (gen i), mul_assoc, mul_sub, hg, hgq, add_sub_cancel_left, hqi]
  have g2 : ∀ i, qInv * (gen i - (q - 1)) * gen i = 1 := by
    intro i
    rw [mul_assoc, sub_mul, hg, add_sub_cancel_left, hqi]
  obtain ⟨w1, w2⟩ := word_inv gen (fun i => qInv * (gen i - (q - 1))) g1 g2 word
  rcases k with m | m
  · simp only [heckeWordProd, heckeWordInv]
    rw [foldl_mul_eq, foldl_mul_eq]
    exact mon_aux3 w1 w2 (pow_mul_pow_eq_one ho1 m) (pow_mul_pow_eq_one ho2 m)
  · simp only [heckeWordProd, heckeWordInv]
    rw [foldl_mul_eq, foldl_mul_eq]
    exact mon_aux3 w1 w2 (pow_mul_pow_eq_one ho2 (m + 1)) (pow_mul_pow_eq_one ho1 (m + 1))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_425757.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ q
    exact ⟨Sol.quad q Sol.isS_s1, Sol.quad q Sol.isS_s0,
      Sol.conjS q _ _ Sol.isS_s1 Sol.isS_s0 (by decide),
      Sol.conjS q _ _ Sol.isS_s0 Sol.isS_s1 (by decide),
      fun w1 w2 h => Sol.lenAdd q h⟩
  · intro R _ q qInv hq
    exact ⟨fun w => Sol.inv_eval q qInv hq w, fun w u h => Sol.support q qInv w u h,
      fun w => Sol.lead q qInv w⟩
  · intro R _ q qInv hq
    exact ⟨fun a1 b1 a2 b2 h1 h2 => Sol.dom_eval q h1 h2,
      fun a1 b1 c1 d1 a2 b2 c2 d2 h1 hd1 h2 hd2 e1 e2 =>
        Sol.part3b q qInv hq h1 hd1 h2 hd2 e1 e2,
      fun a1 b1 c1 d1 a2 b2 c2 d2 h1 hd1 h2 hd2 => Sol.part3c q qInv hq h1 hd1 h2 hd2⟩
  · intro R _ q qInv hq
    exact ⟨Sol.part4a q qInv hq, Sol.part4b q qInv hq, fun c => Sol.part4c q qInv hq c,
      fun hq1 c => Sol.part4d q qInv hq hq1 c⟩
  · exact Sol.domLenSum_add
  · intro A _ q qInv gen om omInv hq1 hq2 hq ho1 ho2 hg word k
    exact Sol.word_main q qInv gen om omInv hq1 hq2 hq ho1 ho2 hg word k
