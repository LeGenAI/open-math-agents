import OMAStatements.S_mo_99687
import Mathlib

namespace Sol

open OMA.S_mo_99687 Finset

/-- The ring structure carried by a g-DGA. -/
instance gRing (A : GDGA) : Ring A.Carrier :=
  @Ring.ofMinimalAxioms A.Carrier ⟨A.add⟩ ⟨A.mul⟩ ⟨A.neg⟩ ⟨A.zero⟩ ⟨A.one⟩
    A.add_assoc A.zero_add (fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a))
    A.mul_assoc A.one_mul A.mul_one A.left_distrib A.right_distrib

/-- `d` as an additive map. -/
def dH (A : GDGA) : A.Carrier →+ A.Carrier := AddMonoidHom.mk' A.d A.d_add

/-- `iota` as an additive map. -/
def iH (A : GDGA) : A.Carrier →+ A.Carrier := AddMonoidHom.mk' A.iota A.iota_add

/-- The Lie derivative as an additive map. -/
def lieH (A : GDGA) : A.Carrier →+ A.Carrier := (dH A).comp (iH A) + (iH A).comp (dH A)

section Algebra

variable {A : GDGA}

theorem e_add (a b : A.Carrier) : A.add a b = a + b := rfl
theorem e_mul (a b : A.Carrier) : A.mul a b = a * b := rfl
theorem e_zero : A.zero = (0 : A.Carrier) := rfl
theorem e_one : A.one = (1 : A.Carrier) := rfl
theorem e_sub (a b : A.Carrier) : gsub A a b = a - b := (sub_eq_add_neg a b).symm

theorem d_add (a b : A.Carrier) : A.d (a + b) = A.d a + A.d b := A.d_add a b
theorem d_zero : A.d (0 : A.Carrier) = 0 := map_zero (dH A)
theorem d_neg (a : A.Carrier) : A.d (-a) = -A.d a := map_neg (dH A) a
theorem d_sub (a b : A.Carrier) : A.d (a - b) = A.d a - A.d b := map_sub (dH A) a b
theorem d_sum (s : Finset ℕ) (f : ℕ → A.Carrier) :
    A.d (∑ k ∈ s, f k) = ∑ k ∈ s, A.d (f k) := map_sum (dH A) f s

theorem i_add (a b : A.Carrier) : A.iota (a + b) = A.iota a + A.iota b := A.iota_add a b
theorem i_zero : A.iota (0 : A.Carrier) = 0 := map_zero (iH A)
theorem i_neg (a : A.Carrier) : A.iota (-a) = -A.iota a := map_neg (iH A) a
theorem i_sub (a b : A.Carrier) : A.iota (a - b) = A.iota a - A.iota b := map_sub (iH A) a b
theorem i_sum (s : Finset ℕ) (f : ℕ → A.Carrier) :
    A.iota (∑ k ∈ s, f k) = ∑ k ∈ s, A.iota (f k) := map_sum (iH A) f s

theorem l_apply (a : A.Carrier) : lieH A a = A.d (A.iota a) + A.iota (A.d a) := rfl
theorem l_zero : lieH A (0 : A.Carrier) = 0 := map_zero (lieH A)
theorem l_sub (a b : A.Carrier) : lieH A (a - b) = lieH A a - lieH A b := map_sub (lieH A) a b
theorem l_sum (s : Finset ℕ) (f : ℕ → A.Carrier) :
    lieH A (∑ k ∈ s, f k) = ∑ k ∈ s, lieH A (f k) := map_sum (lieH A) f s

theorem d_d (a : A.Carrier) : A.d (A.d a) = 0 := A.d_d a
theorem d_mul (a b : A.Carrier) : A.d (a * b) = A.d a * b + A.eps a * A.d b := A.d_leibniz a b
theorem i_i (a : A.Carrier) : A.iota (A.iota a) = 0 := A.iota_iota a
theorem i_mul (a b : A.Carrier) : A.iota (a * b) = A.iota a * b + A.eps a * A.iota b :=
  A.iota_leibniz a b
theorem ep_d (a : A.Carrier) : A.eps (A.d a) = -A.d (A.eps a) := A.eps_d a
theorem ep_i (a : A.Carrier) : A.eps (A.iota a) = -A.iota (A.eps a) := A.eps_iota a
theorem ep_ep (a : A.Carrier) : A.eps (A.eps a) = a := A.eps_eps a
theorem ep_one : A.eps (1 : A.Carrier) = 1 := A.eps_one
theorem ev_comm (a b : A.Carrier) (h : A.eps a = a) : a * b = b * a := A.even_comm a b h

theorem d_one : A.d (1 : A.Carrier) = 0 := by
  have h := d_mul (1 : A.Carrier) 1
  simp only [mul_one, one_mul, ep_one] at h
  exact left_eq_add.1 h

theorem i_one : A.iota (1 : A.Carrier) = 0 := by
  have h := i_mul (1 : A.Carrier) 1
  simp only [mul_one, one_mul, ep_one] at h
  exact left_eq_add.1 h

theorem l_mul (a b : A.Carrier) : lieH A (a * b) = lieH A a * b + a * lieH A b := by
  simp only [l_apply, i_mul, d_mul, d_add, i_add, ep_i, ep_d, ep_ep]
  noncomm_ring

theorem gInv_iff (a : A.Carrier) : IsInv A a ↔ lieH A a = 0 := Iff.rfl

theorem gBasic_iff (a : A.Carrier) : IsBasic A a ↔ A.iota a = 0 ∧ IsInv A a := Iff.rfl

theorem inv_i_d {w : A.Carrier} (hw : IsInv A w) : A.iota (A.d w) = -A.d (A.iota w) := by
  have h : A.d (A.iota w) + A.iota (A.d w) = 0 := hw
  exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h)

theorem inv_d_i {w : A.Carrier} (hw : IsInv A w) : A.d (A.iota w) = -A.iota (A.d w) := by
  rw [inv_i_d hw, neg_neg]

theorem inv_d {w : A.Carrier} (hw : IsInv A w) : IsInv A (A.d w) := by
  rw [gInv_iff, l_apply, d_d, i_zero, add_zero, inv_i_d hw, d_neg, d_d, neg_zero]

theorem inv_i {w : A.Carrier} (hw : IsInv A w) : IsInv A (A.iota w) := by
  rw [gInv_iff, l_apply, i_i, d_zero, zero_add, inv_d_i hw, i_neg, i_i, neg_zero]

theorem bas_d {w : A.Carrier} (hw : IsBasic A w) : IsBasic A (A.d w) := by
  obtain ⟨h1, h2⟩ := (gBasic_iff w).1 hw
  refine (gBasic_iff _).2 ⟨?_, inv_d h2⟩
  rw [inv_i_d h2, h1, d_zero, neg_zero]

theorem bas_mul {a b : A.Carrier} (ha : IsBasic A a) (hb : IsBasic A b) : IsBasic A (a * b) := by
  obtain ⟨ha1, ha2⟩ := (gBasic_iff a).1 ha
  obtain ⟨hb1, hb2⟩ := (gBasic_iff b).1 hb
  refine (gBasic_iff _).2 ⟨?_, (gInv_iff _).2 ?_⟩
  · rw [i_mul, ha1, hb1, zero_mul, mul_zero, add_zero]
  · rw [l_mul, (gInv_iff a).1 ha2, (gInv_iff b).1 hb2, zero_mul, mul_zero, add_zero]

theorem bas_one : IsBasic A (1 : A.Carrier) :=
  (gBasic_iff _).2 ⟨i_one, (gInv_iff _).2 (by rw [l_apply, i_one, d_one, d_zero, i_zero, add_zero])⟩

theorem bas_pow {a : A.Carrier} (ha : IsBasic A a) (n : ℕ) : IsBasic A (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact bas_one
  | succ n ih => rw [pow_succ]; exact bas_mul ih ha

theorem bas_sum (s : Finset ℕ) (f : ℕ → A.Carrier) (h : ∀ k ∈ s, IsBasic A (f k)) :
    IsBasic A (∑ k ∈ s, f k) := by
  refine (gBasic_iff _).2 ⟨?_, (gInv_iff _).2 ?_⟩
  · rw [i_sum]
    exact sum_eq_zero fun k hk => ((gBasic_iff _).1 (h k hk)).1
  · rw [l_sum]
    exact sum_eq_zero fun k hk => (gInv_iff _).1 ((gBasic_iff _).1 (h k hk)).2

theorem dFpow (θ : A.Carrier) (j : ℕ) : A.d (A.d θ ^ j) = 0 := by
  induction j with
  | zero => rw [pow_zero, d_one]
  | succ j ih => rw [pow_succ, d_mul, ih, d_d, zero_mul, mul_zero, add_zero]

/-! Sums, powers and coefficients -/

theorem sumNat_zero (f : ℕ → A.Carrier) : sumNat A 0 f = 0 := rfl
theorem sumNat_succ (n : ℕ) (f : ℕ → A.Carrier) : sumNat A (n + 1) f = sumNat A n f + f n := rfl

theorem sumNat_eq (n : ℕ) (f : ℕ → A.Carrier) : sumNat A n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rw [sumNat_zero, sum_range_zero]
  | succ n ih => rw [sumNat_succ, ih, sum_range_succ]

theorem powA_zero (a : A.Carrier) : powA A a 0 = 1 := rfl
theorem powA_succ (a : A.Carrier) (k : ℕ) : powA A a (k + 1) = powA A a k * a := rfl

theorem powA_eq (a : A.Carrier) (k : ℕ) : powA A a k = a ^ k := by
  induction k with
  | zero => rw [powA_zero, pow_zero]
  | succ k ih => rw [powA_succ, ih, pow_succ]

theorem horiz_eq (θ w : A.Carrier) : horiz A θ w = w - θ * A.iota w := by
  unfold horiz
  rw [e_sub, e_mul]

theorem cd_deg (p : Poly A) : (cartanDiff A p).deg = p.deg + 1 := rfl

theorem cd_zero (p : Poly A) : (cartanDiff A p).coeff 0 = A.d (p.coeff 0) := rfl

theorem cd_succ (p : Poly A) (k : ℕ) :
    (cartanDiff A p).coeff (k + 1) = A.d (p.coeff (k + 1)) - A.iota (p.coeff k) := by
  have h : (cartanDiff A p).coeff (k + 1) =
      gsub A (A.d (p.coeff (k + 1))) (A.iota (p.coeff k)) := rfl
  rw [h, e_sub]

theorem cd_succ2 (p : Poly A) (k : ℕ) :
    (cartanDiff A p).coeff (k + 2) = A.d (p.coeff (k + 2)) - A.iota (p.coeff (k + 1)) :=
  cd_succ p (k + 1)

theorem cd_one (p : Poly A) :
    (cartanDiff A p).coeff 1 = A.d (p.coeff 1) - A.iota (p.coeff 0) := cd_succ p 0

theorem cd_vanish (p : Poly A) (k : ℕ) (hk : p.deg ≤ k) : (cartanDiff A p).coeff (k + 1) = 0 := by
  rw [cd_succ, p.vanish (k + 1) (by omega), p.vanish k hk, e_zero, d_zero, i_zero, sub_zero]

theorem incl_zero (w : A.Carrier) : (cartanIncl A w).coeff 0 = w := rfl

theorem incl_succ (w : A.Carrier) (k : ℕ) : (cartanIncl A w).coeff (k + 1) = 0 := by
  show (if k + 1 = 0 then w else A.zero) = 0
  exact if_neg (show k + 1 ≠ 0 by omega)

theorem incl_one (w : A.Carrier) : (cartanIncl A w).coeff 1 = 0 := incl_succ w 0

theorem incl_succ2 (w : A.Carrier) (k : ℕ) : (cartanIncl A w).coeff (k + 2) = 0 := incl_succ w (k + 1)

theorem K_coeff (θ : A.Carrier) (p : Poly A) (m : ℕ) :
    (cartanHomotopy A θ p).coeff m = ∑ j ∈ range p.deg, θ * p.coeff (m + j + 1) * A.d θ ^ j := by
  show (if m < p.deg then _ else _) = _
  split_ifs with h
  · rw [sumNat_eq]
    refine sum_congr rfl fun j _ => ?_
    rw [powA_eq, e_mul, e_mul, Nat.add_right_comm m 1 j]
  · rw [e_zero]
    symm
    refine sum_eq_zero fun j _ => ?_
    rw [p.vanish (m + j + 1) (by omega), e_zero, mul_zero, zero_mul]

theorem K_coeff0 (θ : A.Carrier) (p : Poly A) :
    (cartanHomotopy A θ p).coeff 0 = ∑ j ∈ range p.deg, θ * p.coeff (j + 1) * A.d θ ^ j := by
  rw [K_coeff]
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]

theorem retract_eq (θ : A.Carrier) (p : Poly A) :
    cartanRetract A θ p = ∑ k ∈ range p.deg, (p.coeff k - θ * A.iota (p.coeff k)) * A.d θ ^ k := by
  unfold cartanRetract
  rw [sumNat_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [horiz_eq, powA_eq, e_mul]

/-! Parts (1) and (2) -/

theorem part1c (p : Poly A) (hp : IsInvPoly A p) : IsInvPoly A (cartanDiff A p) := by
  intro k
  match k with
  | 0 => rw [cd_zero]; exact inv_d (hp 0)
  | k + 1 =>
    rw [cd_succ, gInv_iff, l_sub, (gInv_iff _).1 (inv_d (hp (k + 1))),
      (gInv_iff _).1 (inv_i (hp k)), sub_zero]

theorem part1d (p : Poly A) (hp : IsInvPoly A p) (k : ℕ) :
    (cartanDiff A (cartanDiff A p)).coeff k = A.zero := by
  rw [e_zero]
  match k with
  | 0 => rw [cd_zero, cd_zero, d_d]
  | 1 =>
    rw [cd_one, cd_one, cd_zero, d_sub, d_d, inv_i_d (hp 0)]
    abel
  | k + 2 =>
    rw [cd_succ2, cd_succ2, cd_succ, d_sub, d_d, i_sub, i_i, inv_i_d (hp (k + 1))]
    abel

theorem part2 (w : A.Carrier) (hw : IsBasic A w) :
    IsInvPoly A (cartanIncl A w) ∧
      ∀ k : ℕ, (cartanDiff A (cartanIncl A w)).coeff k = (cartanIncl A (A.d w)).coeff k := by
  obtain ⟨h1, h2⟩ := (gBasic_iff w).1 hw
  refine ⟨fun k => ?_, fun k => ?_⟩
  · match k with
    | 0 => rw [incl_zero]; exact h2
    | k + 1 => rw [incl_succ]; exact (gInv_iff _).2 l_zero
  · match k with
    | 0 => rw [cd_zero, incl_zero, incl_zero]
    | 1 => rw [cd_one, incl_one, incl_one, incl_zero, h1, d_zero, sub_zero]
    | k + 2 => simp only [cd_succ2, incl_succ, incl_succ2, d_zero, i_zero, sub_zero]

/-! Part (3): the connection -/

variable {θ : A.Carrier}

theorem conn (h : IsConnection A θ) : A.eps θ = -θ ∧ A.iota θ = 1 ∧ IsInv A θ := h

theorem F_even (hθ : IsConnection A θ) : A.eps (A.d θ) = A.d θ := by
  obtain ⟨he, -, -⟩ := conn hθ
  rw [ep_d, he, d_neg, neg_neg]

theorem F_comm (hθ : IsConnection A θ) (x : A.Carrier) : A.d θ * x = x * A.d θ :=
  ev_comm _ _ (F_even hθ)

theorem F_basic (hθ : IsConnection A θ) : IsBasic A (A.d θ) := by
  obtain ⟨-, hi, hl⟩ := conn hθ
  refine (gBasic_iff _).2 ⟨?_, inv_d hl⟩
  rw [inv_i_d hl, hi, d_one, neg_zero]

theorem bas_h (hθ : IsConnection A θ) {w : A.Carrier} (hw : IsInv A w) :
    IsBasic A (w - θ * A.iota w) := by
  obtain ⟨he, hi, hl⟩ := conn hθ
  refine (gBasic_iff _).2 ⟨?_, (gInv_iff _).2 ?_⟩
  · rw [i_sub, i_mul, hi, he, i_i, one_mul, mul_zero, add_zero, sub_self]
  · rw [l_sub, l_mul, (gInv_iff θ).1 hl, (gInv_iff w).1 hw, (gInv_iff _).1 (inv_i hw)]
    simp only [zero_mul, mul_zero, add_zero, sub_zero]

theorem part3d (hθ : IsConnection A θ) (p : Poly A) (hp : IsInvPoly A p) :
    IsBasic A (cartanRetract A θ p) := by
  rw [retract_eq]
  exact bas_sum _ _ fun k _ => bas_mul (bas_h hθ (hp k)) (bas_pow (F_basic hθ) k)

/-- `(d P_k - θ ι d P_k) F^k`. -/
def gT (A : GDGA) (θ : A.Carrier) (p : Poly A) (k : ℕ) : A.Carrier :=
  (A.d (p.coeff k) - θ * A.iota (A.d (p.coeff k))) * A.d θ ^ k

/-- `ι P_k F^(k+1)`. -/
def rT (A : GDGA) (θ : A.Carrier) (p : Poly A) (k : ℕ) : A.Carrier :=
  A.iota (p.coeff k) * A.d θ ^ (k + 1)

theorem part3e (hθ : IsConnection A θ) (p : Poly A) (hp : IsInvPoly A p) :
    A.d (cartanRetract A θ p) = cartanRetract A θ (cartanDiff A p) := by
  obtain ⟨he, hi, hl⟩ := conn hθ
  have hL : ∀ k, A.d ((p.coeff k - θ * A.iota (p.coeff k)) * A.d θ ^ k) =
      gT A θ p k - rT A θ p k := by
    intro k
    unfold gT rT
    rw [d_mul, dFpow, mul_zero, add_zero, d_sub, d_mul, he, inv_d_i (hp k),
      F_comm hθ (A.iota (p.coeff k)), pow_succ']
    noncomm_ring
  have hT : ∀ k, ((cartanDiff A p).coeff (k + 1) - θ * A.iota ((cartanDiff A p).coeff (k + 1))) *
      A.d θ ^ (k + 1) = gT A θ p (k + 1) - rT A θ p k := by
    intro k
    unfold gT rT
    rw [cd_succ, i_sub, i_i, sub_zero]
    noncomm_ring
  have hT0 : ((cartanDiff A p).coeff 0 - θ * A.iota ((cartanDiff A p).coeff 0)) * A.d θ ^ 0 =
      gT A θ p 0 := by
    unfold gT
    rw [cd_zero]
  have hgD : gT A θ p p.deg = 0 := by
    unfold gT
    rw [p.vanish p.deg le_rfl, e_zero, d_zero, i_zero, mul_zero, sub_zero, zero_mul]
  have hsplit : ∑ k ∈ range p.deg, gT A θ p (k + 1) + gT A θ p 0 =
      ∑ k ∈ range p.deg, gT A θ p k := by
    rw [← sum_range_succ' (gT A θ p) p.deg, sum_range_succ, hgD, add_zero]
  rw [retract_eq, retract_eq, cd_deg, d_sum, sum_congr rfl fun k _ => hL k, sum_range_succ',
    sum_congr rfl fun k _ => hT k, hT0, sum_sub_distrib, sum_sub_distrib, ← hsplit]
  abel

theorem part3f (hθ : IsConnection A θ) (w : A.Carrier) (hw : IsBasic A w) :
    cartanRetract A θ (cartanIncl A w) = w := by
  have hb := (gBasic_iff w).1 hw
  have hdeg : (cartanIncl A w).deg = 1 := rfl
  rw [retract_eq, hdeg, sum_range_one, incl_zero, pow_zero, mul_one, hb.1, mul_zero, sub_zero]

theorem part3g (hθ : IsConnection A θ) (p : Poly A) (hp : IsInvPoly A p) :
    IsInvPoly A (cartanHomotopy A θ p) := by
  obtain ⟨-, -, hl⟩ := conn hθ
  have hF : ∀ j, lieH A (A.d θ ^ j) = 0 := fun j =>
    (gInv_iff _).1 ((gBasic_iff _).1 (bas_pow (F_basic hθ) j)).2
  intro m
  rw [K_coeff, gInv_iff, l_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [l_mul, l_mul, (gInv_iff θ).1 hl, (gInv_iff _).1 (hp (m + j + 1)), hF]
  simp only [zero_mul, mul_zero, add_zero]

theorem dK_term (hθ : IsConnection A θ) (x : A.Carrier) (j : ℕ) :
    A.d (θ * x * A.d θ ^ j) = (A.d θ * x - θ * A.d x) * A.d θ ^ j := by
  obtain ⟨he, -, -⟩ := conn hθ
  rw [d_mul, dFpow, mul_zero, add_zero, d_mul, he]
  noncomm_ring

theorem iK_term (hθ : IsConnection A θ) (x : A.Carrier) (j : ℕ) :
    A.iota (θ * x * A.d θ ^ j) = (x - θ * A.iota x) * A.d θ ^ j := by
  obtain ⟨he, hi, -⟩ := conn hθ
  rw [i_mul, ((gBasic_iff _).1 (bas_pow (F_basic hθ) j)).1, mul_zero, add_zero, i_mul, hi, he,
    one_mul]
  noncomm_ring

theorem term_zero (hθ : IsConnection A θ) (u v : A.Carrier) (j : ℕ) :
    A.d (θ * u * A.d θ ^ j) + θ * (A.d u - A.iota v) * A.d θ ^ j =
      u * A.d θ ^ (j + 1) - θ * A.iota v * A.d θ ^ j := by
  rw [dK_term hθ, F_comm hθ u, pow_succ']
  noncomm_ring

theorem term_succ (hθ : IsConnection A θ) (u v : A.Carrier) (j : ℕ) :
    A.d (θ * u * A.d θ ^ j) - A.iota (θ * v * A.d θ ^ j) + θ * (A.d u - A.iota v) * A.d θ ^ j =
      u * A.d θ ^ (j + 1) - v * A.d θ ^ j := by
  rw [dK_term hθ, iK_term hθ, F_comm hθ u, pow_succ']
  noncomm_ring

/-- `P_k F^k`. -/
def aT (A : GDGA) (θ : A.Carrier) (p : Poly A) (k : ℕ) : A.Carrier := p.coeff k * A.d θ ^ k

/-- `θ ι P_k F^k`. -/
def bT (A : GDGA) (θ : A.Carrier) (p : Poly A) (k : ℕ) : A.Carrier :=
  θ * A.iota (p.coeff k) * A.d θ ^ k

/-- `P_(m+j+1) F^j`. -/
def cT (A : GDGA) (θ : A.Carrier) (p : Poly A) (m j : ℕ) : A.Carrier :=
  p.coeff (m + j + 1) * A.d θ ^ j

theorem hom0 (hθ : IsConnection A θ) (p : Poly A) :
    (cartanDiff A (cartanHomotopy A θ p)).coeff 0 + (cartanHomotopy A θ (cartanDiff A p)).coeff 0 =
      (cartanIncl A (cartanRetract A θ p)).coeff 0 - p.coeff 0 := by
  have hterm : ∀ j, A.d (θ * p.coeff (j + 1) * A.d θ ^ j) +
      θ * (cartanDiff A p).coeff (j + 1) * A.d θ ^ j = aT A θ p (j + 1) - bT A θ p j := by
    intro j
    unfold aT bT
    rw [cd_succ, term_zero hθ]
  have hab : ∀ k, (p.coeff k - θ * A.iota (p.coeff k)) * A.d θ ^ k =
      aT A θ p k - bT A θ p k := by
    intro k
    unfold aT bT
    rw [sub_mul]
  have haD : aT A θ p p.deg = 0 := by
    unfold aT
    rw [p.vanish p.deg le_rfl, e_zero, zero_mul]
  have ha0 : aT A θ p 0 = p.coeff 0 := by
    unfold aT
    rw [pow_zero, mul_one]
  have hsplit : ∑ k ∈ range p.deg, aT A θ p (k + 1) + aT A θ p 0 =
      ∑ k ∈ range p.deg, aT A θ p k := by
    rw [← sum_range_succ' (aT A θ p) p.deg, sum_range_succ, haD, add_zero]
  rw [cd_zero, K_coeff0, K_coeff0, cd_deg, sum_range_succ, cd_vanish p p.deg le_rfl, mul_zero,
    zero_mul, add_zero, d_sum, ← sum_add_distrib, sum_congr rfl fun j _ => hterm j, incl_zero,
    retract_eq, sum_congr rfl fun k _ => hab k, sum_sub_distrib, sum_sub_distrib, ← hsplit, ha0]
  abel

theorem homS (hθ : IsConnection A θ) (p : Poly A) (m : ℕ) :
    (cartanDiff A (cartanHomotopy A θ p)).coeff (m + 1) +
        (cartanHomotopy A θ (cartanDiff A p)).coeff (m + 1) =
      (cartanIncl A (cartanRetract A θ p)).coeff (m + 1) - p.coeff (m + 1) := by
  have hterm : ∀ j, A.d (θ * p.coeff (m + 1 + j + 1) * A.d θ ^ j) -
      A.iota (θ * p.coeff (m + j + 1) * A.d θ ^ j) +
      θ * (cartanDiff A p).coeff (m + 1 + j + 1) * A.d θ ^ j =
      cT A θ p m (j + 1) - cT A θ p m j := by
    intro j
    unfold cT
    rw [cd_succ, Nat.add_right_comm m 1 j, term_succ hθ,
      show m + (j + 1) + 1 = m + j + 1 + 1 by omega]
  have hcD : cT A θ p m p.deg = 0 := by
    unfold cT
    rw [p.vanish (m + p.deg + 1) (by omega), e_zero, zero_mul]
  have hc0 : cT A θ p m 0 = p.coeff (m + 1) := by
    unfold cT
    rw [Nat.add_zero, pow_zero, mul_one]
  rw [cd_succ, K_coeff, K_coeff, K_coeff, cd_deg, sum_range_succ,
    cd_vanish p (m + 1 + p.deg) (by omega), mul_zero, zero_mul, add_zero, d_sum, i_sum,
    ← sum_sub_distrib, ← sum_add_distrib, sum_congr rfl fun j _ => hterm j,
    sum_range_sub (cT A θ p m), hcD, hc0, incl_succ]

theorem part3h (hθ : IsConnection A θ) (p : Poly A) (m : ℕ) :
    A.add ((cartanDiff A (cartanHomotopy A θ p)).coeff m)
        ((cartanHomotopy A θ (cartanDiff A p)).coeff m) =
      gsub A ((cartanIncl A (cartanRetract A θ p)).coeff m) (p.coeff m) := by
  rw [e_add, e_sub]
  match m with
  | 0 => exact hom0 hθ p
  | m + 1 => exact homS hθ p m

end Algebra

/-! Part (4) -/

theorem u_one (A : GDGA) : (uPoly A).coeff 1 = A.one := rfl

theorem d_u (A : GDGA) (j : ℕ) : A.d ((uPoly A).coeff j) = 0 := by
  show A.d (if j = 1 then A.one else A.zero) = 0
  split_ifs
  · rw [e_one, d_one]
  · rw [e_zero, d_zero]

theorem part4 (A : GDGA) (hι : ∀ a : A.Carrier, A.iota a = A.zero)
    (hd : ∀ a : A.Carrier, A.d a ≠ A.one) :
    (¬ ∃ θ : A.Carrier, IsConnection A θ) ∧
      IsInvPoly A (uPoly A) ∧
      IsCartanCocycle A (uPoly A) ∧
      ∀ (w : A.Carrier) (q : Poly A),
        IsBasic A w → IsInvPoly A q →
        ¬ (∀ m : Nat, (uPoly A).coeff m =
            A.add ((cartanIncl A w).coeff m) ((cartanDiff A q).coeff m)) := by
  have hι' : ∀ a : A.Carrier, A.iota a = 0 := hι
  have hd' : ∀ a : A.Carrier, A.d a ≠ 1 := hd
  have hinv : ∀ a : A.Carrier, IsInv A a := fun a =>
    (gInv_iff a).2 (by rw [l_apply, hι', hι', d_zero, add_zero])
  refine ⟨?_, fun k => hinv _, fun k => ?_, ?_⟩
  · rintro ⟨θ, hθ⟩
    obtain ⟨-, hi, -⟩ := conn hθ
    rw [hι'] at hi
    exact hd' 0 (by rw [d_zero]; exact hi)
  · rw [e_zero]
    match k with
    | 0 => rw [cd_zero, d_u]
    | k + 1 => rw [cd_succ, d_u, hι', sub_zero]
  · intro w q _ _ h
    have h1 := h 1
    rw [u_one, cd_one, incl_one, hι', sub_zero, e_add, zero_add, e_one] at h1
    exact hd' _ h1.symm

/-- The point algebra over the integers: `d = ι = 0`, `ε = id`. -/
def pointAlg : GDGA where
  Carrier := ℤ
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  eps := fun a => a
  d := fun _ => 0
  iota := fun _ => 0
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  add_comm := fun a b => add_comm a b
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_one := fun a => mul_one a
  left_distrib := fun a b c => mul_add a b c
  right_distrib := fun a b c => add_mul a b c
  eps_add := fun _ _ => rfl
  eps_one := rfl
  eps_mul := fun _ _ => rfl
  eps_eps := fun _ => rfl
  even_comm := fun a b _ => mul_comm a b
  d_add := fun _ _ => by simp
  d_d := fun _ => rfl
  d_leibniz := fun _ _ => by simp
  eps_d := fun _ => by simp
  iota_add := fun _ _ => by simp
  iota_iota := fun _ => rfl
  iota_leibniz := fun _ _ => by simp
  eps_iota := fun _ => by simp

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_99687.main := by
  refine ⟨fun A => ⟨fun w hw => Sol.inv_d hw, fun w hw => Sol.bas_d hw,
      fun p hp => Sol.part1c p hp, fun p hp k => Sol.part1d p hp k⟩,
    fun A w hw => Sol.part2 w hw,
    fun A θ hθ => ⟨Sol.F_basic hθ, Sol.d_d θ, fun w hw => ?_, fun p hp => Sol.part3d hθ p hp,
      fun p hp => Sol.part3e hθ p hp, fun w hw => Sol.part3f hθ w hw,
      fun p hp => Sol.part3g hθ p hp, fun p _ m => Sol.part3h hθ p m⟩,
    fun A hι hd => Sol.part4 A hι hd,
    ⟨Sol.pointAlg, fun _ => rfl, fun _ => by show (0 : ℤ) ≠ 1; decide⟩⟩
  rw [Sol.horiz_eq]
  exact Sol.bas_h hθ hw
