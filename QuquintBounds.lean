import Mathlib

/-! Bounds for the Weyl fourth moment of two five-dimensional systems.
The Fourier phase is Mathlib's standard positive additive character on ZMod 5. -/
namespace QuquintBounds

open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

abbrev F := ZMod 5
abbrev G := F × F
abbrev State := G → ℂ

def dot (x y : G) : F := x.1 * y.1 + x.2 * y.2

def fourier (f : State) (v : G) : ℂ := ∑ x, f x * ZMod.stdAddChar (dot x v)

def power (ψ : State) (u v : G) : ℝ :=
  Complex.normSq (fourier (fun x => conj (ψ (x+u)) * ψ x) v)

def purity (ψ : State) : ℝ := (∑ u, ∑ v, (power ψ u v)^2) / 25

def normalized (ψ : State) : Prop := ∑ x, Complex.normSq (ψ x) = 1

private lemma orth1 (t : F) :
    ∑ i : F, ZMod.stdAddChar (t*i) = if t = 0 then (5 : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 5 h)

private lemma orth (x y : G) :
    ∑ v : G, ZMod.stdAddChar (dot x v - dot y v) = if x = y then (25 : ℂ) else 0 := by
  have split (v : G) : dot x v - dot y v =
      (x.1-y.1)*v.1 + (x.2-y.2)*v.2 := by unfold dot; ring
  simp only [split, AddChar.map_add_eq_mul, Fintype.sum_prod_type, ← Finset.mul_sum,
    orth1, ← Finset.sum_mul]
  by_cases h : x.1=y.1 <;> by_cases j : x.2=y.2 <;>
    norm_num [sub_eq_zero, Prod.ext_iff, h, j]

private lemma phase_pair (a b : F) :
    ZMod.stdAddChar a * conj (ZMod.stdAddChar b) = ZMod.stdAddChar (a-b) := by
  rw [AddChar.starComp_apply (by norm_num [ZMod.ringChar_zmod_n] : 0 < ringChar F),
    AddChar.inv_apply, sub_eq_add_neg, AddChar.map_add_eq_mul]

theorem parseval (f : State) :
    ∑ v, Complex.normSq (fourier f v) = 25 * ∑ x, Complex.normSq (f x) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, fourier, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun x _ => Finset.sum_comm ..))
  calc
    _ = ∑ x, ∑ y, (f y * conj (f x)) *
        (∑ v, ZMod.stdAddChar (dot y v - dot x v)) := by
      simp only [Finset.mul_sum, ← phase_pair]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro v _
      ring
    _ = _ := by simp [orth, mul_comm]

theorem shift_mass (ψ : State) (u : G) :
    ∑ v, power ψ u v = 25 * ∑ x, Complex.normSq (ψ (x+u)) * Complex.normSq (ψ x) := by
  simp only [power, parseval, map_mul, Complex.normSq_conj]

theorem total_mass (ψ : State) (hn : normalized ψ) :
    ∑ u, ∑ v, power ψ u v = 25 := by
  simp only [shift_mass, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (x : G) : ∑ u, Complex.normSq (ψ (x+u)) = 1 :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun u => Complex.normSq (ψ u))).trans hn
  simp only [← Finset.sum_mul, hs, one_mul]
  rw [show ∑ x, Complex.normSq (ψ x) = 1 from hn, mul_one]

theorem identity_power (ψ : State) (hn : normalized ψ) : power ψ 0 0 = 1 := by
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hn
  change (↑(∑ x, Complex.normSq (ψ x)) : ℂ) = ↑(1 : ℝ) at hc
  push_cast at hc
  simp [power, fourier, dot, mul_comm (conj _) _, Complex.mul_conj, hc]

abbrev Label := G × G

def nonidentity : Finset Label := univ.erase 0

def r (ψ : State) (i : Label) : ℝ := power ψ i.1 i.2

private theorem card_nonidentity : nonidentity.card = 624 := by
  simp [nonidentity, Fintype.card_prod, ZMod.card]

private lemma mass_off (ψ : State) (hn : normalized ψ) :
    ∑ i ∈ nonidentity, r ψ i = 24 := by
  have h := univ.sum_erase_add (r ψ) (mem_univ (0 : Label))
  rw [Fintype.sum_prod_type, show r ψ 0 = 1 from identity_power ψ hn] at h
  change (∑ i ∈ nonidentity, r ψ i) + 1 = ∑ u, ∑ v, power ψ u v at h
  linarith [total_mass ψ hn]

private lemma purity_off (ψ : State) (hn : normalized ψ) :
    (∑ i ∈ nonidentity, r ψ i ^ 2) + 1 = 25 * purity ψ := by
  have h := univ.sum_erase_add (fun i => r ψ i ^ 2) (mem_univ (0 : Label))
  rw [Fintype.sum_prod_type] at h
  simp only [show r ψ 0 = 1 from identity_power ψ hn, one_pow] at h
  change (∑ i ∈ nonidentity, r ψ i ^ 2) + 1 = ∑ u, ∑ v, (power ψ u v)^2 at h
  rw [h, purity]
  ring

/-- Exact residual for every normalized physical state. -/
theorem variance_identity (ψ : State) (hn : normalized ψ) :
    (∑ i ∈ nonidentity, (r ψ i - 1/26)^2) = 25 * purity ψ - 25/13 := by
  have expand (i : Label) : (r ψ i - 1/26)^2 =
      (r ψ i)^2 - r ψ i*(1/13) + 1/676 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    sum_const, card_nonidentity, nsmul_eq_mul, mass_off ψ hn]
  linarith [purity_off ψ hn]

theorem universal_lower_bound (ψ : State) (hn : normalized ψ) : 1/13 ≤ purity ψ := by
  have h := Finset.sum_nonneg (s := nonidentity) (fun i _ => sq_nonneg (r ψ i - 1/26))
  linarith [variance_identity ψ hn]

theorem conjecture_iff_variance (ψ : State) (hn : normalized ψ) :
    49/625 ≤ purity ψ ↔ 12/325 ≤ ∑ i ∈ nonidentity, (r ψ i - 1/26)^2 := by
  rw [variance_identity ψ hn]
  constructor <;> intro h <;> linarith

/-- A group of 24 nonidentity Weyl overlaps with either zero or sufficiently large
total squared magnitude certifies the conjectured bound for this state. -/
theorem bound_of_subset_mass (ψ : State) (hn : normalized ψ) (s : Finset Label)
    (hs : s ⊆ nonidentity) (hc : s.card = 24)
    (hm : (∑ i ∈ s, r ψ i) = 0 ∨ 24/13 ≤ ∑ i ∈ s, r ψ i) :
    49/625 ≤ purity ψ := by
  let t := nonidentity \ s
  have ht : t.card = 600 := by simp [t, card_sdiff_of_subset hs, hc, card_nonidentity]
  have mass := sum_sdiff hs (f := r ψ)
  have squares := sum_sdiff hs (f := fun i => r ψ i ^ 2)
  change (∑ i ∈ t, r ψ i) + _ = _ at mass
  change (∑ i ∈ t, r ψ i ^ 2) + _ = _ at squares
  rw [mass_off ψ hn] at mass
  have cs (a : Finset Label) : (∑ i ∈ a, r ψ i)^2 ≤
      (a.card : ℝ) * ∑ i ∈ a, r ψ i^2 := by
    simpa using a.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℝ)) (r ψ)
  have left := cs s
  have right := cs t
  rw [hc] at left
  rw [ht, show (∑ i ∈ t, r ψ i) = 24 - ∑ i ∈ s, r ψ i by linarith] at right
  have sign : 0 ≤ (∑ i ∈ s, r ψ i) * (13*(∑ i ∈ s, r ψ i)-24) := by
    rcases hm with h | h
    · rw [h]; norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  norm_num at left right
  have z : 576 ≤ 600 * (∑ i ∈ nonidentity, r ψ i ^ 2) := by
    nlinarith only [left, right, sign, squares]
  linarith [purity_off ψ hn]

/-- Computational measurement collision probability. -/
def collision (ψ : State) : ℝ := ∑ x, (Complex.normSq (ψ x))^2

theorem bound_of_collision (ψ : State) (hn : normalized ψ)
    (h : collision ψ = 1/25 ∨ 37/325 ≤ collision ψ) : 49/625 ≤ purity ψ := by
  let e : G ↪ Label := ⟨fun v => (0, v), by intro a b he; exact (Prod.mk.inj he).2⟩
  let s := (univ.erase (0 : G)).map e
  have hs : s ⊆ nonidentity := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro heq
    exact (Finset.mem_erase.mp hv).1 (congrArg Prod.snd heq)
  have hc : s.card = 24 := by simp [s, Fintype.card_prod, ZMod.card]
  apply bound_of_subset_mass ψ hn s hs hc
  have hz := univ.sum_erase_add (power ψ 0) (mem_univ (0 : G))
  rw [identity_power ψ hn, shift_mass] at hz
  have hz' : (∑ i ∈ s, r ψ i) + 1 = 25 * collision ψ := by
    simp only [s, Finset.sum_map]
    change (∑ v ∈ univ.erase (0 : G), power ψ 0 v) + 1 = 25 * collision ψ
    simpa only [collision, add_zero, pow_two] using hz
  rcases h with h | h
  · left; linarith
  · right; linarith

theorem bound_of_flat (ψ : State) (hn : normalized ψ)
    (hf : ∀ x, Complex.normSq (ψ x) = 1/25) : 49/625 ≤ purity ψ := by
  apply bound_of_collision ψ hn (Or.inl ?_)
  norm_num [collision, hf, Fintype.card_prod, ZMod.card]

def cubic (x : G) : F := x.1^3 + x.1*x.2^2

def witness (x : G) : ℂ := ZMod.stdAddChar (cubic x) / 5

private lemma conj_char (a : F) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.starComp_apply (by norm_num [ZMod.ringChar_zmod_n] : 0 < ringChar F),
    AddChar.inv_apply]

theorem witness_flat (x : G) : Complex.normSq (witness x) = 1/25 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [witness, map_div₀, map_ofNat, div_mul_div_comm, phase_pair, sub_self,
    AddChar.map_zero_eq_one]
  norm_num

theorem witness_normalized : normalized witness := by
  norm_num [normalized, witness_flat, Fintype.card_prod, ZMod.card]

private def exponent (u v x : G) : F := cubic x - cubic (x+u) + dot x v

private lemma witness_overlap (u v : G) :
    fourier (fun x => conj (witness (x+u)) * witness x) v =
      (∑ x, ZMod.stdAddChar (exponent u v x)) / 25 := by
  rw [fourier, Finset.sum_div]
  apply sum_congr rfl; intro x _
  simp only [witness, exponent, map_div₀, map_ofNat, conj_char, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  ring

private def freq (u h : G) : G :=
  (6*u.1*h.1+2*u.2*h.2, 2*u.1*h.2+2*u.2*h.1)

private lemma freq_ne {u h : G} (hu : u ≠ 0) (hh : h ≠ 0) : freq u h ≠ 0 := by
  have finite_fact : ∀ a b : G, a ≠ 0 → b ≠ 0 → freq a b ≠ 0 := by decide
  exact finite_fact u h hu hh

private lemma derivative (u v x h : G) :
    exponent u v (x+h) - exponent u v x =
      (exponent u v h - exponent u v 0) + (dot (0 : G) x - dot (freq u h) x) := by
  simp [exponent, cubic, dot, freq]
  ring

private lemma chirp_energy {u : G} (hu : u ≠ 0) (v : G) :
    Complex.normSq (∑ x, ZMod.stdAddChar (exponent u v x)) = 25 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj, map_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, phase_pair]
  calc
    _ = ∑ x : G, ∑ h : G, ZMod.stdAddChar (exponent u v (x+h) - exponent u v x) := by
      apply sum_congr rfl; intro x _
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun y => ZMod.stdAddChar (exponent u v y - exponent u v x))).symm
    _ = ∑ h : G, ZMod.stdAddChar (exponent u v h - exponent u v 0) *
        (if (0 : G) = freq u h then 25 else 0) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro h _
      simp only [derivative, AddChar.map_add_eq_mul, ← Finset.mul_sum, orth]
    _ = 25 := by
      rw [Finset.sum_eq_single (0 : G)]
      · simp [freq, show (0 : G) = (0,0) from rfl]
      · intro h _ hh
        simp [(freq_ne hu hh).symm]
      · simp

theorem witness_power (u v : G) : power witness u v =
    if u = 0 then (if v = 0 then 1 else 0) else 1 / 25 := by
  rw [power, witness_overlap]
  by_cases h : u = 0
  · subst u
    have z : (∑ x : G, ZMod.stdAddChar (exponent 0 v x)) =
        (if v = 0 then 25 else 0) := by
      convert orth v 0 using 2 with x
      congr 1
      simp [exponent, dot, mul_comm]
    rw [z]
    by_cases hv : v = 0 <;> norm_num [hv]
  · simp [h, map_div₀, chirp_energy h, Complex.normSq_ofNat]

theorem witness_purity : purity witness = 49/625 := by
  rw [purity]
  simp only [witness_power]
  have inner (u : G) : (∑ v : G, (if u = 0 then (if v = 0 then (1 : ℝ) else 0)
      else 1/25)^2) = if u = 0 then 1 else 1/25 := by
    by_cases h : u = 0 <;> norm_num [h, ite_pow, Fintype.card_prod, ZMod.card]
  simp only [inner]
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : G))]
  have rest : (∑ x ∈ (univ.erase (0 : G)), (if x = 0 then (1 : ℝ) else 1/25)) =
      ∑ _x ∈ (univ.erase (0 : G)), (1/25 : ℝ) := by
    apply sum_congr rfl; intro x hx
    simp [(mem_erase.mp hx).1]
  norm_num [rest, Fintype.card_prod, ZMod.card]

end
end QuquintBounds

namespace QuquintBounds
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

private abbrev nz : Finset G := univ.erase 0

private def axes (f : G → G → ℝ) := (∑ u ∈ nz, f u 0) + ∑ v ∈ nz, f 0 v
private def bulk (f : G → G → ℝ) := ∑ u ∈ nz, ∑ v ∈ nz, f u v

private lemma partition (f : G → G → ℝ) :
    (∑ u, ∑ v, f u v) = f 0 0 + axes f + bulk f := by
  have split (g : G → ℝ) : (∑ u, g u) = (∑ u ∈ nz, g u) + g 0 :=
    (univ.sum_erase_add g (mem_univ 0)).symm
  rw [split (fun u => ∑ v, f u v)]
  simp only [split (f _), sum_add_distrib, axes, bulk]
  ring

private lemma tangent (f : G → G → ℝ) (a b : ℝ) :
    2*a*axes f - 48*a^2 + 2*b*bulk f - 576*b^2 ≤
      axes (fun u v => (f u v)^2) + bulk (fun u v => (f u v)^2) := by
  have h : 0 ≤ axes (fun u v => (f u v-a)^2) + bulk (fun u v => (f u v-b)^2) := by
    unfold axes bulk
    positivity
  have hc : nz.card = 24 := by simp [nz, Fintype.card_prod, ZMod.card]
  simp only [axes, bulk, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat] at *
  nlinarith

private def amp (ψ : State) (u : G) : ℂ := ∑ x, conj (ψ (x+u)) * ψ x

private lemma trans_mass (ψ : State) (hn : normalized ψ) :
    ‖∑ x, ψ x‖^2 / 2 - 2 ≤ ∑ u ∈ nz, power ψ u 0 := by
  have hp (u : G) : power ψ u 0 = Complex.normSq (amp ψ u) := by
    simp [amp, power, fourier, dot]
  have hzero : amp ψ 0 = 1 := by
    unfold amp
    simpa [mul_comm, Complex.mul_conj] using
      (show (∑ x, ((Complex.normSq (ψ x) : ℝ) : ℂ)) = 1 by exact_mod_cast hn)
  have ht : (∑ u, amp ψ u) = conj (∑ x, ψ x) * (∑ x, ψ x) := by
    unfold amp
    rw [sum_comm]
    simp only [← sum_mul]
    have shift (x : G) : (∑ u, conj (ψ (x+u))) = conj (∑ u, ψ u) := by
      rw [map_sum]
      exact Equiv.sum_comp (Equiv.addLeft x) (fun u => conj (ψ u))
    simp only [shift, ← mul_sum]
  have hr := congrArg Complex.re (univ.sum_erase_add (amp ψ) (mem_univ (0 : G)))
  rw [ht, hzero, mul_comm, Complex.mul_conj] at hr
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.re_sum] at hr
  have lower (z : ℂ) : z.re / 2 - 1/16 ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re-1/4), sq_nonneg z.im]
  have h := sum_le_sum (s := nz) (fun u _ => lower (amp ψ u))
  have hc : nz.card = 24 := by simp [nz, Fintype.card_prod, ZMod.card]
  simp only [sum_sub_distrib, ← sum_div, sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat] at h
  simp only [hp]
  rw [← Complex.sq_norm] at hr
  change (∑ i ∈ nz, (amp ψ i).re) + 1 = _ at hr
  linarith

private lemma axes_lower (ψ : State) (hn : normalized ψ) :
    25 * collision ψ + ‖∑ x, ψ x‖^2 / 2 - 3 ≤ axes (power ψ) := by
  have hz := univ.sum_erase_add (power ψ 0) (mem_univ (0 : G))
  rw [identity_power ψ hn, shift_mass] at hz
  have hz' : (∑ v ∈ nz, power ψ 0 v) + 1 = 25 * collision ψ := by
    simpa only [collision, add_zero, pow_two] using hz
  unfold axes
  linarith [trans_mass ψ hn]

private lemma amplitude_moment (ψ : State) (hn : normalized ψ) (t : ℝ) (ht : 0 ≤ t) :
    3*t^2 - 2*t^3*(∑ x, ‖ψ x‖) ≤ collision ψ := by
  have point (a : ℝ) (ha : 0 ≤ a) : 3*t^2*a^2 - 2*t^3*a ≤ a^4 := by
    nlinarith [mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ a+2*t)) (sq_nonneg (a-t))]
  have h := sum_le_sum (s := (univ : Finset G)) (fun x _ => point ‖ψ x‖ (norm_nonneg _))
  have norm : (∑ x, ‖ψ x‖^2) = 1 := by
    simp only [Complex.sq_norm]
    exact hn
  simp only [sum_sub_distrib, ← mul_sum, norm, mul_one] at h
  simpa only [collision, ← Complex.sq_norm, ← pow_mul] using h

private theorem purity_tangent (ψ : State) (hn : normalized ψ) (a b : ℝ) :
    (1 + 2*a*axes (power ψ) - 48*a^2 + 2*b*(24-axes (power ψ)) - 576*b^2)/25
      ≤ purity ψ := by
  have mass := partition (power ψ)
  rw [total_mass ψ hn, identity_power ψ hn] at mass
  have energy := partition (fun u v => (power ψ u v)^2)
  rw [identity_power ψ hn] at energy
  unfold purity
  have h := tangent (power ψ) a b
  rw [show bulk (power ψ) = 24-axes (power ψ) by linarith] at h
  linarith

theorem common_phase_bound (ψ : State) (hn : normalized ψ)
    (h : ‖∑ x, ψ x‖ = ∑ x, ‖ψ x‖) : 73/900 < purity ψ := by
  have hm := amplitude_moment ψ hn (3/8) (by norm_num)
  have ha := axes_lower ψ hn
  rw [h] at ha
  have h4 : 4 < axes (power ψ) := by
    nlinarith [sq_nonneg ((∑ x, ‖ψ x‖) - 50*(3/8:ℝ)^3)]
  linarith [purity_tangent ψ hn (4/48) (20/576)]

theorem phase_coherence_bound (ψ : State) (hn : normalized ψ)
    (h : 7*(∑ x, ‖ψ x‖) ≤ 8*‖∑ x, ψ x‖) : 49/625 < purity ψ := by
  have hm := amplitude_moment ψ hn (7/20) (by norm_num)
  have ha := axes_lower ψ hn
  have nonneg : 0 ≤ ∑ x, ‖ψ x‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have hh := mul_self_le_mul_self (by positivity : 0 ≤ 7*(∑ x, ‖ψ x‖)) h
  have h19 : 19/6 < axes (power ψ) := by
    nlinarith [sq_nonneg ((7/8:ℝ)*(∑ x, ‖ψ x‖) - (8/7:ℝ)*50*(7/20:ℝ)^3)]
  linarith [purity_tangent ψ hn (19/288) ((24-19/6)/576)]

end
end QuquintBounds
namespace QuquintBounds
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private def centerMap : (G × G) ≃ (G × G) where
  toFun p := (p.1+p.2, p.1-p.2)
  invFun p := (3 • (p.1+p.2), 3 • (p.1-p.2))
  left_inv := by decide
  right_inv := by decide

private def dbl : G ≃ G where
  toFun v := v+v
  invFun v := 3 • v
  left_inv := by decide
  right_inv := by decide

def pairMatrix (ψ : State) (x t : G) := ψ (x+t) * ψ (x-t)
def pairGram (ψ : State) (x y : G) := ∑ t, conj (pairMatrix ψ y t) * pairMatrix ψ x t

private theorem sum_centers (f : G → G → ℂ) :
    (∑ a, ∑ b, f a b) = ∑ x, ∑ t, f (x+t) (x-t) := by
  have h := Equiv.sum_comp centerMap (fun p : G × G => f p.1 p.2)
  simpa only [Fintype.sum_prod_type, centerMap, Equiv.coe_fn_mk] using h.symm

private theorem square_overlap (ψ : State) (u v : G) :
    (fourier (fun x => conj (ψ (x+u)) * ψ x) v)^2 =
      fourier (fun x => pairGram ψ x (x+u)) (v+v) := by
  let f (a : G) := conj (ψ (a+u)) * ψ a * ZMod.stdAddChar (dot a v)
  change (∑ a, f a)^2 = _
  rw [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_centers (fun a b => f a * f b)]
  unfold fourier
  apply sum_congr rfl; intro x _
  simp only [pairGram, sum_mul]
  apply sum_congr rfl; intro t _
  have hd : dot (x+t) v + dot (x-t) v = dot x (v+v) := by
    simp [dot]; ring
  have h₁ : x+t+u=x+u+t := by abel
  have h₂ : x-t+u=x+u-t := by abel
  simp only [f, pairMatrix, map_mul, h₁, h₂, ← hd, AddChar.map_add_eq_mul]
  ring

theorem purity_eq_pairGram (ψ : State) :
    purity ψ = ∑ x, ∑ y, Complex.normSq (pairGram ψ x y) := by
  have row (u : G) : (∑ v, (power ψ u v)^2) =
      25 * ∑ x, Complex.normSq (pairGram ψ x (x+u)) := by
    simp only [power, ← map_pow, square_overlap]
    have h := Equiv.sum_comp dbl
      (fun v => Complex.normSq (fourier (fun x => pairGram ψ x (x+u)) v))
    exact h.trans (parseval _)
  simp only [purity, row, ← mul_sum]
  rw [sum_comm]
  have shift (x : G) : (∑ u, Complex.normSq (pairGram ψ x (x+u))) =
      ∑ y, Complex.normSq (pairGram ψ x y) :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => Complex.normSq (pairGram ψ x y))
  simp only [shift]
  ring

theorem pairMatrix_even_columns (ψ : State) (x t : G) :
    pairMatrix ψ x (-t) = pairMatrix ψ x t := by
  simp [pairMatrix, sub_eq_add_neg, mul_comm]

theorem pairMatrix_skew_of_odd (ψ : State) (h : ∀ x, ψ (-x) = -ψ x) (x t : G) :
    pairMatrix ψ t x = -pairMatrix ψ x t := by
  simp only [pairMatrix, add_comm t x, show t-x = -(x-t) by abel, h, mul_neg]

open Matrix
open scoped Matrix

private abbrev K (ψ : State) : Matrix G G ℂ := pairMatrix ψ
private abbrev R (ψ : State) : Matrix G G ℂ := K ψ * (K ψ)ᴴ

private lemma R_entry (ψ : State) (x y : G) : R ψ x y = pairGram ψ x y := by
  change (∑ t, pairMatrix ψ x t * conj (pairMatrix ψ y t)) = _
  simp only [pairGram, mul_comm]

private lemma trace_R (ψ : State) (hn : normalized ψ) : (R ψ).trace = 1 := by
  have hs : (∑ x, (Complex.normSq (ψ x) : ℂ)) = 1 := by exact_mod_cast hn
  have h := sum_centers (fun a b => (Complex.normSq (ψ a) : ℂ) * (Complex.normSq (ψ b) : ℂ))
  simp only [← mul_sum, hs, mul_one] at h
  rw [h]
  simp only [Matrix.trace, Matrix.diag, R_entry, pairGram, pairMatrix, ← Complex.mul_conj, map_mul]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro t _
  ring

private lemma trace_R_sq (ψ : State) : ((R ψ)^2).trace = (purity ψ : ℂ) := by
  rw [purity_eq_pairGram, sq]
  push_cast
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Complex.mul_conj]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  change R ψ x y * R ψ y x = _
  rw [R_entry, R_entry]
  simp [pairGram, mul_comm]

private lemma spectrum_sq (A : Matrix G G ℂ) (hA : A.IsHermitian) :
    (A^2).trace = ∑ i, (hA.eigenvalues i : ℂ)^2 := by
  calc
    _ = (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        ((diagonal (RCLike.ofReal ∘ hA.eigenvalues))^2)).trace := by
          rw [map_pow, ← hA.spectral_theorem]
    _ = _ := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [sq, diagonal_mul_diagonal, Matrix.trace_diagonal]

open scoped ComplexOrder in
private theorem rank_times_purity (ψ : State) (hn : normalized ψ) :
    1 ≤ ((K ψ).rank : ℝ) * purity ψ := by
  classical
  let hA := Matrix.isHermitian_mul_conjTranspose_self (K ψ)
  let e := hA.eigenvalues
  have hs₁ : ∑ i, e i = 1 := by
    have hh := hA.trace_eq_sum_eigenvalues
    rw [trace_R ψ hn] at hh
    simpa [e, Complex.re_sum] using congrArg Complex.re hh.symm
  have hs₂ : ∑ i, (e i)^2 = purity ψ := by
    have hh := spectrum_sq (R ψ) hA
    rw [trace_R_sq] at hh
    exact_mod_cast hh.symm
  let S := univ.filter (fun i => e i ≠ 0)
  have hcard : S.card = (K ψ).rank := by
    rw [← Matrix.rank_self_mul_conjTranspose (K ψ), hA.rank_eq_card_non_zero_eigs]
    simp [S, e, Fintype.card_subtype]
  have h1 : ∑ i ∈ S, e i = 1 := by
    convert hs₁ using 1
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    by_cases hi : e i = 0 <;> simp [hi]
  have h2 : ∑ i ∈ S, (e i)^2 = purity ψ := by
    convert hs₂ using 1
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    by_cases hi : e i = 0 <;> simp [hi]
  have h := S.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) e
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard, h1, h2] using h

theorem bound_of_pairMatrix_rank (ψ : State) (hn : normalized ψ)
    (hr : Matrix.rank (pairMatrix ψ : Matrix G G ℂ) ≤ 12) : 1/12 ≤ purity ψ := by
  have h := rank_times_purity ψ hn
  have hp : 0 ≤ purity ψ := by linarith [universal_lower_bound ψ hn]
  have hc : ((K ψ).rank : ℝ) ≤ 12 := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_right hc hp]

private def key (x : G) := x.1.val*5+x.2.val
private abbrev Rep := {x : G // key x ≤ key (-x)}
private def repr (x : G) : Rep :=
  if h : key x ≤ key (-x) then ⟨x,h⟩ else ⟨-x, by simpa using (le_of_not_ge h)⟩

theorem pairMatrix_rank_le (ψ : State) : Matrix.rank (pairMatrix ψ : Matrix G G ℂ) ≤ 13 := by
  have card : Fintype.card Rep = 13 := by decide
  classical
  let B : Matrix G Rep ℂ := fun x j => K ψ x j.val
  let D : Matrix Rep G ℂ := fun j t => if repr t = j then 1 else 0
  have factor : K ψ = B * D := by
    ext x t
    change K ψ x t = ∑ j : Rep, K ψ x j.val * (if repr t = j then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    unfold repr
    split_ifs <;> simp [K, pairMatrix_even_columns]
  change (K ψ).rank ≤ 13
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans (B.rank_le_card_width.trans_eq card)

private lemma odd_rank (ψ : State) (h : ∀ x, ψ (-x) = -ψ x) : (K ψ).rank ≤ 12 := by
  have card : Fintype.card Rep = 13 := by decide
  classical
  let C : Matrix Rep Rep ℂ := fun i j => K ψ i.val j.val
  let D : Matrix G Rep ℂ := fun x i => if repr x = i then 1 else 0
  have col (x t : G) : K ψ x (repr t).val = K ψ x t := by
    unfold repr
    split_ifs <;> simp [K, pairMatrix_even_columns]
  have row (x t : G) : K ψ (repr x).val t = K ψ x t := by
    change pairMatrix ψ _ _ = pairMatrix ψ _ _
    rw [pairMatrix_skew_of_odd ψ h t _, pairMatrix_skew_of_odd ψ h t x]
    exact congrArg Neg.neg (col t x)
  have factor : K ψ = D * C * Dᵀ := by
    ext x t
    change K ψ x t = ∑ j : Rep, (∑ i : Rep, (if repr x = i then 1 else 0) *
      K ψ i.val j.val) * (if repr t = j then 1 else 0)
    simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    exact ((row x _).trans (col x t)).symm
  have skew : Cᵀ = -C := by
    ext x t
    exact pairMatrix_skew_of_odd ψ h x.val t.val
  have hd := Matrix.det_transpose C
  rw [skew, Matrix.det_neg, card] at hd
  norm_num at hd
  have hz : C.det = 0 := by linear_combination -hd / 2
  have hne : LinearMap.range C.mulVecLin ≠ ⊤ := by
    intro hh
    have hu := (Matrix.mulVec_surjective_iff_isUnit (A := C)).mp (LinearMap.range_eq_top.mp hh)
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hz
  have small := Submodule.finrank_lt hne
  rw [Module.finrank_pi, card] at small
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (show C.rank ≤ 12 from Nat.le_of_lt_succ small))

theorem odd_purity_bound (ψ : State) (hn : normalized ψ) (h : ∀ x, ψ (-x) = -ψ x) :
    1/12 ≤ purity ψ := bound_of_pairMatrix_rank ψ hn (odd_rank ψ h)

end
end QuquintBounds

namespace QuquintBounds
open scoped BigOperators

/-- The part of the all-state conjecture left by the rank and amplitude bounds. -/
theorem all_states_iff_remaining :
    (∀ ψ : State, normalized ψ → 49/625 ≤ purity ψ) ↔
    (∀ ψ : State, normalized ψ → Matrix.rank (pairMatrix ψ : Matrix G G ℂ) = 13 →
      8*‖∑ x, ψ x‖ < 7*(∑ x, ‖ψ x‖) → 49/625 ≤ purity ψ) := by
  constructor
  · intro h ψ hn _ _
    exact h ψ hn
  · intro h ψ hn
    by_cases hc : 7*(∑ x, ‖ψ x‖) ≤ 8*‖∑ x, ψ x‖
    · exact (phase_coherence_bound ψ hn hc).le
    by_cases hr : Matrix.rank (pairMatrix ψ : Matrix G G ℂ) ≤ 12
    · linarith [bound_of_pairMatrix_rank ψ hn hr]
    exact h ψ hn (by have := pairMatrix_rank_le ψ; omega) (lt_of_not_ge hc)

end QuquintBounds

#print axioms QuquintBounds.purity_eq_pairGram
#print axioms QuquintBounds.pairMatrix_rank_le
#print axioms QuquintBounds.bound_of_pairMatrix_rank
#print axioms QuquintBounds.odd_purity_bound
#print axioms QuquintBounds.common_phase_bound
#print axioms QuquintBounds.phase_coherence_bound
#print axioms QuquintBounds.all_states_iff_remaining
namespace QuquintBounds
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

/-- This real polynomial uses ordinary complex arithmetic and no fifth roots of unity. -/
def gramGap (ψ : State) : ℝ :=
  625 * (∑ x, ∑ y, Complex.normSq (pairGram ψ x y)) -
    49 * (∑ x, Complex.normSq (ψ x))^4

private lemma scale_power (a : ℂ) (ψ : State) (u v : G) :
    power (fun x => a*ψ x) u v = (Complex.normSq a)^2 * power ψ u v := by
  have he : fourier (fun x => conj (a*ψ (x+u)) * (a*ψ x)) v =
      (conj a*a) * fourier (fun x => conj (ψ (x+u)) * ψ x) v := by
    simp only [fourier, mul_sum, map_mul]
    apply sum_congr rfl; intro x _
    ring
  unfold power
  rw [he]
  simp only [map_mul, Complex.normSq_conj, sq]

private lemma scale_purity (a : ℂ) (ψ : State) :
    purity (fun x => a*ψ x) = (Complex.normSq a)^4 * purity ψ := by
  simp only [purity, scale_power, mul_pow, ← mul_sum, ← pow_mul]
  ring

theorem all_states_iff_gramGap :
    (∀ ψ : State, normalized ψ → 49/625 ≤ purity ψ) ↔
      ∀ ψ : State, 0 ≤ gramGap ψ := by
  constructor
  · intro h ψ
    let m := ∑ x, Complex.normSq (ψ x)
    have hm : 0 ≤ m := sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    rw [gramGap, ← purity_eq_pairGram]
    change 0 ≤ 625 * purity ψ - 49*m^4
    rcases hm.eq_or_lt with hz | hpos
    · rw [← hz]
      have hp : 0 ≤ purity ψ := by unfold purity; positivity
      nlinarith
    let a : ℂ := (Real.sqrt m : ℂ)⁻¹
    have ha : Complex.normSq a = m⁻¹ := by
      simp [a, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hm]
    have hn : normalized (fun x => a * ψ x) := by
      simp only [normalized, map_mul, ← mul_sum, ha]
      change m⁻¹ * m = 1
      exact inv_mul_cancel₀ hpos.ne'
    have hb := h _ hn
    rw [scale_purity, ha, inv_pow] at hb
    have k := mul_le_mul_of_nonneg_left hb (show 0 ≤ m^4 by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hpos.ne'), one_mul] at k
    linarith
  · intro h ψ hn
    have hh := h ψ
    rw [gramGap, ← purity_eq_pairGram, show (∑ x, Complex.normSq (ψ x)) = 1 from hn] at hh
    linarith

private def rationalVector (z : G → ℚ × ℚ) : State := fun i => ⟨z i |>.1, z i |>.2⟩

private lemma rational_dense : DenseRange rationalVector := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  have hr : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact DenseRange.piMap (fun (_ : G) => e.surjective.denseRange.comp (hr.prodMap hr) e.continuous)

private lemma gramGap_continuous : Continuous gramGap := by
  unfold gramGap pairGram pairMatrix
  fun_prop

private lemma scale_gap (a : ℂ) (ψ : State) :
    gramGap (fun i => a*ψ i) = (Complex.normSq a)^4 * gramGap ψ := by
  simp only [gramGap, ← purity_eq_pairGram, scale_purity, map_mul, ← mul_sum, mul_pow]
  ring

private lemma common_den (f : G → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ n : G → ℤ, ∀ i, (d : ℝ) * (f i : ℝ) = (n i : ℝ) := by
  refine ⟨∏ i, (f i).den, prod_pos (fun i _ => (f i).den_pos), ?_⟩
  let b (i : G) := ∏ j ∈ univ.erase i, (f j).den
  refine ⟨fun i => (b i : ℤ)*(f i).num, ?_⟩
  intro i
  have eq : b i * (f i).den = ∏ j, (f j).den := prod_erase_mul _ _ (mem_univ i)
  rw [← eq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Rat.cast_def (f i)]
  have hd : ((f i).den : ℝ) ≠ 0 := by exact_mod_cast (f i).den_ne_zero
  field_simp

/-- Exact reduction to vectors with Gaussian-integer coordinates and no normalization. -/
theorem all_states_iff_gaussian_integer_gap :
    (∀ ψ : State, normalized ψ → 49/625 ≤ purity ψ) ↔
    ∀ r s : G → ℤ, 0 ≤ gramGap (fun i => ⟨(r i : ℝ), (s i : ℝ)⟩) := by
  rw [all_states_iff_gramGap]
  constructor
  · exact fun h r s => h _
  intro h ψ
  refine DenseRange.induction_on (p := fun v : State => 0 ≤ gramGap v) rational_dense ψ
    (isClosed_le continuous_const gramGap_continuous) ?_
  intro z
  obtain ⟨d, hd, r, hr⟩ := common_den (fun i => (z i).1)
  obtain ⟨b, hb, s, hs⟩ := common_den (fun i => (z i).2)
  let a : ℂ := ((d*b : ℕ) : ℂ)
  have he : (fun i => a*rationalVector z i) =
      (fun i => (⟨((b : ℤ)*r i : ℤ), ((d : ℤ)*s i : ℤ)⟩ : ℂ)) := by
    funext i
    apply Complex.ext <;> simp [a, rationalVector, Complex.mul_re, Complex.mul_im]
    · rw [mul_right_comm, hr i, mul_comm]
    · rw [mul_assoc, hs i]
  have hw := h (fun i => (b : ℤ)*r i) (fun i => (d : ℤ)*s i)
  rw [← he, scale_gap] at hw
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast (Nat.mul_pos hd hb).ne'
  exact nonneg_of_mul_nonneg_right hw (pow_pos (Complex.normSq_pos.mpr ha) 4)

end
end QuquintBounds
#print axioms QuquintBounds.all_states_iff_gaussian_integer_gap

namespace QuquintBounds
open Finset
open scoped BigOperators ComplexConjugate

private def integerPair (z : G → GaussianInt) (x t : G) := z (x+t)*z (x-t)

def integerGap (z : G → GaussianInt) : ℤ :=
  625 * (∑ x : G, ∑ y : G, (∑ t : G, star (integerPair z y t) * integerPair z x t).norm) -
  49 * (∑ x : G, (z x).norm)^4

private lemma integerGap_cast (z : G → GaussianInt) :
    (integerGap z : ℝ) = gramGap (fun i => (z i : ℂ)) := by
  have pair (x t : G) : GaussianInt.toComplex (integerPair z x t) =
      pairMatrix (fun i => (z i : ℂ)) x t := GaussianInt.toComplex.map_mul _ _
  have gram (x y : G) :
      GaussianInt.toComplex (∑ t, star (integerPair z y t) * integerPair z x t) =
      pairGram (fun i => (z i : ℂ)) x y := by
    simp only [map_sum, map_mul, pairGram]
    apply sum_congr rfl; intro t _
    rw [show GaussianInt.toComplex (star (integerPair z y t)) =
      conj (GaussianInt.toComplex (integerPair z y t)) from GaussianInt.toComplex_star _, pair, pair]
  unfold gramGap integerGap
  push_cast
  simp only [GaussianInt.intCast_real_norm]
  simp only [← gram]

/-- Nonnegativity of one explicit integer polynomial on all Gaussian-integer vectors
is equivalent to the original lower bound on all normalized complex states. -/
theorem all_states_iff_integerGap :
    (∀ ψ : State, normalized ψ → 49/625 ≤ purity ψ) ↔
    ∀ z : G → GaussianInt, 0 ≤ integerGap z := by
  rw [all_states_iff_gaussian_integer_gap]
  constructor
  · intro h z
    have hz := h (fun i => (z i).re) (fun i => (z i).im)
    simp only [← GaussianInt.toComplex_def₂, ← integerGap_cast] at hz
    exact_mod_cast hz
  · intro h r s
    let z : G → GaussianInt := fun i => ⟨r i,s i⟩
    have hz : 0 ≤ (integerGap z : ℝ) := by exact_mod_cast h z
    rw [integerGap_cast] at hz
    simpa only [z, GaussianInt.toComplex_def₂] using hz
end QuquintBounds
#print axioms QuquintBounds.all_states_iff_integerGap

namespace QuquintBounds
open Finset
open scoped BigOperators Matrix
noncomputable section

private lemma product_from_moments {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hm : ∑ i ∈ s, z i = 12) (hv : ∑ i ∈ s, z i^2 < 12) :
    (2:ℝ)^12 < ∏ i ∈ s, (1+z i) := by
  let f := fun t : ℝ => (∑ i ∈ s, Real.log (1+t*z i)) - 12 * Real.log (1+t)
  let d := fun t : ℝ => (∑ i ∈ s, z i/(1+t*z i)) - 12*(1/(1+t))
  have deriv_at (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (d t) t := by
    have hf (i : ι) (hi : i ∈ s) : HasDerivAt (fun u => Real.log (1+u*z i))
        (z i/(1+t*z i)) t := by
      have h₀ : 0 < 1+t*z i := by nlinarith [mul_nonneg ht (hz i hi)]
      simpa using (((hasDerivAt_id t).mul_const (z i)).const_add 1).log h₀.ne'
    have h₁ : HasDerivAt (fun u : ℝ => Real.log (1+u)) (1/(1+t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log (by linarith : 1+t ≠ 0)
    exact (HasDerivAt.fun_sum hf).sub (h₁.const_mul 12)
  have inc : StrictMonoOn f (Set.Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (deriv_at t ht.1).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    rw [(deriv_at t ht.1.le).deriv]
    have point (v : ℝ) (hv₀ : 0 ≤ v) :
        (2*t+1)*v - t*v^2 ≤ (1+t)^2*(v/(1+t*v)) := by
      have hp : 0 < 1+t*v := by nlinarith [mul_nonneg ht.1.le hv₀]
      rw [← mul_div_assoc, le_div_iff₀ hp]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hv₀) (sq_nonneg (v-1))]
    have bound := sum_le_sum (s := s) (fun i hi => point (z i) (hz i hi))
    simp only [sum_sub_distrib, ← mul_sum, hm] at bound
    have hp : 0 < 1+t := by linarith [ht.1]
    have hh : 12 * (1+t) < (1+t)^2 * ∑ i ∈ s, z i/(1+t*z i) := by
      nlinarith [mul_lt_mul_of_pos_left hv ht.1]
    have fact : 12/(1+t) < ∑ i ∈ s, z i/(1+t*z i) := by
      rw [div_lt_iff₀ hp]
      apply lt_of_mul_lt_mul_right (a := 1+t)
      · nlinarith only [hh]
      · exact hp.le
    dsimp [d]
    apply sub_pos.mpr
    simpa only [div_eq_mul_inv, one_mul] using fact
  have hlog := inc (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) zero_lt_one
  have logsum := Real.log_prod (s := s) (f := fun i => 1+z i)
    (fun i hi => by linarith [hz i hi])
  have lh : Real.log ((2:ℝ)^12) < Real.log (∏ i ∈ s, (1+z i)) := by
    rw [Real.log_pow, logsum]
    norm_num [f] at hlog ⊢
    exact hlog
  exact (Real.log_lt_log_iff (by positivity) (prod_pos fun i hi => by linarith [hz i hi])).mp lh

private lemma small_purity_forces_product {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) (hc : s.card = 13) (hm : ∑ i ∈ s, x i = 1)
    (hp : ∑ i ∈ s, x i^2 < 49/625) : (2:ℝ)^12 < ∏ i ∈ s, (25*x i) := by
  let z := fun i => 25*x i-1
  have h₁ : ∑ i ∈ s, z i = 12 := by norm_num [z, sum_sub_distrib, ← mul_sum, hm, hc]
  have h₂ : ∑ i ∈ s, (z i)^2 < 12 := by
    have e (i : ι) : (z i)^2 = 625*(x i)^2-50*x i+1 := by dsimp [z]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, hc, sum_const, nsmul_eq_mul] 
    norm_num at *
    linarith
  have nonneg (i : ι) (hi : i ∈ s) : 0 ≤ z i := by
    have m := s.sum_erase_add z hi
    have v := s.sum_erase_add (fun j => (z j)^2) hi
    rw [h₁] at m
    have cs := (s.erase i).sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) z
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul, card_erase_of_mem hi, hc] at cs
    norm_num at cs
    by_contra! h
    have large : 12 < ∑ j ∈ s.erase i, z j := by linarith
    nlinarith [sq_nonneg (z i), sq_nonneg ((∑ j ∈ s.erase i, z j)-12)]
  simpa [z] using product_from_moments s z nonneg h₁ h₂

/-- The product of 25 times each nonzero eigenvalue of the physical Gram matrix. -/
def scaledGramProduct (ψ : State) : ℝ := by
  classical
  let e := (Matrix.isHermitian_mul_conjTranspose_self (K ψ)).eigenvalues
  exact ∏ i ∈ univ.filter (fun i => e i ≠ 0), (25*e i)

open scoped ComplexOrder in
theorem bound_of_gramProduct (ψ : State) (hn : normalized ψ)
    (hd : scaledGramProduct ψ ≤ 2^12) : 49/625 ≤ purity ψ := by
  classical
  by_contra! h
  have hr : (K ψ).rank = 13 := by
    have upper := pairMatrix_rank_le ψ
    change (K ψ).rank ≤ 13 at upper
    by_contra hne
    have hr' : (K ψ).rank ≤ 12 := by omega
    linarith [bound_of_pairMatrix_rank ψ hn hr']
  let hA := Matrix.isHermitian_mul_conjTranspose_self (K ψ)
  let e := hA.eigenvalues
  let S := univ.filter (fun i => e i ≠ 0)
  have card : S.card = 13 := by
    rw [← hr, ← Matrix.rank_self_mul_conjTranspose (K ψ), hA.rank_eq_card_non_zero_eigs]
    simp [S, e, Fintype.card_subtype]
  have mass : ∑ i, e i = 1 := by
    have hh := hA.trace_eq_sum_eigenvalues
    rw [trace_R ψ hn] at hh
    simpa [e, Complex.re_sum] using congrArg Complex.re hh.symm
  have moment : ∑ i, (e i)^2 = purity ψ := by
    have hh := spectrum_sq (R ψ) hA
    rw [trace_R_sq] at hh
    exact_mod_cast hh.symm
  have r1 : ∑ i ∈ S, e i = 1 := by
    rw [← mass]
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    by_cases hi : e i = 0 <;> simp [hi]
  have r2 : ∑ i ∈ S, (e i)^2 = purity ψ := by
    rw [← moment]
    dsimp only [S]
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    by_cases hi : e i = 0 <;> simp [hi]
  exact (not_lt_of_ge hd) (small_purity_forces_product S e card r1 (r2.trans_lt h))

end
end QuquintBounds
#print axioms QuquintBounds.bound_of_gramProduct
