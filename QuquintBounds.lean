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
