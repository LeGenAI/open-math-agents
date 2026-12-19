import OMAStatements.S_mo_403290
import Mathlib

namespace Sol

open OMA.S_mo_403290

/-! The kernel of multiplication by an integer on `ZMod M` -/

theorem cx_nat_dvd_mul_iff (a M v : ℕ) (hM : 0 < M) :
    M ∣ a * v ↔ M / Nat.gcd a M ∣ v := by
  have hg : 0 < Nat.gcd a M := Nat.gcd_pos_of_pos_right a hM
  have hcop : Nat.Coprime (a / Nat.gcd a M) (M / Nat.gcd a M) :=
    Nat.coprime_div_gcd_div_gcd hg
  have ha : Nat.gcd a M * (a / Nat.gcd a M) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a M)
  have hMe : Nat.gcd a M * (M / Nat.gcd a M) = M :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a M)
  constructor
  · intro hdiv
    have h2 : Nat.gcd a M * (M / Nat.gcd a M) ∣ Nat.gcd a M * ((a / Nat.gcd a M) * v) := by
      rw [hMe, ← Nat.mul_assoc, ha]
      exact hdiv
    have h3 : M / Nat.gcd a M ∣ (a / Nat.gcd a M) * v := (Nat.mul_dvd_mul_iff_left hg).1 h2
    exact hcop.symm.dvd_of_dvd_mul_left h3
  · intro hdiv
    have h3 : M / Nat.gcd a M ∣ (a / Nat.gcd a M) * v := dvd_mul_of_dvd_right hdiv _
    have h2 : Nat.gcd a M * (M / Nat.gcd a M) ∣ Nat.gcd a M * ((a / Nat.gcd a M) * v) :=
      Nat.mul_dvd_mul_left _ h3
    rw [hMe, ← Nat.mul_assoc, ha] at h2
    exact h2

theorem cx_mul_eq_zero_iff (M : ℕ) [NeZero M] (c : ℤ) (x : ZMod M) :
    (c : ZMod M) * x = 0 ↔ M / Nat.gcd c.natAbs M ∣ x.val := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : (c : ZMod M) * x = ((c * (x.val : ℤ) : ℤ) : ZMod M) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast]
  exact cx_nat_dvd_mul_iff _ _ _ hM

theorem cx_card_filter_dvd_val (M m k : ℕ) [NeZero M] (hm : 0 < m) (hMk : M = m * k) :
    (Finset.univ.filter fun x : ZMod M => m ∣ x.val).card = k := by
  have key : (Finset.range k).card =
      (Finset.univ.filter fun x : ZMod M => m ∣ x.val).card := by
    apply Finset.card_nbij' (fun i => ((m * i : ℕ) : ZMod M)) (fun x => x.val / m)
    · intro i hi
      have hi' : i < k := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hlt : m * i < M := by rw [hMk]; exact Nat.mul_lt_mul_of_pos_left hi' hm
      apply Finset.mem_coe.mpr
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_cast_of_lt hlt]
      exact dvd_mul_right m i
    · intro x hx
      have hx' : m ∣ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      apply Finset.mem_coe.mpr
      rw [Finset.mem_range]
      show x.val / m < k
      have hlt : x.val < m * k := by rw [← hMk]; exact ZMod.val_lt x
      obtain ⟨j, hj⟩ := hx'
      rw [hj] at hlt
      rw [hj, Nat.mul_div_cancel_left j hm]
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro i hi
      have hi' : i < k := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hlt : m * i < M := by rw [hMk]; exact Nat.mul_lt_mul_of_pos_left hi' hm
      show ((m * i : ℕ) : ZMod M).val / m = i
      rw [ZMod.val_cast_of_lt hlt, Nat.mul_div_cancel_left i hm]
    · intro x hx
      have hx' : m ∣ x.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      show ((m * (x.val / m) : ℕ) : ZMod M) = x
      rw [Nat.mul_div_cancel' hx', ZMod.natCast_zmod_val]
  rw [← key, Finset.card_range]

theorem cx_card_kernel (M : ℕ) [NeZero M] (c : ℤ) :
    (Finset.univ.filter fun x : ZMod M => (c : ZMod M) * x = 0).card =
      Nat.gcd c.natAbs M := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hg : 0 < Nat.gcd c.natAbs M := Nat.gcd_pos_of_pos_right _ hM
  have hfilt : (Finset.univ.filter fun x : ZMod M => (c : ZMod M) * x = 0) =
      (Finset.univ.filter fun x : ZMod M => M / Nat.gcd c.natAbs M ∣ x.val) :=
    Finset.filter_congr (fun x _ => cx_mul_eq_zero_iff M c x)
  rw [hfilt]
  exact cx_card_filter_dvd_val M (M / Nat.gcd c.natAbs M) (Nat.gcd c.natAbs M)
    (Nat.div_pos_iff.2 ⟨hg, Nat.gcd_le_right c.natAbs hM⟩)
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

theorem cx_card_fixed (M : ℕ) [NeZero M] (α : ℤ) (k : ℕ) :
    (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M := by
  have h := cx_card_kernel M (α ^ k - 1)
  rw [Int.cast_sub, Int.cast_pow, Int.cast_one] at h
  exact h

/-! Minimal periods of `x ↦ a * x` -/

theorem cx_fix_iff_dvd (M : ℕ) (a x : ZMod M) (k : ℕ) :
    (a ^ k - 1) * x = 0 ↔ Function.minimalPeriod (fun y : ZMod M => a * y) x ∣ k := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  show _ ↔ (fun y : ZMod M => a * y)^[k] x = x
  rw [mul_left_iterate_apply, sub_mul, one_mul, sub_eq_zero]

theorem cx_reg_iff (M : ℕ) (a x : ZMod M) (h : ℕ) (hh : 0 < h) (ha : a ^ h = 1) :
    (∀ k ∈ Finset.range h, 0 < k → (a ^ k - 1) * x ≠ 0) ↔
      Function.minimalPeriod (fun y : ZMod M => a * y) x = h := by
  have hd : Function.minimalPeriod (fun y : ZMod M => a * y) x ∣ h :=
    (cx_fix_iff_dvd M a x h).1 (by rw [ha, sub_self, zero_mul])
  have hp : 0 < Function.minimalPeriod (fun y : ZMod M => a * y) x :=
    Nat.pos_of_dvd_of_pos hd hh
  constructor
  · intro H
    by_contra hne
    have hlt : Function.minimalPeriod (fun y : ZMod M => a * y) x < h :=
      lt_of_le_of_ne (Nat.le_of_dvd hh hd) hne
    exact H _ (Finset.mem_range.2 hlt) hp ((cx_fix_iff_dvd M a x _).2 dvd_rfl)
  · intro H k hk hk0 hzero
    rw [cx_fix_iff_dvd, H] at hzero
    have h1 := Nat.le_of_dvd hk0 hzero
    have h2 := Finset.mem_range.1 hk
    omega

theorem cx_sum_card_mp (M : ℕ) [NeZero M] (a : ZMod M) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.divisors, (Finset.univ.filter
        (fun x : ZMod M => Function.minimalPeriod (fun y : ZMod M => a * y) x = i)).card =
      (Finset.univ.filter (fun x : ZMod M => (a ^ n - 1) * x = 0)).card := by
  have hfix : (Finset.univ.filter (fun x : ZMod M => (a ^ n - 1) * x = 0)) =
      Finset.univ.filter
        (fun x : ZMod M => Function.minimalPeriod (fun y : ZMod M => a * y) x ∣ n) :=
    Finset.filter_congr (fun x _ => cx_fix_iff_dvd M a x n)
  have hmaps : Set.MapsTo
      (fun x : ZMod M => Function.minimalPeriod (fun y : ZMod M => a * y) x)
      ↑(Finset.univ.filter
        (fun x : ZMod M => Function.minimalPeriod (fun y : ZMod M => a * y) x ∣ n))
      ↑n.divisors := by
    intro x hx
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    exact Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨hx', by omega⟩)
  rw [hfix, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · intro hx
    exact ⟨by rw [hx]; exact Nat.dvd_of_mem_divisors he, hx⟩
  · intro hx
    exact hx.2

/-! Points of exact period `h` come in orbits of size `h` -/

def cx_orb {X : Type*} [DecidableEq X] (f : X → X) (h : ℕ) (x : X) : Finset X :=
  (Finset.range h).image (fun i => f^[i] x)

theorem cx_mem_orb {X : Type*} [DecidableEq X] (f : X → X) (h : ℕ) (x y : X) :
    y ∈ cx_orb f h x ↔ ∃ i < h, f^[i] x = y := by
  unfold cx_orb
  simp only [Finset.mem_image, Finset.mem_range]

theorem cx_dvd_card_exact_period {X : Type*} [Fintype X] [DecidableEq X] (f : X → X) (h : ℕ)
    (hh : 0 < h) :
    h ∣ (Finset.univ.filter (fun x : X => Function.minimalPeriod f x = h)).card := by
  have hcard : ∀ x : X, Function.minimalPeriod f x = h → (cx_orb f h x).card = h := by
    intro x hx
    unfold cx_orb
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < Function.minimalPeriod f x := by
      rw [hx]; exact Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' : j < Function.minimalPeriod f x := by
      rw [hx]; exact Finset.mem_range.1 (Finset.mem_coe.1 hj)
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hi') (Set.mem_Iio.2 hj') hij
  have hstable : ∀ x : X, Function.minimalPeriod f x = h → ∀ y ∈ cx_orb f h x,
      Function.minimalPeriod f y = h ∧ cx_orb f h y = cx_orb f h x := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := (cx_mem_orb f h x y).1 hy
    have hper : x ∈ Function.periodicPts f :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [hx]; exact hh)
    have hy' : Function.minimalPeriod f (f^[i] x) = h := by
      rw [Function.minimalPeriod_apply_iterate hper]; exact hx
    refine ⟨hy', ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, _, rfl⟩ := (cx_mem_orb f h _ z).1 hz
      rw [cx_mem_orb]
      refine ⟨(j + i) % h, Nat.mod_lt _ hh, ?_⟩
      rw [← Function.iterate_add_apply]
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := j + i)
      rw [hx] at hmod
      exact hmod
    · have h1 := hcard x hx
      have h2 := hcard _ hy'
      omega
  rw [Finset.card_eq_sum_card_image (cx_orb f h)]
  rw [Finset.sum_const_nat (m := h)]
  · exact dvd_mul_left h _
  · intro T hT
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hT
    have hy' : Function.minimalPeriod f y = h := (Finset.mem_filter.1 hy).2
    refine Eq.trans ?_ (hcard y hy')
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hz⟩
      rw [← hz, cx_mem_orb]
      exact ⟨0, hh, rfl⟩
    · intro hz
      exact hstable y hy' z hz

/-! Part 1 -/

theorem cx_card_reg_eq (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (ha : (α : ZMod M) ^ h = 1) :
    ((coxeterRegularSet M α h).card : ℤ) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) := by
  have hreg : coxeterRegularSet M α h = Finset.univ.filter
      (fun x : ZMod M => Function.minimalPeriod (fun y : ZMod M => (α : ZMod M) * y) x = h) :=
    Finset.filter_congr (fun x _ => cx_reg_iff M (α : ZMod M) x h (by omega) ha)
  have hsum : ∀ n > 0, ∑ i ∈ n.divisors, ((Finset.univ.filter (fun x : ZMod M =>
        Function.minimalPeriod (fun y : ZMod M => (α : ZMod M) * y) x = i)).card : ℤ) =
      ((Nat.gcd (α ^ n - 1).natAbs M : ℕ) : ℤ) := by
    intro n hn
    have h1 := cx_sum_card_mp M (α : ZMod M) n hn
    have h2 : (Finset.univ.filter (fun x : ZMod M => ((α : ZMod M) ^ n - 1) * x = 0)).card =
        Nat.gcd (α ^ n - 1).natAbs M := cx_card_fixed M α n
    rw [h2] at h1
    exact_mod_cast h1
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.1 hsum) h (by omega)
  try simp only [Int.cast_id] at hinv
  rw [hreg, ← hinv]
  exact Nat.sum_divisorsAntidiagonal
    (fun i j => (ArithmeticFunction.moebius i : ℤ) * ((Nat.gcd (α ^ j - 1).natAbs M : ℕ) : ℤ))

theorem cx_dvd_reg (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (ha : (α : ZMod M) ^ h = 1) :
    h ∣ (coxeterRegularSet M α h).card := by
  have hreg : coxeterRegularSet M α h = Finset.univ.filter
      (fun x : ZMod M => Function.minimalPeriod (fun y : ZMod M => (α : ZMod M) * y) x = h) :=
    Finset.filter_congr (fun x _ => cx_reg_iff M (α : ZMod M) x h (by omega) ha)
  rw [hreg]
  exact cx_dvd_card_exact_period _ h (by omega)

/-! Arithmetic helpers -/

theorem cx_natAbs_pow_sub_one (q m : ℕ) (hq : 1 ≤ q) :
    ((q : ℤ) ^ m - 1).natAbs = q ^ m - 1 := by
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
  have h2 : ((q : ℤ) ^ m - 1) = ((q ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [h2, Int.natAbs_natCast]

theorem cx_natAbs_neg_pow_sub_one (q m : ℕ) (hm : Odd m) :
    ((-(q : ℤ)) ^ m - 1).natAbs = q ^ m + 1 := by
  rw [Odd.neg_pow hm]
  have h : -((q : ℤ) ^ m) - 1 = -(((q ^ m + 1 : ℕ) : ℤ)) := by push_cast; ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

theorem cx_cast_pow_eq_one {M q h : ℕ} (hq : 1 ≤ q) (hd : M ∣ q ^ h - 1) :
    ((q : ℤ) : ZMod M) ^ h = 1 := by
  have h1 : 1 ≤ q ^ h := Nat.one_le_pow _ _ (by omega)
  obtain ⟨c, hc⟩ := hd
  have h2 : q ^ h = M * c + 1 := by omega
  rw [Int.cast_natCast, ← Nat.cast_pow, h2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul, zero_add, Nat.cast_one]

theorem cx_moebius_sum_eq_zero (n : ℕ) (hn : n ≠ 1) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne hn] at h
  exact h

theorem cx_geom_mul (q n : ℕ) (hq : 1 ≤ q) :
    q ^ n - 1 = (q - 1) * ∑ i ∈ Finset.range n, q ^ i := by
  have h := geom_sum_mul_add (q - 1) n
  rw [Nat.sub_add_cancel hq] at h
  rw [← h, Nat.add_sub_cancel, Nat.mul_comm]

theorem cx_div_eq_geom (q n : ℕ) (hq : 2 ≤ q) :
    (q ^ n - 1) / (q - 1) = ∑ i ∈ Finset.range n, q ^ i :=
  (Nat.geomSum_eq hq n).symm

theorem cx_geom_split (q k m : ℕ) :
    ∑ i ∈ Finset.range (k * m), q ^ i =
      (∑ i ∈ Finset.range k, q ^ i) * ∑ j ∈ Finset.range m, (q ^ k) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add_one, Finset.sum_range_add (fun i => q ^ i) (k * m) k, ih,
      Finset.sum_range_succ (fun j => (q ^ k) ^ j)]
    have hshift : ∑ x ∈ Finset.range k, q ^ (k * m + x) =
        q ^ (k * m) * ∑ x ∈ Finset.range k, q ^ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_add]
    rw [hshift, ← pow_mul]
    ring

theorem cx_geom_modEq (y m r : ℕ) (hy : Nat.ModEq r y 1) :
    Nat.ModEq r (∑ j ∈ Finset.range m, y ^ j) m := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : Nat.ModEq r (y ^ m) 1 := by
      have h2 := hy.pow m
      rwa [one_pow] at h2
    exact ih.add h1

theorem cx_gcd_two_eq (a : ℕ) : Nat.gcd a 2 = if a % 2 = 0 then 2 else 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem cx_pow_mod_two (q k : ℕ) (hk : 0 < k) : q ^ k % 2 = q % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · rw [h]; simp [zero_pow (Nat.pos_iff_ne_zero.1 hk)]
  · rw [h]; simp

theorem cx_coprime_two_of_odd (d : ℕ) (hd : d % 2 = 1) : Nat.Coprime d 2 := by
  show Nat.gcd d 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, hd, Nat.gcd_one_left]

theorem cx_dvd_pow_add_one (q a b : ℕ) (hb : Odd b) : q ^ a + 1 ∣ q ^ (a * b) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (q ^ a) 1 hb
  rwa [one_pow, ← pow_mul] at h

theorem cx_gcd_sq (A t : ℕ) (hA : 1 ≤ A) :
    Nat.gcd (A ^ 2 - 1) (A ^ (2 * t + 1) + 1) = A + 1 := by
  have hsq : A ^ 2 - 1 = (A + 1) * (A - 1) := by
    have h1 : (A + 1) * (A - 1) + 1 = A ^ 2 := by
      obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    omega
  obtain ⟨c, hc⟩ := Nat.sub_one_dvd_pow_sub_one (A ^ 2) t
  have h1 : 1 ≤ (A ^ 2) ^ t := Nat.one_le_pow _ _ (pow_pos (by omega) 2)
  have hX : (A ^ 2) ^ t = (A ^ 2 - 1) * c + 1 := by omega
  have e : A ^ (2 * t + 1) + 1 = (A + 1) + (A ^ 2 - 1) * (A * c) := by
    have e1 : A ^ (2 * t + 1) = A * (A ^ 2) ^ t := by ring
    rw [e1, hX]
    ring
  rw [e, Nat.gcd_add_mul_left_right, Nat.gcd_eq_right ⟨A - 1, hsq⟩]

/-! Parts 2 to 5 -/

theorem cx_part2 (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) [NeZero (q ^ n - 1)] :
    ((coxeterRegularSet (q ^ n - 1) (q : ℤ) n).card : ℤ) = irredPolyCountNum q n := by
  rw [cx_card_reg_eq (q ^ n - 1) (q : ℤ) n (by omega) (cx_cast_pow_eq_one (by omega) dvd_rfl)]
  unfold irredPolyCountNum
  have hsum := cx_moebius_sum_eq_zero n (by omega)
  calc ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
          (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ)
      = ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ) -
          (ArithmeticFunction.moebius d : ℤ)) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
        have h1 : 1 ≤ q ^ (n / d) := Nat.one_le_pow _ _ (by omega)
        rw [cx_natAbs_pow_sub_one q (n / d) (by omega),
          Nat.gcd_eq_left (Nat.pow_sub_one_dvd_pow_sub_one q (Nat.div_dvd_of_dvd hdn)),
          Nat.cast_sub h1]
        push_cast
        ring
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ) := by
        rw [Finset.sum_sub_distrib, hsum, sub_zero]

theorem cx_part3_gcd (q n k : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ n) :
    Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
      ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k) := by
  obtain ⟨m, rfl⟩ := hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.zero_mul] at hn; omega
    · exact h0
  have hqk : Nat.ModEq (q - 1) (q ^ k) 1 := by
    have h0 : Nat.ModEq (q - 1) 1 q := (Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl
    have h2 := h0.symm.pow k
    rwa [one_pow] at h2
  have hmod : Nat.ModEq (q - 1) (∑ j ∈ Finset.range m, (q ^ k) ^ j) m :=
    cx_geom_modEq (q ^ k) m (q - 1) hqk
  rw [Nat.mul_div_cancel_left m hk0, cx_div_eq_geom q (k * m) hq, cx_div_eq_geom q k hq,
    cx_geom_split, cx_geom_mul q k (by omega), Nat.mul_comm (q - 1), Nat.gcd_mul_left]
  congr 1
  exact (Nat.gcd_comm _ _).trans (hmod.gcd_eq.trans (Nat.gcd_comm _ _))

theorem cx_part3_card (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q ^ n - 1) / (q - 1))] :
    ((coxeterRegularSet ((q ^ n - 1) / (q - 1)) (q : ℤ) n).card : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (((q ^ (n / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ) := by
  have hdvd : (q ^ n - 1) / (q - 1) ∣ q ^ n - 1 :=
    Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one q n)
  rw [cx_card_reg_eq ((q ^ n - 1) / (q - 1)) (q : ℤ) n hn (cx_cast_pow_eq_one (by omega) hdvd)]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  rw [cx_natAbs_pow_sub_one q (n / d) (by omega),
    cx_part3_gcd q n (n / d) hq hn (Nat.div_dvd_of_dvd hdn), Nat.div_div_self hdn (by omega)]

theorem cx_part3c (q : ℕ) (hq : 2 ≤ q) [NeZero ((q ^ 2 - 1) / (q - 1))] :
    (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card / 2 =
      if q % 2 = 0 then q / 2 else (q - 1) / 2 := by
  have h := cx_part3_card q 2 hq (by norm_num)
  rw [Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (show (1 : ℕ) ≠ 2 by norm_num)] at h
  have e1 : (q ^ (2 / 1) - 1) / (q - 1) * Nat.gcd (q - 1) 1 = q + 1 := by
    rw [Nat.div_one, Nat.gcd_one_right, Nat.mul_one, cx_div_eq_geom q 2 hq, geom_sum_two]
  have e2 : (q ^ (2 / 2) - 1) / (q - 1) * Nat.gcd (q - 1) 2 = Nat.gcd (q - 1) 2 := by
    rw [Nat.div_self (by norm_num : 0 < 2), pow_one, Nat.div_self (by omega : 0 < q - 1),
      Nat.one_mul]
  rw [e1, e2, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two] at h
  have hg := cx_gcd_two_eq (q - 1)
  have hc : (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card +
      Nat.gcd (q - 1) 2 = q + 1 := by
    omega
  rw [hg] at hc
  split_ifs at hc with h1 <;> split_ifs with h2 <;> omega

theorem cx_part4 (q n : ℕ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hodd : n % 2 = 1)
    [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (-(q : ℤ)) n).card : ℤ) = irredPolyCountNum q n := by
  have hnodd : Odd n := Nat.odd_iff.2 hodd
  have hpow : ((-(q : ℤ) : ℤ) : ZMod (q ^ n + 1)) ^ n = 1 := by
    have h0 : ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    have h1 : ((q : ZMod (q ^ n + 1))) ^ n = -1 := eq_neg_of_add_eq_zero_left h0
    rw [Int.cast_neg, Int.cast_natCast, Odd.neg_pow hnodd, h1, neg_neg]
  rw [cx_card_reg_eq (q ^ n + 1) (-(q : ℤ)) n (by omega) hpow]
  unfold irredPolyCountNum
  have hsum := cx_moebius_sum_eq_zero n (by omega)
  calc ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
          (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ)
      = ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ) +
          (ArithmeticFunction.moebius d : ℤ)) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hdodd : Odd d := Odd.of_dvd_nat hnodd hdn
        have hqodd : Odd (n / d) := Odd.of_dvd_nat hnodd (Nat.div_dvd_of_dvd hdn)
        have hdv : q ^ (n / d) + 1 ∣ q ^ n + 1 := by
          have h5 := cx_dvd_pow_add_one q (n / d) d hdodd
          rwa [Nat.div_mul_cancel hdn] at h5
        rw [cx_natAbs_neg_pow_sub_one q (n / d) hqodd, Nat.gcd_eq_left hdv]
        push_cast
        ring
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (q ^ (n / d) : ℤ) := by
        rw [Finset.sum_add_distrib, hsum, add_zero]

theorem cx_part5_gcd (q n k : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ 2 * n) :
    Nat.gcd (q ^ k - 1) (q ^ n + 1) =
      if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1 := by
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
  split_ifs with hkn
  · have hdvd : q ^ k - 1 ∣ q ^ n - 1 := Nat.pow_sub_one_dvd_pow_sub_one q hkn
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    obtain ⟨c, hc⟩ := hdvd
    have e : q ^ n + 1 = 2 + (q ^ k - 1) * c := by omega
    have hpar : (q ^ k - 1) % 2 = (q - 1) % 2 := by
      have h3 := cx_pow_mod_two q k hk0
      omega
    rw [e, Nat.gcd_add_mul_left_right, cx_gcd_two_eq, cx_gcd_two_eq, hpar]
  · have hkeven : k % 2 = 0 := by
      by_contra hodd
      exact hkn ((cx_coprime_two_of_odd k (by omega)).dvd_of_dvd_mul_left hk)
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have hjn : j ∣ n := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 hk
    obtain ⟨m, hm⟩ := hjn
    have hmodd : m % 2 = 1 := by
      by_contra hev
      obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      exact hkn ⟨m', by rw [hm, hm']; ring⟩
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    rw [Nat.mul_div_cancel_left j (by norm_num : 0 < 2), pow_mul', hm, ht, pow_mul]
    exact cx_gcd_sq (q ^ j) t (Nat.one_le_pow _ _ (by omega))

theorem cx_part5_card (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (q : ℤ) (2 * n)).card : ℤ) =
      (∑ d ∈ n.divisors.filter (fun d => d % 2 = 1),
        (ArithmeticFunction.moebius d : ℤ) * ((q ^ (n / d) + 1 : ℕ) : ℤ)) +
      (Nat.gcd (q - 1) 2 : ℤ) *
        ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (2 * e) : ℤ) := by
  have hpow : ((q : ℤ) : ZMod (q ^ n + 1)) ^ (2 * n) = 1 := by
    have h0 : ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    have h1 : ((q : ZMod (q ^ n + 1))) ^ n = -1 := eq_neg_of_add_eq_zero_left h0
    rw [Int.cast_natCast, pow_mul', h1, neg_one_sq]
  rw [cx_card_reg_eq (q ^ n + 1) (q : ℤ) (2 * n) (by omega) hpow]
  have hterm : ∀ d ∈ (2 * n).divisors,
      (ArithmeticFunction.moebius d : ℤ) *
          (Nat.gcd ((q : ℤ) ^ (2 * n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
        (ArithmeticFunction.moebius d : ℤ) *
          ((if 2 * n / d ∣ n then Nat.gcd (q - 1) 2 else q ^ (2 * n / d / 2) + 1 : ℕ) : ℤ) := by
    intro d hd
    rw [cx_natAbs_pow_sub_one q (2 * n / d) (by omega),
      cx_part5_gcd q n (2 * n / d) hq hn (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_filter_add_sum_filter_not (2 * n).divisors (fun d => d % 2 = 1)]
  congr 1
  · have hset : (2 * n).divisors.filter (fun d => d % 2 = 1) =
        n.divisors.filter (fun d => d % 2 = 1) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hodd⟩
        exact ⟨⟨(cx_coprime_two_of_odd d hodd).dvd_of_dvd_mul_left hd, by omega⟩, hodd⟩
      · rintro ⟨⟨hd, _⟩, hodd⟩
        exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩
    rw [hset]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd1, hodd⟩ := Finset.mem_filter.1 hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd1
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd1
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, Nat.mul_zero] at he; omega
      · exact h0
    have h2 : 2 * n / d = 2 * e := by
      rw [he, show 2 * (d * e) = d * (2 * e) by ring, Nat.mul_div_cancel_left _ hd0]
    have h3 : n / d = e := by
      rw [he, Nat.mul_div_cancel_left _ hd0]
    have hnot : ¬ (2 * e ∣ n) := by
      rintro ⟨c, hc⟩
      have h4 : d * e = (2 * c) * e := by rw [← he, hc]; ring
      have h5 := Nat.eq_of_mul_eq_mul_right he0 h4
      omega
    rw [h2, if_neg hnot, Nat.mul_div_cancel_left e (by norm_num : 0 < 2), h3]
  · rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij' (fun e => 2 * e) (fun d => d / 2)
    · intro e he
      have hen : e ∣ n := Nat.dvd_of_mem_divisors he
      show 2 * e ∈ (2 * n).divisors.filter (fun d => ¬ d % 2 = 1)
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_dvd_mul_left 2 hen, by omega⟩, by omega⟩
    · intro d hd
      obtain ⟨hd1, hev⟩ := Finset.mem_filter.1 hd
      have hdd : d ∣ 2 * n := Nat.dvd_of_mem_divisors hd1
      have hd2 : d = 2 * (d / 2) := by omega
      have hdd' : 2 * (d / 2) ∣ 2 * n := by rw [← hd2]; exact hdd
      exact Nat.mem_divisors.2 ⟨(Nat.mul_dvd_mul_iff_left (by norm_num)).1 hdd', by omega⟩
    · intro e _
      exact Nat.mul_div_cancel_left e (by norm_num)
    · intro d hd
      obtain ⟨_, hev⟩ := Finset.mem_filter.1 hd
      show 2 * (d / 2) = d
      omega
    · intro e he
      have hen : e ∣ n := Nat.dvd_of_mem_divisors he
      have h2 : 2 * n / (2 * e) = n / e := Nat.mul_div_mul_left n e (by norm_num)
      show (Nat.gcd (q - 1) 2 : ℤ) * (ArithmeticFunction.moebius (2 * e) : ℤ) =
        (ArithmeticFunction.moebius (2 * e) : ℤ) *
          ((if 2 * n / (2 * e) ∣ n then Nat.gcd (q - 1) 2
            else q ^ (2 * n / (2 * e) / 2) + 1 : ℕ) : ℤ)
      rw [h2, if_pos (Nat.div_dvd_of_dvd hen), mul_comm]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ α h hh ha
    exact ⟨fun k => Sol.cx_card_fixed M α k, Sol.cx_card_reg_eq M α h hh ha,
      Sol.cx_dvd_reg M α h hh ha⟩
  · intro q n hq hn _
    exact Sol.cx_part2 q n hq hn
  · intro q n hq hn
    exact ⟨fun k hk => Sol.cx_part3_gcd q n k hq hn hk, Sol.cx_part3_card q n hq hn⟩
  · intro q hq _
    exact Sol.cx_part3c q hq
  · intro q n hq hn hodd _
    exact Sol.cx_part4 q n hq hn hodd
  · intro q n hq hn
    exact ⟨fun k hk => Sol.cx_part5_gcd q n k hq hn hk, Sol.cx_part5_card q n hq hn⟩
