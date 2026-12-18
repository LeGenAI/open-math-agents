import OMAStatements.S_mo_45379

namespace Sol

open OMA.S_mo_45379
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/- Powers are taken in the endomorphism monoid, so multiplication is composition. -/
lemma iter_add (F : K →+* K) (a b : ℕ) (x : K) :
    (F ^ (a + b)) x = (F ^ a) ((F ^ b) x) := by
  rw [pow_add]
  rfl

lemma iter_comm (F : K →+* K) (a b : ℕ) (x : K) :
    (F ^ a) ((F ^ b) x) = (F ^ b) ((F ^ a) x) := by
  rw [← iter_add, ← iter_add, Nat.add_comm a b]

lemma iter_eval (F : K →+* K) (q : ℕ) (hF : ∀ x, F x = x ^ q) (i : ℕ) (x : K) :
    (F ^ i) x = x ^ (q ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [iter_add, pow_one, hF, map_pow, ih, pow_succ, pow_mul]

def dmap (F : K →+* K) (i : ℕ) : K →+ K :=
  (F ^ i).toAddMonoidHom - AddMonoidHom.id K

lemma dmap_apply (F : K →+* K) (i : ℕ) (x : K) :
    dmap F i x = (F ^ i) x - x := rfl

lemma dmap_zero_iff (F : K →+* K) (i : ℕ) (x : K) :
    dmap F i x = 0 ↔ (F ^ i) x = x := by
  rw [dmap_apply, sub_eq_zero]

def spaceD (F : K →+* K) (i : ℕ) : AddSubgroup K := (dmap F i).range

lemma mem_spaceD (F : K →+* K) (i : ℕ) (x : K) :
    x ∈ spaceD F i ↔ ∃ y, dmap F i y = x := Iff.rfl

lemma spaceD_card (F : K →+* K) (i : ℕ) :
    Nat.card (spaceD F i) * Nat.card {x : K // dmap F i x = 0} = Nat.card K := by
  change Nat.card (dmap F i).range * Nat.card (dmap F i).ker = _
  rw [← AddSubgroup.index_ker, AddSubgroup.index_mul_card]

section
open OMA.S_mo_45379
open scoped BigOperators

theorem power_fixed_card (L : Type*) [Field L] [Finite L] (d : ℕ) (hd : 0 < d)
    (hdvd : d - 1 ∣ Nat.card L - 1) :
    Nat.card {x : L // x ^ d = x} = d := by
  let U := (powMonoidHom (d - 1) : Lˣ →* Lˣ).ker
  let S := {x : L // x ^ d = x}
  have splitPow (x : L) : x ^ d = x ^ (d - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have test (u : Lˣ) : u ∈ U ↔ (u : L) ^ d = (u : L) := by
    change u ^ (d - 1) = 1 ↔ _
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, splitPow (u : L)]
    constructor
    · intro h
      rw [h, one_mul]
    · intro h
      exact mul_right_cancel₀ u.ne_zero (h.trans (one_mul (u : L)).symm)
  let f : Unit ⊕ ↥U → S := Sum.elim
    (fun _ => ⟨0, zero_pow hd.ne'⟩)
    (fun u => ⟨(u.val : L), (test u.val).mp u.property⟩)
  have fi : Function.Injective f := by
    intro i j hij
    have hv := congrArg (fun z : S => z.val) hij
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact (j.val.ne_zero hv.symm).elim
    · exact (i.val.ne_zero hv).elim
    · exact congrArg Sum.inr (Subtype.ext (Units.ext hv))
  have fs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    by_cases hz : x = 0
    · exact ⟨Sum.inl (), Subtype.ext hz.symm⟩
    · let u := Units.mk0 x hz
      exact ⟨Sum.inr ⟨u, (test u).mpr hx⟩, Subtype.ext rfl⟩
  have hu : Nat.card U = d - 1 := by
    unfold U
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_eq_right hdvd]
  change Nat.card S = d
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨fi, fs⟩), Nat.card_sum,
    Nat.card_unique (α := Unit), hu, Nat.add_comm, Nat.sub_add_cancel hd]
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem dmap_fixed_card [Finite K] (F : K →+* K) (q N i : ℕ)
    (hq : 0 < q) (hF : ∀ x, F x = x ^ q) (hK : Nat.card K = q ^ N) (hi : i ∣ N) :
    Nat.card {x : K // dmap F i x = 0} = q ^ i := by
  calc
    _ = Nat.card {x : K // x ^ (q ^ i) = x} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      rw [dmap_zero_iff, iter_eval F q hF]
    _ = q ^ i := by
      apply power_fixed_card K (q ^ i) (pow_pos hq i)
      rw [hK]
      exact Nat.pow_sub_one_dvd_pow_sub_one q hi
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem spaceD_step (F : K →+* K) (a b : ℕ) :
    spaceD F a ⊔ spaceD F (b + a) = spaceD F a ⊔ spaceD F b := by
  have step (x : K) :
      dmap F (b + a) x = dmap F a ((F ^ b) x) + dmap F b x := by
    rw [dmap_apply, dmap_apply, dmap_apply, Nat.add_comm b a, iter_add,
      sub_add_sub_cancel]
  have mem (i : ℕ) (x : K) : dmap F i x ∈ spaceD F i :=
    (mem_spaceD F i _).mpr ⟨x, rfl⟩
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · intro y hy
    obtain ⟨x, rfl⟩ := (mem_spaceD F (b + a) y).mp hy
    exact AddSubgroup.mem_sup.mpr
      ⟨_, mem a ((F ^ b) x), _, mem b x, (step x).symm⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := (mem_spaceD F b y).mp hy
    refine AddSubgroup.mem_sup.mpr
      ⟨_, neg_mem (mem a ((F ^ b) x)), _, mem (b + a) x, ?_⟩
    rw [step, neg_add_cancel_left]
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem spaceD_gcd (F : K →+* K) (a b : ℕ) :
    spaceD F a ⊔ spaceD F b = spaceD F (Nat.gcd a b) := by
  have reduce (a r k : ℕ) :
      spaceD F a ⊔ spaceD F (r + k * a) = spaceD F a ⊔ spaceD F r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, spaceD_step, ih]
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    rw [Nat.gcd_zero_left]
    apply sup_eq_right.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := (mem_spaceD F 0 y).mp hy
    rw [dmap_apply, pow_zero, RingHom.one_def, RingHom.id_apply, sub_self]
    exact (spaceD F b).zero_mem
  | H1 a b _ ih =>
    conv_lhs => rw [← Nat.mod_add_div' b a]
    rw [reduce, sup_comm, ih, ← Nat.gcd_rec a b]
end

lemma spaceD_le (F : K →+* K) (a : ℕ) : spaceD F a ≤ spaceD F 1 := by
  have h : spaceD F a ⊔ spaceD F 1 = spaceD F 1 := by rw [spaceD_gcd, Nat.gcd_one_right]
  exact sup_eq_right.mp h

/- Coefficients on all of ℕ. Only the bridge to langTop needs a power map. -/
def unitSeq (k : ℕ) : K := if k = 0 then 1 else 0

def twMul (F : K →+* K) (u v : ℕ → K) (k : ℕ) : K :=
  ∑ i ∈ Finset.range (k + 1), u i * (F ^ i) (v (k - i))

def twPow (F : K →+* K) (u : ℕ → K) : ℕ → ℕ → K
  | 0 => unitSeq
  | j + 1 => twMul F u (twPow F u j)

def invSeq (F : K →+* K) (n : ℕ) (x : ℕ → K) : ℕ → K :=
  ∑ j ∈ Finset.range (n + 1), twPow F (-x) j

def topCoeff (F : K →+* K) (n : ℕ) (x : ℕ → K) : K :=
  twMul F ((F ^ n) ∘ (unitSeq + x)) (invSeq F n x) n

def pad {n : ℕ} (x : Fin n → K) (i : ℕ) : K :=
  if hi : 0 < i ∧ i ≤ n then x ⟨i - 1, by omega⟩ else 0

lemma pad_zero {n : ℕ} (x : Fin n → K) : pad x 0 = 0 := by simp [pad]

lemma twMul_assoc (F : K →+* K) (u v w : ℕ → K) :
    twMul F (twMul F u v) w = twMul F u (twMul F v w) := by
  funext k
  let f (i a : ℕ) := u i * (F ^ i) (v (a - i)) * (F ^ a) (w (k - a))
  have hx := Finset.sum_Ico_Ico_comm 0 (k + 1) f
  simp only [Nat.Ico_zero_eq_range] at hx
  calc
    _ = ∑ a ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (a + 1), f i a := by
      simp only [twMul, Finset.sum_mul, f]
    _ = ∑ i ∈ Finset.range (k + 1), ∑ a ∈ Finset.Ico i (k + 1), f i a := hx.symm
    _ = _ := by
      unfold twMul
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hik := Finset.mem_range.mp hi
      rw [Finset.sum_Ico_eq_sum_range, show k + 1 - i = k - i + 1 by omega,
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      dsimp only [f]
      rw [show i + j - i = j by omega,
        show k - (i + j) = k - i - j by omega,
        iter_add F i j, map_mul, mul_assoc]

section
open OMA.S_mo_45379
open scoped BigOperators


theorem twMul_unit (F : K →+* K) (u : ℕ → K) :
    twMul F unitSeq u = u ∧ twMul F u unitSeq = u := by
  constructor
  · funext k
    rw [twMul, Finset.sum_eq_single 0]
    · simp [unitSeq]
    · intro i _ hi
      simp [unitSeq, hi]
    · simp
  · funext k
    rw [twMul, Finset.sum_eq_single k]
    · simp [unitSeq]
    · intro i hi hik
      have hi' := Finset.mem_range.mp hi
      have h : k - i ≠ 0 := by omega
      simp [unitSeq, h]
    · simp
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem twMul_sum_right (F : K →+* K) (u : ℕ → K) (v : ℕ → ℕ → K) (r : ℕ) :
    twMul F u (∑ j ∈ Finset.range r, v j) =
      ∑ j ∈ Finset.range r, twMul F u (v j) := by
  funext k
  simp only [twMul, Finset.sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem twMul_sum_left (F : K →+* K) (u : ℕ → K) (v : ℕ → ℕ → K) (r : ℕ) :
    twMul F (∑ j ∈ Finset.range r, v j) u =
      ∑ j ∈ Finset.range r, twMul F (v j) u := by
  funext k
  simp only [twMul, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
end

lemma twMul_skew (F : K →+* K) (q : ℕ) (hF : ∀ x, F x = x ^ q) (u v : ℕ → K) :
    twMul F u v = skewMul q u v := by
  funext k
  simp only [twMul, skewMul, iter_eval F q hF]

lemma twPow_skew (F : K →+* K) (q : ℕ) (hF : ∀ x, F x = x ^ q) (u : ℕ → K) (j : ℕ) :
    twPow F u j = skewPow q u j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [twPow, skewPow, ih, twMul_skew F q hF]

section
open OMA.S_mo_45379
open scoped BigOperators


theorem lang_bridge (F : K →+* K) (q : ℕ) (hF : ∀ x, F x = x ^ q)
    {n : ℕ} (x : Fin n → K) :
    langTop q x = topCoeff F n (pad x) := by
  have hseq : (F ^ n) ∘ (unitSeq + pad x) =
      fun i => if i = 0 then (1 : K) else pad x i ^ (q ^ n) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [unitSeq, pad_zero]
    · simpa [unitSeq, hi] using iter_eval F q hF n (pad x i)
  rw [topCoeff, hseq, invSeq, twMul_sum_right, Finset.sum_apply]
  simp only [langTop, twMul_skew F q hF, twPow_skew F q hF]
  rfl
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem twPow_order (F : K →+* K) (u : ℕ → K) (hu : u 0 = 0)
    (j k : ℕ) (hk : k < j) : twPow F u j k = 0 := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    rw [twPow, twMul]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : i = 0
    · rw [h, hu, zero_mul]
    · have hik := Finset.mem_range.mp hi
      rw [ih (k - i) (by omega), map_zero, mul_zero]
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem twPow_right (F : K →+* K) (u : ℕ → K) (j : ℕ) :
    twMul F (twPow F u j) u = twPow F u (j + 1) := by
  induction j with
  | zero => exact (twMul_unit F u).1.trans (twMul_unit F u).2.symm
  | succ j ih =>
    change twMul F (twMul F u (twPow F u j)) u = twMul F u (twPow F u (j + 1))
    rw [twMul_assoc, ih]
end

lemma inv_products (F : K →+* K) (n : ℕ) (x : ℕ → K) (hx : x 0 = 0)
    (k : ℕ) (hk : k ≤ n) :
    twMul F (unitSeq + x) (invSeq F n x) k = unitSeq k ∧
    twMul F (invSeq F n x) (unitSeq + x) k = unitSeq k := by
  let u : ℕ → K := -x
  let p := twPow F u
  let B := invSeq F n x
  let S := ∑ j ∈ Finset.range (n + 1), p (j + 1)
  have hu : u 0 = 0 := by simp [u, hx]
  have tel : B k - S k = unitSeq k := by
    have h := (Finset.sum_range_succ p (n + 1)).symm.trans
      (Finset.sum_range_succ' p (n + 1))
    have e := congrFun h k
    change B k + p (n + 1) k = S k + unitSeq k at e
    have h0 : p (n + 1) k = 0 := twPow_order F u hu _ _ (by omega)
    rw [h0, add_zero] at e
    exact sub_eq_iff_eq_add'.2 e
  have left : twMul F u B = S := by
    change twMul F u (∑ j ∈ Finset.range (n + 1), twPow F u j) = _
    rw [twMul_sum_right]
    rfl
  have right : twMul F B u = S := by
    change twMul F (∑ j ∈ Finset.range (n + 1), twPow F u j) u = _
    rw [twMul_sum_left]
    exact Finset.sum_congr rfl (fun j _ => twPow_right F u j)
  have dl : twMul F (unitSeq + x) B k = twMul F unitSeq B k - twMul F u B k := by
    simp only [twMul, Pi.add_apply, u, Pi.neg_apply, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_neg_eq_add]
  have dr : twMul F B (unitSeq + x) k = twMul F B unitSeq k - twMul F B u k := by
    simp only [twMul, Pi.add_apply, u, Pi.neg_apply, map_add, map_neg, mul_add, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_neg_eq_add]
  constructor
  · change twMul F (unitSeq + x) B k = _
    rw [dl, (twMul_unit F B).1, left]
    exact tel
  · change twMul F B (unitSeq + x) k = _
    rw [dr, (twMul_unit F B).2, right]
    exact tel

section
open OMA.S_mo_45379
open scoped BigOperators


theorem inv_rec (F : K →+* K) (n : ℕ) (x : ℕ → K) (hx : x 0 = 0)
    (k : ℕ) (hk : k ≤ n) :
    invSeq F n x k + x k = unitSeq k -
      ∑ i ∈ (Finset.range k).erase 0, x i * (F ^ i) (invSeq F n x (k - i)) := by
  have h0 : invSeq F n x 0 = 1 := by
    simpa [twMul, unitSeq, hx] using (inv_products F n x hx 0 (Nat.zero_le n)).1
  have h := (inv_products F n x hx k hk).1
  have hu := congrFun (twMul_unit F (invSeq F n x)).1 k
  simp only [twMul, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h hu
  rw [hu, Finset.sum_range_succ, Nat.sub_self, h0, map_one, mul_one] at h
  rw [Finset.sum_erase _, eq_sub_iff_add_eq, add_assoc, add_comm (x k)]
  · exact h
  · simp [hx]
end

lemma inv_zero (F : K →+* K) (n : ℕ) (x : ℕ → K) (hx : x 0 = 0) :
    invSeq F n x 0 = 1 := by
  simpa [unitSeq, hx] using inv_rec F n x hx 0 (Nat.zero_le _)

section
open OMA.S_mo_45379
open scoped BigOperators


theorem inv_prefix (F : K →+* K) (n r : ℕ) (x y : ℕ → K)
    (hx : x 0 = 0) (hy : y 0 = 0) (k : ℕ) (hk : k ≤ n)
    (h : ∀ i, i < k → y i = (F ^ r) (x i)) :
    invSeq F n y k + y k = (F ^ r) (invSeq F n x k + x k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hu : (F ^ r) (unitSeq k) = unitSeq k := by
      unfold unitSeq
      split <;> simp
    rw [inv_rec F n y hy k hk, inv_rec F n x hx k hk, map_sub, hu, map_sum]
    apply congrArg (fun z : K => unitSeq k - z)
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    have hik := Finset.mem_range.mp hmem
    have hj : k - i < k := by omega
    have hb := ih (k - i) hj (hj.le.trans hk) (fun a ha => h a (ha.trans hj))
    rw [map_add, h (k - i) hj] at hb
    rw [h i hik, add_right_cancel hb, map_mul, iter_comm F i r]
end

lemma inv_same (F : K →+* K) (n : ℕ) (x y : ℕ → K)
    (hx : x 0 = 0) (hy : y 0 = 0) (k : ℕ) (hk : k ≤ n)
    (h : ∀ i, i ≤ k → y i = x i) :
    invSeq F n y k = invSeq F n x k := by
  have hh := inv_prefix F n 0 x y hx hy k hk (fun i hi => by simpa using h i hi.le)
  simpa [h k le_rfl] using hh

lemma inv_dmap (F : K →+* K) (n : ℕ) (x : ℕ → K) (hx : x 0 = 0)
    (k : ℕ) (hk : k ≤ n) (h : ∀ i, i < k → dmap F n (x i) = 0) :
    dmap F n (invSeq F n x k) = -dmap F n (x k) := by
  have hh := inv_prefix F n n x x hx hx k hk
    (fun i hi => ((dmap_zero_iff F n _).mp (h i hi)).symm)
  rw [map_add] at hh
  rw [dmap_apply, dmap_apply]
  linear_combination -hh

section
open OMA.S_mo_45379
open scoped BigOperators


theorem top_expand (F : K →+* K) (n : ℕ) (hn : 0 < n)
    (x : ℕ → K) (hx : x 0 = 0) :
    topCoeff F n x = ∑ i ∈ Finset.range (n + 1),
      dmap F n (x i) * (F ^ i) (invSeq F n x (n - i)) := by
  have hz : twMul F (unitSeq + x) (invSeq F n x) n = 0 := by
    rw [(inv_products F n x hx n le_rfl).1]
    simp [unitSeq, hn.ne']
  calc
    _ = topCoeff F n x - twMul F (unitSeq + x) (invSeq F n x) n := by
      rw [hz, sub_zero]
    _ = _ := by
      unfold topCoeff twMul
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hu : (F ^ n) (unitSeq i) = unitSeq i := by
        unfold unitSeq
        split <;> simp
      rw [← sub_mul, Function.comp_apply, Pi.add_apply, map_add, hu,
        add_sub_add_left_eq_sub, dmap_apply]
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem top_mem_one (F : K →+* K) (n : ℕ) (hn : 0 < n)
    (x : ℕ → K) (hx : x 0 = 0) :
    topCoeff F n x ∈ spaceD F 1 := by
  let g : ℕ → K := unitSeq + x
  let B := invSeq F n x
  let f (j : ℕ) := B j * (F ^ j) (g (n - j))
  have hz : (∑ i ∈ Finset.range (n + 1), f (n - i)) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range (n + 1), f j := Finset.sum_range_reflect f (n + 1)
      _ = unitSeq n := (inv_products F n x hx n le_rfl).2
      _ = 0 := if_neg hn.ne'
  have h : topCoeff F n x =
      ∑ i ∈ Finset.range (n + 1), dmap F i (f (n - i)) := by
    simp only [dmap_apply, Finset.sum_sub_distrib, hz, sub_zero]
    unfold topCoeff twMul
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only [f, Function.comp_apply]
    rw [map_mul, ← iter_add, show i + (n - i) = n by omega,
      show n - (n - i) = i by omega, mul_comm]
  rw [h]
  refine sum_mem fun i _ => ?_
  exact spaceD_le F i ((mem_spaceD F i _).mpr ⟨f (n - i), rfl⟩)
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem top_mem_fixed (F : K →+* K) (n h : ℕ) (hn : n = h + (h + 1))
    (x : ℕ → K) (hx : x 0 = 0) (hf : ∀ i, i ≤ h → dmap F n (x i) = 0) :
    topCoeff F n x ∈ spaceD F n := by
  rw [top_expand F n (by omega) x hx]
  apply (spaceD F n).sum_mem
  intro i _
  by_cases hi : i ≤ h
  · rw [hf i hi, zero_mul]
    exact (spaceD F n).zero_mem
  have hj : n - i ≤ h := by omega
  have hfix : (F ^ n) (invSeq F n x (n - i)) = invSeq F n x (n - i) := by
    apply (dmap_zero_iff F n _).mp
    rw [inv_dmap F n x hx (n - i) (Nat.sub_le _ _) (fun j hji => hf j (by omega)),
      hf (n - i) hj, neg_zero]
  refine (mem_spaceD F n _).mpr ⟨x i * (F ^ i) (invSeq F n x (n - i)), ?_⟩
  rw [dmap_apply, map_mul, iter_comm F n i, hfix, dmap_apply, sub_mul]
end

/- Translation in a single high coordinate. The case t = 0 moves the last one. -/
def pulse (l : ℕ) (y : K) (i : ℕ) : K := if i = l then y else 0

lemma top_shift_raw (F : K →+* K) (n l t : ℕ) (hn : l + t = n) (hlt : t < l)
    (x : ℕ → K) (hx : x 0 = 0) (hf : ∀ i, i < t → dmap F n (x i) = 0) (y : K) :
    topCoeff F n (x + pulse l y) = topCoeff F n x +
      dmap F n y * (F ^ l) (invSeq F n x t) - dmap F n (x t) * (F ^ t) y := by
  let z := x + pulse l y
  have hl : 0 < l := by omega
  have hlow (i : ℕ) (hi : i ≠ l) : z i = x i := by simp [z, pulse, hi]
  have hz : z 0 = 0 := (hlow 0 (by omega)).trans hx
  have hzl : z l = x l + y := by simp [z, pulse]
  have hsame (k : ℕ) (hk : k < l) : invSeq F n z k = invSeq F n x k :=
    inv_same F n x z hx hz k (by omega) (fun i hi => hlow i (by omega))
  have hL : invSeq F n z l = invSeq F n x l - y := by
    have hh := inv_prefix F n 0 x z hx hz l (by omega)
      (fun i hi => by simpa using hlow i (by omega))
    rw [hzl, pow_zero, RingHom.one_def, RingHom.id_apply] at hh
    linear_combination hh
  let f (u : ℕ → K) (i : ℕ) := dmap F n (u i) * (F ^ i) (invSeq F n u (n - i))
  let A := dmap F n y * (F ^ l) (invSeq F n x t)
  let B := dmap F n (x t) * (F ^ t) y
  have term (i : ℕ) (_hi : i ∈ Finset.range (n + 1)) :
      f z i - f x i = (if i = l then A else 0) - (if i = t then B else 0) := by
    by_cases hil : i = l
    · subst i
      dsimp only [f, A]
      rw [hzl, map_add, show n - l = t by omega, hsame t hlt,
        if_pos rfl, if_neg (by omega : l ≠ t)]
      ring
    rw [if_neg hil]
    dsimp only [f]
    rw [hlow i hil]
    by_cases hit : i = t
    · subst i
      dsimp only [B]
      rw [show n - t = l by omega, hL, map_sub, if_pos rfl]
      ring
    rw [if_neg hit]
    rcases lt_or_gt_of_ne hit with hi' | hi'
    · rw [hf i hi', zero_mul, zero_mul]
    · rw [hsame (n - i) (by omega), sub_self, sub_self]
  have hs := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl term
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  have ml : l ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have mt : t ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  simp only [Finset.sum_ite_eq', if_pos ml, if_pos mt] at hs
  change topCoeff F n z = topCoeff F n x + A - B
  rw [top_expand F n (by omega) z hz, top_expand F n (by omega) x hx]
  change (∑ i ∈ Finset.range (n + 1), f z i) = (∑ i ∈ Finset.range (n + 1), f x i) + A - B
  linear_combination hs

section
open OMA.S_mo_45379
open scoped BigOperators


theorem shift_identity (F : K →+* K) (n l t : ℕ) (hn : l + t = n)
    (a c y : K) (hc : dmap F n c = -a) :
    dmap F n y * (F ^ l) c - a * (F ^ t) y =
      dmap F n (y * (F ^ l) c) + dmap F l (a * (F ^ t) y) := by
  rw [dmap_apply, sub_eq_iff_eq_add', ← sub_eq_add_neg] at hc
  simp only [dmap_apply, map_mul]
  rw [iter_comm F n l c, hc, map_sub, ← iter_add F l t y, hn]
  ring
end

lemma top_shift (F : K →+* K) (n l t : ℕ) (hn : l + t = n) (hlt : t < l)
    (x : ℕ → K) (hx : x 0 = 0) (hf : ∀ i, i < t → dmap F n (x i) = 0) (y : K) :
    topCoeff F n (x + pulse l y) = topCoeff F n x +
      (dmap F n (y * (F ^ l) (invSeq F n x t)) +
        dmap F l (dmap F n (x t) * (F ^ t) y)) := by
  rw [top_shift_raw F n l t hn hlt x hx hf, add_sub_assoc,
    shift_identity F n l t hn _ _ _ (inv_dmap F n x hx t (by omega) hf)]

lemma top_last (F : K →+* K) (n : ℕ) (hn : 0 < n)
    (x : ℕ → K) (hx : x 0 = 0) (w : K) :
    topCoeff F n (x + pulse n w) = topCoeff F n x + dmap F n w := by
  rw [top_shift_raw F n n 0 (Nat.add_zero _) hn x hx (by intro i hi; omega),
    inv_zero F n x hx, hx]
  simp

section
open OMA.S_mo_45379
open scoped BigOperators


theorem solve_shift [Finite K] (F : K →+* K) (n l t : ℕ) (hcop : n.Coprime l)
    (a c e : K) (ha : a ≠ 0) (he : e ∈ spaceD F 1) :
    ∃ y w : K, dmap F n (y * c) + dmap F l (a * (F ^ t) y) + dmap F n w = e := by
  have hsup : e ∈ spaceD F n ⊔ spaceD F l := by
    rw [spaceD_gcd, hcop.gcd_eq_one]
    exact he
  obtain ⟨u, hu, v, hv, huv⟩ := AddSubgroup.mem_sup.mp hsup
  obtain ⟨b, rfl⟩ := (mem_spaceD F n u).mp hu
  obtain ⟨z, rfl⟩ := (mem_spaceD F l v).mp hv
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective (F ^ t).injective (a⁻¹ * z)
  refine ⟨y, b - y * c, ?_⟩
  rw [hy, mul_inv_cancel_left₀ ha, map_sub, ← huv]
  abel
end

/- Prefixes and completions. The prefix length h is independent of n in these definitions. -/
def row {h : ℕ} (u : Fin h → K) (v : Fin (h + 1) → K) : ℕ → K :=
  pad (Fin.append u v)

def stable (F : K →+* K) (n : ℕ) {h : ℕ} (u : Fin h → K) : Prop :=
  ∀ j, dmap F n (u j) = 0

def covers {A : Type*} [Add A] (f : A → K) (J : AddSubgroup K) : Prop :=
  (∀ v, f v ∈ J) ∧ ∀ e ∈ J, ∃ d : A, ∀ v, f (v + d) = f v + e

lemma row_zero {h : ℕ} (u : Fin h → K) (v : Fin (h + 1) → K) : row u v 0 = 0 :=
  pad_zero _

section
open OMA.S_mo_45379
open scoped BigOperators


theorem row_low {h : ℕ} (u : Fin h → K) (v : Fin (h + 1) → K) (i : ℕ) (hi : i ≤ h) :
    row u v i = pad u i := by
  by_cases hi0 : i = 0
  · rw [hi0, row_zero, pad_zero]
  unfold row pad
  rw [dif_pos (show 0 < i ∧ i ≤ h + (h + 1) by omega),
      dif_pos (show 0 < i ∧ i ≤ h by omega)]
  exact Fin.append_left u v ⟨i - 1, by omega⟩
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem row_shift {h : ℕ} (u : Fin h → K) (l : ℕ) (hl : h < l)
    (hu : l ≤ h + (h + 1)) (y : K) :
    ∃ d : Fin (h + 1) → K, ∀ v, row u (v + d) = row u v + pulse l y := by
  let d : Fin (h + 1) → K := fun j => pulse l y (h + 1 + j.val)
  refine ⟨d, ?_⟩
  intro v
  funext i
  rw [Pi.add_apply]
  by_cases hi : i ≤ h
  · rw [row_low u (v + d) i hi, row_low u v i hi]
    simp [pulse, show i ≠ l by omega]
  by_cases hi' : i ≤ h + (h + 1)
  · let j : Fin (h + 1) := ⟨i - 1 - h, by omega⟩
    have hij : (⟨i - 1, by omega⟩ : Fin (h + (h + 1))) = Fin.natAdd h j := by
      apply Fin.ext
      change i - 1 = h + (i - 1 - h)
      omega
    have hr (w : Fin (h + 1) → K) : row u w i = w j := by
      unfold row pad
      rw [dif_pos (show 0 < i ∧ i ≤ h + (h + 1) by omega), hij, Fin.append_right]
    have hj : h + 1 + j.val = i := by dsimp [j]; omega
    rw [hr, hr, Pi.add_apply]
    unfold d
    rw [hj]
  · simp [row, pad, hi', pulse, show i ≠ l by omega]
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem stable_pad (F : K →+* K) (n : ℕ) {h : ℕ} (u : Fin h → K) :
    stable F n u ↔ ∀ i, i ≤ h → dmap F n (pad u i) = 0 := by
  constructor
  · intro hu i hi
    by_cases hi0 : i = 0
    · rw [hi0, pad_zero, map_zero]
    rw [pad, dif_pos (show 0 < i ∧ i ≤ h by omega)]
    exact hu ⟨i - 1, by omega⟩
  · intro hp j
    have hj := hp (j.val + 1) j.isLt
    rw [pad, dif_pos (show 0 < j.val + 1 ∧ j.val + 1 ≤ h by omega)] at hj
    exact hj
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem first_move (F : K →+* K) (n : ℕ) {h : ℕ} (u : Fin h → K) (hu : ¬stable F n u) :
    ∃ t, 0 < t ∧ t ≤ h ∧ dmap F n (pad u t) ≠ 0 ∧
      ∀ i, i < t → dmap F n (pad u i) = 0 := by
  classical
  rw [stable_pad] at hu
  push Not at hu
  obtain ⟨ht, hne⟩ := Nat.find_spec hu
  refine ⟨Nat.find hu, ?_, ht, hne, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hzero
    apply hne
    rw [hzero, pad_zero, map_zero]
  · intro i hi
    by_contra hmove
    exact Nat.find_min hu hi ⟨hi.le.trans ht, hmove⟩
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem covers_stable (F : K →+* K) (n h : ℕ) (hn : n = h + (h + 1))
    (u : Fin h → K) (hu : stable F n u) :
    covers (fun v => topCoeff F n (row u v)) (spaceD F n) := by
  constructor
  · intro v
    apply top_mem_fixed F n h hn _ (row_zero u v)
    intro i hi
    rw [row_low u v i hi]
    exact (stable_pad F n u).mp hu i hi
  · intro e he
    obtain ⟨w, rfl⟩ := (mem_spaceD F n e).mp he
    obtain ⟨d, hd⟩ := row_shift u n (by omega) hn.le w
    refine ⟨d, ?_⟩
    intro v
    change topCoeff F n (row u (v + d)) = topCoeff F n (row u v) + dmap F n w
    rw [hd v, top_last F n (by omega) _ (row_zero u v)]
end

lemma covers_moving [Finite K] (F : K →+* K) (n h : ℕ) (hn : n = h + (h + 1))
    (hp : n.Prime) (u : Fin h → K) (hu : ¬stable F n u) :
    covers (fun v => topCoeff F n (row u v)) (spaceD F 1) := by
  obtain ⟨t, ht, hth, ha, hf⟩ := first_move F n u hu
  let l := n - t
  have hlt : t < l := by dsimp [l]; omega
  have heq : l + t = n := by dsimp [l]; omega
  have hcop : n.Coprime l := hp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by omega : 0 < l) hd
    omega)
  refine ⟨fun v => top_mem_one F n hp.pos _ (row_zero u v), ?_⟩
  intro e he
  obtain ⟨y, w, hw⟩ := solve_shift F n l t hcop (dmap F n (pad u t))
    ((F ^ l) (invSeq F n (pad u) t)) e ha he
  obtain ⟨d, hd⟩ := row_shift u l (by omega) (by omega) y
  obtain ⟨b, hb⟩ := row_shift u n (by omega) (by omega) w
  refine ⟨d + b, ?_⟩
  intro v
  have hlow (i : ℕ) (hi : i < t) : dmap F n (row u v i) = 0 := by
    rw [row_low u v i (by omega)]
    exact hf i hi
  have hi := inv_same F n (pad u) (row u v) (pad_zero u) (row_zero u v) t
    (by omega) (fun i hi => row_low u v i (by omega))
  change topCoeff F n (row u (v + (d + b))) = topCoeff F n (row u v) + e
  rw [← add_assoc, hb, top_last F n hp.pos _ (row_zero u (v + d)), hd,
    top_shift F n l t heq hlt _ (row_zero u v) hlow, hi, row_low u v t hth,
    add_assoc, hw]

/- Finite counting. All the cardinalities in statements use Nat.card. -/
section
open OMA.S_mo_45379
open scoped BigOperators


theorem card_of_covers [Finite K] {A : Type*} [AddGroup A] [Finite A]
    (f : A → K) (J : AddSubgroup K) (hc : covers f J) :
    Nat.card J * Nat.card {v : A // f v = 0} = Nat.card A := by
  classical
  letI : Fintype ↥J := Fintype.ofFinite _
  have same (e : J) :
      Nat.card {v : A // f v = (e : K)} = Nat.card {v : A // f v = 0} := by
    obtain ⟨d, hd⟩ := hc.2 e e.property
    symm
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Equiv.addRight d) ?_
    intro v
    change f v = 0 ↔ f (v + d) = (e : K)
    rw [hd, add_eq_right]
  have hall := Nat.card_congr (Equiv.sigmaSubtypeFiberEquiv f (fun e => e ∈ J) hc.1)
  change Nat.card (Σ e : ↥J, {v : A // f v = (e : K)}) = Nat.card A at hall
  rw [Nat.card_sigma] at hall
  simpa only [same, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] using hall
end

lemma completion_count [Finite K] (F : K →+* K) (j h : ℕ)
    (f : (Fin (h + 1) → K) → K) (hc : covers f (spaceD F j)) :
    Nat.card {v // f v = 0} =
      Nat.card {x : K // dmap F j x = 0} * Nat.card K ^ h := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(spaceD F j)))
  rw [card_of_covers f _ hc, ← mul_assoc, spaceD_card, Nat.card_fun, Nat.card_fin, pow_succ']

section
open OMA.S_mo_45379
open scoped BigOperators

theorem card_two_cases {A B : Type*} [Finite A] [Finite B] (P : A → B → Prop)
    (G : A → Prop) (b c : ℕ)
    (hg : ∀ u, G u → Nat.card {v : B // P u v} = b + c)
    (hb : ∀ u, ¬G u → Nat.card {v : B // P u v} = b) :
    Nat.card {z : A × B // P z.1 z.2} = Nat.card A * b + Nat.card {u // G u} * c := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  have fiber (u : A) : Nat.card {v : B // P u v} = b + (if G u then c else 0) := by
    by_cases h : G u
    · rw [hg u h, if_pos h]
    · rw [hb u h, if_neg h, add_zero]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), Nat.card_sigma]
  simp_rw [fiber]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
end

lemma stable_card (F : K →+* K) (n h : ℕ) :
    Nat.card {u : Fin h → K // stable F n u} = Nat.card {x : K // dmap F n x = 0} ^ h := by
  let e : {u : Fin h → K // stable F n u} ≃ (Fin h → {x : K // dmap F n x = 0}) :=
    Equiv.subtypePiEquivPi (p := fun (_ : Fin h) (x : K) => dmap F n x = 0)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

section
open OMA.S_mo_45379
open scoped BigOperators


theorem count_rows [Finite K] (F : K →+* K) (n h q Q : ℕ) (hn : n = h + (h + 1))
    (hp : n.Prime) (hle : q ≤ Q)
    (h1 : Nat.card {x : K // dmap F 1 x = 0} = q)
    (hN : Nat.card {x : K // dmap F n x = 0} = Q) :
    Nat.card {z : (Fin h → K) × (Fin (h + 1) → K) // topCoeff F n (row z.1 z.2) = 0} =
      q * Nat.card K ^ (2 * h) + (Q - q) * Q ^ h * Nat.card K ^ h := by
  let P (u : Fin h → K) (v : Fin (h + 1) → K) := topCoeff F n (row u v) = 0
  have hs (u : Fin h → K) (hu : stable F n u) :
      Nat.card {v // P u v} = q * Nat.card K ^ h + (Q - q) * Nat.card K ^ h := by
    unfold P
    rw [completion_count F n h _ (covers_stable F n h hn u hu), hN,
      ← Nat.add_mul, Nat.add_sub_of_le hle]
  have hm (u : Fin h → K) (hu : ¬stable F n u) :
      Nat.card {v // P u v} = q * Nat.card K ^ h := by
    unfold P
    rw [completion_count F 1 h _ (covers_moving F n h hn hp u hu), h1]
  refine (card_two_cases P (stable F n) _ _ hs hm).trans ?_
  rw [Nat.card_fun, Nat.card_fin, stable_card, hN, two_mul, pow_add]
  ac_rfl
end

section
open OMA.S_mo_45379
open scoped BigOperators


theorem count_tuples [Finite K] (F : K →+* K) (n h m q : ℕ) (hn : n = h + (h + 1))
    (hp : n.Prime) (hq : 0 < q) (hF : ∀ x, F x = x ^ q) (hK : Nat.card K = q ^ (n * m)) :
    Nat.card {x : Fin n → K // langTop q x = 0} =
      q * Nat.card K ^ (2 * h) + (q ^ n - q) * (q ^ n) ^ h * Nat.card K ^ h := by
  have h1 := dmap_fixed_card F q (n * m) 1 hq hF hK (one_dvd _)
  rw [pow_one] at h1
  have hN := dmap_fixed_card F q (n * m) n hq hF hK (dvd_mul_right n m)
  have hle : q ≤ q ^ n := le_self_pow (Nat.succ_le_of_lt hq) hp.ne_zero
  refine Eq.trans ?_ (count_rows F n h q (q ^ n) hn hp hle h1 hN)
  subst n
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Fin.appendEquiv (α := K) h (h + 1)) ?_)
  intro z
  change topCoeff F _ (row z.1 z.2) = 0 ↔ langTop q (Fin.append z.1 z.2) = 0
  rw [lang_bridge F q hF, row]
end

section
theorem normalize_count (q n h m : ℕ) (hn : n = h + (h + 1)) :
    q * (q ^ (n * m)) ^ (2 * h) + (q ^ n - q) * (q ^ n) ^ h * (q ^ (n * m)) ^ h =
    (q ^ (n * (n - 1) / 2) * (q ^ n - q)) * (q ^ (n * (n - 1) / 2)) ^ m +
      q * (q ^ (n * (n - 1))) ^ m := by
  have hpred : n - 1 = 2 * h := by omega
  have hhalf : n * (n - 1) / 2 = n * h := by
    rw [hpred, mul_comm 2 h, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hpow (j : ℕ) : (q ^ (n * m)) ^ j = (q ^ (n * j)) ^ m := by
    rw [← pow_mul, ← pow_mul, mul_right_comm n m j]
  rw [hhalf, hpred, hpow (2 * h), hpow h, ← pow_mul q n h]
  ac_rfl
end

lemma point_formula (p s n m : ℕ) [Fact p.Prime] (hs : 0 < s)
    (hp : n.Prime) (hn : 3 ≤ n) (hm : 0 < m) :
    let q := p ^ s
    pointCount p s n m =
      (q ^ (n * (n - 1) / 2) * (q ^ n - q)) * (q ^ (n * (n - 1) / 2)) ^ m +
        q * (q ^ (n * (n - 1))) ^ m := by
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have he : n = h + (h + 1) := by omega
  let L := GaloisField p (s * n * m)
  have hK : Nat.card L = (p ^ s) ^ (n * m) := by
    rw [GaloisField.card p _ (by positivity), ← pow_mul, Nat.mul_assoc]
  have hq : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos _
  have hc := count_tuples (iterateFrobenius L p s) n h m (p ^ s) he hp hq (fun _ => rfl) hK
  rw [hK] at hc
  exact hc.trans (normalize_count _ _ _ _ he)

/- Formal power series over the rationals. -/
open PowerSeries

def logSeries (c : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 0
    | m + 1 => (c (m + 1) : ℚ) / (m + 1 : ℕ)

def denom (a : ℕ) : PowerSeries ℚ := 1 - C (a : ℚ) * X

def slope (a r : ℕ) : PowerSeries ℚ := C ((r : ℚ) * (a : ℚ)) * geometricFactor a

section
open OMA.S_mo_45379
open scoped BigOperators
open PowerSeries

theorem denom_geometric (a : ℕ) : denom a * geometricFactor a = 1 := by
  rw [denom, sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geometricFactor]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp [geometricFactor, pow_succ']
end

section
open OMA.S_mo_45379
open scoped BigOperators
open PowerSeries

theorem denom_derivative (a r : ℕ) :
    derivative ℚ (denom a ^ r) = -(slope a r) * denom a ^ r := by
  cases r with
  | zero => simp [slope, derivative_one]
  | succ r =>
    have hp : derivative ℚ (denom a) = -C (a : ℚ) := by
      simp only [denom, map_sub, derivative_one, Derivation.leibniz, derivative_X,
        derivative_C, smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub]
    have hg : geometricFactor a * denom a ^ (r + 1) = denom a ^ r := by
      rw [pow_succ', ← mul_assoc, mul_comm (geometricFactor a), denom_geometric, one_mul]
    rw [derivative_pow, hp, Nat.succ_sub_one, slope, map_mul, neg_mul,
      mul_assoc _ (geometricFactor a), hg]
    simp only [map_natCast, mul_neg]
    rw [mul_right_comm]
end

section
open OMA.S_mo_45379
open scoped BigOperators
open PowerSeries

theorem log_derivative (c : ℕ → ℕ) (a b r d : ℕ)
    (hc : ∀ m, 0 < m → c m = r * a ^ m + d * b ^ m) :
    derivative ℚ (logSeries c) = slope a r + slope b d := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, logSeries, coeff_mk]
  change (c (n + 1) : ℚ) / ((n + 1 : ℕ) : ℚ) * (n + 1 : ℚ) = _
  rw [Nat.cast_succ, div_mul_cancel₀ _ (by positivity), hc (n + 1) (Nat.succ_pos n)]
  rw [map_add, slope, slope, coeff_C_mul, coeff_C_mul]
  simp [geometricFactor, pow_succ', mul_assoc]
end

section
open OMA.S_mo_45379
open scoped BigOperators
open PowerSeries

theorem exp_subst_rules (U : PowerSeries ℚ) (hu : constantCoeff U = 0) :
    constantCoeff (subst U (PowerSeries.exp ℚ)) = 1 ∧
    derivative ℚ (subst U (PowerSeries.exp ℚ)) =
      subst U (PowerSeries.exp ℚ) * derivative ℚ U := by
  have hs := HasSubst.of_constantCoeff_zero' hu
  constructor
  · have he : constantCoeff (PowerSeries.exp ℚ - C (1 : ℚ)) = 0 := by
      simp [constantCoeff_exp]
    have h := constantCoeff_subst_eq_zero (a := U) hu _ he
    rw [subst_sub hs, subst_C, map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h
    exact h
  · rw [derivative_subst hs, derivative_exp]
end

section
open OMA.S_mo_45379
open scoped BigOperators
open PowerSeries

theorem series_unique (Z : PowerSeries ℚ) (a b r d : ℕ)
    (hz : constantCoeff Z = 1) (hd : derivative ℚ Z = Z * (slope a r + slope b d)) :
    Z = geometricFactor a ^ r * geometricFactor b ^ d := by
  have hw : Z * denom a ^ r * denom b ^ d = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, Derivation.leibniz, hd,
        denom_derivative, denom_derivative, derivative_one]
      simp only [smul_eq_mul]
      ring
    · simp [denom, hz]
  calc
    Z = Z * (denom a * geometricFactor a) ^ r * (denom b * geometricFactor b) ^ d := by
      simp only [denom_geometric, one_pow, mul_one]
    _ = (Z * denom a ^ r * denom b ^ d) * (geometricFactor a ^ r * geometricFactor b ^ d) := by
      rw [mul_pow, mul_pow]
      ac_rfl
    _ = _ := by rw [hw, one_mul]
end

lemma series_formula (c : ℕ → ℕ) (a b r d : ℕ)
    (hc : ∀ m, 0 < m → c m = r * a ^ m + d * b ^ m) :
    subst (logSeries c) (PowerSeries.exp ℚ) = geometricFactor a ^ r * geometricFactor b ^ d := by
  have h0 : constantCoeff (logSeries c) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, logSeries, coeff_mk]
  obtain ⟨hz, hd⟩ := exp_subst_rules _ h0
  rw [log_derivative c a b r d hc] at hd
  exact series_unique _ a b r d hz hd

end
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_45379.main := by
  intro p s n hp hs hn h3
  let q := p ^ s
  let a := q ^ (n * (n - 1) / 2)
  let b := q ^ (n * (n - 1))
  exact Sol.series_formula (OMA.S_mo_45379.pointCount p s n) a b (a * (q ^ n - q)) q
    (fun m hm => Sol.point_formula p s n m hs hn h3 hm)
