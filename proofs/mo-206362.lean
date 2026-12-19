import OMAStatements.S_mo_206362
import Mathlib

namespace Sol

open OMA.S_mo_206362 hiding LaurentSeries IsPrimitiveRoot

noncomputable section

/-! Laurent series as Hahn series -/

section PartA

variable {K : Type} [Field K]

theorem finSum_eq (n : ℕ) (F : ℕ → K) : finSum n F = ∑ j ∈ Finset.range n, F j := by
  induction n with
  | zero =>
    show (0 : K) = ∑ j ∈ Finset.range 0, F j
    rw [Finset.sum_range_zero]
  | succ n ih =>
    show finSum n F + F n = ∑ j ∈ Finset.range (n + 1), F j
    rw [ih, Finset.sum_range_succ]

theorem bdd (f : OMA.S_mo_206362.LaurentSeries K) : BddBelow (Function.support f.coeff) := by
  refine ⟨f.bound, fun k hk => ?_⟩
  by_contra h
  exact (Function.mem_support.mp hk) (f.zero_lt k (not_le.mp h))

def toH (f : OMA.S_mo_206362.LaurentSeries K) : HahnSeries ℤ K :=
  HahnSeries.ofSuppBddBelow f.coeff (bdd f)

theorem toH_coeff (f : OMA.S_mo_206362.LaurentSeries K) (k : ℤ) :
    (toH f).coeff k = f.coeff k := rfl

theorem toH_eq_iff (f g : OMA.S_mo_206362.LaurentSeries K) : toH f = toH g ↔ laurentEq f g := by
  constructor
  · intro h k
    have := congrArg (fun x : HahnSeries ℤ K => x.coeff k) h
    exact this
  · intro h
    ext k
    exact h k

theorem mul_coeff (f g : OMA.S_mo_206362.LaurentSeries K) (k : ℤ) :
    (laurentMul f g).coeff k =
      if k < f.bound + g.bound then 0
      else finSum ((k - (f.bound + g.bound)).toNat + 1)
        (fun j => f.coeff (f.bound + (j : ℤ)) * g.coeff (k - (f.bound + (j : ℤ)))) := rfl

theorem scale_coeff (n : ℕ) (hn : 0 < n) (f : OMA.S_mo_206362.LaurentSeries K) (k : ℤ) :
    (laurentScale n hn f).coeff k = if k % (n : ℤ) = 0 then f.coeff (k / (n : ℤ)) else 0 := rfl

theorem T_coeff (m k : ℤ) : (laurentT (K := K) m).coeff k = if k = m then 1 else 0 := rfl

theorem one_coeff (k : ℤ) : (laurentOne K).coeff k = if k = 0 then 1 else 0 := rfl

theorem kummer_coeff (ζ : K) (f : OMA.S_mo_206362.LaurentSeries K) (k : ℤ) :
    (kummerAut ζ f).coeff k = ζ ^ k * f.coeff k := rfl

theorem kummer_bound (ζ : K) (f : OMA.S_mo_206362.LaurentSeries K) :
    (kummerAut ζ f).bound = f.bound := rfl

theorem toH_add (f g : OMA.S_mo_206362.LaurentSeries K) :
    toH (laurentAdd f g) = toH f + toH g := by
  ext k
  exact (HahnSeries.coeff_add (x := toH f) (y := toH g) (a := k)).symm

theorem toH_zero : toH (laurentZero K) = 0 := by
  ext k
  exact HahnSeries.coeff_zero.symm

theorem toH_T (m : ℤ) : toH (laurentT (K := K) m) = HahnSeries.single m 1 := by
  ext k
  rw [HahnSeries.coeff_single, toH_coeff, T_coeff]
  by_cases h : k = m
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem toH_one : toH (laurentOne K) = HahnSeries.single 0 1 := by
  ext k
  rw [HahnSeries.coeff_single, toH_coeff, one_coeff]
  by_cases h : k = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem toH_mul (f g : OMA.S_mo_206362.LaurentSeries K) :
    toH (laurentMul f g) = toH f * toH g := by
  ext k
  rw [HahnSeries.coeff_mul, toH_coeff, mul_coeff]
  have hf : ∀ i, f.coeff i ≠ 0 → f.bound ≤ i := fun i hi => by
    by_contra h
    exact hi (f.zero_lt i (not_le.mp h))
  have hg : ∀ i, g.coeff i ≠ 0 → g.bound ≤ i := fun i hi => by
    by_contra h
    exact hi (g.zero_lt i (not_le.mp h))
  by_cases hk : k < f.bound + g.bound
  · rw [if_pos hk]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨i, l⟩ hij
    obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hij
    have a1 : f.bound ≤ i := hf i h1
    have a2 : g.bound ≤ l := hg l h2
    have a3 : i + l = k := h3
    exfalso
    omega
  · rw [if_neg hk, finSum_eq]
    refine Finset.sum_bij_ne_zero
      (fun j _ _ => (f.bound + (j : ℤ), k - (f.bound + (j : ℤ)))) ?_ ?_ ?_ ?_
    · intro j _ hne
      refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, ?_⟩
      · exact left_ne_zero_of_mul hne
      · exact right_ne_zero_of_mul hne
      · show f.bound + (j : ℤ) + (k - (f.bound + (j : ℤ))) = k
        ring
    · intro a _ _ b _ _ hab
      have e : f.bound + (a : ℤ) = f.bound + (b : ℤ) := congrArg Prod.fst hab
      omega
    · rintro ⟨i, l⟩ hij hne
      obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hij
      have a1 : f.bound ≤ i := hf i h1
      have a2 : g.bound ≤ l := hg l h2
      have a3 : i + l = k := h3
      have e1 : f.bound + (((i - f.bound).toNat : ℕ) : ℤ) = i := by omega
      have e2 : k - i = l := by omega
      refine ⟨(i - f.bound).toNat, ?_, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · show f.coeff (f.bound + (((i - f.bound).toNat : ℕ) : ℤ)) *
          g.coeff (k - (f.bound + (((i - f.bound).toNat : ℕ) : ℤ))) ≠ 0
        rw [e1, e2]
        exact hne
      · show (f.bound + (((i - f.bound).toNat : ℕ) : ℤ),
          k - (f.bound + (((i - f.bound).toNat : ℕ) : ℤ))) = (i, l)
        rw [e1, e2]
    · intro j _ _
      rfl

def ofH (h : HahnSeries ℤ K) : OMA.S_mo_206362.LaurentSeries K where
  coeff := h.coeff
  bound := h.order
  zero_lt := fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order hk

theorem toH_ofH (h : HahnSeries ℤ K) : toH (ofH h) = h := by
  ext k
  rfl

theorem inv_exists (f : OMA.S_mo_206362.LaurentSeries K) (hf : ∃ k : ℤ, f.coeff k ≠ 0) :
    ∃ g : OMA.S_mo_206362.LaurentSeries K,
      laurentEq (laurentMul f g) (laurentOne K) ∧ laurentEq (laurentMul g f) (laurentOne K) := by
  have hne : toH f ≠ 0 := by
    obtain ⟨k, hk⟩ := hf
    intro h
    apply hk
    have := congrArg (fun x : HahnSeries ℤ K => x.coeff k) h
    exact this.trans HahnSeries.coeff_zero
  refine ⟨ofH (toH f)⁻¹, ?_, ?_⟩
  · rw [← toH_eq_iff, toH_mul, toH_ofH, toH_one, mul_inv_cancel₀ hne,
      HahnSeries.single_zero_one]
  · rw [← toH_eq_iff, toH_mul, toH_ofH, toH_one, inv_mul_cancel₀ hne,
      HahnSeries.single_zero_one]

/-! Ramified inclusions -/

def scaleEmb (n : ℕ) (hn : 0 < n) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun k : ℤ => (n : ℤ) * k)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by exact_mod_cast hn))

theorem toH_scale (n : ℕ) (hn : 0 < n) (f : OMA.S_mo_206362.LaurentSeries K) :
    toH (laurentScale n hn f) = HahnSeries.embDomain (scaleEmb n hn) (toH f) := by
  ext k
  rw [toH_coeff, scale_coeff]
  by_cases h : k % (n : ℤ) = 0
  · rw [if_pos h]
    have hk : scaleEmb n hn (k / (n : ℤ)) = k := by
      show (n : ℤ) * (k / (n : ℤ)) = k
      exact Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr h)
    have := HahnSeries.embDomain_coeff (f := scaleEmb n hn) (x := toH f) (a := k / (n : ℤ))
    rw [hk] at this
    rw [this, toH_coeff]
  · rw [if_neg h]
    symm
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨j, hj⟩
    apply h
    rw [← hj]
    show ((n : ℤ) * j) % (n : ℤ) = 0
    exact Int.mul_emod_right _ _

theorem scale_inj (n : ℕ) (hn : 0 < n) (f g : OMA.S_mo_206362.LaurentSeries K)
    (h : laurentEq (laurentScale n hn f) (laurentScale n hn g)) : laurentEq f g := by
  rw [← toH_eq_iff, toH_scale, toH_scale] at h
  rw [← toH_eq_iff]
  exact HahnSeries.embDomain_injective h

theorem scale_add (n : ℕ) (hn : 0 < n) (f g : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentAdd f g))
      (laurentAdd (laurentScale n hn f) (laurentScale n hn g)) := by
  rw [← toH_eq_iff, toH_scale, toH_add, toH_add, toH_scale, toH_scale,
    HahnSeries.embDomain_add]

theorem scale_mul (n : ℕ) (hn : 0 < n) (f g : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (laurentScale n hn (laurentMul f g))
      (laurentMul (laurentScale n hn f) (laurentScale n hn g)) := by
  rw [← toH_eq_iff, toH_scale, toH_mul, toH_mul, toH_scale, toH_scale]
  exact HahnSeries.embDomain_mul _ (fun x y => by
    show (n : ℤ) * (x + y) = (n : ℤ) * x + (n : ℤ) * y
    ring) _ _

/-! Puiseux series via Hahn series over `ℚ` -/

def qEmb (d : ℕ) (hd : 0 < d) : ℤ ↪o ℚ :=
  OrderEmbedding.ofStrictMono (fun k : ℤ => (k : ℚ) / (d : ℚ))
    (fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hd))

theorem qEmb_apply (d : ℕ) (hd : 0 < d) (k : ℤ) : qEmb d hd k = (k : ℚ) / (d : ℚ) := rfl

theorem qEmb_add (d : ℕ) (hd : 0 < d) (x y : ℤ) :
    qEmb d hd (x + y) = qEmb d hd x + qEmb d hd y := by
  rw [qEmb_apply, qEmb_apply, qEmb_apply]
  push_cast
  ring

theorem emb_trans {Γ1 Γ2 Γ3 : Type} [PartialOrder Γ1] [PartialOrder Γ2] [PartialOrder Γ3]
    (u : Γ1 ↪o Γ2) (v : Γ2 ↪o Γ3) (x : HahnSeries Γ1 K) :
    HahnSeries.embDomain v (HahnSeries.embDomain u x) = HahnSeries.embDomain (u.trans v) x := by
  ext g
  by_cases hg : g ∈ Set.range (u.trans v)
  · obtain ⟨c, rfl⟩ := hg
    have h1 := HahnSeries.embDomain_coeff (f := u.trans v) (x := x) (a := c)
    have h2 : (HahnSeries.embDomain v (HahnSeries.embDomain u x)).coeff (v (u c)) = x.coeff c := by
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
    exact h2.trans h1.symm
  · rw [HahnSeries.embDomain_of_notMem_range hg]
    by_cases hg2 : g ∈ Set.range v
    · obtain ⟨d, rfl⟩ := hg2
      rw [HahnSeries.embDomain_coeff]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨c, hc⟩
      exact hg ⟨c, by show v (u c) = v d; rw [hc]⟩
    · exact HahnSeries.embDomain_of_notMem_range hg2

def pval (p : PuiseuxRep K) : HahnSeries ℚ K :=
  HahnSeries.embDomain (qEmb p.deg p.deg_pos) (toH p.series)

theorem pval_deg1 (f : OMA.S_mo_206362.LaurentSeries K) :
    pval ⟨1, Nat.zero_lt_one, f⟩ = HahnSeries.embDomain (qEmb 1 Nat.zero_lt_one) (toH f) := rfl

theorem val_scale (d e m : ℕ) (hd : 0 < d) (he : 0 < e) (hm : 0 < m) (hde : m = d * e)
    (f : OMA.S_mo_206362.LaurentSeries K) :
    HahnSeries.embDomain (qEmb m hm) (toH (laurentScale e he f)) =
      HahnSeries.embDomain (qEmb d hd) (toH f) := by
  have hemb : (scaleEmb e he).trans (qEmb m hm) = qEmb d hd := by
    apply RelEmbedding.ext
    intro k
    show ((((e : ℤ) * k : ℤ)) : ℚ) / (m : ℚ) = (k : ℚ) / (d : ℚ)
    subst hde
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    push_cast
    rw [div_eq_div_iff (mul_ne_zero hd' he') hd']
    ring
  rw [toH_scale, emb_trans, hemb]

theorem pval_add (p q : PuiseuxRep K) : pval (puiseuxAdd p q) = pval p + pval q := by
  show HahnSeries.embDomain (qEmb (p.deg * q.deg) (Nat.mul_pos p.deg_pos q.deg_pos))
      (toH (laurentAdd (laurentScale q.deg q.deg_pos p.series)
        (laurentScale p.deg p.deg_pos q.series))) =
    HahnSeries.embDomain (qEmb p.deg p.deg_pos) (toH p.series) +
      HahnSeries.embDomain (qEmb q.deg q.deg_pos) (toH q.series)
  rw [toH_add, HahnSeries.embDomain_add, val_scale p.deg q.deg _ p.deg_pos q.deg_pos _ rfl,
    val_scale q.deg p.deg _ q.deg_pos p.deg_pos _ (Nat.mul_comm _ _)]

theorem pval_mul (p q : PuiseuxRep K) : pval (puiseuxMul p q) = pval p * pval q := by
  show HahnSeries.embDomain (qEmb (p.deg * q.deg) (Nat.mul_pos p.deg_pos q.deg_pos))
      (toH (laurentMul (laurentScale q.deg q.deg_pos p.series)
        (laurentScale p.deg p.deg_pos q.series))) =
    HahnSeries.embDomain (qEmb p.deg p.deg_pos) (toH p.series) *
      HahnSeries.embDomain (qEmb q.deg q.deg_pos) (toH q.series)
  rw [toH_mul, HahnSeries.embDomain_mul _ (qEmb_add _ _),
    val_scale p.deg q.deg _ p.deg_pos q.deg_pos _ rfl,
    val_scale q.deg p.deg _ q.deg_pos p.deg_pos _ (Nat.mul_comm _ _)]

theorem rel_of_pval (p q : PuiseuxRep K) (h : pval p = pval q) : PuiseuxRel K p q := by
  show laurentEq (laurentScale q.deg q.deg_pos p.series) (laurentScale p.deg p.deg_pos q.series)
  rw [← toH_eq_iff]
  apply HahnSeries.embDomain_injective (f := qEmb (p.deg * q.deg) (Nat.mul_pos p.deg_pos q.deg_pos))
  rw [val_scale p.deg q.deg _ p.deg_pos q.deg_pos _ rfl,
    val_scale q.deg p.deg _ q.deg_pos p.deg_pos _ (Nat.mul_comm _ _)]
  exact h

theorem hq0 : qEmb 1 Nat.zero_lt_one 0 = 0 := by
  rw [qEmb_apply]
  simp

theorem pval_zero : pval (puiseuxZero K) = 0 := by
  show HahnSeries.embDomain (qEmb 1 Nat.zero_lt_one) (toH (laurentZero K)) = 0
  rw [toH_zero, HahnSeries.embDomain_zero]

theorem pval_pow (p : PuiseuxRep K) (k : ℕ) : pval (puiseuxPow p k) = pval p ^ k := by
  induction k with
  | zero =>
    show HahnSeries.embDomain (qEmb 1 Nat.zero_lt_one) (toH (laurentOne K)) = pval p ^ 0
    rw [pow_zero, toH_one, HahnSeries.embDomain_single, hq0, HahnSeries.single_zero_one]
  | succ k ih =>
    show pval (puiseuxMul (puiseuxPow p k) p) = pval p ^ (k + 1)
    rw [pval_mul, ih, pow_succ]

theorem pval_root (n : ℕ) (hn : 0 < n) :
    pval (puiseuxRoot K n hn) = HahnSeries.single (qEmb n hn 1) 1 := by
  show HahnSeries.embDomain (qEmb n hn) (toH (laurentT 1)) = HahnSeries.single (qEmb n hn 1) 1
  rw [toH_T, HahnSeries.embDomain_single]

theorem pval_X : pval (puiseuxX K) = HahnSeries.single (qEmb 1 Nat.zero_lt_one 1) 1 := by
  show HahnSeries.embDomain (qEmb 1 Nat.zero_lt_one) (toH (laurentT 1)) =
    HahnSeries.single (qEmb 1 Nat.zero_lt_one 1) 1
  rw [toH_T, HahnSeries.embDomain_single]

theorem root_pow (n : ℕ) (hn : 0 < n) :
    pval (puiseuxPow (puiseuxRoot K n hn) n) = pval (puiseuxX K) := by
  have hq : n • qEmb n hn 1 = qEmb 1 Nat.zero_lt_one 1 := by
    rw [qEmb_apply, qEmb_apply, nsmul_eq_mul]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  rw [pval_pow, pval_root, pval_X, HahnSeries.single_pow, one_pow, hq]

theorem poly_coeff (cs : List K) (k : ℤ) :
    (polyToLaurent cs).coeff k = if k < 0 then 0 else (cs[k.toNat]?).getD 0 := by
  show (if k < 0 then (0 : K) else _) = _
  by_cases hk : k < 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk]
    cases cs[k.toNat]? <;> rfl

theorem toH_poly0 : toH (polyToLaurent ([] : List K)) = 0 := by
  ext k
  rw [toH_coeff, poly_coeff, HahnSeries.coeff_zero]
  simp

theorem toH_poly1 : toH (polyToLaurent [(1 : K)]) = HahnSeries.single 0 1 := by
  ext k
  rw [toH_coeff, poly_coeff, HahnSeries.coeff_single]
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [if_pos h, if_neg (ne_of_lt h)]
  · simp
  · rw [if_neg (by omega), if_neg (by omega), List.getElem?_eq_none (by simp; omega)]
    rfl

theorem toH_poly2 : toH (polyToLaurent [(0 : K), -1]) = HahnSeries.single 1 (-1) := by
  ext k
  rw [toH_coeff, poly_coeff, HahnSeries.coeff_single]
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [if_pos h, if_neg (by omega)]
  · simp
  · rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | h2
    · simp
    · rw [if_neg (by omega), if_neg (by omega), List.getElem?_eq_none (by simp; omega)]
      rfl

theorem pval_eval_cons (c : List K) (rest : List (List K)) (p : PuiseuxRep K) :
    pval (evalPolyOverKX (c :: rest) p) =
      pval ⟨1, Nat.zero_lt_one, polyToLaurent c⟩ + pval p * pval (evalPolyOverKX rest p) := by
  show pval (puiseuxAdd _ (puiseuxMul p (evalPolyOverKX rest p))) = _
  rw [pval_add, pval_mul]

theorem pval_eval_nil (p : PuiseuxRep K) : pval (evalPolyOverKX [] p) = 0 := pval_zero

theorem pval_rep (p : PuiseuxRep K) (j : ℕ) :
    pval (evalPolyOverKX (List.replicate j ([] : List K) ++ [[(1 : K)]]) p) = pval p ^ j := by
  induction j with
  | zero =>
    show pval (evalPolyOverKX [[(1 : K)]] p) = pval p ^ 0
    rw [pval_eval_cons, pval_eval_nil, mul_zero, add_zero, pow_zero, pval_deg1, toH_poly1,
      HahnSeries.embDomain_single, hq0, HahnSeries.single_zero_one]
  | succ j ih =>
    show pval (evalPolyOverKX ([] :: (List.replicate j ([] : List K) ++ [[(1 : K)]])) p) =
      pval p ^ (j + 1)
    rw [pval_eval_cons, ih, pval_deg1, toH_poly0, HahnSeries.embDomain_zero, zero_add, pow_succ']

theorem root_alg (n : ℕ) (hn : 0 < n) : IsAlgOverRat K (puiseuxRoot K n hn) := by
  refine ⟨[0, -1] :: (List.replicate (n - 1) [] ++ [[1]]),
    ⟨[0, -1], by simp, -1, by simp, by simp⟩, ?_⟩
  apply rel_of_pval
  rw [pval_eval_cons, pval_rep, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n from hn), ← pval_pow,
    root_pow, pval_deg1, toH_poly2, HahnSeries.embDomain_single, pval_X, pval_zero,
    HahnSeries.single_neg, neg_add_cancel]

theorem not_in (n : ℕ) (hn : 0 < n) (h2 : 2 ≤ n) :
    ¬ ∃ f : OMA.S_mo_206362.LaurentSeries K,
      PuiseuxRel K (puiseuxRoot K n hn) ⟨1, Nat.zero_lt_one, f⟩ := by
  rintro ⟨f, hf⟩
  have h1 : (laurentScale 1 Nat.zero_lt_one (laurentT (K := K) 1)).coeff 1 =
      (laurentScale n hn f).coeff 1 := hf 1
  rw [scale_coeff, scale_coeff, T_coeff] at h1
  have a : (1 : ℤ) % ((1 : ℕ) : ℤ) = 0 := by norm_num
  have b : (1 : ℤ) % (n : ℤ) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by norm_num) (by omega)]
    norm_num
  rw [if_pos a, if_neg b] at h1
  have c : (1 : ℤ) / ((1 : ℕ) : ℤ) = 1 := by norm_num
  rw [c, if_pos rfl] at h1
  exact one_ne_zero h1

/-! Kummer action -/

theorem toML {n : ℕ} {ζ : K} (h : OMA.S_mo_206362.IsPrimitiveRoot n ζ) : IsPrimitiveRoot ζ n :=
  IsPrimitiveRoot.mk_of_lt ζ h.1 h.2.1 h.2.2

theorem prim_ne_zero {n : ℕ} {ζ : K} (h : OMA.S_mo_206362.IsPrimitiveRoot n ζ) : ζ ≠ 0 := by
  intro h0
  have h1 := h.2.1
  rw [h0, zero_pow h.1.ne'] at h1
  exact zero_ne_one h1

theorem zpow_one_iff {n : ℕ} {ζ : K} (h : OMA.S_mo_206362.IsPrimitiveRoot n ζ) (k : ℤ) :
    ζ ^ k = 1 ↔ k % (n : ℤ) = 0 := by
  rw [(toML h).zpow_eq_one_iff_dvd, Int.dvd_iff_emod_eq_zero]

theorem kummer_add (ζ : K) (f g : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (kummerAut ζ (laurentAdd f g)) (laurentAdd (kummerAut ζ f) (kummerAut ζ g)) :=
  fun k => mul_add (ζ ^ k) (f.coeff k) (g.coeff k)

theorem kummer_mul (ζ : K) (hζ : ζ ≠ 0) (f g : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (kummerAut ζ (laurentMul f g)) (laurentMul (kummerAut ζ f) (kummerAut ζ g)) := by
  intro k
  rw [kummer_coeff, mul_coeff, mul_coeff]
  by_cases hk : k < f.bound + g.bound
  · rw [if_pos hk, if_pos (show k < (kummerAut ζ f).bound + (kummerAut ζ g).bound from hk),
      mul_zero]
  · rw [if_neg hk, if_neg (show ¬ k < (kummerAut ζ f).bound + (kummerAut ζ g).bound from hk),
      finSum_eq, finSum_eq, Finset.mul_sum]
    simp only [kummer_bound, kummer_coeff]
    apply Finset.sum_congr rfl
    intro j _
    have e : ζ ^ k = ζ ^ (f.bound + (j : ℤ)) * ζ ^ (k - (f.bound + (j : ℤ))) := by
      rw [← zpow_add₀ hζ]
      congr 1
      ring
    rw [e]
    ring

theorem kummer_inv (ζ : K) (hζ : ζ ≠ 0) (f : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (kummerAut ζ (kummerAut ζ⁻¹ f)) f ∧ laurentEq (kummerAut ζ⁻¹ (kummerAut ζ f)) f := by
  constructor
  · intro k
    show ζ ^ k * (ζ⁻¹ ^ k * f.coeff k) = f.coeff k
    rw [inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hζ), one_mul]
  · intro k
    show ζ⁻¹ ^ k * (ζ ^ k * f.coeff k) = f.coeff k
    rw [inv_zpow, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero k hζ), one_mul]

theorem kummer_faithful (n : ℕ) (ζ : K) (hp : OMA.S_mo_206362.IsPrimitiveRoot n ζ) (a b : Fin n) :
    laurentEq (kummerAut (ζ ^ a.val) (laurentT 1)) (kummerAut (ζ ^ b.val) (laurentT 1)) ↔
      a = b := by
  constructor
  · intro h
    have h1 := h 1
    rw [kummer_coeff, kummer_coeff, T_coeff, if_pos rfl, zpow_one, zpow_one, mul_one,
      mul_one] at h1
    exact Fin.ext ((toML hp).pow_inj a.isLt b.isLt h1)
  · rintro rfl k
    rfl

def fixG (n : ℕ) (hn : 0 < n) (f : OMA.S_mo_206362.LaurentSeries K) :
    OMA.S_mo_206362.LaurentSeries K where
  coeff := fun j => f.coeff ((n : ℤ) * j)
  bound := min f.bound 0
  zero_lt := fun j hj => f.zero_lt _ (by
    have h1 : j < 0 := lt_of_lt_of_le hj (min_le_right _ _)
    have h2 : j < f.bound := lt_of_lt_of_le hj (min_le_left _ _)
    have h3 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith)

theorem kummer_fixed_fwd (n : ℕ) (hn : 0 < n) (ζ : K) (hp : OMA.S_mo_206362.IsPrimitiveRoot n ζ)
    (f : OMA.S_mo_206362.LaurentSeries K) (h : laurentEq (kummerAut ζ f) f) :
    ∃ g : OMA.S_mo_206362.LaurentSeries K, laurentEq f (laurentScale n hn g) := by
  refine ⟨fixG n hn f, fun k => ?_⟩
  rw [scale_coeff]
  by_cases hk : k % (n : ℤ) = 0
  · rw [if_pos hk]
    show f.coeff k = f.coeff ((n : ℤ) * (k / (n : ℤ)))
    rw [Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr hk)]
  · rw [if_neg hk]
    have h1 := h k
    rw [kummer_coeff] at h1
    have h2 : ζ ^ k ≠ 1 := fun h3 => hk ((zpow_one_iff hp k).mp h3)
    have h4 : (ζ ^ k - 1) * f.coeff k = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd (sub_eq_zero.mp h5) h2
    · exact h5

theorem kummer_fixed_bwd (n : ℕ) (hn : 0 < n) (ζ : K) (hp : OMA.S_mo_206362.IsPrimitiveRoot n ζ)
    (f : OMA.S_mo_206362.LaurentSeries K)
    (h : ∃ g : OMA.S_mo_206362.LaurentSeries K, laurentEq f (laurentScale n hn g)) :
    laurentEq (kummerAut ζ f) f := by
  obtain ⟨g, hg⟩ := h
  intro k
  rw [kummer_coeff, hg k, scale_coeff]
  by_cases hk : k % (n : ℤ) = 0
  · rw [if_pos hk, (zpow_one_iff hp k).mpr hk, one_mul]
  · rw [if_neg hk, mul_zero]

end PartA

/-! Free groups -/

theorem freeLift_gen {I G : Type} [Group G] (f : I → G) (x : I) :
    freeLift f (freeGen x) = f x :=
  mul_one (f x)

def fmk {I : Type} (u : List (I ⊕ I)) : FreeGrp I := Quot.mk (FreeStep I) u

theorem fmk_cons_inl {I : Type} (x : I) (t : List (I ⊕ I)) :
    fmk (Sum.inl x :: t) = freeGen x * fmk t := rfl

theorem fmk_cons_inr {I : Type} (x : I) (t : List (I ⊕ I)) :
    fmk (Sum.inr x :: t) = (freeGen x)⁻¹ * fmk t := rfl

theorem fmk_nil {I : Type} : (fmk [] : FreeGrp I) = 1 := rfl

theorem freeLift_unique {I G : Type} [Group G] (f : I → G) (φ : FreeGrp I →* G)
    (hφ : ∀ x : I, φ (freeGen x) = f x) : φ = freeLift f := by
  have key : ∀ u : List (I ⊕ I), φ (fmk u) = freeLift f (fmk u) := by
    intro u
    induction u with
    | nil => rw [fmk_nil, map_one, map_one]
    | cons c t ih =>
      cases c with
      | inl x => rw [fmk_cons_inl, map_mul, map_mul, ih, hφ, freeLift_gen]
      | inr x => rw [fmk_cons_inr, map_mul, map_mul, map_inv, map_inv, ih, hφ, freeLift_gen]
  apply MonoidHom.ext
  intro a
  exact Quot.inductionOn a key

theorem forget_some {I J : Type} (p : I → Option J) (x : I) (j : J) (h : p x = some j) :
    freeForget p (freeGen x) = freeGen j := by
  simp only [freeForget, freeLift_gen, h]

theorem forget_none {I J : Type} (p : I → Option J) (x : I) (h : p x = none) :
    freeForget p (freeGen x) = 1 := by
  simp only [freeForget, freeLift_gen, h]

theorem forget_surj (I J : Type) (p : I → Option J) (ι : J → I)
    (hι : ∀ j : J, p (ι j) = some j) : ∀ y : FreeGrp J, ∃ x : FreeGrp I, freeForget p x = y := by
  intro y
  refine ⟨freeLift (fun j => freeGen (ι j)) y, ?_⟩
  have h1 : (freeForget p).comp (freeLift (fun j => freeGen (ι j))) = freeLift freeGen :=
    freeLift_unique _ _ (fun j => by
      rw [MonoidHom.comp_apply, freeLift_gen, forget_some p (ι j) j (hι j)])
  have h2 : MonoidHom.id (FreeGrp J) = freeLift freeGen :=
    freeLift_unique _ _ (fun _ => rfl)
  exact congrArg (fun φ : FreeGrp J →* FreeGrp J => φ y) (h1.trans h2.symm)

theorem forget_comp (I J L : Type) (p : I → Option J) (q : J → Option L) :
    freeForget (fun x => (p x).bind q) = (freeForget q).comp (freeForget p) := by
  symm
  apply freeLift_unique
  intro x
  rw [MonoidHom.comp_apply]
  cases hp : p x with
  | none =>
    rw [forget_none p x hp, map_one]
    simp [hp]
  | some j =>
    rw [forget_some p x j hp]
    cases hq : q j with
    | none =>
      rw [forget_none q j hq]
      simp [hp, hq]
    | some l =>
      rw [forget_some q j l hq]
      simp [hp, hq]

theorem realize (I : Type) (m : ℕ) [Group (FinCarrier m)] (p : I → Option (FinCarrier m))
    (ι : FinCarrier m → I) (hι : ∀ j : FinCarrier m, p (ι j) = some j) :
    (∃ φ : FreeGrp I →* FinCarrier m, ∀ y : FinCarrier m, ∃ x : FreeGrp I, φ x = y) ∧
    (∃ Φ : ProfiniteCompletion (FreeGrp I) →* FinCarrier m,
      ∀ y : FinCarrier m, ∃ x : ProfiniteCompletion (FreeGrp I), Φ x = y) := by
  have key : ∀ y : FinCarrier m,
      ((freeLift (fun j : FinCarrier m => j)).comp (freeForget p)) (freeGen (ι y)) = y := by
    intro y
    rw [MonoidHom.comp_apply, forget_some p (ι y) y (hι y), freeLift_gen]
  exact ⟨⟨_, fun y => ⟨_, key y⟩⟩,
    ⟨profiniteEval m ((freeLift (fun j : FinCarrier m => j)).comp (freeForget p)),
      fun y => ⟨toProfinite _ (freeGen (ι y)), key y⟩⟩⟩

/-! Non-abelian quotients -/

def fcEquiv (m : ℕ) : FinCarrier m ≃ Fin m :=
  ⟨FinCarrier.val, FinCarrier.mk, fun _ => rfl, fun _ => rfl⟩

def eqv6 : FinCarrier 6 ≃ Equiv.Perm (Fin 3) :=
  (fcEquiv 6).trans
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin]; rfl)).symm

instance grp6 : Group (FinCarrier 6) := eqv6.group

theorem mul6 (u v : Equiv.Perm (Fin 3)) : eqv6.symm u * eqv6.symm v = eqv6.symm (u * v) := by
  show eqv6.symm (eqv6 (eqv6.symm u) * eqv6 (eqv6.symm v)) = eqv6.symm (u * v)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem perm_noncomm :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by
  intro h
  have h0 := congrArg (fun s : Equiv.Perm (Fin 3) => s 0) h
  exact absurd h0 (by decide)

theorem two_hom {I G : Type} [DecidableEq I] [Group G] (x y : I) (hxy : x ≠ y) (s t : G) :
    ∃ φ : FreeGrp I →* G, φ (freeGen x) = s ∧ φ (freeGen y) = t :=
  ⟨freeLift (fun i => if i = x then s else if i = y then t else 1),
    by simp [freeLift_gen], by simp [freeLift_gen, Ne.symm hxy]⟩

theorem free_noncomm {I : Type} [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    ∃ a b : FreeGrp I, a * b ≠ b * a := by
  obtain ⟨φ, h1, h2⟩ := two_hom x y hxy (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  refine ⟨freeGen x, freeGen y, fun h => perm_noncomm ?_⟩
  have := congrArg φ h
  rwa [map_mul, map_mul, h1, h2] at this

theorem prof_noncomm {I : Type} [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    ∃ a b : ProfiniteCompletion (FreeGrp I), a * b ≠ b * a := by
  obtain ⟨φ, h1, h2⟩ := two_hom (G := FinCarrier 6) x y hxy
    (eqv6.symm (Equiv.swap (0 : Fin 3) 1)) (eqv6.symm (Equiv.swap (1 : Fin 3) 2))
  refine ⟨toProfinite _ (freeGen x), toProfinite _ (freeGen y), fun h => perm_noncomm ?_⟩
  have h3 : φ (freeGen x) * φ (freeGen y) = φ (freeGen y) * φ (freeGen x) :=
    congrArg (fun z : ProfiniteCompletion (FreeGrp I) => z.proj 6 φ) h
  rw [h1, h2, mul6, mul6] at h3
  exact eqv6.symm.injective h3

/-! Abelian completion of `F(Unit)` -/

theorem unit_zpow (a : FreeGrp Unit) : ∃ k : ℤ, a = freeGen () ^ k := by
  refine Quot.inductionOn a (fun u => ?_)
  induction u with
  | nil => exact ⟨0, (zpow_zero (freeGen ())).symm⟩
  | cons c t ih =>
    obtain ⟨k, hk⟩ := ih
    cases c with
    | inl x =>
      refine ⟨1 + k, ?_⟩
      have e : (Quot.mk (FreeStep Unit) (Sum.inl x :: t) : FreeGrp Unit) =
          @HMul.hMul (FreeGrp Unit) (FreeGrp Unit) (FreeGrp Unit) _ (freeGen ())
            (Quot.mk (FreeStep Unit) t) := rfl
      rw [e, hk, zpow_one_add]
    | inr x =>
      refine ⟨-1 + k, ?_⟩
      have e : (Quot.mk (FreeStep Unit) (Sum.inr x :: t) : FreeGrp Unit) =
          @HMul.hMul (FreeGrp Unit) (FreeGrp Unit) (FreeGrp Unit) _ (freeGen ())⁻¹
            (Quot.mk (FreeStep Unit) t) := rfl
      rw [e, hk, zpow_add, zpow_neg_one]

theorem free_unit_comm (a b : FreeGrp Unit) : a * b = b * a := by
  obtain ⟨i, rfl⟩ := unit_zpow a
  obtain ⟨j, rfl⟩ := unit_zpow b
  rw [← zpow_add, ← zpow_add, add_comm]

theorem prof_ext {G : Type} [Group G] (a b : ProfiniteCompletion G)
    (h : ∀ (m : ℕ) [Group (FinCarrier m)] (φ : G →* FinCarrier m), a.proj m φ = b.proj m φ) :
    a = b := by
  cases a
  cases b
  congr
  funext m inst φ
  exact h m φ

theorem proj_mem_range {G : Type} [Group G] (x : ProfiniteCompletion G) (m : ℕ)
    [Group (FinCarrier m)] (φ : G →* FinCarrier m) : ∃ g : G, x.proj m φ = φ g := by
  haveI : Finite (FinCarrier m) := Finite.of_equiv (Fin m) (fcEquiv m).symm
  let e : FinCarrier (Nat.card φ.range) ≃ φ.range :=
    (fcEquiv (Nat.card φ.range)).trans (Finite.equivFin φ.range).symm
  letI : Group (FinCarrier (Nat.card φ.range)) := e.group
  let ι : FinCarrier (Nat.card φ.range) →* FinCarrier m :=
    MonoidHom.mk' (fun z => ((e z : φ.range) : FinCarrier m)) (fun a b =>
      congrArg (fun w : φ.range => (w : FinCarrier m)) (Equiv.apply_symm_apply e (e a * e b)))
  let ψ : G →* FinCarrier (Nat.card φ.range) :=
    MonoidHom.mk' (fun g => e.symm (φ.rangeRestrict g)) (fun a b => by
      show e.symm (φ.rangeRestrict (a * b)) =
        e.symm (e (e.symm (φ.rangeRestrict a)) * e (e.symm (φ.rangeRestrict b)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul])
  have hcomp : ι.comp ψ = φ := by
    apply MonoidHom.ext
    intro g
    exact (congrArg (fun w : φ.range => (w : FinCarrier m))
      (Equiv.apply_symm_apply e (φ.rangeRestrict g)))
  have h1 : x.proj m φ = ι (x.proj _ ψ) := by
    rw [← x.compat ψ ι, hcomp]
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (e (x.proj _ ψ)).2
  exact ⟨g, h1.trans hg.symm⟩

theorem prof_unit_comm (a b : ProfiniteCompletion (FreeGrp Unit)) : a * b = b * a := by
  apply prof_ext
  intro m _ φ
  obtain ⟨g1, h1⟩ := proj_mem_range a m φ
  obtain ⟨g2, h2⟩ := proj_mem_range b m φ
  show a.proj m φ * b.proj m φ = b.proj m φ * a.proj m φ
  rw [h1, h2, ← map_mul, ← map_mul, free_unit_comm g1 g2]

theorem not_iso {I : Type} [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    ¬ GrpIso (ProfiniteCompletion (FreeGrp I)) (ProfiniteCompletion (FreeGrp Unit)) := by
  rintro ⟨φ, hinj, -⟩
  obtain ⟨a, b, hab⟩ := prof_noncomm x y hxy
  apply hab
  apply hinj
  rw [map_mul, map_mul]
  exact prof_unit_comm _ _

/-! Rank invariance -/

def homEquiv (I G : Type) [Group G] : (FreeGrp I →* G) ≃ (I → G) where
  toFun φ := fun i => φ (freeGen i)
  invFun f := freeLift f
  left_inv φ := (freeLift_unique (fun i => φ (freeGen i)) φ (fun _ => rfl)).symm
  right_inv f := funext fun i => freeLift_gen f i

theorem rank (m n : ℕ) (hmn : m ≠ n) : ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)) := by
  rintro ⟨φ, hinj, hsurj⟩
  let e : FreeGrp (Fin m) ≃* FreeGrp (Fin n) := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hc : (FreeGrp (Fin n) →* Equiv.Perm (Fin 3)) ≃ (FreeGrp (Fin m) →* Equiv.Perm (Fin 3)) :=
    { toFun := fun ψ => ψ.comp e.toMonoidHom
      invFun := fun χ => χ.comp e.symm.toMonoidHom
      left_inv := fun ψ => by
        apply MonoidHom.ext
        intro z
        simp
      right_inv := fun χ => by
        apply MonoidHom.ext
        intro z
        simp }
  have h1 : Nat.card (Fin n → Equiv.Perm (Fin 3)) = Nat.card (Fin m → Equiv.Perm (Fin 3)) :=
    (Nat.card_congr (homEquiv _ _)).symm.trans
      ((Nat.card_congr hc).trans (Nat.card_congr (homEquiv _ _)))
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [Nat.card_fun, Nat.card_fun, h6] at h1
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  exact hmn (Nat.pow_right_injective (by norm_num) h1).symm

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _
    exact ⟨fun f hf => Sol.inv_exists f hf,
      fun n hn => ⟨Sol.scale_inj n hn, Sol.scale_add n hn, Sol.scale_mul n hn⟩,
      fun n hn => ⟨Sol.rel_of_pval _ _ (Sol.root_pow n hn), Sol.root_alg n hn⟩,
      fun n hn => Sol.not_in n _ hn⟩
  · intro K _ n hn ζ hp
    have hζ := Sol.prim_ne_zero hp
    exact ⟨fun f g => ⟨Sol.kummer_add ζ f g, Sol.kummer_mul ζ hζ f g⟩,
      fun f => Sol.kummer_inv ζ hζ f,
      fun a b => Sol.kummer_faithful n ζ hp a b,
      fun f => ⟨Sol.kummer_fixed_fwd n hn ζ hp f, Sol.kummer_fixed_bwd n hn ζ hp f⟩⟩
  · exact ⟨fun I G _ f => ⟨Sol.freeLift_gen f, fun φ hφ => Sol.freeLift_unique f φ hφ⟩,
      fun I m _ f x => Sol.freeLift_gen f x⟩
  · exact ⟨Sol.forget_surj, Sol.forget_comp⟩
  · exact Sol.realize
  · exact ⟨fun I _ x y hxy =>
      ⟨Sol.free_noncomm x y hxy, Sol.prof_noncomm x y hxy, Sol.not_iso x y hxy⟩,
      ⟨Sol.free_unit_comm, Sol.prof_unit_comm⟩, Sol.rank⟩
