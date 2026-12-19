import OMAStatements.S_mo_456658
import Mathlib

namespace Sol

open OMA.S_mo_456658

/-! The Sobolev form -/

theorem h1_eq (f g : ℕ →₀ ℂ) (s : Finset ℕ) (hs : f.support ⊆ s) :
    h1Inner f g = ∑ n ∈ s, ((n + 1 : ℕ) : ℂ) * star (f n) * g n := by
  unfold h1Inner
  exact Finsupp.sum_of_support_subset f hs _ (fun n _ => by simp)

theorem h1_zero_left (g : ℕ →₀ ℂ) : h1Inner 0 g = 0 := by
  simp [h1Inner]

theorem h1_zero_right (f : ℕ →₀ ℂ) : h1Inner f 0 = 0 := by
  simp [h1Inner]

theorem h1_add_left (f₁ f₂ g : ℕ →₀ ℂ) :
    h1Inner (f₁ + f₂) g = h1Inner f₁ g + h1Inner f₂ g := by
  classical
  rw [h1_eq (f₁ + f₂) g (f₁.support ∪ f₂.support) Finsupp.support_add,
    h1_eq f₁ g (f₁.support ∪ f₂.support) Finset.subset_union_left,
    h1_eq f₂ g (f₁.support ∪ f₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [Finsupp.add_apply, star_add]
  ring

theorem h1_add_right (f g₁ g₂ : ℕ →₀ ℂ) :
    h1Inner f (g₁ + g₂) = h1Inner f g₁ + h1Inner f g₂ := by
  rw [h1_eq f (g₁ + g₂) f.support subset_rfl, h1_eq f g₁ f.support subset_rfl,
    h1_eq f g₂ f.support subset_rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [Finsupp.add_apply]
  ring

theorem h1_star (f g : ℕ →₀ ℂ) : star (h1Inner f g) = h1Inner g f := by
  classical
  rw [h1_eq f g (f.support ∪ g.support) Finset.subset_union_left,
    h1_eq g f (f.support ∪ g.support) Finset.subset_union_right, star_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [star_mul', star_star, star_natCast]
  ring

theorem four (x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ : ℂ) (hx : x₁ * x₂ = x₃ * x₄)
    (ha : a₁ + a₂ = a₃ + a₄) :
    x₁ * Complex.exp a₁ * (x₂ * Complex.exp a₂) =
      x₃ * Complex.exp a₃ * (x₄ * Complex.exp a₄) := by
  rw [mul_mul_mul_comm, ← Complex.exp_add, hx, ha, mul_mul_mul_comm x₃, ← Complex.exp_add]

/-! Part 1: the cocycle -/

theorem coc_norm (g₁ g₂ : LU1) : ‖psCocycle g₁ g₂‖ = 1 := by
  unfold psCocycle
  rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul, Complex.norm_exp,
    Real.exp_eq_one_iff, ← h1_star g₁.2.2 g₂.2.2, ← starRingEnd_apply]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

theorem coc_one_left (g : LU1) : psCocycle lu1One g = 1 := by
  simp [psCocycle, lu1One, h1_zero_left, h1_zero_right]

theorem coc_one_right (g : LU1) : psCocycle g lu1One = 1 := by
  simp [psCocycle, lu1One, h1_zero_left, h1_zero_right]

theorem coc_assoc (g₁ g₂ g₃ : LU1) :
    psCocycle g₁ g₂ * psCocycle (lu1Mul g₁ g₂) g₃ =
      psCocycle g₁ (lu1Mul g₂ g₃) * psCocycle g₂ g₃ := by
  obtain ⟨l₁, w₁, f₁⟩ := g₁
  obtain ⟨l₂, w₂, f₂⟩ := g₂
  obtain ⟨l₃, w₃, f₃⟩ := g₃
  simp only [psCocycle, lu1Mul]
  refine four _ _ _ _ _ _ _ _ ?_ ?_
  · rw [Circle.coe_mul, zpow_add₀ (Circle.coe_ne_zero l₁), mul_zpow]
    ring
  · simp only [h1_add_left, h1_add_right]
    ring

theorem coc_nontriv : ¬ ∃ b : LU1 → ℂ, (∀ g, b g ≠ 0) ∧
    ∀ g₁ g₂, psCocycle g₁ g₂ * b (lu1Mul g₁ g₂) = b g₁ * b g₂ := by
  rintro ⟨b, hb0, hb⟩
  set u : LU1 := (-1, 0, 0) with hu
  set v : LU1 := (1, 1, 0) with hv
  have h1 := hb u v
  have h2 := hb v u
  have hm : lu1Mul u v = lu1Mul v u := by simp [hu, hv, lu1Mul]
  have c1 : psCocycle u v = -1 := by simp [hu, hv, psCocycle, h1_zero_left]
  have c2 : psCocycle v u = 1 := by simp [hu, hv, psCocycle, h1_zero_left]
  rw [hm, c1] at h1
  rw [c2] at h2
  have h3 : (-1 : ℂ) * b (lu1Mul v u) = 1 * b (lu1Mul v u) := by
    rw [h1, h2, mul_comm]
  have h4 := mul_right_cancel₀ (hb0 (lu1Mul v u)) h3
  norm_num at h4

/-! Part 2: the action -/

noncomputable def cf (g : LU1) (p : ℤ × (ℕ →₀ ℂ)) : ℂ :=
  ((g.1 : ℂ) ^ p.1) * Complex.exp (-(1 / 2 : ℂ) * h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)

theorem act_single (g : LU1) (p : ℤ × (ℕ →₀ ℂ)) (a : ℂ) :
    basicAction g (Finsupp.single p a) =
      Finsupp.single (p.1 + g.2.1, p.2 + g.2.2) (a * cf g p) := by
  simp only [basicAction, cf, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one]

theorem cf_one (p : ℤ × (ℕ →₀ ℂ)) : cf lu1One p = 1 := by
  simp [cf, lu1One, h1_zero_left]

theorem cf_mul (g₁ g₂ : LU1) (p : ℤ × (ℕ →₀ ℂ)) :
    cf g₂ p * cf g₁ (p.1 + g₂.2.1, p.2 + g₂.2.2) = psCocycle g₁ g₂ * cf (lu1Mul g₁ g₂) p := by
  obtain ⟨l₁, w₁, f₁⟩ := g₁
  obtain ⟨l₂, w₂, f₂⟩ := g₂
  obtain ⟨k, α⟩ := p
  simp only [cf, psCocycle, lu1Mul]
  refine four _ _ _ _ _ _ _ _ ?_ ?_
  · rw [Circle.coe_mul, zpow_add₀ (Circle.coe_ne_zero l₁), mul_zpow]
    ring
  · simp only [h1_add_left, h1_add_right]
    ring

theorem unit_aux (x : ℂ) (hx : star x * x = 1) (A B C D : ℂ) (h : star A + B + C = D) :
    star (x * Complex.exp A) * (x * Complex.exp B) * Complex.exp C = Complex.exp D := by
  have he : star (Complex.exp A) = Complex.exp (star A) := by
    rw [← starRingEnd_apply, ← starRingEnd_apply, Complex.exp_conj]
  rw [star_mul', he, ← h, Complex.exp_add, Complex.exp_add]
  linear_combination (Complex.exp (star A) * Complex.exp B * Complex.exp C) * hx

theorem cf_unit (g : LU1) (p q : ℤ × (ℕ →₀ ℂ)) (hpq : p.1 = q.1) :
    star (cf g p) * cf g q * Complex.exp (h1Inner (p.2 + g.2.2) (q.2 + g.2.2)) =
      Complex.exp (h1Inner p.2 q.2) := by
  obtain ⟨l, w, f⟩ := g
  obtain ⟨k, α⟩ := p
  obtain ⟨k', β⟩ := q
  simp only at hpq
  subst hpq
  simp only [cf]
  apply unit_aux
  · rw [← Circle.coe_zpow, ← starRingEnd_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one]
  · have h2 : star (1 / 2 : ℂ) = 1 / 2 := by
      rw [← starRingEnd_apply, map_div₀, map_one, map_ofNat]
    simp only [h1_add_left, h1_add_right, star_sub, star_mul', star_neg, h1_star, h2]
    ring

theorem bf_single (p q : ℤ × (ℕ →₀ ℂ)) (a b : ℂ) :
    bargmannForm (Finsupp.single p a) (Finsupp.single q b) =
      if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0 := by
  unfold bargmannForm
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  all_goals simp

theorem bf_zero_left (y : CohFock) : bargmannForm 0 y = 0 := by
  simp [bargmannForm]

theorem bf_zero_right (x : CohFock) : bargmannForm x 0 = 0 := by
  simp [bargmannForm]

theorem bf_add_left (x₁ x₂ y : CohFock) :
    bargmannForm (x₁ + x₂) y = bargmannForm x₁ y + bargmannForm x₂ y := by
  unfold bargmannForm
  refine Finsupp.sum_add_index' (fun p => ?_) (fun p a₁ a₂ => ?_)
  · simp
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr (fun q _ => ?_)
    split_ifs <;> simp [star_add, add_mul]

theorem bf_add_right (x y₁ y₂ : CohFock) :
    bargmannForm x (y₁ + y₂) = bargmannForm x y₁ + bargmannForm x y₂ := by
  unfold bargmannForm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr (fun p _ => ?_)
  refine Finsupp.sum_add_index' (fun q => ?_) (fun q b₁ b₂ => ?_)
  · simp
  · split_ifs <;> simp [mul_add, add_mul]

theorem act_one : basicAction lu1One = LinearMap.id := by
  refine Finsupp.lhom_ext (fun p a => ?_)
  rw [act_single, cf_one]
  simp [lu1One]

theorem act_comp (g₁ g₂ : LU1) :
    (basicAction g₁).comp (basicAction g₂) = psCocycle g₁ g₂ • basicAction (lu1Mul g₁ g₂) := by
  refine Finsupp.lhom_ext (fun p a => ?_)
  rw [LinearMap.comp_apply, act_single, act_single, LinearMap.smul_apply, act_single,
    Finsupp.smul_single, smul_eq_mul]
  congr 1
  · simp only [lu1Mul, Prod.mk.injEq]
    constructor <;> abel
  · rw [mul_assoc, cf_mul]
    ring

theorem act_unitary (g : LU1) (x y : CohFock) :
    bargmannForm (basicAction g x) (basicAction g y) = bargmannForm x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [bf_zero_left]
  | add x₁ x₂ h₁ h₂ => rw [map_add, bf_add_left, bf_add_left, h₁, h₂]
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [bf_zero_right]
    | add y₁ y₂ h₁ h₂ => rw [map_add, bf_add_right, bf_add_right, h₁, h₂]
    | single q b =>
      rw [act_single, act_single, bf_single, bf_single]
      simp only [add_left_inj]
      by_cases hpq : p.1 = q.1
      · rw [if_pos hpq, if_pos hpq, ← cf_unit g p q hpq, star_mul']
        ring
      · rw [if_neg hpq, if_neg hpq]

theorem act_vac (k : ℤ) (α : ℕ →₀ ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧
      basicAction (1, k, α) (Finsupp.single (0, 0) 1) = c • Finsupp.single (k, α) 1 := by
  refine ⟨cf (1, k, α) (0, 0), ?_, ?_⟩
  · unfold cf
    exact mul_ne_zero (zpow_ne_zero _ (Circle.coe_ne_zero _)) (Complex.exp_ne_zero _)
  · rw [act_single, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul]
    congr 1
    simp

/-! Part 3: the oscillator algebra -/

theorem J0_single (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJ0 (Finsupp.single k P) = Finsupp.single k ((k : ℂ) • P) := by
  simp [opJ0, Finsupp.lsum_single]

theorem JNeg_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJNeg n (Finsupp.single k P) = Finsupp.single k (MvPolynomial.X n * P) := by
  simp [opJNeg, Finsupp.lsum_single]

theorem JPos_single (n : ℕ) (k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opJPos n (Finsupp.single k P) =
      Finsupp.single k (((n + 1 : ℕ) : ℂ) • MvPolynomial.pderiv n P) := by
  simp [opJPos, Finsupp.lsum_single]

theorem Shift_single (w k : ℤ) (P : MvPolynomial ℕ ℂ) :
    opShift w (Finsupp.single k P) = Finsupp.single (k + w) P := by
  simp [opShift, Finsupp.lsum_single]

theorem comm_pos_neg (m n : ℕ) :
    (opJPos m).comp (opJNeg n) - (opJNeg n).comp (opJPos m) =
      (if m = n then ((m + 1 : ℕ) : ℂ) else 0) • LinearMap.id := by
  refine Finsupp.lhom_ext (fun k P => ?_)
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, JNeg_single,
    JPos_single, JPos_single, JNeg_single, ← Finsupp.single_sub, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.smul_single]
  congr 1
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
  by_cases h : m = n
  · subst h
    simp [smul_add, mul_smul_comm]
  · simp [Pi.single_apply, h, Ne.symm h, smul_add, mul_smul_comm]

theorem pderiv_comm (m n : ℕ) (P : MvPolynomial ℕ ℂ) :
    MvPolynomial.pderiv m (MvPolynomial.pderiv n P) =
      MvPolynomial.pderiv n (MvPolynomial.pderiv m P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i h =>
    simp only [MvPolynomial.pderiv_mul, map_add, h, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp only [MvPolynomial.pderiv_one, map_zero, mul_one, mul_zero, add_zero,
      zero_add] <;> ring

theorem comm_pos_pos (m n : ℕ) : (opJPos m).comp (opJPos n) = (opJPos n).comp (opJPos m) := by
  refine Finsupp.lhom_ext (fun k P => ?_)
  simp only [LinearMap.comp_apply, JPos_single, Derivation.map_smul, smul_smul]
  rw [pderiv_comm m n P, mul_comm]

theorem comm_neg_neg (m n : ℕ) : (opJNeg m).comp (opJNeg n) = (opJNeg n).comp (opJNeg m) := by
  refine Finsupp.lhom_ext (fun k P => ?_)
  simp only [LinearMap.comp_apply, JNeg_single]
  rw [mul_left_comm]

theorem comm_J0_shift (w : ℤ) :
    opJ0.comp (opShift w) - (opShift w).comp opJ0 = (w : ℂ) • opShift w := by
  refine Finsupp.lhom_ext (fun k P => ?_)
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, Shift_single,
    J0_single, J0_single, Shift_single, ← Finsupp.single_sub, LinearMap.smul_apply, Shift_single,
    Finsupp.smul_single, ← sub_smul]
  congr 2
  push_cast
  ring

theorem J0_apply (x : AlgFock) (j : ℤ) : (opJ0 x) j = (j : ℂ) • x j := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, smul_add]
  | single k P =>
    rw [J0_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp

theorem isolate (W : Submodule ℂ AlgFock) (hJ0 : ∀ x ∈ W, opJ0 x ∈ W) :
    ∀ N : ℕ, ∀ x ∈ W, x ≠ 0 → x.support.card ≤ N →
      ∃ k P, P ≠ 0 ∧ Finsupp.single k P ∈ W := by
  intro N
  induction N with
  | zero =>
    intro x _ hx hcard
    exact absurd (Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))) hx
  | succ N ih =>
    intro x hxW hx hcard
    by_cases h1 : x.support.card ≤ 1
    · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hx
      have hsub : x.support ⊆ {k} := by
        intro j hj
        rw [Finset.mem_singleton]
        exact Finset.card_le_one.mp h1 j hj k hk
      refine ⟨k, x k, Finsupp.mem_support_iff.mp hk, ?_⟩
      rw [← Finsupp.support_subset_singleton.mp hsub]
      exact hxW
    · push_neg at h1
      obtain ⟨k₀, hk₀, k₁, hk₁, hne⟩ := Finset.one_lt_card.mp h1
      have hyW : opJ0 x - (k₁ : ℂ) • x ∈ W := W.sub_mem (hJ0 x hxW) (W.smul_mem _ hxW)
      have hyapp : ∀ j, (opJ0 x - (k₁ : ℂ) • x) j = ((j : ℂ) - k₁) • x j := by
        intro j
        rw [Finsupp.sub_apply, J0_apply, Finsupp.smul_apply, sub_smul]
      have hne' : ((k₀ : ℂ) - k₁) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast hne
      have hy0 : opJ0 x - (k₁ : ℂ) • x ≠ 0 := by
        intro h0
        have := hyapp k₀
        rw [h0, Finsupp.zero_apply] at this
        exact Finsupp.mem_support_iff.mp hk₀ ((smul_eq_zero.mp this.symm).resolve_left hne')
      have hsupp : (opJ0 x - (k₁ : ℂ) • x).support ⊆ x.support.erase k₁ := by
        intro j hj
        rw [Finsupp.mem_support_iff, hyapp] at hj
        rw [Finset.mem_erase, Finsupp.mem_support_iff]
        refine ⟨fun h => hj (by rw [h, sub_self, zero_smul]), fun h => hj (by rw [h, smul_zero])⟩
      have hc : (opJ0 x - (k₁ : ℂ) • x).support.card ≤ N := by
        have := Finset.card_le_card hsupp
        rw [Finset.card_erase_of_mem hk₁] at this
        omega
      exact ih _ hyW hy0 hc

theorem deg_pderiv (i : ℕ) (P : MvPolynomial ℕ ℂ) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  have key : ∀ t ∈ (MvPolynomial.pderiv i P).support,
      (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro t ht
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at ht
    have hs : t + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      exact left_ne_zero_of_mul ht
    have h1 := MvPolynomial.le_totalDegree hs
    have e : ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    omega
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le (fun t ht => ?_)
  have := key t ht
  unfold MvPolynomial.totalDegree at this
  omega

theorem exists_pderiv_ne (P : MvPolynomial ℕ ℂ) (h : P.totalDegree ≠ 0) :
    ∃ i, MvPolynomial.pderiv i P ≠ 0 := by
  have hex : ∃ s ∈ P.support, s ≠ 0 := by
    by_contra hs
    push_neg at hs
    apply h
    unfold MvPolynomial.totalDegree
    refine Nat.eq_zero_of_le_zero (Finset.sup_le (fun s hs' => ?_))
    rw [hs s hs']
    simp
  obtain ⟨s, hsP, hs0⟩ := hex
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hs0 (Finsupp.ext hc)
  refine ⟨i, fun h0 => ?_⟩
  have := MvPolynomial.coeff_pderiv (i := i) P (s - Finsupp.single i 1)
  rw [h0, MvPolynomial.coeff_zero, Finsupp.sub_add_single_one_cancel hi] at this
  rw [MvPolynomial.mem_support_iff] at hsP
  have h2 : (((s - Finsupp.single i 1 : ℕ →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact mul_ne_zero hsP h2 this.symm

theorem const_case (W : Submodule ℂ AlgFock) (k : ℤ) (P : MvPolynomial ℕ ℂ) (hP : P ≠ 0)
    (hd : P.totalDegree = 0) (hW : Finsupp.single k P ∈ W) :
    Finsupp.single k (1 : MvPolynomial ℕ ℂ) ∈ W := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
  obtain ⟨a, ha⟩ : ∃ a, P = MvPolynomial.C a := ⟨_, hd⟩
  subst ha
  have ha0 : a ≠ 0 := by
    intro h0
    apply hP
    rw [h0, map_zero]
  have e : Finsupp.single k (1 : MvPolynomial ℕ ℂ) = a⁻¹ • Finsupp.single k (MvPolynomial.C a) := by
    rw [Finsupp.smul_single, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul,
      inv_mul_cancel₀ ha0, MvPolynomial.C_1]
  rw [e]
  exact W.smul_mem _ hW

theorem lower (W : Submodule ℂ AlgFock) (hJPos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W) (k : ℤ) :
    ∀ d : ℕ, ∀ P : MvPolynomial ℕ ℂ, P ≠ 0 → P.totalDegree ≤ d →
      Finsupp.single k P ∈ W → Finsupp.single k (1 : MvPolynomial ℕ ℂ) ∈ W := by
  intro d
  induction d with
  | zero =>
    intro P hP hd hW
    exact const_case W k P hP (Nat.le_zero.mp hd) hW
  | succ d ih =>
    intro P hP hd hW
    by_cases h0 : P.totalDegree = 0
    · exact const_case W k P hP h0 hW
    · obtain ⟨i, hi⟩ := exists_pderiv_ne P h0
      have hW' := hJPos i _ hW
      rw [JPos_single] at hW'
      refine ih _ ?_ ?_ hW'
      · have hc : ((i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
        exact smul_ne_zero hc hi
      · have h1 := MvPolynomial.totalDegree_smul_le (((i + 1 : ℕ) : ℂ)) (MvPolynomial.pderiv i P)
        have h2 := deg_pderiv i P
        omega

theorem irred (W : Submodule ℂ AlgFock) (hW : W ≠ ⊥)
    (hJ0 : ∀ x ∈ W, opJ0 x ∈ W) (hNeg : ∀ n : ℕ, ∀ x ∈ W, opJNeg n x ∈ W)
    (hPos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W) (hS : ∀ w : ℤ, ∀ x ∈ W, opShift w x ∈ W) :
    W = ⊤ := by
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨k, P, hP, hkP⟩ := isolate W hJ0 _ x hxW hx0 le_rfl
  have h1 := lower W hPos k _ P hP le_rfl hkP
  have h2 : ∀ j : ℤ, Finsupp.single j (1 : MvPolynomial ℕ ℂ) ∈ W := by
    intro j
    have := hS (j - k) _ h1
    have e : k + (j - k) = j := by ring
    rwa [Shift_single, e] at this
  have h3 : ∀ (j : ℤ) (Q : MvPolynomial ℕ ℂ), Finsupp.single j Q ∈ W := by
    intro j Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.C_eq_smul_one, ← Finsupp.smul_single]
      exact W.smul_mem _ (h2 j)
    | add p q hp hq =>
      rw [Finsupp.single_add]
      exact W.add_mem hp hq
    | mul_X p n hp =>
      have := hNeg n _ hp
      rwa [JNeg_single, mul_comm] at this
  refine Submodule.eq_top_iff'.mpr (fun y => ?_)
  induction y using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add a b ha hb => exact W.add_mem ha hb
  | single j Q => exact h3 j Q

/-! Part 4: particle-hole configurations versus partitions -/

def sg (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1

def chg (D : Finset ℤ) : ℤ := ∑ x ∈ D, sg x

def eng (D : Finset ℤ) : ℤ := ∑ x ∈ D, |x|

def Good (c : ℤ) (D : Finset ℤ) : Prop := ∀ x : ℤ, c < x → (x ∈ D ↔ x < 0)

abbrev FS (c k E : ℤ) : Type := {D : Finset ℤ // Good c D ∧ chg D = k ∧ eng D = E}

def wt (μ : ℕ →₀ ℕ) : ℕ := μ.sum fun n m => (n + 1) * m

abbrev PS (L : ℕ) (k E : ℤ) : Type :=
  {μ : ℕ →₀ ℕ // (∀ n ∈ μ.support, n < L) ∧ (wt μ : ℤ) + k * (k - 1) / 2 = E}

def tog (c : ℤ) (D : Finset ℤ) : Finset ℤ := if c ∈ D then D.erase c else insert c D

noncomputable def Dc (c : ℤ) : Finset ℤ := if 0 ≤ c then Finset.Icc 0 c else Finset.Ioo c 0

theorem sg_pos {x : ℤ} (h : 0 ≤ x) : sg x = 1 := by
  unfold sg
  rw [if_pos h]

theorem sg_neg {x : ℤ} (h : x < 0) : sg x = -1 := by
  unfold sg
  rw [if_neg (not_le.mpr h)]

theorem tri_shift (k : ℤ) : k * (k - 1) / 2 = (k - 1) * (k - 1 - 1) / 2 + (k - 1) := by
  have h : k * (k - 1) = (k - 1) * (k - 1 - 1) + 2 * (k - 1) := by ring
  rw [h]
  omega

theorem tri_nonneg (k : ℤ) : 0 ≤ k * (k - 1) / 2 := by
  have : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h
    · nlinarith
    · have h1 : 1 ≤ k := by omega
      nlinarith
  omega

theorem tog_ne (c x : ℤ) (D : Finset ℤ) (h : x ≠ c) : x ∈ tog c D ↔ x ∈ D := by
  unfold tog
  split_ifs <;> simp [h]

theorem tog_self (c : ℤ) (D : Finset ℤ) : c ∈ tog c D ↔ c ∉ D := by
  unfold tog
  split_ifs with h <;> simp [h]

theorem tog_tog (c : ℤ) (D : Finset ℤ) : tog c (tog c D) = D := by
  ext x
  by_cases h : x = c
  · subst h
    rw [tog_self, tog_self, not_not]
  · rw [tog_ne _ _ _ h, tog_ne _ _ _ h]

theorem sum_tog (f : ℤ → ℤ) (c : ℤ) (D : Finset ℤ) :
    ∑ x ∈ tog c D, f x = if c ∈ D then ∑ x ∈ D, f x - f c else ∑ x ∈ D, f x + f c := by
  unfold tog
  split_ifs with h
  · rw [Finset.sum_erase_eq_sub h]
  · rw [Finset.sum_insert h, add_comm]

theorem tog_stats_down (c k E : ℤ) (D : Finset ℤ) (hp : ¬ (c ∈ D ↔ c < 0))
    (hk : chg D = k) (hE : eng D = E) : chg (tog c D) = k - 1 ∧ eng (tog c D) = E - c := by
  unfold chg eng at *
  rw [sum_tog, sum_tog]
  by_cases hc : c ∈ D
  · have h0 : 0 ≤ c := by
      by_contra h
      exact hp ⟨fun _ => by omega, fun _ => hc⟩
    rw [if_pos hc, if_pos hc, hk, hE, sg_pos h0, abs_of_nonneg h0]
    constructor <;> ring
  · have h0 : c < 0 := by
      by_contra h
      exact hp ⟨fun h' => absurd h' hc, fun h' => absurd h' h⟩
    rw [if_neg hc, if_neg hc, hk, hE, sg_neg h0, abs_of_neg h0]
    constructor <;> ring

theorem tog_stats_up (c k E : ℤ) (D : Finset ℤ) (hp : (c ∈ D ↔ c < 0))
    (hk : chg D = k - 1) (hE : eng D = E - c) : chg (tog c D) = k ∧ eng (tog c D) = E := by
  unfold chg eng at *
  rw [sum_tog, sum_tog]
  by_cases hc : c ∈ D
  · have h0 : c < 0 := hp.mp hc
    rw [if_pos hc, if_pos hc, hk, hE, sg_neg h0, abs_of_neg h0]
    constructor <;> ring
  · have h0 : 0 ≤ c := by
      by_contra h
      exact hc (hp.mpr (by omega))
    rw [if_neg hc, if_neg hc, hk, hE, sg_pos h0, abs_of_nonneg h0]
    constructor <;> ring

theorem good_down (c : ℤ) (D : Finset ℤ) (hg : Good c D) (hp : c ∈ D ↔ c < 0) :
    Good (c - 1) D := by
  intro x hx
  rcases eq_or_lt_of_le (show c ≤ x by omega) with h | h
  · subst h
    exact hp
  · exact hg x h

theorem good_up (c : ℤ) (D : Finset ℤ) (hg : Good (c - 1) D) : Good c D :=
  fun x hx => hg x (by omega)

theorem good_tog_down (c : ℤ) (D : Finset ℤ) (hg : Good c D) (hp : ¬ (c ∈ D ↔ c < 0)) :
    Good (c - 1) (tog c D) := by
  intro x hx
  rcases eq_or_lt_of_le (show c ≤ x by omega) with h | h
  · subst h
    rw [tog_self]
    tauto
  · rw [tog_ne _ _ _ (show x ≠ c by omega)]
    exact hg x h

theorem good_tog_up (c : ℤ) (D : Finset ℤ) (hg : Good (c - 1) D) : Good c (tog c D) := by
  intro x hx
  rw [tog_ne _ _ _ (show x ≠ c by omega)]
  exact hg x (by omega)

theorem notp_tog_up (c : ℤ) (D : Finset ℤ) (hg : Good (c - 1) D) :
    ¬ (c ∈ tog c D ↔ c < 0) := by
  rw [tog_self]
  have := hg c (by omega)
  tauto

theorem fs_split (c k E : ℤ) :
    Nonempty (FS c k E ≃ FS (c - 1) k E ⊕ FS (c - 1) (k - 1) (E - c)) := by
  classical
  let p : FS c k E → Prop := fun D => (c ∈ D.1 ↔ c < 0)
  let e1 : {D : FS c k E // p D} ≃ FS (c - 1) k E :=
    { toFun := fun D => ⟨D.1.1, good_down c D.1.1 D.1.2.1 D.2, D.1.2.2⟩
      invFun := fun D => ⟨⟨D.1, good_up c D.1 D.2.1, D.2.2⟩, D.2.1 c (by omega)⟩
      left_inv := fun D => rfl
      right_inv := fun D => rfl }
  let e2 : {D : FS c k E // ¬ p D} ≃ FS (c - 1) (k - 1) (E - c) :=
    { toFun := fun D => ⟨tog c D.1.1, good_tog_down c D.1.1 D.1.2.1 D.2,
        tog_stats_down c k E D.1.1 D.2 D.1.2.2.1 D.1.2.2.2⟩
      invFun := fun D => ⟨⟨tog c D.1, good_tog_up c D.1 D.2.1,
        tog_stats_up c k E D.1 (D.2.1 c (by omega)) D.2.2.1 D.2.2.2⟩,
        notp_tog_up c D.1 D.2.1⟩
      left_inv := fun D => Subtype.ext (Subtype.ext (tog_tog c D.1.1))
      right_inv := fun D => Subtype.ext (tog_tog c D.1) }
  exact ⟨(Equiv.sumCompl p).symm.trans (Equiv.sumCongr e1 e2)⟩

theorem wt_add (μ ν : ℕ →₀ ℕ) : wt (μ + ν) = wt μ + wt ν := by
  unfold wt
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem wt_single (L m : ℕ) : wt (Finsupp.single L m) = (L + 1) * m := by
  unfold wt
  exact Finsupp.sum_single_index (mul_zero _)

theorem sub_single_spec (μ : ℕ →₀ ℕ) (L : ℕ) (h : μ L ≠ 0) :
    μ - Finsupp.single L 1 + Finsupp.single L 1 = μ :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))

theorem wt_sub_single (μ : ℕ →₀ ℕ) (L : ℕ) (h : μ L ≠ 0) :
    wt μ = wt (μ - Finsupp.single L 1) + (L + 1) := by
  conv_lhs => rw [← sub_single_spec μ L h]
  rw [wt_add, wt_single, mul_one]

theorem supp_sub_single (μ : ℕ →₀ ℕ) (L n : ℕ) (hn : n ∈ (μ - Finsupp.single L 1).support) :
    n ∈ μ.support := by
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hn
  rw [Finsupp.mem_support_iff]
  omega

theorem supp_add_single (μ : ℕ →₀ ℕ) (L n : ℕ) (hn : n ∈ (μ + Finsupp.single L 1).support) :
    n ∈ μ.support ∨ n = L := by
  by_cases h : n = L
  · exact Or.inr h
  · left
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h),
      add_zero] at hn
    exact Finsupp.mem_support_iff.mpr hn

theorem ps_split (L : ℕ) (k E c : ℤ) (hc : c = (L : ℤ) + k) :
    Nonempty (PS (L + 1) k E ≃ PS L k E ⊕ PS (L + 1) (k - 1) (E - c)) := by
  classical
  have tri := tri_shift k
  let p : PS (L + 1) k E → Prop := fun μ => μ.1 L = 0
  let e1 : {μ : PS (L + 1) k E // p μ} ≃ PS L k E :=
    { toFun := fun μ => ⟨μ.1.1, fun n hn => by
          have h1 := μ.1.2.1 n hn
          have h2 : n ≠ L := by
            intro h
            rw [h] at hn
            exact Finsupp.mem_support_iff.mp hn μ.2
          omega, μ.1.2.2⟩
      invFun := fun μ => ⟨⟨μ.1, fun n hn => by have := μ.2.1 n hn; omega, μ.2.2⟩,
        Finsupp.notMem_support_iff.mp (fun h => by have := μ.2.1 L h; omega)⟩
      left_inv := fun μ => rfl
      right_inv := fun μ => rfl }
  let e2 : {μ : PS (L + 1) k E // ¬ p μ} ≃ PS (L + 1) (k - 1) (E - c) :=
    { toFun := fun μ => ⟨μ.1.1 - Finsupp.single L 1,
        fun n hn => μ.1.2.1 n (supp_sub_single _ _ _ hn), by
          have h1 := wt_sub_single μ.1.1 L μ.2
          have h2 := μ.1.2.2
          omega⟩
      invFun := fun μ => ⟨⟨μ.1 + Finsupp.single L 1, fun n hn => by
            rcases supp_add_single _ _ _ hn with h | h
            · have := μ.2.1 n h
              omega
            · omega, by
            have h1 := wt_add μ.1 (Finsupp.single L 1)
            have h2 := wt_single L 1
            have h3 := μ.2.2
            omega⟩, by
          show (μ.1 + Finsupp.single L 1 : ℕ →₀ ℕ) L ≠ 0
          rw [Finsupp.add_apply, Finsupp.single_eq_same]
          omega⟩
      left_inv := fun μ => Subtype.ext (Subtype.ext (sub_single_spec μ.1.1 L μ.2))
      right_inv := fun μ => Subtype.ext (add_tsub_cancel_right _ _) }
  exact ⟨(Equiv.sumCompl p).symm.trans (Equiv.sumCongr e1 e2)⟩

theorem dc_good (c : ℤ) : Good c (Dc c) := by
  intro x hx
  unfold Dc
  split_ifs with h
  · rw [Finset.mem_Icc]
    constructor <;> intro h' <;> omega
  · rw [Finset.mem_Ioo]
    constructor <;> intro h' <;> omega

theorem dc_sdiff_neg (c : ℤ) (D : Finset ℤ) (hg : Good c D) : ∀ x ∈ D \ Dc c, x < 0 := by
  intro x hx
  rw [Finset.mem_sdiff] at hx
  by_contra h
  unfold Dc at hx
  split_ifs at hx with hc
  · rw [Finset.mem_Icc] at hx
    have : c < x := by omega
    exact h ((hg x this).mp hx.1)
  · have : c < x := by omega
    exact h ((hg x this).mp hx.1)

theorem dc_sdiff_pos (c : ℤ) (D : Finset ℤ) (hg : Good c D) : ∀ x ∈ Dc c \ D, 0 ≤ x := by
  intro x hx
  rw [Finset.mem_sdiff] at hx
  unfold Dc at hx
  split_ifs at hx with hc
  · rw [Finset.mem_Icc] at hx
    exact hx.1.1
  · rw [Finset.mem_Ioo] at hx
    exact absurd ((hg x hx.1.1).mpr hx.1.2) hx.2

theorem chg_dc (c : ℤ) : chg (Dc c) = c + 1 := by
  unfold chg Dc
  split_ifs with h
  · rw [Finset.sum_congr rfl (fun x hx => sg_pos (Finset.mem_Icc.mp hx).1), Finset.sum_const,
      nsmul_eq_mul, mul_one, Int.card_Icc_of_le 0 c (show (0 : ℤ) ≤ c + 1 by omega)]
    ring
  · rw [Finset.sum_congr rfl (fun x hx => sg_neg (Finset.mem_Ioo.mp hx).2), Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one, Int.card_Ioo_of_lt c 0 (show c < 0 by omega)]
    ring

theorem chg_gap (c : ℤ) (D : Finset ℤ) (hg : Good c D) :
    chg D + (((D \ Dc c).card : ℤ) + ((Dc c \ D).card : ℤ)) = c + 1 := by
  have h1 := Finset.sum_inter_add_sum_sdiff D (Dc c) sg
  have h2 := Finset.sum_inter_add_sum_sdiff (Dc c) D sg
  rw [Finset.inter_comm] at h2
  have h3 : ∑ x ∈ D \ Dc c, sg x = -((D \ Dc c).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun x hx => sg_neg (dc_sdiff_neg c D hg x hx)), Finset.sum_const,
      nsmul_eq_mul]
    ring
  have h4 : ∑ x ∈ Dc c \ D, sg x = ((Dc c \ D).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun x hx => sg_pos (dc_sdiff_pos c D hg x hx)), Finset.sum_const,
      nsmul_eq_mul]
    ring
  have h5 := chg_dc c
  unfold chg at *
  linarith

theorem good_eq_dc (c : ℤ) (D : Finset ℤ) (hg : Good c D) (hk : chg D = c + 1) : D = Dc c := by
  have h := chg_gap c D hg
  have h1 : (D \ Dc c).card = 0 := by omega
  have h2 : (Dc c \ D).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h1 h2
  exact Finset.Subset.antisymm h1 h2

theorem eng_Icc (n : ℕ) : 2 * eng (Finset.Icc 0 (n : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp [eng]
  | succ n ih =>
    have e : Finset.Icc 0 ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Finset.Icc 0 (n : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      constructor <;> intro h <;> omega
    have hn : ((n : ℤ) + 1) ∉ Finset.Icc 0 (n : ℤ) := by
      rw [Finset.mem_Icc]
      omega
    unfold eng at ih ⊢
    rw [e, Finset.sum_insert hn, mul_add, ih,
      abs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) + 1 by positivity)]
    push_cast
    ring

theorem eng_Ioo (n : ℕ) :
    2 * eng (Finset.Ioo (-(n : ℤ) - 1) 0) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero =>
    have e : Finset.Ioo (-((0 : ℕ) : ℤ) - 1) 0 = ∅ := by
      ext x
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [e]
    simp [eng]
  | succ n ih =>
    have e : Finset.Ioo (-((n + 1 : ℕ) : ℤ) - 1) 0 =
        insert (-(n : ℤ) - 1) (Finset.Ioo (-(n : ℤ) - 1) 0) := by
      ext x
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      push_cast
      constructor <;> intro h <;> omega
    have hn : (-(n : ℤ) - 1) ∉ Finset.Ioo (-(n : ℤ) - 1) 0 := by
      rw [Finset.mem_Ioo]
      omega
    unfold eng at ih ⊢
    rw [e, Finset.sum_insert hn, mul_add, ih, abs_of_neg (show -(n : ℤ) - 1 < 0 by omega)]
    push_cast
    ring

theorem eng_dc (c : ℤ) : 2 * eng (Dc c) = c * (c + 1) := by
  unfold Dc
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact eng_Icc n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, c = -(n : ℤ) - 1 := ⟨(-c - 1).toNat, by omega⟩
    subst hn
    rw [eng_Ioo]
    ring

theorem sum_ge_of_lower (s : Finset ℤ) : ∀ b : ℤ, (∀ x ∈ s, b ≤ x) →
    (s.card : ℤ) * (s.card - 1) ≤ 2 * ∑ x ∈ s, (x - b) := by
  induction s using Finset.induction_on_max with
  | empty => intro b _; simp
  | insert a s ha ih =>
    intro b hb
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hba : b ≤ a := hb a (Finset.mem_insert_self a s)
    have h1 := ih b (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    have hsub : s ⊆ Finset.Ico b a := fun x hx =>
      Finset.mem_Ico.mpr ⟨hb x (Finset.mem_insert_of_mem hx), ha x hx⟩
    have h2 : (s.card : ℤ) ≤ a - b := by
      have := Finset.card_le_card hsub
      have h3 : ((Finset.Ico b a).card : ℤ) = a - b := Int.card_Ico_of_le b a hba
      omega
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has]
    push_cast
    nlinarith

theorem sum_ge_of_upper (s : Finset ℤ) : ∀ b : ℤ, (∀ x ∈ s, x ≤ b) →
    (s.card : ℤ) * (s.card - 1) ≤ 2 * ∑ x ∈ s, (b - x) := by
  induction s using Finset.induction_on_min with
  | empty => intro b _; simp
  | insert a s ha ih =>
    intro b hb
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hab : a ≤ b := hb a (Finset.mem_insert_self a s)
    have h1 := ih b (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    have hsub : s ⊆ Finset.Ioc a b := fun x hx =>
      Finset.mem_Ioc.mpr ⟨ha x hx, hb x (Finset.mem_insert_of_mem hx)⟩
    have h2 : (s.card : ℤ) ≤ b - a := by
      have := Finset.card_le_card hsub
      have h3 : ((Finset.Ioc a b).card : ℤ) = b - a := Int.card_Ioc_of_le a b hab
      omega
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has]
    push_cast
    nlinarith

theorem eng_ge (D : Finset ℤ) : chg D * (chg D - 1) / 2 ≤ eng D := by
  set P := D.filter (fun x => 0 ≤ x) with hPdef
  set N := D.filter (fun x => x < 0) with hNdef
  have hsplit : ∀ f : ℤ → ℤ, ∑ x ∈ D, f x = ∑ x ∈ P, f x + ∑ x ∈ N, f x := by
    intro f
    rw [hPdef, hNdef, ← Finset.sum_filter_add_sum_filter_not D (fun x => 0 ≤ x)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, not_le]
  have hPpos : ∀ x ∈ P, 0 ≤ x := fun x hx => (Finset.mem_filter.mp hx).2
  have hNneg : ∀ x ∈ N, x < 0 := fun x hx => (Finset.mem_filter.mp hx).2
  have hch : chg D = (P.card : ℤ) - N.card := by
    unfold chg
    rw [hsplit, Finset.sum_congr rfl (fun x hx => sg_pos (hPpos x hx)),
      Finset.sum_congr rfl (fun x hx => sg_neg (hNneg x hx))]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    ring
  have hN1 : ∑ x ∈ N, -x = ∑ x ∈ N, (-1 - x) + (N.card : ℤ) := by
    have e : ∑ x ∈ N, -x = ∑ x ∈ N, ((-1 - x) + 1) := Finset.sum_congr rfl (fun x _ => by ring)
    rw [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hP0 : ∑ x ∈ P, x = ∑ x ∈ P, (x - 0) := Finset.sum_congr rfl (fun x _ => by ring)
  have hen : eng D = ∑ x ∈ P, (x - 0) + (∑ x ∈ N, (-1 - x) + (N.card : ℤ)) := by
    unfold eng
    rw [hsplit, Finset.sum_congr rfl (fun x hx => abs_of_nonneg (hPpos x hx)),
      Finset.sum_congr rfl (fun x hx => abs_of_neg (hNneg x hx)), hN1, hP0]
  have hP := sum_ge_of_lower P 0 hPpos
  have hN := sum_ge_of_upper N (-1) (fun x hx => by have := hNneg x hx; omega)
  have key : chg D * (chg D - 1) ≤ 2 * eng D := by
    rw [hch, hen]
    have hp0 : (0 : ℤ) ≤ P.card := Nat.cast_nonneg _
    have hn0 : (0 : ℤ) ≤ N.card := Nat.cast_nonneg _
    nlinarith [mul_nonneg hp0 hn0]
  omega

theorem eng_nonneg (D : Finset ℤ) : 0 ≤ eng D := Finset.sum_nonneg (fun i _ => abs_nonneg i)

theorem good_of_eng (c : ℤ) (D : Finset ℤ) (h : eng D ≤ c) : Good c D := by
  intro x hx
  constructor
  · intro hxD
    have h1 : |x| ≤ ∑ y ∈ D, |y| :=
      Finset.single_le_sum (f := fun y => |y|) (fun i _ => abs_nonneg i) hxD
    have h2 := le_abs_self x
    unfold eng at h
    omega
  · intro hx0
    have := eng_nonneg D
    omega

theorem fs_empty (c k E : ℤ) (h : E < k * (k - 1) / 2) (D : FS c k E) : False := by
  have h1 := eng_ge D.1
  rw [D.2.2.1, D.2.2.2] at h1
  omega

theorem ps_empty (L : ℕ) (k E : ℤ) (h : E < k * (k - 1) / 2) (μ : PS L k E) : False := by
  have := μ.2.2
  omega

theorem equiv_of_false {α β : Type} (ha : α → False) (hb : β → False) : Nonempty (α ≃ β) :=
  ⟨⟨fun a => (ha a).elim, fun b => (hb b).elim, fun a => (ha a).elim, fun b => (hb b).elim⟩⟩

theorem equiv_of_sub {α β : Type} (ha : ∀ x y : α, x = y) (hb : ∀ x y : β, x = y)
    (h : Nonempty α ↔ Nonempty β) : Nonempty (α ≃ β) := by
  by_cases hα : Nonempty α
  · obtain ⟨a⟩ := hα
    obtain ⟨b⟩ := h.mp ⟨a⟩
    exact ⟨⟨fun _ => b, fun _ => a, fun x => ha _ _, fun y => hb _ _⟩⟩
  · exact equiv_of_false (fun a => hα ⟨a⟩) (fun b => hα (h.mpr ⟨b⟩))

theorem base (c k E : ℤ) (hL : c - k + 1 = 0) : Nonempty (FS c k E ≃ PS 0 k E) := by
  have hk : k = c + 1 := by omega
  have hps : ∀ μ : PS 0 k E, μ.1 = 0 := fun μ =>
    Finsupp.support_eq_empty.mp
      (Finset.eq_empty_of_forall_notMem (fun n hn => by have := μ.2.1 n hn; omega))
  have hfs : ∀ D : FS c k E, D.1 = Dc c := fun D =>
    good_eq_dc c D.1 D.2.1 (by rw [D.2.2.1, hk])
  have hkk : k * (k - 1) / 2 = c * (c + 1) / 2 := by
    have : (c + 1) * (c + 1 - 1) = c * (c + 1) := by ring
    rw [hk, this]
  have he := eng_dc c
  apply equiv_of_sub
  · intro x y
    exact Subtype.ext ((hfs x).trans (hfs y).symm)
  · intro x y
    exact Subtype.ext ((hps x).trans (hps y).symm)
  · constructor
    · rintro ⟨D⟩
      have h1 := D.2.2.2
      rw [hfs D] at h1
      refine ⟨⟨0, fun n hn => by simp at hn, ?_⟩⟩
      simp only [wt, Finsupp.sum_zero_index, Nat.cast_zero, zero_add]
      omega
    · rintro ⟨μ⟩
      have h2 := μ.2.2
      rw [hps μ] at h2
      simp only [wt, Finsupp.sum_zero_index, Nat.cast_zero, zero_add] at h2
      exact ⟨⟨Dc c, dc_good c, by rw [chg_dc, hk], by omega⟩⟩

theorem claim (L : ℕ) : ∀ (n : ℕ) (c k E : ℤ), c - k + 1 = L → E - k * (k - 1) / 2 < n →
    Nonempty (FS c k E ≃ PS L k E) := by
  induction L with
  | zero =>
    intro n c k E hL _
    exact base c k E (by omega)
  | succ L ih =>
    intro n
    induction n with
    | zero =>
      intro c k E _ hm
      exact equiv_of_false (fs_empty c k E (by omega)) (ps_empty (L + 1) k E (by omega))
    | succ n ihn =>
      intro c k E hL hm
      have tri := tri_shift k
      obtain ⟨e1⟩ := fs_split c k E
      obtain ⟨e2⟩ := ih (n + 1) (c - 1) k E (by push_cast at hL ⊢; omega) hm
      obtain ⟨e3⟩ := ihn (c - 1) (k - 1) (E - c) (by push_cast at hL ⊢; omega)
        (by push_cast at hL hm ⊢; omega)
      obtain ⟨e4⟩ := ps_split L k E c (by push_cast at hL; omega)
      exact ⟨e1.trans ((Equiv.sumCongr e2 e3).trans e4.symm)⟩

noncomputable def bridge : Finset ℕ × Finset ℕ ≃ Finset ℤ :=
  Finset.sumEquiv.toEquiv.symm.trans (Equiv.finsetCongr Equiv.intEquivNatSumNat.symm)

theorem bridge_apply (p : Finset ℕ × Finset ℕ) :
    bridge p = (p.1.disjSum p.2).map Equiv.intEquivNatSumNat.symm.toEmbedding := rfl

theorem sum_bridge (f : ℤ → ℤ) (p : Finset ℕ × Finset ℕ) :
    ∑ x ∈ bridge p, f x = ∑ a ∈ p.1, f (a : ℤ) + ∑ b ∈ p.2, f (Int.negSucc b) := by
  rw [bridge_apply, Finset.sum_map, Finset.sum_disjSum]
  rfl

theorem chg_bridge (p : Finset ℕ × Finset ℕ) : chg (bridge p) = (p.1.card : ℤ) - p.2.card := by
  unfold chg
  rw [sum_bridge, Finset.sum_congr rfl (fun a _ => sg_pos (Int.natCast_nonneg a)),
    Finset.sum_congr rfl (fun b _ => sg_neg (Int.negSucc_lt_zero b))]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  ring

theorem eng_bridge (p : Finset ℕ × Finset ℕ) :
    eng (bridge p) = ((∑ a ∈ p.1, a + ∑ b ∈ p.2, (b + 1) : ℕ) : ℤ) := by
  unfold eng
  rw [sum_bridge]
  push_cast
  rw [Finset.sum_congr rfl (fun a _ => abs_of_nonneg (Int.natCast_nonneg a)),
    Finset.sum_congr rfl (fun b _ => show |Int.negSucc b| = (b : ℤ) + 1 by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (show (0 : ℤ) ≤ (b : ℤ) + 1 by omega)])]

theorem wt_ge (μ : ℕ →₀ ℕ) (n : ℕ) (hn : n ∈ μ.support) : n + 1 ≤ wt μ := by
  have h1 : 1 ≤ μ n := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hn)
  have h2 : (n + 1) * μ n ≤ wt μ := by
    unfold wt Finsupp.sum
    exact Finset.single_le_sum (f := fun n => (n + 1) * μ n) (fun i _ => Nat.zero_le _) hn
  calc n + 1 = (n + 1) * 1 := (mul_one _).symm
    _ ≤ (n + 1) * μ n := Nat.mul_le_mul_left _ h1
    _ ≤ wt μ := h2

theorem part4 (k : ℤ) (E : ℕ) :
    Nonempty
      ({p : Finset ℕ × Finset ℕ //
          (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧
          (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
        {μ : ℕ →₀ ℕ //
          ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)}) := by
  have e1 : {p : Finset ℕ × Finset ℕ //
      (p.1.card : ℤ) - (p.2.card : ℤ) = k ∧ (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
      {D : Finset ℤ // chg D = k ∧ eng D = (E : ℤ)} :=
    Equiv.subtypeEquiv bridge (fun p => by rw [chg_bridge, eng_bridge, Nat.cast_inj])
  have hk0 := abs_nonneg k
  have hk1 := le_abs_self k
  have hk2 := neg_abs_le k
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = (E : ℤ) + 1 + 2 * |k| :=
    ⟨((E : ℤ) + 1 + 2 * |k|).toNat, by omega⟩
  have e2 : {D : Finset ℤ // chg D = k ∧ eng D = (E : ℤ)} ≃ FS ((L : ℤ) + k - 1) k E :=
    Equiv.subtypeEquivRight (fun D =>
      ⟨fun h => ⟨good_of_eng _ D (by rw [h.2]; omega), h⟩, fun h => h.2⟩)
  obtain ⟨e3⟩ := claim L ((E - k * (k - 1) / 2).toNat + 1) ((L : ℤ) + k - 1) k E
    (by omega) (by omega)
  have e4 : PS L k E ≃
      {μ : ℕ →₀ ℕ // ((μ.sum fun n m => (n + 1) * m : ℕ) : ℤ) + k * (k - 1) / 2 = (E : ℤ)} :=
    Equiv.subtypeEquivRight (fun μ => ⟨fun h => h.2, fun h => ⟨fun n hn => by
      have h1 := wt_ge μ n hn
      have h2 : (wt μ : ℤ) + k * (k - 1) / 2 = E := h
      have h3 := tri_nonneg k
      omega, h⟩⟩)
  exact ⟨e1.trans (e2.trans (e3.trans e4))⟩

/-! Part 5: the naive action on the polarization -/

theorem lm_single_right (γ : ℤ →₀ ℂ) (j m : ℤ) :
    laurentMul γ (Finsupp.single j 1) (m + j) = γ m := by
  have h : laurentMul γ (Finsupp.single j 1) = γ.mapDomain (· + j) := by
    unfold laurentMul Finsupp.mapDomain
    refine Finsupp.sum_congr (fun m _ => ?_)
    rw [Finsupp.sum_single_index]
    · rw [mul_one]
    · simp
  rw [h]
  exact Finsupp.mapDomain_apply (add_left_injective j) γ m

theorem lm_const (c : ℂ) (v : ℤ →₀ ℂ) (n : ℤ) :
    laurentMul (Finsupp.single 0 c) v n = c * v n := by
  unfold laurentMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_apply, Finsupp.sum_eq_single n]
    · simp
    · intro b _ hb
      simp [Finsupp.single_apply, hb]
    · intro _
      simp
  · simp

theorem part5 (γ : ℤ →₀ ℂ) :
    ((∀ v : ℤ →₀ ℂ, (∀ m < 0, v m = 0) → ∀ m < 0, laurentMul γ v m = 0) ∧
       (∀ v : ℤ →₀ ℂ, (∀ m ≥ 0, v m = 0) → ∀ m ≥ 0, laurentMul γ v m = 0)) ↔
      (∀ m : ℤ, m ≠ 0 → γ m = 0) := by
  constructor
  · rintro ⟨h1, h2⟩ m hm
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have := h1 (Finsupp.single 0 1)
        (fun j hj => by rw [Finsupp.single_apply, if_neg (by omega)]) m hneg
      have e := lm_single_right γ 0 m
      rw [add_zero] at e
      rw [e] at this
      exact this
    · have := h2 (Finsupp.single (-1) 1)
        (fun j hj => by rw [Finsupp.single_apply, if_neg (by omega)]) (m + -1) (by omega)
      rw [lm_single_right] at this
      exact this
  · intro h
    have hγ : γ = Finsupp.single 0 (γ 0) := by
      ext m
      rw [Finsupp.single_apply]
      split_ifs with hm
      · rw [hm]
      · exact h m (Ne.symm hm)
    rw [hγ]
    refine ⟨fun v hv m hm => ?_, fun v hv m hm => ?_⟩
    · rw [lm_const, hv m hm, mul_zero]
    · rw [lm_const, hv m hm, mul_zero]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_456658.main := by
  refine ⟨⟨Sol.coc_norm, fun g => ⟨Sol.coc_one_left g, Sol.coc_one_right g⟩, Sol.coc_assoc,
      Sol.coc_nontriv⟩,
    ⟨Sol.act_one, Sol.act_comp, Sol.act_unitary, Sol.act_vac⟩,
    ⟨Sol.comm_pos_neg, Sol.comm_pos_pos, Sol.comm_neg_neg, Sol.comm_J0_shift, Sol.irred⟩,
    Sol.part4, Sol.part5⟩
