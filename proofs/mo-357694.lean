import OMAStatements.S_mo_357694

noncomputable section

namespace Sol

open Polynomial Set Topology OMA.S_mo_357694

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem comp_shift_shift (q : K) (hq : q ≠ 0) (m n : ℤ) (p : K[X]) :
    (p.comp (C (q ^ m) * X)).comp (C (q ^ n) * X) = p.comp (C (q ^ (m + n)) * X) := by
  rw [Polynomial.comp_assoc, mul_comp, C_comp, X_comp, zpow_add₀ hq, C_mul, mul_assoc]

theorem comp_shift_zero (p : K[X]) (q : K) : p.comp (C (q ^ (0 : ℤ)) * X) = p := by
  rw [zpow_zero, C_1, one_mul, comp_X]

def shift (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) : Torus v := by
  refine ⟨fun p => x.val (p.comp (C (q ^ n) * X)), ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact x.2.1 _
  · intro c
    simp only [C_comp]
    exact x.2.2.1 c
  · intro p r
    simp only [mul_comp]
    exact x.2.2.2.1 _ _
  · intro p r
    simp only [add_comp]
    exact x.2.2.2.2.1 _ _
  · simp only [X_comp]
    rw [x.2.2.2.1, x.2.2.1]
    exact mul_pos (v.pos (zpow_ne_zero n hq)) x.2.2.2.2.2

theorem shift_val (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) (p : K[X]) :
    (shift v q hq n x).val p = x.val (p.comp (C (q ^ n) * X)) := rfl

theorem shift_X (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) :
    (shift v q hq n x).val X = v q ^ n * x.val X := by
  rw [shift_val, X_comp, x.2.2.2.1, x.2.2.1, map_zpow₀]

theorem shift_zero (q : K) (hq : q ≠ 0) (x : Torus v) : shift v q hq 0 x = x := by
  apply Subtype.ext
  funext p
  rw [shift_val, comp_shift_zero]

theorem trop_shift (q : K) (hq : q ≠ 0) (hq1 : v q < 1) (n : ℤ) (x : Torus v) :
    trop v q (shift v q hq n x) = trop v q x + n := by
  have hvq : 0 < v q := v.pos hq
  have hl : Real.log (v q) ≠ 0 := (Real.log_neg hvq hq1).ne
  show Real.log ((shift v q hq n x).val X) / Real.log (v q) =
    Real.log (x.val X) / Real.log (v q) + n
  rw [shift_X, Real.log_mul (zpow_pos hvq n).ne' x.2.2.2.2.2.ne', Real.log_zpow, add_div,
    mul_div_assoc, div_self hl, mul_one, add_comm]

def Q (q : K) (hq : q ≠ 0) : Setoid (Torus v) where
  r x y := ∃ n : ℤ, ∀ p, y.val p = x.val (p.comp (C (q ^ n) * X))
  iseqv := by
    refine ⟨fun x => ⟨0, fun p => by rw [comp_shift_zero]⟩, ?_, ?_⟩
    · rintro x y ⟨n, hn⟩
      refine ⟨-n, fun p => ?_⟩
      rw [hn, comp_shift_shift q hq, neg_add_cancel, zpow_zero, C_1, one_mul, comp_X]
    · rintro x y z ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨n + m, fun p => ?_⟩
      rw [hn, hm, comp_shift_shift q hq]

theorem Q_rel_iff (q : K) (hq : q ≠ 0) (x y : Torus v) :
    (Q v q hq).r x y ↔ ∃ n : ℤ, y = shift v q hq n x := by
  show (∃ n : ℤ, ∀ p, y.val p = x.val (p.comp (C (q ^ n) * X))) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext (funext hn)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, fun p => rfl⟩

theorem mk_shift (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) :
    Quotient.mk (Q v q hq) (shift v q hq n x) = Quotient.mk (Q v q hq) x := by
  symm
  apply Quotient.sound
  exact (Q_rel_iff v q hq x (shift v q hq n x)).2 ⟨n, rfl⟩

theorem continuous_shift (q : K) (hq : q ≠ 0) (n : ℤ) : Continuous (shift v q hq n) := by
  apply continuous_induced_rng.2
  exact continuous_pi fun p =>
    (continuous_apply (p.comp (C (q ^ n) * X))).comp continuous_subtype_val

theorem continuous_trop (q : K) : Continuous (trop v q) := by
  have h1 : Continuous fun x : Torus v => x.val X :=
    (continuous_apply X).comp continuous_subtype_val
  have h2 : Continuous fun x : Torus v => Real.log (x.val X) :=
    h1.log fun x => x.2.2.2.2.2.ne'
  exact h2.div_const _

theorem gaussNorm_X_eq (r : ℝ) : (X : K[X]).gaussNorm v r = r := by
  rw [← monomial_one_one_eq_X, Polynomial.gaussNorm_monomial, v.map_one, pow_one, one_mul]

def gaussPt (hv : IsNonarchimedean v) (r : ℝ) (hr : 0 < r) : Torus v :=
  ⟨Polynomial.gaussNorm v r, fun p => p.gaussNorm_nonneg v hr.le,
    fun c => Polynomial.gaussNorm_C v r c, fun p s => Polynomial.gaussNorm_mul hv hr p s,
    Polynomial.isNonarchimedean_gaussNorm v hv hr.le, by
      show 0 < (X : K[X]).gaussNorm v r
      rw [gaussNorm_X_eq]
      exact hr⟩

theorem trop_surj (hv : IsNonarchimedean v) (q : K) (hq : q ≠ 0) (hq1 : v q < 1) :
    Function.Surjective (trop v q) := by
  intro t
  have hvq : 0 < v q := v.pos hq
  have hl : Real.log (v q) ≠ 0 := (Real.log_neg hvq hq1).ne
  refine ⟨gaussPt v hv (Real.exp (t * Real.log (v q))) (Real.exp_pos _), ?_⟩
  show Real.log ((X : K[X]).gaussNorm v (Real.exp (t * Real.log (v q)))) / Real.log (v q) = t
  rw [gaussNorm_X_eq, Real.log_exp, mul_div_assoc, div_self hl, mul_one]

theorem mk_isOpenMap (q : K) (hq : q ≠ 0) : IsOpenMap (Quotient.mk (Q v q hq)) := by
  intro U hU
  have hpre : Quotient.mk (Q v q hq) ⁻¹' (Quotient.mk (Q v q hq) '' U) =
      ⋃ n : ℤ, shift v q hq n ⁻¹' U := by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨n, hn⟩ := (Q_rel_iff v q hq y x).1 (Quotient.exact hxy.symm)
      refine ⟨n, ?_⟩
      rw [← hn]
      exact hx
    · rintro ⟨n, hn⟩
      exact ⟨shift v q hq n y, hn, mk_shift v q hq n y⟩
  have hopen : IsOpen (⋃ n : ℤ, shift v q hq n ⁻¹' U) :=
    isOpen_iUnion fun n => hU.preimage (continuous_shift v q hq n)
  rw [← hpre] at hopen
  exact isOpen_coinduced.2 hopen

theorem continuous_base : Continuous base := QuotientAddGroup.continuous_mk

theorem isOpenMap_base : IsOpenMap base := QuotientAddGroup.isOpenMap_coe

theorem base_eq_iff (s t : ℝ) : base s = base t ↔ ∃ k : ℤ, t = s + k := by
  show (s : Circle) = (t : Circle) ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_one] at hk
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_one]
    linarith

theorem base_add_int (s : ℝ) (n : ℤ) : base (s + n) = base s :=
  ((base_eq_iff s (s + n)).2 ⟨n, rfl⟩).symm

theorem int_eq_zero_of_Ioo {a s t : ℝ} {k : ℤ} (hs : s ∈ Ioo a (a + 1))
    (ht : t ∈ Ioo a (a + 1)) (hk : t = s + k) : k = 0 := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  omega

def rho (q : K) (hq : q ≠ 0) (hq1 : v q < 1) : Quotient (Q v q hq) → Circle :=
  Quotient.lift (fun x => base (trop v q x)) (by
    intro x y h
    obtain ⟨n, rfl⟩ := (Q_rel_iff v q hq x y).1 h
    show base (trop v q x) = base (trop v q (shift v q hq n x))
    rw [trop_shift v q hq hq1, base_add_int])

theorem rho_mk (q : K) (hq : q ≠ 0) (hq1 : v q < 1) (x : Torus v) :
    rho v q hq hq1 (Quotient.mk (Q v q hq) x) = base (trop v q x) := rfl

theorem continuous_rho (q : K) (hq : q ≠ 0) (hq1 : v q < 1) :
    Continuous (rho v q hq hq1) := by
  unfold rho
  exact Continuous.quotient_lift (continuous_base.comp (continuous_trop v q)) _

theorem rho_surj (hv : IsNonarchimedean v) (q : K) (hq : q ≠ 0) (hq1 : v q < 1) :
    Function.Surjective (rho v q hq hq1) := by
  intro t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨x, hx⟩ := trop_surj v hv q hq hq1 s
  refine ⟨Quotient.mk (Q v q hq) x, ?_⟩
  rw [rho_mk, hx]
  rfl

theorem cover (t : Circle) : ∃ a : ℝ, t ∈ base '' Ioo a (a + 1) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨s - 1 / 2, s, mem_Ioo.2 ⟨by linarith, by linarith⟩, rfl⟩

theorem base_openEmb (a : ℝ) : IsOpenEmbedding (fun x : Ioo a (a + 1) => base x.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_base.comp continuous_subtype_val
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ hst
    obtain ⟨k, hk⟩ := (base_eq_iff s t).1 hst
    have hk0 : k = 0 := int_eq_zero_of_Ioo hs ht hk
    apply Subtype.ext
    show s = t
    rw [hk, hk0, Int.cast_zero, add_zero]
  · exact isOpenMap_base.comp isOpen_Ioo.isOpenMap_subtype_val

theorem isOpen_strip (q : K) (a : ℝ) : IsOpen (strip v q a) :=
  isOpen_Ioo.preimage (continuous_trop v q)

theorem strip_openEmb (q : K) (hq : q ≠ 0) (hq1 : v q < 1) (a : ℝ) :
    IsOpenEmbedding (fun x : strip v q a => Quotient.mk (Q v q hq) x.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_quotient_mk'.comp continuous_subtype_val
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨n, rfl⟩ := (Q_rel_iff v q hq x y).1 (Quotient.exact hxy)
    have hx' : trop v q x ∈ Ioo a (a + 1) := hx
    have hy' : trop v q (shift v q hq n x) ∈ Ioo a (a + 1) := hy
    rw [trop_shift v q hq hq1] at hy'
    have hn : n = 0 := int_eq_zero_of_Ioo hx' hy' rfl
    subst hn
    apply Subtype.ext
    exact (shift_zero v q hq x).symm
  · exact (mk_isOpenMap v q hq).comp (isOpen_strip v q a).isOpenMap_subtype_val

theorem image_strip (q : K) (hq : q ≠ 0) (hq1 : v q < 1) (a : ℝ) :
    Quotient.mk (Q v q hq) '' strip v q a = rho v q hq hq1 ⁻¹' (base '' Ioo a (a + 1)) := by
  ext ζ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨trop v q x, hx, rfl⟩
  · intro h
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective ζ
    obtain ⟨s, hs, hbs⟩ := h
    rw [rho_mk] at hbs
    obtain ⟨k, hk⟩ := (base_eq_iff s (trop v q x)).1 hbs
    refine ⟨shift v q hq (-k) x, ?_, mk_shift v q hq (-k) x⟩
    show trop v q (shift v q hq (-k) x) ∈ Ioo a (a + 1)
    have he : trop v q (shift v q hq (-k) x) = s := by
      rw [trop_shift v q hq hq1, hk, Int.cast_neg]
      ring
    rw [he]
    exact hs

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_357694.main := by
  intro K _ v hv q hq hq1
  exact ⟨Sol.continuous_trop v q, Sol.trop_surj v hv q hq hq1, Sol.Q v q hq, fun x y => Iff.rfl,
    Sol.rho v q hq hq1, Sol.continuous_rho v q hq hq1, Sol.rho_surj v hv q hq hq1,
    fun x => rfl, Sol.cover, fun a => ⟨Sol.base_openEmb a, Sol.strip_openEmb v q hq hq1 a,
    Sol.image_strip v q hq hq1 a⟩⟩
