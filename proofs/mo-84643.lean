import OMAStatements.S_mo_84643
import Mathlib

namespace Sol

open OMA.S_mo_84643

noncomputable section

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem re_zero_of {z : ℂ} (h : z = 0) : z.re = 0 := by simp [h]

theorem killing_iff (A : DenselyDefinedOp H) : IsFSKillingGenerator A ↔ IsSymmetricOp A := by
  constructor
  · intro hK u v
    have h1 := hK u v
    have h2 := hK (Complex.I • u) v
    simp only [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, map_neg,
      Complex.conj_I, neg_neg] at h1 h2
    simp [Complex.mul_re, Complex.mul_im] at h1 h2
    apply Complex.ext
    · linarith
    · linarith
  · intro hS u v
    have h := hS u v
    simp only [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg]
    apply re_zero_of
    linear_combination Complex.I * h

theorem variation_zero (A : DenselyDefinedOp H) (hA : IsSymmetricOp A) (ψ u v : A.dom) :
    fsMetricVariation A ψ u v = 0 := by
  have h1 := hA u v
  have h2 := hA u ψ
  have h3 := hA ψ v
  simp only [fsMetricVariation, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
    neg_neg]
  apply re_zero_of
  linear_combination Complex.I * h1 - Complex.I * inner ℂ (ψ : H) (v : H) * h2 -
    Complex.I * inner ℂ (u : H) (ψ : H) * h3

theorem symm_im (A : DenselyDefinedOp H) (hA : IsSymmetricOp A) (x : A.dom) :
    (inner ℂ (A.apply x) (x : H)).im = 0 := by
  have h := hA x x
  rw [← inner_conj_symm (x : H) (A.apply x)] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem self_im (y : H) : (inner ℂ y y).im = 0 := by
  simpa using inner_self_im (𝕜 := ℂ) y

theorem eig_zero (A : DenselyDefinedOp H) (hA : IsSymmetricOp A) (y : A.dom) (μ : ℂ)
    (hμ : μ.im ≠ 0) (h : A.apply y = μ • (y : H)) : (y : H) = 0 := by
  have h1 := symm_im A hA y
  rw [h, inner_smul_left, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    self_im (y : H)] at h1
  have h2 : μ.im * (inner ℂ (y : H) (y : H)).re = 0 := by linear_combination -h1
  have h3 : (inner ℂ (y : H) (y : H)).re = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 hμ
    · exact h4
  exact inner_self_eq_zero.mp (Complex.ext h3 (self_im (y : H)))

theorem sa_eig_free (A : DenselyDefinedOp H) (hA : IsSelfAdjointOp A) (μ : ℂ) (hμ : μ.im ≠ 0)
    (y : H) (h : IsAdjointPair A y (μ • y)) : y = 0 := by
  obtain ⟨hy, hAy⟩ := hA.2 y (μ • y) h
  exact eig_zero A hA.1 ⟨y, hy⟩ μ hμ hAy

theorem sa_def_minus (A : DenselyDefinedOp H) (hA : IsSelfAdjointOp A) (y : H)
    (h : ∀ x : A.dom, inner ℂ (A.apply x - Complex.I • (x : H)) y = 0) : y = 0 := by
  apply sa_eig_free A hA (-Complex.I) (by simp) y
  intro x
  have hx := h x
  rw [inner_sub_left, sub_eq_zero, inner_smul_left, Complex.conj_I] at hx
  rw [hx, inner_smul_right]

theorem sa_def_plus (A : DenselyDefinedOp H) (hA : IsSelfAdjointOp A) (y : H)
    (h : ∀ x : A.dom, inner ℂ (A.apply x + Complex.I • (x : H)) y = 0) : y = 0 := by
  apply sa_eig_free A hA Complex.I (by simp) y
  intro x
  have hx := h x
  rw [inner_add_left, inner_smul_left, Complex.conj_I, add_eq_zero_iff_eq_neg] at hx
  rw [hx, inner_smul_right]
  ring

theorem pyth (A : DenselyDefinedOp H) (hA : IsSymmetricOp A) (x : A.dom) :
    ‖A.apply x + Complex.I • (x : H)‖ ^ 2 = ‖A.apply x‖ ^ 2 + ‖(x : H)‖ ^ 2 ∧
    ‖A.apply x - Complex.I • (x : H)‖ ^ 2 = ‖A.apply x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  have him := symm_im A hA x
  have hre : RCLike.re (inner ℂ (A.apply x) (Complex.I • (x : H))) = 0 := by
    rw [inner_smul_right]
    simp [Complex.mul_re, him]
  have hn : ‖Complex.I • (x : H)‖ = ‖(x : H)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  constructor
  · rw [norm_add_sq (𝕜 := ℂ), hre, hn]
    ring
  · rw [norm_sub_sq (𝕜 := ℂ), hre, hn]
    ring

theorem top_sa (A : DenselyDefinedOp H) (htop : A.dom = ⊤) (hK : IsFSKillingGenerator A) :
    IsSelfAdjointOp A := by
  have hS := (killing_iff A).mp hK
  refine ⟨hS, fun y z hyz => ?_⟩
  have hall : ∀ w : H, w ∈ A.dom := Submodule.eq_top_iff'.mp htop
  have hy : y ∈ A.dom := hall y
  refine ⟨hy, ?_⟩
  have key : ∀ x : A.dom, inner ℂ (x : H) (A.apply ⟨y, hy⟩ - z) = 0 := by
    intro x
    have e1 : inner ℂ (A.apply x) y = inner ℂ (x : H) (A.apply ⟨y, hy⟩) := hS x ⟨y, hy⟩
    rw [inner_sub_right, ← e1, hyz x, sub_self]
  have hmem : A.apply ⟨y, hy⟩ - z ∈ A.dom := hall _
  have h' : inner ℂ (A.apply ⟨y, hy⟩ - z) (A.apply ⟨y, hy⟩ - z) = 0 := key ⟨_, hmem⟩
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h')

theorem dom_le (A T : DenselyDefinedOp H) (hT : IsSymmetricOp T)
    (hsurj : ∀ w : H, ∃ x : A.dom, A.apply x + Complex.I • (x : H) = w)
    (h : A.dom ≤ T.dom) (c : ℂ) (hc : c.im = 0)
    (hx : ∀ x : A.dom, T.apply ⟨x.1, h x.2⟩ = A.apply x + c • (x : H)) : T.dom ≤ A.dom := by
  intro v hv
  obtain ⟨x, hxv⟩ := hsurj (T.apply ⟨v, hv⟩ - c • v + Complex.I • v)
  have hAx : A.apply x = T.apply ⟨v, hv⟩ - c • v + Complex.I • v - Complex.I • (x : H) :=
    eq_sub_of_add_eq hxv
  have hTw : T.apply (⟨v, hv⟩ - ⟨x.1, h x.2⟩) =
      (c - Complex.I) • ((⟨v, hv⟩ - ⟨x.1, h x.2⟩ : T.dom) : H) := by
    rw [map_sub, hx x, hAx]
    show _ = (c - Complex.I) • (v - (x : H))
    rw [sub_smul, smul_sub, smul_sub]
    abel
  have hμ : (c - Complex.I).im ≠ 0 := by simp [hc]
  have h0 := eig_zero T hT (⟨v, hv⟩ - ⟨x.1, h x.2⟩) (c - Complex.I) hμ hTw
  have h0' : v - (x : H) = 0 := h0
  rw [sub_eq_zero.mp h0']
  exact x.2

theorem const_scalar {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f g : V →ₗ[ℂ] W) (hg : Function.Injective g) (h : ∀ x, ∃ c : ℂ, f x = c • g x) :
    ∃ c : ℂ, ∀ x, f x = c • g x := by
  by_cases hV : ∀ x : V, x = 0
  · refine ⟨0, fun x => ?_⟩
    simp [hV x]
  · push_neg at hV
    obtain ⟨x0, hx0⟩ := hV
    have hgx0 : g x0 ≠ 0 := by
      intro hc
      apply hx0
      apply hg
      rw [hc, map_zero]
    obtain ⟨c, hc⟩ := h x0
    refine ⟨c, fun x => ?_⟩
    obtain ⟨cx, hcx⟩ := h x
    obtain ⟨c', hc'⟩ := h (x + x0)
    have e : c' • (g x + g x0) = cx • g x + c • g x0 := by
      rw [← map_add, ← hc', map_add, hcx, hc]
    have key : (c' - cx) • g x + (c' - c) • g x0 = 0 := by
      calc (c' - cx) • g x + (c' - c) • g x0
          = c' • (g x + g x0) - (cx • g x + c • g x0) := by
            rw [sub_smul, sub_smul, smul_add]
            abel
        _ = 0 := by rw [e, sub_self]
    by_cases hd : c' - cx = 0
    · rw [hd, zero_smul, zero_add, smul_eq_zero] at key
      rcases key with h1 | h1
      · have hcxc : cx = c := (sub_eq_zero.mp hd).symm.trans (sub_eq_zero.mp h1)
        rw [hcx, hcxc]
      · exact absurd h1 hgx0
    · obtain ⟨t, ht⟩ : ∃ t : ℂ, g x = t • g x0 := by
        refine ⟨-((c' - cx)⁻¹ * (c' - c)), ?_⟩
        have e3 : (c' - cx) • g x = -((c' - c) • g x0) := eq_neg_of_add_eq_zero_left key
        calc g x = (c' - cx)⁻¹ • ((c' - cx) • g x) := (inv_smul_smul₀ hd _).symm
          _ = -((c' - cx)⁻¹ * (c' - c)) • g x0 := by
            rw [e3, smul_neg, smul_smul, neg_smul]
      have hxt : x = t • x0 := by
        apply hg
        rw [map_smul]
        exact ht
      rw [hxt, map_smul, map_smul, hc, smul_comm]

theorem im_zero_of (A T : DenselyDefinedOp H) (hA : IsSymmetricOp A) (hT : IsSymmetricOp T)
    (h : A.dom ≤ T.dom) (c : ℂ)
    (hx : ∀ x : A.dom, T.apply ⟨x.1, h x.2⟩ = A.apply x + c • (x : H))
    (x0 : A.dom) (hx0 : (x0 : H) ≠ 0) : c.im = 0 := by
  have h1 := symm_im T hT ⟨x0.1, h x0.2⟩
  have h1' : (inner ℂ (A.apply x0 + c • (x0 : H)) (x0 : H)).im = 0 := by
    rw [← hx x0]
    exact h1
  have h2 := symm_im A hA x0
  rw [inner_add_left, inner_smul_left, Complex.add_im, h2, zero_add, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, self_im (x0 : H), mul_zero, zero_add] at h1'
  have h4 : (inner ℂ (x0 : H) (x0 : H)).re ≠ 0 := by
    intro h5
    apply hx0
    exact inner_self_eq_zero.mp (Complex.ext h5 (self_im (x0 : H)))
  rcases mul_eq_zero.mp h1' with h6 | h6
  · exact neg_eq_zero.mp h6
  · exact absurd h6 h4

theorem no_sa_twisted (A T : DenselyDefinedOp H) (hA : IsSymmetricOp A) (e0 : H) (he0 : e0 ≠ 0)
    (horth : ∀ x : A.dom, inner ℂ (A.apply x - Complex.I • (x : H)) e0 = 0)
    (hsurj : ∀ w : H, ∃ x : A.dom, A.apply x + Complex.I • (x : H) = w)
    (hT : IsSelfAdjointOp T) (h : A.dom ≤ T.dom)
    (hc : ∀ x : A.dom, ∃ c : ℂ, T.apply ⟨x.1, h x.2⟩ = A.apply x + c • (x : H)) : False := by
  let f : A.dom →ₗ[ℂ] H := T.apply ∘ₗ Submodule.inclusion h - A.apply
  have hf : ∀ x : A.dom, f x = T.apply ⟨x.1, h x.2⟩ - A.apply x := fun x => rfl
  obtain ⟨c, hc'⟩ := const_scalar f A.dom.subtype (Submodule.injective_subtype _) (fun x => by
    obtain ⟨c, hcx⟩ := hc x
    exact ⟨c, by rw [hf, hcx, Submodule.subtype_apply, add_sub_cancel_left]⟩)
  have hc2 : ∀ x : A.dom, T.apply ⟨x.1, h x.2⟩ = A.apply x + c • (x : H) := by
    intro x
    have := hc' x
    rw [hf, Submodule.subtype_apply, sub_eq_iff_eq_add'] at this
    exact this
  obtain ⟨x0, hx0⟩ := hsurj e0
  have hx0ne : (x0 : H) ≠ 0 := by
    intro hz
    have hz0 : x0 = 0 := Submodule.coe_eq_zero.mp hz
    apply he0
    rw [← hx0, hz0]
    simp
  have hcim : c.im = 0 := im_zero_of A T hA hT.1 h c hc2 x0 hx0ne
  have hle : T.dom ≤ A.dom := dom_le A T hT.1 hsurj h c hcim hc2
  have hpair : IsAdjointPair T e0 (((starRingEnd ℂ) c - Complex.I) • e0) := by
    intro y
    have hyA : (y : H) ∈ A.dom := hle y.2
    have hy : T.apply y = A.apply ⟨y, hyA⟩ + c • (y : H) := hc2 ⟨y, hyA⟩
    have ho : inner ℂ (A.apply ⟨y, hyA⟩) e0 = -Complex.I * inner ℂ (y : H) e0 := by
      have := horth ⟨y, hyA⟩
      rw [inner_sub_left, sub_eq_zero, inner_smul_left, Complex.conj_I] at this
      exact this
    rw [hy, inner_add_left, ho, inner_smul_left, inner_smul_right]
    ring
  obtain ⟨he0T, hTe0⟩ := hT.2 e0 _ hpair
  have hμ : ((starRingEnd ℂ) c - Complex.I).im ≠ 0 := by simp [hcim]
  exact he0 (eig_zero T hT.1 ⟨e0, he0T⟩ _ hμ hTe0)

end General

section Shift

/-- The right shift of a sequence. -/
def sh (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f n

theorem sh_mem (x : Ell2) : Memℓp (sh x) 2 := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (p := 2) (by norm_num)] at hx ⊢
  refine (summable_nat_add_iff 1).mp ?_
  exact hx

/-- The unilateral shift on `Ell2`. -/
def S : Ell2 →ₗ[ℂ] Ell2 where
  toFun x := ⟨sh x, sh_mem x⟩
  map_add' x y := by
    ext n
    cases n with
    | zero =>
      show (0 : ℂ) = 0 + 0
      simp
    | succ n => rfl
  map_smul' c x := by
    ext n
    cases n with
    | zero =>
      show (0 : ℂ) = c • 0
      simp
    | succ n => rfl

theorem S_zero (x : Ell2) : (S x) 0 = 0 := rfl

theorem S_succ (x : Ell2) (n : ℕ) : (S x) (n + 1) = x n := rfl

theorem S_inner (x y : Ell2) : inner ℂ (S x) (S y) = inner ℂ x y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    (lp.summable_inner (𝕜 := ℂ) (S x) (S y)).tsum_eq_zero_add]
  simp only [S_zero, S_succ, inner_zero_left, zero_add]

/-- The first standard basis vector. -/
def e0 : Ell2 := lp.single 2 0 (1 : ℂ)

theorem S_orth (z : Ell2) : inner ℂ (S z) e0 = 0 := by
  show inner ℂ (S z) (lp.single 2 0 (1 : ℂ)) = 0
  rw [lp.inner_single_right]
  show inner ℂ (0 : ℂ) 1 = 0
  rw [inner_zero_left]

theorem e0_ne : e0 ≠ 0 := by
  intro h
  have h1 : (e0 : ℕ → ℂ) 0 = (0 : Ell2) 0 := by rw [h]
  have h2 : (e0 : ℕ → ℂ) 0 = 1 := lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)
  rw [h2] at h1
  exact one_ne_zero h1

theorem one_sub_S_inj : Function.Injective (LinearMap.id - S : Ell2 →ₗ[ℂ] Ell2) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h1 : x = S x := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    exact hx
  have h2 : ∀ n, x n = 0 := by
    intro n
    induction n with
    | zero =>
      rw [h1]
      rfl
    | succ n ih =>
      rw [h1]
      exact ih
  ext n
  exact h2 n

theorem S_single (n : ℕ) : S (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + 1) (1 : ℂ) := by
  ext m
  cases m with
  | zero =>
    show (0 : ℂ) = (lp.single 2 (n + 1) (1 : ℂ) : Ell2) 0
    rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (n + 1) (1 : ℂ) (by omega)]
  | succ m =>
    show (lp.single 2 n (1 : ℂ) : Ell2) m = (lp.single 2 (n + 1) (1 : ℂ) : Ell2) (m + 1)
    simp [Pi.single_apply]

theorem inner_one_left' (a : ℂ) : inner ℂ (1 : ℂ) a = a := by
  simp [RCLike.inner_apply]

theorem range_dense :
    Dense ((LinearMap.range (LinearMap.id - S : Ell2 →ₗ[ℂ] Ell2) : Submodule ℂ Ell2) :
      Set Ell2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  have hstep : ∀ n, y (n + 1) = y n := by
    intro n
    have h := hy ((LinearMap.id - S : Ell2 →ₗ[ℂ] Ell2) (lp.single 2 n (1 : ℂ)))
      (LinearMap.mem_range_self _ _)
    rw [LinearMap.sub_apply, LinearMap.id_apply, S_single, inner_sub_left,
      lp.inner_single_left, lp.inner_single_left, inner_one_left', inner_one_left',
      sub_eq_zero] at h
    exact h.symm
  have hconst : ∀ n, y n = y 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  have hsum : Summable (fun _ : ℕ => inner ℂ (y 0) (y 0)) := by
    refine (lp.summable_inner (𝕜 := ℂ) y y).congr ?_
    intro i
    rw [hconst i]
  rw [summable_const_iff] at hsum
  have hy0 : y 0 = 0 := inner_self_eq_zero.mp hsum
  ext n
  exact (hconst n).trans hy0

/-- The linear equivalence `Ell2 ≃ ran(1 - S)`. -/
def cE : Ell2 ≃ₗ[ℂ] LinearMap.range (LinearMap.id - S : Ell2 →ₗ[ℂ] Ell2) :=
  LinearEquiv.ofInjective _ one_sub_S_inj

/-- The Cayley transform of the shift: `A((1 - S) z) = i (1 + S) z`. -/
def cayley : DenselyDefinedOp Ell2 where
  dom := LinearMap.range (LinearMap.id - S : Ell2 →ₗ[ℂ] Ell2)
  dense := range_dense
  apply := (Complex.I • (LinearMap.id + S)) ∘ₗ cE.symm.toLinearMap

theorem cayley_spec (x : cayley.dom) :
    ∃ z : Ell2, (x : Ell2) = z - S z ∧ cayley.apply x = Complex.I • (z + S z) := by
  refine ⟨cE.symm x, ?_, rfl⟩
  have e : cE (cE.symm x) = x := LinearEquiv.apply_symm_apply _ _
  have e2 : ((cE (cE.symm x) : LinearMap.range (LinearMap.id - S : Ell2 →ₗ[ℂ] Ell2)) : Ell2) =
      cE.symm x - S (cE.symm x) := rfl
  rw [e] at e2
  exact e2

theorem cayley_mk (z : Ell2) :
    ∃ x : cayley.dom, (x : Ell2) = z - S z ∧ cayley.apply x = Complex.I • (z + S z) := by
  refine ⟨cE z, rfl, ?_⟩
  have e : cE.symm (cE z) = z := LinearEquiv.symm_apply_apply _ _
  calc cayley.apply (cE z)
        = Complex.I • ((LinearMap.id + S : Ell2 →ₗ[ℂ] Ell2) (cE.symm (cE z))) := rfl
    _ = Complex.I • ((LinearMap.id + S : Ell2 →ₗ[ℂ] Ell2) z) := by rw [e]
    _ = Complex.I • (z + S z) := rfl

theorem cayley_symm : IsSymmetricOp cayley := by
  intro x y
  obtain ⟨z, hx, hAx⟩ := cayley_spec x
  obtain ⟨w, hy, hAy⟩ := cayley_spec y
  rw [hAx, hAy, hx, hy]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.conj_I]
  linear_combination (2 * Complex.I) * S_inner z w

theorem cayley_orth (x : cayley.dom) :
    inner ℂ (cayley.apply x - Complex.I • (x : Ell2)) e0 = 0 := by
  obtain ⟨z, hx, hAx⟩ := cayley_spec x
  rw [hAx, hx]
  simp only [inner_sub_left, inner_smul_left, inner_add_left, Complex.conj_I]
  linear_combination (-2 * Complex.I) * S_orth z

theorem cayley_surj (w : Ell2) :
    ∃ x : cayley.dom, cayley.apply x + Complex.I • (x : Ell2) = w := by
  obtain ⟨x, hx, hAx⟩ := cayley_mk ((2 * Complex.I)⁻¹ • w)
  refine ⟨x, ?_⟩
  rw [hAx, hx]
  have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have key : ∀ z : Ell2, Complex.I • (z + S z) + Complex.I • (z - S z) =
      (2 * Complex.I) • z := by
    intro z
    rw [smul_add, smul_sub, two_mul, add_smul]
    abel
  rw [key, smul_inv_smul₀ h2]

end Shift

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_84643.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ A
    exact ⟨Sol.killing_iff A, fun hS ψ u v => Sol.variation_zero A hS ψ u v⟩
  · intro H _ _ A hA
    exact ⟨(Sol.killing_iff A).mpr hA.1, fun x => Sol.pyth A hA.1 x, Sol.sa_def_minus A hA,
      Sol.sa_def_plus A hA⟩
  · refine ⟨Sol.cayley, (Sol.killing_iff _).mpr Sol.cayley_symm,
      fun ψ u v => Sol.variation_zero _ Sol.cayley_symm ψ u v, ?_,
      ⟨Sol.e0, Sol.e0_ne, Sol.cayley_orth⟩, Sol.cayley_surj, ?_, ?_, ?_⟩
    · intro hsa
      exact Sol.e0_ne (Sol.sa_def_minus _ hsa _ Sol.cayley_orth)
    · rintro T hT ⟨h, hx⟩
      refine le_antisymm (Sol.dom_le _ T hT Sol.cayley_surj h 0 (by simp) ?_) h
      intro x
      rw [hx x, zero_smul, add_zero]
    · rintro T hT ⟨h, hc⟩
      exact Sol.no_sa_twisted _ T Sol.cayley_symm Sol.e0 Sol.e0_ne Sol.cayley_orth
        Sol.cayley_surj hT h hc
    · rintro T hT ⟨h, hx⟩
      refine Sol.no_sa_twisted _ T Sol.cayley_symm Sol.e0 Sol.e0_ne Sol.cayley_orth
        Sol.cayley_surj hT h (fun x => ⟨0, ?_⟩)
      rw [hx x, zero_smul, add_zero]
  · intro H _ _ A htop hK
    exact Sol.top_sa A htop hK
