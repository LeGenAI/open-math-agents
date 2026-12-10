import OMAStatements.S_mo_374075

namespace UHFProjections

open OMA.S_mo_374075

/-! ### Murray–von Neumann equivalence -/

section Equivalence

variable {A : Type*} [CStarAlgebra A]

/-- Murray–von Neumann equivalence. -/
def Equ (p q : A) : Prop := ∃ v : A, v * star v = p ∧ star v * v = q

theorem Equ.symm {p q : A} (h : Equ p q) : Equ q p := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨star v, by rw [star_star]; exact h2, by rw [star_star]; exact h1⟩

theorem Equ.trans {p q r : A} (hp : p * p = p) (hr : r * r = r) (h : Equ p q) (h' : Equ q r) :
    Equ p r := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨w, h3, h4⟩ := h'
  refine ⟨v * w, ?_, ?_⟩
  · calc v * w * star (v * w) = v * (w * star w) * star v := by rw [star_mul]; noncomm_ring
      _ = v * star v * (v * star v) := by rw [h3, ← h2]; noncomm_ring
      _ = p := by rw [h1, hp]
  · calc star (v * w) * (v * w) = star w * (star v * v) * w := by rw [star_mul]; noncomm_ring
      _ = star w * w * (star w * w) := by rw [h2, ← h3]; noncomm_ring
      _ = r := by rw [h4, hr]

theorem partial_isometry {p v : A} (hp : p * p = p) (h : v * star v = p) :
    v * star v * v = v := by
  have hs : star p = p := by rw [← h, star_mul, star_star]
  have h1 : (p * v - v) * star (p * v - v) = 0 := by
    calc (p * v - v) * star (p * v - v)
        = p * (v * star v) * star p - p * (v * star v) - (v * star v) * star p + v * star v := by
          rw [star_sub, star_mul]; noncomm_ring
      _ = 0 := by rw [h, hs, hp, hp]; noncomm_ring
  rw [h]
  exact sub_eq_zero.1 ((CStarRing.mul_star_self_eq_zero_iff _).1 h1)

/-- Projections at small distance are equivalent. -/
theorem equ_of_close {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hd : 3 * ‖q - p‖ < 1) : Equ p q := by
  have hpp : p * p = p := hp.isIdempotentElem
  have hqq : q * q = q := hq.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  have hqs : star q = q := hq.isSelfAdjoint
  set w : A := p * q + (1 - p) * (1 - q) with hw
  have hpw : p * w = p * q := by
    calc p * w = p * p * q + (p - p * p) * (1 - q) := by rw [hw]; noncomm_ring
      _ = p * q := by rw [hpp]; noncomm_ring
  have hwq : w * q = p * q := by
    calc w * q = p * (q * q) + (1 - p) * (q - q * q) := by rw [hw]; noncomm_ring
      _ = p * q := by rw [hqq]; noncomm_ring
  have hnp : ‖2 • p - 1‖ ≤ 3 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim (2 • p - 1) (0 : A), norm_zero]; norm_num
    · refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(2 : ℕ) • p‖ ≤ 2 * ‖p‖ := by
        rw [two_nsmul, two_mul]
        exact norm_add_le _ _
      have h2 := hp.norm_le
      rw [CStarRing.norm_one]
      linarith
  have hunit : IsUnit w := by
    have h1 : w = 1 - (-((2 • p - 1) * (q - p))) := by
      have h2 : (2 • p - 1) * (q - p) = 2 • (p * q) - 2 • (p * p) - q + p := by noncomm_ring
      rw [h2, hpp, hw]
      noncomm_ring
    rw [h1]
    refine isUnit_one_sub_of_norm_lt_one ?_
    rw [norm_neg]
    refine (norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hd)
    exact mul_le_mul_of_nonneg_right hnp (norm_nonneg _)
  set h := star w * w with hh
  have hhs : IsSelfAdjoint h := IsSelfAdjoint.star_mul_self w
  have hhu : IsUnit h := hunit.star.mul hunit
  have hpos : ∀ x ∈ spectrum ℝ h, 0 < x := fun x hx => by
    refine lt_of_le_of_ne (spectrum_star_mul_self_nonneg x hx) fun h0 => ?_
    rw [← h0] at hx
    exact spectrum.zero_notMem ℝ hhu hx
  have hcomm : Commute h q := by
    have h1 : star w * p = q * star w := by
      have := congrArg star (hpw.trans hwq.symm)
      rwa [star_mul, star_mul, hps, hqs] at this
    change star w * w * q = q * (star w * w)
    rw [mul_assoc, hwq, ← hpw, ← mul_assoc, h1, mul_assoc]
  set r := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) h with hr
  have hcont : ContinuousOn (fun x : ℝ => (Real.sqrt x)⁻¹) (spectrum ℝ h) :=
    ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun x hx =>
      (Real.sqrt_pos.2 (hpos x hx)).ne'
  have hrs : star r = r := (cfc_predicate (fun x : ℝ => (Real.sqrt x)⁻¹) h : IsSelfAdjoint r)
  have hrhr : r * h * r = 1 := by
    have h1 : r * h * r = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) h := by
      rw [cfc_mul (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (fun x : ℝ => (Real.sqrt x)⁻¹) h
        (hcont.mul continuousOn_id) hcont, cfc_mul (fun x : ℝ => (Real.sqrt x)⁻¹) (fun x : ℝ => x) h
        hcont continuousOn_id, cfc_id' ℝ h]
    rw [h1, cfc_congr (g := fun _ => (1 : ℝ)) fun x hx => ?_, cfc_const_one ℝ h]
    have h2 := Real.sqrt_pos.2 (hpos x hx)
    have h3 := Real.mul_self_sqrt (hpos x hx).le
    change (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = 1
    field_simp
    rw [sq, h3]
  have hrq : Commute r q := hcomm.cfc_real _
  have hrh : Commute r h := ((Commute.refl h).cfc_real _)
  have hru : IsUnit r := by
    refine ⟨⟨r, h * r, by rw [← mul_assoc]; exact hrhr, ?_⟩, rfl⟩
    rw [← hrh.eq]
    exact hrhr
  set u := w * r with hu
  have huu : star u * u = 1 := by
    calc star u * u = r * (star w * w) * r := by rw [hu, star_mul, hrs]; noncomm_ring
      _ = 1 := hrhr
  have huu' : u * star u = 1 := by
    obtain ⟨U, hU⟩ : IsUnit u := hunit.mul hru
    have h1 : star u = (↑U⁻¹ : A) := by
      rw [← hU] at huu ⊢
      exact Units.eq_inv_of_mul_eq_one_right huu
    rw [h1, ← hU]
    exact U.mul_inv
  have hpu : p * u = u * q := by
    rw [hu, ← mul_assoc, hpw, ← hwq, mul_assoc, mul_assoc, hrq.eq]
  refine ⟨u * q, ?_, ?_⟩
  · calc u * q * star (u * q) = u * (q * q) * star u := by rw [star_mul, hqs]; noncomm_ring
      _ = p * (u * star u) := by rw [hqq, ← hpu, mul_assoc]
      _ = p := by rw [huu', mul_one]
  · calc star (u * q) * (u * q) = q * (star u * u) * q := by rw [star_mul, hqs]; noncomm_ring
      _ = q := by rw [huu, mul_one, hqq]

/-- A projection near a closed star subalgebra is near a projection of the subalgebra. -/
theorem exists_projection {p b : A} (hp : IsStarProjection p) (B : StarSubalgebra ℂ A)
    (hB : IsClosed (B : Set A)) (hb : b ∈ B) (hd : ‖p - b‖ < 1 / 32) :
    ∃ q ∈ B, IsStarProjection q ∧ 3 * ‖q - p‖ < 1 := by
  have hpp : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  set a : A := (1 / 2 : ℂ) • (b + star b) with ha
  have haB : a ∈ B := B.smul_mem (add_mem hb (star_mem hb)) _
  have has : IsSelfAdjoint a := by
    change star a = a
    rw [ha, star_smul, star_add, star_star, add_comm (star b)]
    congr 1
    simp
  have hda : ‖a - p‖ < 1 / 32 := by
    have h1 : a - p = (1 / 2 : ℂ) • ((b - p) + star (b - p)) := by
      rw [ha, star_sub, hps]
      module
    rw [h1, norm_smul]
    have h2 : ‖b - p + star (b - p)‖ ≤ 2 * ‖p - b‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_star, norm_sub_rev b p, two_mul]
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h3]
    linarith
  have hp1 := hp.norm_le
  have hη : ‖a * a - a‖ ≤ 1 / 8 := by
    have h1 : a * a - a = (a - p) * (a - p) + p * (a - p) + (a - p) * p - (a - p) := by
      have : a * a - a = (a - p) * (a - p) + p * (a - p) + (a - p) * p - (a - p) + (p * p - p) := by
        noncomm_ring
      rw [this, hpp, sub_self, add_zero]
    have h0 := norm_nonneg (a - p)
    have h2 : ‖(a - p) * (a - p)‖ ≤ ‖a - p‖ := by
      refine (norm_mul_le _ _).trans ?_
      nlinarith
    have h3 : ‖p * (a - p)‖ ≤ ‖a - p‖ := by
      refine (norm_mul_le _ _).trans ?_
      nlinarith [norm_nonneg p]
    have h4 : ‖(a - p) * p‖ ≤ ‖a - p‖ := by
      refine (norm_mul_le _ _).trans ?_
      nlinarith [norm_nonneg p]
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h5 := (norm_add_le ((a - p) * (a - p) + p * (a - p)) ((a - p) * p))
    have h6 := norm_add_le ((a - p) * (a - p)) (p * (a - p))
    linarith
  have hspec : ∀ x ∈ spectrum ℝ a, |x * x - x| ≤ 1 / 8 := fun x hx => by
    have h1 : cfc (fun x : ℝ => x * x - x) a = a * a - a := by
      rw [cfc_sub (fun x : ℝ => x * x) (fun x : ℝ => x) a, cfc_mul (fun x : ℝ => x) (fun x => x) a,
        cfc_id' ℝ a]
    have h2 := norm_apply_le_norm_cfc (fun x : ℝ => x * x - x) a hx
    rw [h1] at h2
    exact h2.trans hη
  have hhalf : ∀ x ∈ spectrum ℝ a, x ≠ 1 / 2 := fun x hx h => by
    have := hspec x hx
    rw [h] at this
    norm_num [abs_le] at this
  let f : ℝ → ℝ := fun x => if 1 / 2 < x then 1 else 0
  have hf : ContinuousOn f (spectrum ℝ a) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne (hhalf x hx) with h | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with y hy
      exact (if_neg (not_lt.2 hy.le)).symm
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact (if_pos hy).symm
  have hff : ∀ x, f x * f x = f x := fun x => by
    by_cases h : 1 / 2 < x
    · have h1 : f x = 1 := if_pos h
      rw [h1, one_mul]
    · have h1 : f x = 0 := if_neg h
      rw [h1, zero_mul]
  have hq1 : cfc f a * cfc f a = cfc f a := by
    rw [← cfc_mul f f a hf hf]
    exact cfc_congr fun x _ => hff x
  have hq2 : ‖cfc f a - a‖ ≤ 1 / 4 := by
    have h1 : cfc f a - a = cfc (fun x => f x - x) a := by
      rw [cfc_sub f (fun x : ℝ => x) a hf, cfc_id' ℝ a]
    rw [h1]
    refine norm_cfc_le (by norm_num) fun x hx => ?_
    have h2 := abs_le.1 (hspec x hx)
    rw [Real.norm_eq_abs, abs_le]
    by_cases hx2 : 1 / 2 < x
    · have : f x = 1 := if_pos hx2
      rw [this]
      constructor <;> nlinarith
    · have h3 : x < 1 / 2 := lt_of_le_of_ne (not_lt.1 hx2) (hhalf x hx)
      have : f x = 0 := if_neg hx2
      rw [this]
      constructor <;> nlinarith
  refine ⟨cfc f a, ?_, ⟨hq1, cfc_predicate f a⟩, ?_⟩
  · have : IsClosed (B : Set A) := hB
    exact cfc_mem (𝕜' := ℂ) f haB
  · have h1 : ‖cfc f a - p‖ ≤ ‖cfc f a - a‖ + ‖a - p‖ := by
      have := norm_add_le (cfc f a - a) (a - p)
      rwa [sub_add_sub_cancel] at this
    linarith

end Equivalence

/-! ### Matrices -/

section Matrices

open Matrix

theorem antitone_eq {m : ℕ} {f g : Fin m → ℝ} (hf : Antitone f) (hg : Antitone g)
    (f01 : ∀ i, f i = 0 ∨ f i = 1) (g01 : ∀ i, g i = 0 ∨ g i = 1) (h : ∑ i, f i = ∑ i, g i) :
    f = g := by
  have key : ∀ {f g : Fin m → ℝ}, Antitone f → Antitone g → (∀ i, f i = 0 ∨ f i = 1) →
      (∀ i, g i = 0 ∨ g i = 1) → ∑ i, f i = ∑ i, g i → ∀ i, f i = 1 → g i = 1 := by
    intro f g hf hg f01 g01 h i hi
    rcases g01 i with h0 | h1
    · exfalso
      have hlt : ∑ j, g j < ∑ j, f j := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by rw [hi, h0]; norm_num⟩
        rcases le_total i j with hij | hij
        · have h2 := hg hij
          rw [h0] at h2
          rcases f01 j with h3 | h3 <;> rw [h3] <;> linarith
        · have h2 := hf hij
          rw [hi] at h2
          rcases g01 j with h3 | h3 <;> rw [h3] <;> linarith
      linarith
    · exact h1
  funext i
  rcases f01 i with h0 | h1
  · rcases g01 i with h2 | h2
    · rw [h0, h2]
    · have := key hg hf g01 f01 h.symm i h2
      rw [this, h2]
  · rw [h1, key hf hg f01 g01 h i h1]

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diagonal_form {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    P = (hP.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hP.eigenvalues i : ℝ) : ℂ)) *
      star (hP.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hP.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

theorem eigenvalues_01 {P : Matrix n n ℂ} (hP : P.IsHermitian) (h : P * P = P) (i : n) :
    hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  have h1 := hP.conjStarAlgAut_star_eigenvectorUnitary
  have h2 := (map_mul (Unitary.conjStarAlgAut ℂ _ (star hP.eigenvectorUnitary)) P P).symm.trans
    ((congrArg _ h).trans h1)
  rw [h1, diagonal_mul_diagonal] at h2
  have h3 := congrFun (diagonal_injective h2) i
  have h4 : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
    have h5 : ((hP.eigenvalues i : ℝ) : ℂ) * (hP.eigenvalues i : ℝ) = (hP.eigenvalues i : ℝ) := h3
    exact_mod_cast h5
  have h5 : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (by linarith)

theorem matrix_equ {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (ht : P.trace = Q.trace) :
    ∃ V : Matrix n n ℂ, V * star V = P ∧ star V * V = Q := by
  have hsum : ∑ i, hP.eigenvalues i = ∑ i, hQ.eigenvalues i := by
    rw [hP.trace_eq_sum_eigenvalues, hQ.trace_eq_sum_eigenvalues] at ht
    exact_mod_cast ht
  set e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) : Fin (Fintype.card n) ≃ n)
    with he
  have hP0 : ∀ i, hP.eigenvalues₀ i = hP.eigenvalues (e i) := fun i => by
    unfold Matrix.IsHermitian.eigenvalues
    rw [← he, Equiv.symm_apply_apply]
  have hQ0 : ∀ i, hQ.eigenvalues₀ i = hQ.eigenvalues (e i) := fun i => by
    unfold Matrix.IsHermitian.eigenvalues
    rw [← he, Equiv.symm_apply_apply]
  have h0 : hP.eigenvalues₀ = hQ.eigenvalues₀ := by
    refine antitone_eq hP.eigenvalues₀_antitone hQ.eigenvalues₀_antitone
      (fun i => by rw [hP0]; exact eigenvalues_01 hP hPP _)
      (fun i => by rw [hQ0]; exact eigenvalues_01 hQ hQQ _) ?_
    simp_rw [hP0, hQ0]
    rw [e.sum_comp hP.eigenvalues, e.sum_comp hQ.eigenvalues, hsum]
  have hev : hP.eigenvalues = hQ.eigenvalues := by
    funext i
    have := congrFun h0 (e.symm i)
    rwa [hP0, hQ0, Equiv.apply_symm_apply] at this
  set D := diagonal (fun i => ((hP.eigenvalues i : ℝ) : ℂ)) with hD
  set U := (hP.eigenvectorUnitary : Matrix n n ℂ) with hU
  set W := (hQ.eigenvectorUnitary : Matrix n n ℂ) with hW
  have hPD : P = U * D * star U := diagonal_form hP
  have hQD : Q = W * D * star W := by
    have := diagonal_form hQ
    rwa [← hev] at this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hWW : star W * W = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hDs : star D = D := by
    rw [hD, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hDD : D * D = D := by
    rw [hD, diagonal_mul_diagonal]
    congr 1
    funext i
    rcases eigenvalues_01 hP hPP i with h | h <;> rw [h] <;> simp
  refine ⟨U * D * star W, ?_, ?_⟩
  · calc U * D * star W * star (U * D * star W)
        = U * D * (star W * W) * star D * star U := by
          rw [star_mul, star_mul, star_star]; noncomm_ring
      _ = U * (D * D) * star U := by rw [hWW, hDs]; noncomm_ring
      _ = P := by rw [hDD, ← hPD]
  · calc star (U * D * star W) * (U * D * star W)
        = W * star D * (star U * U) * D * star W := by
          rw [star_mul, star_mul, star_star]; noncomm_ring
      _ = W * (D * D) * star W := by rw [hUU, hDs]; noncomm_ring
      _ = Q := by rw [hDD, ← hQD]

theorem trace_unique (f : Matrix n n ℂ →ₗ[ℂ] ℂ) (hf : ∀ x y, f (x * y) = f (y * x)) (k : n)
    (X : Matrix n n ℂ) : f X = X.trace * f (single k k 1) := by
  have h1 : ∀ i j, f (single i j 1) = if i = j then f (single k k 1) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have h2 := hf (single i k 1) (single k i 1)
      rwa [single_mul_single_same, single_mul_single_same, one_mul] at h2
    · have h2 := hf (single i i 1) (single i j 1)
      rw [single_mul_single_same, single_mul_single_of_ne _ _ _ _ (Ne.symm hij), one_mul,
        map_zero] at h2
      exact h2
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [map_sum]
  simp_rw [map_sum]
  have h3 : ∀ i j, f (single i j (X i j)) = X i j * if i = j then f (single k k 1) else 0 := by
    intro i j
    rw [← h1, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  simp_rw [h3]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [trace, Finset.sum_mul]
  rfl

end Matrices

theorem main_proof : type_of% @OMA.S_mo_374075.main := by
  intro A _ hA τ hτ _ p q hp hq hpq
  obtain ⟨B, hmono, hiso, hdense⟩ := hA
  obtain ⟨hτ1, -, hτc⟩ := hτ
  have hcl : ∀ n, IsClosed (B n : Set A) := fun n => by
    obtain ⟨φ⟩ := hiso n
    have : FiniteDimensional ℂ (B n) := φ.toAlgEquiv.toLinearEquiv.finiteDimensional
    exact Submodule.closed_of_finiteDimensional (B n).toSubalgebra.toSubmodule
  have happ : ∀ p : A, ∃ n, ∃ b ∈ B n, ‖p - b‖ < 1 / 32 := fun p => by
    obtain ⟨b, hb, hb2⟩ := Metric.dense_iff.1 hdense p (1 / 32) (by norm_num)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb2
    exact ⟨n, b, hn, by rw [← dist_eq_norm, dist_comm]; exact hb⟩
  obtain ⟨n₁, b₁, hb₁, hd₁⟩ := happ p
  obtain ⟨n₂, b₂, hb₂, hd₂⟩ := happ q
  set n := max n₁ n₂ with hn
  obtain ⟨p', hp'B, hp', hpd⟩ :=
    exists_projection hp (B n) (hcl n) (hmono (le_max_left n₁ n₂) hb₁) hd₁
  obtain ⟨q', hq'B, hq', hqd⟩ :=
    exists_projection hq (B n) (hcl n) (hmono (le_max_right n₁ n₂) hb₂) hd₂
  have e1 : Equ p p' := equ_of_close hp hp' hpd
  have e2 : Equ q q' := equ_of_close hq hq' hqd
  have ht : ∀ {x y : A}, Equ x y → τ x = τ y := by
    rintro x y ⟨v, rfl, rfl⟩
    exact hτc _ _
  have htr : τ p' = τ q' := by rw [← ht e1, ← ht e2, hpq]
  obtain ⟨φ⟩ := hiso n
  let f : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] ℂ :=
    (τ : A →ₗ[ℂ] ℂ).comp ((B n).subtype.toAlgHom.toLinearMap.comp φ.toAlgEquiv.toLinearMap)
  have hf : ∀ x, f x = τ (φ x : A) := fun x => rfl
  have hfc : ∀ x y, f (x * y) = f (y * x) := fun x y => by
    rw [hf, hf, map_mul, map_mul]
    exact hτc _ _
  have hf1 : f 1 = 1 := by
    rw [hf, map_one]
    exact hτ1
  let k : Fin (2 ^ n) := ⟨0, by positivity⟩
  have hk : f (Matrix.single k k 1) ≠ 0 := fun h0 => by
    have := trace_unique f hfc k 1
    rw [hf1, h0, mul_zero] at this
    exact one_ne_zero this
  set P := φ.symm ⟨p', hp'B⟩ with hP
  set Q := φ.symm ⟨q', hq'B⟩ with hQ
  have hφP : φ P = ⟨p', hp'B⟩ := φ.apply_symm_apply _
  have hφQ : φ Q = ⟨q', hq'B⟩ := φ.apply_symm_apply _
  have hPP : P * P = P := by
    rw [hP, ← map_mul]
    exact congrArg φ.symm (Subtype.ext hp'.isIdempotentElem)
  have hQQ : Q * Q = Q := by
    rw [hQ, ← map_mul]
    exact congrArg φ.symm (Subtype.ext hq'.isIdempotentElem)
  have hPs : P.IsHermitian := by
    change star P = P
    rw [hP, ← map_star]
    exact congrArg φ.symm (Subtype.ext hp'.isSelfAdjoint)
  have hQs : Q.IsHermitian := by
    change star Q = Q
    rw [hQ, ← map_star]
    exact congrArg φ.symm (Subtype.ext hq'.isSelfAdjoint)
  have hPQ : P.trace = Q.trace := by
    have h1 : f P = f Q := by
      rw [hf, hf, hφP, hφQ]
      exact htr
    rw [trace_unique f hfc k P, trace_unique f hfc k Q] at h1
    exact mul_right_cancel₀ hk h1
  obtain ⟨V, hV1, hV2⟩ := matrix_equ hPs hQs hPP hQQ hPQ
  have e3 : Equ p' q' := by
    refine ⟨(φ V : A), ?_, ?_⟩
    · have := congrArg (fun x => ((φ x : B n) : A)) hV1
      simp only [map_mul, map_star, hφP] at this
      exact this
    · have := congrArg (fun x => ((φ x : B n) : A)) hV2
      simp only [map_mul, map_star, hφQ] at this
      exact this
  have hpp : p * p = p := hp.isIdempotentElem
  have hqq : q * q = q := hq.isIdempotentElem
  obtain ⟨v, hv1, hv2⟩ :=
    (e1.trans hpp hq'.isIdempotentElem e3).trans hpp hqq e2.symm
  exact ⟨v, partial_isometry hpp hv1, hv1, hv2⟩

end UHFProjections

theorem OMA.solution : type_of% @OMA.S_mo_374075.main := UHFProjections.main_proof
