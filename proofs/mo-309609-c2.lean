import OMAStatements.S_mo_309609_c2

namespace OMA.S_mo_309609_c2

open PowerSeries

variable {k : Type} [Field k]

-- The two coordinates in the quadratic algebra, before any irreducibility assumption.

lemma quad_monic (a b : k⟦X⟧) : (quad a b).Monic := by
  rw [quad, add_assoc]
  exact Polynomial.monic_X_pow_add (n := 2) Polynomial.degree_linear_lt

lemma quad_degree (a b : k⟦X⟧) : (quad a b).degree = 2 := by
  simpa only [quad, map_one, one_mul] using
    (Polynomial.degree_quadratic (b := a) (c := b) (one_ne_zero : (1 : k⟦X⟧) ≠ 0))

lemma quad_remainder (a b : k⟦X⟧) (p : Polynomial k⟦X⟧) :
    (p %ₘ quad a b).natDegree ≤ 1 := by
  have hd := Polynomial.degree_modByMonic_lt p (quad_monic a b)
  rw [quad_degree] at hd
  by_cases hz : p %ₘ quad a b = 0
  · rw [hz, Polynomial.natDegree_zero]
    omega
  have h : (p %ₘ quad a b).natDegree < 2 :=
    (Polynomial.natDegree_lt_iff_degree_lt (n := 2) hz).mpr hd
  omega

lemma quad_coordinates (a b : k⟦X⟧) (z : AdjoinRoot (quad a b)) :
    ∃ g l : k⟦X⟧, z = AdjoinRoot.of (quad a b) l * AdjoinRoot.root (quad a b) +
      AdjoinRoot.of (quad a b) g := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hm := quad_monic a b
  have h := AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk (quad a b) p)
  rw [AdjoinRoot.modByMonicHom_mk,
    Polynomial.eq_X_add_C_of_natDegree_le_one (quad_remainder a b p),
    map_add, map_mul] at h
  exact ⟨(p %ₘ quad a b).coeff 0, (p %ₘ quad a b).coeff 1, h.symm⟩

lemma shifted_coordinates (a b : k⟦X⟧) (c : k) (z : AdjoinRoot (quad a b)) :
    ∃ g l : k⟦X⟧, z = AdjoinRoot.of (quad a b) g +
      (AdjoinRoot.root (quad a b) - AdjoinRoot.of (quad a b) (C c)) *
        AdjoinRoot.of (quad a b) l := by
  obtain ⟨g, l, hz⟩ := quad_coordinates a b z
  refine ⟨g + C c * l, l, ?_⟩
  rw [hz, map_add, map_mul]
  ring

set_option maxHeartbeats 400000 in
lemma quad_not_dvd (a b v : k⟦X⟧) :
    ¬ AdjoinRoot.of (quad a b) X ∣
      AdjoinRoot.root (quad a b) - AdjoinRoot.of (quad a b) v := by
  rintro ⟨z, hz⟩
  have hm := quad_monic a b
  have hd : (Polynomial.X - Polynomial.C v).degree < (quad a b).degree := by
    rw [Polynomial.degree_X_sub_C, quad_degree]
    exact WithBot.coe_lt_coe.mpr (show (1 : ℕ) < 2 by omega)
  have he : AdjoinRoot.mk (quad a b) (Polynomial.X - Polynomial.C v) =
      (X : k⟦X⟧) • z := by
    rw [map_sub, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    exact hz
  have hr := congrArg (AdjoinRoot.modByMonicHom hm) he
  rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff hm).mpr hd,
    (AdjoinRoot.modByMonicHom hm).map_smul (X : k⟦X⟧) z] at hr
  have hc := congrArg (fun p : Polynomial k⟦X⟧ => p.coeff 1) hr
  change (Polynomial.X - Polynomial.C v).coeff 1 =
    ((X : k⟦X⟧) • AdjoinRoot.modByMonicHom hm z).coeff 1 at hc
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_one,
    Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero,
    Polynomial.coeff_smul, smul_eq_mul] at hc
  have h := congrArg (constantCoeff (R := k)) hc
  rw [map_one, map_mul, constantCoeff_X, zero_mul] at h
  exact one_ne_zero h

lemma quad_eval {A : Type} [CommRing A] (a b : k⟦X⟧) (i : k⟦X⟧ →+* A) (x : A) :
    (quad a b).eval₂ i x = x ^ 2 + i a * x + i b := by
  simp only [quad, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C]

-- Splitting off one coefficient works for arbitrary algebra maps, even without
-- any continuity hypothesis.

noncomputable def psTail (g : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) g

lemma psTail_coeff (g : k⟦X⟧) (n : ℕ) : coeff n (psTail g) = coeff (n + 1) g := by
  rw [psTail, coeff_mk]

lemma psTail_const (g : k⟦X⟧) : constantCoeff (psTail g) = coeff 1 g := by
  rw [← coeff_zero_eq_constantCoeff_apply, psTail_coeff]

lemma ps_split (g : k⟦X⟧) : g = C (constantCoeff g) + X * psTail g := by
  rw [add_comm]
  exact eq_X_mul_shift_add_const g

lemma map_const_series (φ : k⟦X⟧ →ₐ[k] k⟦X⟧) (u : k) : φ (C u) = C u :=
  φ.commutes u

lemma map_split (φ : k⟦X⟧ →ₐ[k] k⟦X⟧) (g : k⟦X⟧) :
    φ g = C (constantCoeff g) + φ X * φ (psTail g) := by
  calc
    φ g = φ (C (constantCoeff g) + X * psTail g) := congrArg φ (ps_split g)
    _ = C (constantCoeff g) + φ X * φ (psTail g) := by
      rw [map_add, map_mul, map_const_series]

lemma map_const_coeff (φ : k⟦X⟧ →ₐ[k] k⟦X⟧) (hφ : constantCoeff (φ X) = 0)
    (g : k⟦X⟧) : constantCoeff (φ g) = constantCoeff g := by
  rw [map_split φ g, map_add, constantCoeff_C, map_mul, hφ, zero_mul, add_zero]

noncomputable def linFactor (a b : k⟦X⟧) (c : k) (φ : k⟦X⟧ →ₐ[k] k⟦X⟧)
    (Y : k⟦X⟧) : k⟦X⟧ :=
  φ (psTail a) * (C c + Y) + φ (psTail b)

lemma linFactor_const (a b : k⟦X⟧) (c : k) (φ : k⟦X⟧ →ₐ[k] k⟦X⟧)
    (Y : k⟦X⟧) (hφ : constantCoeff (φ X) = 0) (hY : constantCoeff Y = 0) :
    constantCoeff (linFactor a b c φ Y) = slopeAt a b c := by
  simp only [linFactor, map_add, map_mul, map_const_coeff φ hφ, constantCoeff_C, hY,
    add_zero, psTail_const, slopeAt]

set_option maxHeartbeats 400000 in
lemma quad_expand (a b : k⟦X⟧) (c : k) (φ : k⟦X⟧ →ₐ[k] k⟦X⟧) (Y : k⟦X⟧) :
    (C c + Y) ^ 2 + φ a * (C c + Y) + φ b =
      C (c ^ 2 + constantCoeff a * c + constantCoeff b) +
      Y * (C (2 * c + constantCoeff a) + Y) + φ X * linFactor a b c φ Y := by
  rw [map_split φ a, map_split φ b]
  simp only [linFactor, map_add, map_mul, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 400000 in
lemma linFactor_dvd (a b : k⟦X⟧) (c : k) (φ : k⟦X⟧ →ₐ[k] k⟦X⟧)
    (Y : k⟦X⟧) (hd : Y ∣ φ X) (hβ : slopeAt a b c = 0) :
    Y ∣ linFactor a b c φ Y := by
  obtain ⟨D, hD⟩ := hd
  let V := φ (psTail a) + D * (φ (psTail (psTail a)) * C c + φ (psTail (psTail b)))
  refine ⟨V, ?_⟩
  calc
    linFactor a b c φ Y = C (slopeAt a b c) + Y * V := by
      dsimp only [linFactor, V]
      rw [map_split φ (psTail a), map_split φ (psTail b), hD,
        psTail_const, psTail_const, slopeAt, map_add, map_mul]
      ring
    _ = Y * V := by rw [hβ, map_zero, zero_add]

-- Necessity. Write S for the image of the old parameter, and Y for the
-- shifted root. The coordinate of the root shows that S does not divide Y.

lemma derivative_vanishes {S Y U : k⟦X⟧} {d : k} (hY : constantCoeff Y = 0)
    (hn : ¬ S ∣ Y) (h : Y * (C d + Y) + S * U = 0) : d = 0 := by
  by_contra hne
  have hu : IsUnit (C d + Y) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_add, constantCoeff_C, hY, add_zero]
    exact hne
  have hd : S ∣ Y * (C d + Y) := by
    refine ⟨-U, ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left h
  exact hn (hu.dvd_mul_right.mp hd)

lemma factor_not_dvd {S Y U : k⟦X⟧} (hn : ¬ S ∣ Y) (h : Y * Y + S * U = 0) :
    ¬ Y ∣ U := by
  rintro ⟨V, hV⟩
  have hy : Y ≠ 0 := by
    intro hz
    apply hn
    rw [hz]
    exact dvd_zero S
  have hx : Y * (Y + S * V) = 0 := by
    rw [hV] at h
    calc
      _ = Y * Y + S * (Y * V) := by ring
      _ = 0 := h
  have hv := (mul_eq_zero_iff_left hy).mp hx
  apply hn
  refine ⟨-V, ?_⟩
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left hv

lemma necessary_relation (a b : k⟦X⟧) (c : k) (φ : k⟦X⟧ →ₐ[k] k⟦X⟧)
    (Y : k⟦X⟧) (hY : constantCoeff Y = 0) (hn : ¬ φ X ∣ Y)
    (h : (C c + Y) ^ 2 + φ a * (C c + Y) + φ b = 0) :
    EisensteinAt a b c := by
  have hd : Y ∣ φ X := (ValuationRing.dvd_total (φ X) Y).resolve_left hn
  have hS : constantCoeff (φ X) = 0 := by
    obtain ⟨D, hD⟩ := hd
    rw [hD, map_mul, hY, zero_mul]
  rw [quad_expand] at h
  have h0 := congrArg (constantCoeff (R := k)) h
  simp only [map_add, map_mul, constantCoeff_C, hY, hS, zero_mul, add_zero, map_zero] at h0
  rw [h0, map_zero, zero_add] at h
  have h1 := derivative_vanishes hY hn h
  rw [h1, map_zero, zero_add] at h
  exact ⟨h0, h1, fun hb => factor_not_dvd hn h (linFactor_dvd a b c φ Y hd hb)⟩

set_option maxHeartbeats 400000 in
lemma necessary (a b : k⟦X⟧) (e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧) :
    ∃ c, EisensteinAt a b c := by
  let φ := e.toAlgHom.comp (AdjoinRoot.ofAlgHom k (quad a b))
  let x := e (AdjoinRoot.root (quad a b))
  let c := constantCoeff x
  let Y := x - C c
  have hY : constantCoeff Y = 0 := by
    change constantCoeff (x - C c) = 0
    rw [map_sub, constantCoeff_C]
    exact sub_eq_zero.mpr rfl
  have hn : ¬ φ X ∣ Y := by
    rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := e.surjective w
    have hc : e (AdjoinRoot.of (quad a b) (C c)) = C c := map_const_series φ c
    apply quad_not_dvd a b (C c)
    refine ⟨z, e.injective ?_⟩
    rw [map_sub, map_mul, hc]
    exact hw
  refine ⟨c, necessary_relation a b c φ Y hY hn ?_⟩
  have h := AdjoinRoot.eval₂_root (quad a b)
  rw [quad_eval] at h
  have he := congrArg e h
  rw [map_add, map_add, map_pow, map_mul, map_zero] at he
  have hx : C c + Y = x := by
    change C c + (x - C c) = x
    ring
  rw [hx]
  exact he

-- Substitution and congruences for the X-adic filtration.

variable {S T : k⟦X⟧}

noncomputable def plug (hS : constantCoeff S = 0) : k⟦X⟧ →ₐ[k] k⟦X⟧ :=
  PowerSeries.substAlgHom (R := k) (HasSubst.of_constantCoeff_zero' hS)

lemma plug_apply (hS : constantCoeff S = 0) (g : k⟦X⟧) : plug hS g = g.subst S :=
  congrFun (PowerSeries.coe_substAlgHom (R := k) (HasSubst.of_constantCoeff_zero' hS)) g

lemma plug_X (hS : constantCoeff S = 0) : plug hS X = S :=
  PowerSeries.substAlgHom_X (R := k) (HasSubst.of_constantCoeff_zero' hS)

lemma plug_split (hS : constantCoeff S = 0) (g : k⟦X⟧) :
    plug hS g = C (constantCoeff g) + S * plug hS (psTail g) := by
  rw [map_split (plug hS) g, plug_X]

lemma dvd_raise {n : ℕ} {v : k⟦X⟧} (hS : constantCoeff S = 0) (hv : X ^ n ∣ v) :
    X ^ (n + 1) ∣ S * v := by
  rw [pow_succ']
  exact mul_dvd_mul (X_dvd_iff.mpr hS) hv

lemma dvd_product_diff {u v w : k⟦X⟧} (h₁ : w ∣ (S - T) * v)
    (h₂ : w ∣ S * (u - v)) : w ∣ S * u - T * v := by
  rw [show S * u - T * v = (S - T) * v + S * (u - v) by ring]
  exact dvd_add h₁ h₂

lemma plug_congr (hS : constantCoeff S = 0) (hT : constantCoeff T = 0)
    (n : ℕ) (hd : X ^ n ∣ S - T) (g : k⟦X⟧) :
    X ^ n ∣ plug hS g - plug hT g := by
  revert hd g
  induction n with
  | zero =>
    intro hd g
    rw [pow_zero]
    exact one_dvd _
  | succ n ih =>
    intro hd g
    have hd' : X ^ n ∣ S - T := by
      rw [pow_succ] at hd
      exact dvd_trans (dvd_mul_right _ _) hd
    rw [plug_split hS g, plug_split hT g, add_sub_add_left_eq_sub]
    exact dvd_product_diff (dvd_mul_of_dvd_left hd _)
      (dvd_raise hS (ih hd' (psTail g)))

lemma coeff_eq_of_dvd {n i : ℕ} (hd : X ^ n ∣ S - T) (hi : i < n) :
    coeff i S = coeff i T := by
  have hc := X_pow_dvd_iff.mp hd i hi
  rw [map_sub] at hc
  exact sub_eq_zero.mp hc

lemma eq_of_dvd_all (hd : ∀ n : ℕ, X ^ n ∣ S - T) : S = T := by
  apply PowerSeries.ext
  intro n
  exact coeff_eq_of_dvd (hd (n + 1)) (by omega)

variable {a b : k⟦X⟧} {c : k}

lemma plug_factor_const (a b : k⟦X⟧) (c : k) (hS : constantCoeff S = 0) :
    constantCoeff (linFactor a b c (plug hS) X) = slopeAt a b c := by
  apply linFactor_const
  · rw [plug_X, hS]
  · exact constantCoeff_X

lemma plug_factor_congr (a b : k⟦X⟧) (c : k)
    (hS : constantCoeff S = 0) (hT : constantCoeff T = 0)
    (n : ℕ) (hd : X ^ n ∣ S - T) :
    X ^ n ∣ linFactor a b c (plug hS) X - linFactor a b c (plug hT) X := by
  unfold linFactor
  have he (r s u v w : k⟦X⟧) :
      r * w + u - (s * w + v) = (r - s) * w + (u - v) := by ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left (plug_congr hS hT n hd (psTail a)) _)
    (plug_congr hS hT n hd (psTail b))

lemma lhs_formula (h : EisensteinAt a b c) (hS : constantCoeff S = 0) :
    lhs a b c S = X ^ 2 + S * linFactor a b c (plug hS) X := by
  rw [lhs, ← plug_apply hS a, ← plug_apply hS b, quad_expand, h.1, h.2.1]
  simp only [map_zero, zero_add, plug_X, pow_two]

-- Subtracting the linear term makes the remaining variable part a product
-- of two series with zero constant term.

lemma step_formula (h : EisensteinAt a b c) (hS : constantCoeff S = 0) :
    step a b c S = -C (slopeAt a b c)⁻¹ *
      (X ^ 2 + S * (linFactor a b c (plug hS) X - C (slopeAt a b c))) := by
  rw [step, lhs_formula h hS]
  apply sub_eq_zero.mp
  calc
    _ = (1 - C (slopeAt a b c)⁻¹ * C (slopeAt a b c)) * S := by ring
    _ = 0 := by rw [← map_mul, inv_mul_cancel₀ h.2.2, map_one, sub_self, zero_mul]

lemma step_const (h : EisensteinAt a b c) (hS : constantCoeff S = 0) :
    constantCoeff (step a b c S) = 0 := by
  rw [step_formula h hS, pow_two]
  simp only [map_mul, map_add, constantCoeff_X, hS, zero_mul, add_zero, mul_zero]

lemma step_congr (h : EisensteinAt a b c) (hS : constantCoeff S = 0)
    (hT : constantCoeff T = 0) (n : ℕ) (hd : X ^ n ∣ S - T) :
    X ^ (n + 1) ∣ step a b c S - step a b c T := by
  rw [step_formula h hS, step_formula h hT, ← mul_sub, add_sub_add_left_eq_sub]
  apply dvd_mul_of_dvd_right
  apply dvd_product_diff
  · rw [pow_succ]
    apply mul_dvd_mul hd
    rw [X_dvd_iff, map_sub, plug_factor_const, constantCoeff_C, sub_self]
  · apply dvd_raise hS
    rw [sub_sub_sub_cancel_right]
    exact plug_factor_congr a b c hS hT n hd

-- The nth iterate has already stabilized through degree n.

lemma iter_const (h : EisensteinAt a b c) (n : ℕ) :
    constantCoeff ((step a b c)^[n] 0) = 0 := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, constantCoeff_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_const h ih

lemma iter_compare (h : EisensteinAt a b c) (n m : ℕ) (hle : n ≤ m) :
    X ^ (n + 1) ∣ (step a b c)^[n] 0 - (step a b c)^[m] 0 := by
  induction n generalizing m with
  | zero =>
    change (X : k⟦X⟧) ^ 1 ∣ (step a b c)^[0] 0 - (step a b c)^[m] 0
    rw [pow_one, X_dvd_iff, map_sub, iter_const h 0, iter_const h m, sub_self]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Function.iterate_succ_apply' _ n, Function.iterate_succ_apply' _ m]
      exact step_congr h (iter_const h n) (iter_const h m) (n + 1) (ih m (by omega))

lemma image_const (a b : k⟦X⟧) (c : k) : constantCoeff (imageOfT a b c) = 0 := by
  rw [imageOfT, constantCoeff_mk, Function.iterate_zero_apply, map_zero]

lemma image_compare (h : EisensteinAt a b c) (n : ℕ) :
    X ^ (n + 1) ∣ imageOfT a b c - (step a b c)^[n] 0 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub, imageOfT, coeff_mk]
  exact sub_eq_zero.mpr (coeff_eq_of_dvd (iter_compare h i n (by omega)) (by omega))

lemma image_fixed (h : EisensteinAt a b c) :
    step a b c (imageOfT a b c) = imageOfT a b c := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      step_const h (image_const a b c), image_const]
  | succ n =>
    have hd := step_congr h (image_const a b c) (iter_const h n) (n + 1)
      (image_compare h n)
    calc
      _ = coeff (n + 1) (step a b c ((step a b c)^[n] 0)) :=
        coeff_eq_of_dvd hd (by omega)
      _ = coeff (n + 1) (imageOfT a b c) := by
        rw [imageOfT, coeff_mk, Function.iterate_succ_apply']

lemma step_fixed_iff (h : EisensteinAt a b c) (S : k⟦X⟧) :
    step a b c S = S ↔ lhs a b c S = 0 := by
  have hc : C (slopeAt a b c)⁻¹ ≠ (0 : k⟦X⟧) := by
    intro he
    have hh := congrArg (constantCoeff (R := k)) he
    rw [constantCoeff_C, map_zero] at hh
    exact inv_ne_zero h.2.2 hh
  rw [step, sub_eq_self, mul_eq_zero_iff_left hc]

lemma image_solves (h : EisensteinAt a b c) : lhs a b c (imageOfT a b c) = 0 :=
  (step_fixed_iff h _).mp (image_fixed h)

lemma image_unique (h : EisensteinAt a b c) (S : k⟦X⟧) (hS : constantCoeff S = 0)
    (he : lhs a b c S = 0) : S = imageOfT a b c := by
  have hf := (step_fixed_iff h S).mpr he
  apply eq_of_dvd_all
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    exact one_dvd _
  | succ n ih =>
    have hd := step_congr h hS (image_const a b c) n ih
    rw [hf, image_fixed h] at hd
    exact hd

lemma parameter_factor (h : EisensteinAt a b c) (hT : constantCoeff T = 0)
    (he : lhs a b c T = 0) : ∃ W : k⟦X⟧, X ^ 2 = T * W ∧ IsUnit W := by
  rw [lhs_formula h hT] at he
  refine ⟨-linFactor a b c (plug hT) X, ?_, ?_⟩
  · rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left he
  · rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, map_neg, plug_factor_const,
      neg_ne_zero]
    exact h.2.2

-- Expansion in the basis 1, X over the series in T.

noncomputable def pairValue (hT : constantCoeff T = 0) (g l : k⟦X⟧) : k⟦X⟧ :=
  plug hT g + X * plug hT l

lemma pair_split (hT : constantCoeff T = 0) (g l : k⟦X⟧) :
    pairValue hT g l = C (constantCoeff g) + X * C (constantCoeff l) +
      T * pairValue hT (psTail g) (psTail l) := by
  unfold pairValue
  rw [plug_split hT g, plug_split hT l]
  ring

lemma head_zero {u v : k} {r : k⟦X⟧} (hd : X ^ 2 ∣ T)
    (he : C u + X * C v + T * r = 0) : u = 0 ∧ v = 0 := by
  have hdiv : X ^ 2 ∣ C u + X * C v := by
    rw [eq_neg_of_add_eq_zero_left he, dvd_neg]
    exact dvd_mul_of_dvd_left hd r
  have h0 := X_pow_dvd_iff.mp hdiv 0 (by omega)
  have h1 := X_pow_dvd_iff.mp hdiv 1 (by omega)
  rw [map_add, coeff_zero_C, coeff_zero_X_mul, add_zero] at h0
  rw [map_add, coeff_C_of_ne_zero one_ne_zero, coeff_succ_X_mul 0, coeff_zero_C, zero_add] at h1
  exact ⟨h0, h1⟩

lemma pair_strip (hT : constantCoeff T = 0) (hne : T ≠ 0) (hd : X ^ 2 ∣ T)
    (g l : k⟦X⟧) (he : pairValue hT g l = 0) :
    (constantCoeff g = 0 ∧ constantCoeff l = 0) ∧
      pairValue hT (psTail g) (psTail l) = 0 := by
  rw [pair_split] at he
  have h0 := head_zero hd he
  refine ⟨h0, ?_⟩
  simp only [h0.1, h0.2, map_zero, mul_zero, zero_add] at he
  exact (mul_eq_zero_iff_left hne).mp he

lemma pair_zero_coeff (hT : constantCoeff T = 0) (hne : T ≠ 0) (hd : X ^ 2 ∣ T)
    (n : ℕ) (g l : k⟦X⟧) (he : pairValue hT g l = 0) :
    coeff n g = 0 ∧ coeff n l = 0 := by
  induction n generalizing g l with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    exact (pair_strip hT hne hd g l he).1
  | succ n ih =>
    have h := ih (psTail g) (psTail l) (pair_strip hT hne hd g l he).2
    rw [psTail_coeff, psTail_coeff] at h
    exact h

lemma pair_zero (hT : constantCoeff T = 0) (hne : T ≠ 0) (hd : X ^ 2 ∣ T)
    (g l : k⟦X⟧) (he : pairValue hT g l = 0) : g = 0 ∧ l = 0 := by
  have h (n : ℕ) := pair_zero_coeff hT hne hd n g l he
  exact ⟨(forall_coeff_eq_zero g).mp (fun n => (h n).1),
    (forall_coeff_eq_zero l).mp (fun n => (h n).2)⟩

-- Given X² = T W, remove the constant and linear terms and divide by T.
-- Iterate this operation to read off the coefficients of the two series.

noncomputable def nextBlock (W f : k⟦X⟧) : k⟦X⟧ :=
  W * psTail (psTail f)

noncomputable def blockSeries (W : k⟦X⟧) (i : ℕ) (f : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun n => coeff i ((nextBlock W)^[n] f)

lemma block_const (W : k⟦X⟧) (i : ℕ) (f : k⟦X⟧) :
    constantCoeff (blockSeries W i f) = coeff i f := by
  rw [blockSeries, constantCoeff_mk, Function.iterate_zero_apply]

lemma block_tail (W : k⟦X⟧) (i : ℕ) (f : k⟦X⟧) :
    psTail (blockSeries W i f) = blockSeries W i (nextBlock W f) := by
  apply PowerSeries.ext
  intro n
  rw [psTail_coeff]
  simp only [blockSeries, coeff_mk, Function.iterate_succ_apply]

lemma block_split {W : k⟦X⟧} (hW : X ^ 2 = T * W) (f : k⟦X⟧) :
    f = C (coeff 0 f) + X * C (coeff 1 f) + T * nextBlock W f := by
  calc
    f = C (constantCoeff f) + X * psTail f := ps_split f
    _ = C (coeff 0 f) + X * (C (coeff 1 f) + X * psTail (psTail f)) := by
      rw [coeff_zero_eq_constantCoeff_apply, ← psTail_const f]
      exact congrArg (fun z => C (constantCoeff f) + X * z) (ps_split (psTail f))
    _ = C (coeff 0 f) + X * C (coeff 1 f) + X ^ 2 * psTail (psTail f) := by ring
    _ = C (coeff 0 f) + X * C (coeff 1 f) + T * nextBlock W f := by
      rw [nextBlock, hW, mul_assoc]

lemma dvd_block {f p r s : k⟦X⟧} {n : ℕ} (hT : constantCoeff T = 0)
    (hf : f = p + T * r) (hd : X ^ n ∣ r - s) :
    X ^ (n + 1) ∣ f - (p + T * s) := by
  rw [hf, add_sub_add_left_eq_sub, ← mul_sub]
  exact dvd_raise hT hd

lemma block_approx (hT : constantCoeff T = 0) {W : k⟦X⟧} (hW : X ^ 2 = T * W)
    (n : ℕ) (f : k⟦X⟧) :
    X ^ n ∣ f - pairValue hT (blockSeries W 0 f) (blockSeries W 1 f) := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero]
    exact one_dvd _
  | succ n ih =>
    rw [pair_split, block_const, block_const, block_tail, block_tail]
    exact dvd_block hT (block_split hW f) (ih (nextBlock W f))

lemma pair_surj (hT : constantCoeff T = 0) {W : k⟦X⟧} (hW : X ^ 2 = T * W)
    (f : k⟦X⟧) : ∃ g l : k⟦X⟧, f = pairValue hT g l :=
  ⟨blockSeries W 0 f, blockSeries W 1 f, eq_of_dvd_all (fun n => block_approx hT hW n f)⟩

-- Lift the substitution map to the quadratic algebra and check its coordinates.

lemma lift_exists (hT : constantCoeff T = 0) (he : lhs a b c T = 0) :
    ∃ F : AdjoinRoot (quad a b) →ₐ[k] k⟦X⟧,
      F (AdjoinRoot.root (quad a b)) = C c + X ∧
      ∀ g : k⟦X⟧, F (AdjoinRoot.of (quad a b) g) = plug hT g := by
  have hr : (quad a b).eval₂ (plug hT).toRingHom (C c + X) = 0 := by
    rw [quad_eval]
    change (C c + X) ^ 2 + plug hT a * (C c + X) + plug hT b = 0
    rw [plug_apply, plug_apply]
    exact he
  exact ⟨AdjoinRoot.liftAlgHom (quad a b) (plug hT) (C c + X) hr,
    AdjoinRoot.liftAlgHom_root (quad a b) (plug hT) (C c + X) hr,
    AdjoinRoot.liftAlgHom_of (quad a b) (plug hT) (C c + X) hr⟩

lemma lift_pair (hT : constantCoeff T = 0) (F : AdjoinRoot (quad a b) →ₐ[k] k⟦X⟧)
    (hr : F (AdjoinRoot.root (quad a b)) = C c + X)
    (ho : ∀ g : k⟦X⟧, F (AdjoinRoot.of (quad a b) g) = plug hT g) (g l : k⟦X⟧) :
    F (AdjoinRoot.of (quad a b) g +
      (AdjoinRoot.root (quad a b) - AdjoinRoot.of (quad a b) (C c)) *
        AdjoinRoot.of (quad a b) l) = pairValue hT g l := by
  simp only [map_add, map_mul, map_sub, hr, ho, map_const_series, pairValue]
  ring

lemma lift_injective (hT : constantCoeff T = 0) (hne : T ≠ 0) (hd : X ^ 2 ∣ T)
    (F : AdjoinRoot (quad a b) →ₐ[k] k⟦X⟧)
    (hr : F (AdjoinRoot.root (quad a b)) = C c + X)
    (ho : ∀ g : k⟦X⟧, F (AdjoinRoot.of (quad a b) g) = plug hT g) :
    Function.Injective F := by
  intro x y hxy
  have hz : F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨g, l, he⟩ := shifted_coordinates a b c (x - y)
  rw [he, lift_pair hT F hr ho] at hz
  obtain ⟨hg, hl⟩ := pair_zero hT hne hd g l hz
  apply sub_eq_zero.mp
  rw [he, hg, hl, map_zero, mul_zero, add_zero]

lemma lift_surjective (hT : constantCoeff T = 0) {W : k⟦X⟧} (hW : X ^ 2 = T * W)
    (F : AdjoinRoot (quad a b) →ₐ[k] k⟦X⟧)
    (hr : F (AdjoinRoot.root (quad a b)) = C c + X)
    (ho : ∀ g : k⟦X⟧, F (AdjoinRoot.of (quad a b) g) = plug hT g) :
    Function.Surjective F := by
  intro f
  obtain ⟨g, l, he⟩ := pair_surj hT hW f
  exact ⟨_, (lift_pair hT F hr ho g l).trans he.symm⟩

lemma make_equiv (h : EisensteinAt a b c) (hT : constantCoeff T = 0)
    (he : lhs a b c T = 0) :
    ∃ e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧,
      e (AdjoinRoot.root (quad a b)) = C c + X ∧
      ∀ g : k⟦X⟧, e (AdjoinRoot.of (quad a b) g) = g.subst T := by
  obtain ⟨W, hW, hu⟩ := parameter_factor h hT he
  have hne : T ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hW
    exact pow_ne_zero 2 X_ne_zero hW
  have hd : X ^ 2 ∣ T := hu.dvd_mul_right.mp (dvd_of_eq hW)
  obtain ⟨F, hr, ho⟩ := lift_exists hT he
  have hf : Function.Bijective F :=
    ⟨lift_injective hT hne hd F hr ho, lift_surjective hT hW F hr ho⟩
  refine ⟨AlgEquiv.ofBijective F hf, ?_, ?_⟩
  · rw [AlgEquiv.ofBijective_apply, hr]
  · intro g
    rw [AlgEquiv.ofBijective_apply, ho, plug_apply]

lemma quad_irreducible (e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧) :
    Irreducible (quad a b) := by
  have hd : IsDomain (AdjoinRoot (quad a b)) := Function.Injective.isDomain e e.injective
  apply Prime.irreducible
  apply (Ideal.span_singleton_prime (quad_monic a b).ne_zero).mp
  exact (Ideal.Quotient.isDomain_iff_prime
    (Ideal.span {quad a b} : Ideal (Polynomial k⟦X⟧))).mp hd

theorem main_proof : ∀ (k : Type) [Field k] (a b : k⟦X⟧),
    (Nonempty (AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧) ↔ ∃ c, EisensteinAt a b c) ∧
    ∀ c, EisensteinAt a b c →
      Irreducible (quad a b) ∧
      (constantCoeff (imageOfT a b c) = 0 ∧ lhs a b c (imageOfT a b c) = 0) ∧
      (∀ S : k⟦X⟧, constantCoeff S = 0 → lhs a b c S = 0 → S = imageOfT a b c) ∧
      ∃ e : AdjoinRoot (quad a b) ≃ₐ[k] k⟦X⟧,
        e (AdjoinRoot.root (quad a b)) = C c + X ∧
        ∀ g : k⟦X⟧, e (AdjoinRoot.of (quad a b) g) = g.subst (imageOfT a b c) := by
  intro k _ a b
  constructor
  · constructor
    · rintro ⟨e⟩
      exact necessary a b e
    · rintro ⟨c, h⟩
      obtain ⟨e, _⟩ := make_equiv h (image_const a b c) (image_solves h)
      exact ⟨e⟩
  · intro c h
    have h0 := image_const a b c
    have he := image_solves h
    obtain ⟨e, hr, ho⟩ := make_equiv h h0 he
    exact ⟨quad_irreducible e, ⟨h0, he⟩, image_unique h, e, hr, ho⟩

end OMA.S_mo_309609_c2

theorem OMA.solution : type_of% @OMA.S_mo_309609_c2.main := OMA.S_mo_309609_c2.main_proof
