import OMAStatements.S_mo_52643

namespace FiniteRealRepresentationProof

open OMA.S_mo_52643
open scoped BigOperators

private abbrev End (n : ℕ) := Module.End ℝ (Fin n → ℝ)

private noncomputable def average {n : ℕ} (B : End n) (d : ℕ) : End n :=
  (d : ℝ)⁻¹ • ∑ k ∈ Finset.range d, B ^ k

private theorem average_mul_eq {n d : ℕ} (B : End n) (hB : B ^ d = 1) :
    B * average B d = average B d ∧ average B d * B = average B d := by
  have hl : B * (∑ k ∈ Finset.range d, B ^ k) = ∑ k ∈ Finset.range d, B ^ k := by
    apply sub_eq_zero.mp
    simpa only [sub_mul, one_mul, hB, sub_self] using mul_geom_sum B d
  have hr : (∑ k ∈ Finset.range d, B ^ k) * B = ∑ k ∈ Finset.range d, B ^ k := by
    apply sub_eq_zero.mp
    simpa only [mul_sub, mul_one, hB, sub_self] using geom_sum_mul B d
  exact ⟨by simp only [average, mul_smul_comm, hl], by simp only [average, smul_mul_assoc, hr]⟩

private theorem pow_apply_of_eigenvector {n : ℕ} (A : End n) (c : ℝ) (v : Fin n → ℝ)
    (hv : A v = c • v) (k : ℕ) : (A ^ k) v = c ^ k • v := by
  induction k with
  | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
  | succ k ih =>
    rw [pow_succ' A k, Module.End.mul_apply, ih, A.map_smul, hv, smul_smul, pow_succ c k]

private theorem average_apply_fixed {n : ℕ} (B : End n) (d : ℕ) (hd : d ≠ 0)
    (v : Fin n → ℝ) (hv : B v = v) : average B d v = v := by
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hpow (k : ℕ) : (B ^ k) v = v := by
    simpa only [one_smul, one_pow] using
      pow_apply_of_eigenvector B 1 v (by simpa only [one_smul] using hv) k
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, hpow, Finset.sum_const,
    Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hd_cast, one_smul]

private theorem det_of_projection_reflection {n : ℕ} (P : End n)
    (hP : LinearMap.IsProj (LinearMap.range P) P) :
    LinearMap.det (1 - (2 : ℝ) • P) = (-1 : ℝ) ^ Module.finrank ℝ (LinearMap.range P) := by
  let e := (LinearMap.range P).prodEquivOfIsCompl (LinearMap.ker P) hP.isCompl
  let Q : Module.End ℝ (LinearMap.range P × LinearMap.ker P) :=
    LinearMap.prodMap LinearMap.id 0
  have he : P = e.conj Q := hP.eq_conj_prodMap
  have he_one : e.conj (1 : Module.End ℝ (LinearMap.range P × LinearMap.ker P)) = 1 :=
    e.conj_id
  have hconj : e.conj (1 - (2 : ℝ) • Q) = 1 - (2 : ℝ) • P := by
    calc
      e.conj (1 - (2 : ℝ) • Q) = e.conj 1 - e.conj ((2 : ℝ) • Q) :=
        map_sub (e.conj) 1 ((2 : ℝ) • Q)
      _ = 1 - (2 : ℝ) • P :=
        congrArg₂ (fun f g : End n => f - g) he_one
          ((LinearEquiv.map_smul (e.conj) (2 : ℝ) Q).trans
            (congrArg (fun f : End n => (2 : ℝ) • f) he.symm))
  have hsplit : 1 - (2 : ℝ) • Q =
      LinearMap.prodMap ((-1 : ℝ) • (1 : Module.End ℝ (LinearMap.range P)))
        (1 : Module.End ℝ (LinearMap.ker P)) := by
    apply LinearMap.ext
    intro v
    change (v.1 - (2 : ℝ) • v.1, v.2 - (2 : ℝ) • (0 : LinearMap.ker P)) =
      ((-1 : ℝ) • v.1, v.2)
    simp only [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub, smul_zero, sub_zero]
    exact congrArg (fun w : LinearMap.range P => (w, v.2)) (neg_one_smul ℝ v.1).symm
  calc
    LinearMap.det (1 - (2 : ℝ) • P) = LinearMap.det (e.conj (1 - (2 : ℝ) • Q)) := by
      rw [hconj]
    _ = LinearMap.det (1 - (2 : ℝ) • Q) := by
      simp only [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
    _ = _ := by simp only [hsplit, LinearMap.det_prodMap, LinearMap.det_smul, map_one, mul_one]

private theorem det_pos_of_no_nonpositive_eigenvector {n : ℕ} (R : End n)
    (hR : ∀ (c : ℝ), c ≤ 0 → ∀ v : Fin n → ℝ, R v = c • v → v = 0) :
    0 < LinearMap.det R := by
  let segment (t : ℝ) : End n := (1 - t) • (1 : End n) + t • R
  have hzero : segment 0 = 1 := by simp only [segment, sub_zero, one_smul, zero_smul, add_zero]
  have hone : segment 1 = R := by simp only [segment, sub_self, zero_smul, one_smul, zero_add]
  have hnonzero (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : LinearMap.det (segment t) ≠ 0 := by
    intro hdet
    apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet)
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · simpa only [← hz, hzero, Module.End.one_apply] using hv
    · change (1 - t) • v + t • R v = 0 at hv
      have he : t • R v = (-(1 - t)) • v := by
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
        exact hv
      have he' := congrArg (fun w : Fin n → ℝ => t⁻¹ • w) he
      simp only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] at he'
      have hc : t⁻¹ * -(1 - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (neg_nonpos.mpr (sub_nonneg.mpr ht.2))
      exact hR _ hc v he'
  have hmatrix (t : ℝ) : LinearMap.toMatrix' (segment t) =
      (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • LinearMap.toMatrixAlgEquiv' R := by
    change LinearMap.toMatrixAlgEquiv' (segment t) = _
    simp only [segment, map_add, map_smul, map_one]
  have hcontMatrix : Continuous fun t : ℝ =>
      (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • LinearMap.toMatrixAlgEquiv' R := by
    have hsub : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    exact (hsub.smul continuous_const).add (continuous_id.smul continuous_const)
  have hcont : Continuous (fun t : ℝ => LinearMap.det (segment t)) := by
    simpa only [← hmatrix, LinearMap.det_toMatrix'] using hcontMatrix.matrix_det
  by_contra h
  have hmem : (0 : ℝ) ∈ Set.Icc (LinearMap.det (segment 1)) (LinearMap.det (segment 0)) := by
    rw [hone, hzero, map_one]
    exact ⟨le_of_not_gt h, zero_le_one⟩
  obtain ⟨t, ht, hz⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
  exact hnonzero t ht hz

theorem main_proof : ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (ρ : G →* GL (Fin n) ℝ) (g : G), ∃ N : ℕ,
      (2 * (orderOf g : ℝ) * N =
        ∑ k ∈ Finset.range (2 * orderOf g),
          (-1 : ℝ) ^ k * Matrix.trace ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ∧
      Matrix.det ((ρ g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = (-1 : ℝ) ^ N := by
  intro G _ _ n ρ g
  let A₀ : Matrix (Fin n) (Fin n) ℝ := ↑(ρ g)
  let A : End n := Matrix.toLinAlgEquiv' A₀
  let d : ℕ := 2 * orderOf g
  have hd : d ≠ 0 := (Nat.mul_pos (by decide : 0 < 2) (orderOf_pos g)).ne'
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hmatrix_pow (k : ℕ) : ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = A₀ ^ k := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  have hm : A ^ orderOf g = 1 := by
    have hm_matrix : A₀ ^ orderOf g = 1 := by
      rw [← hmatrix_pow, pow_orderOf_eq_one, map_one, Units.val_one]
    change (Matrix.toLinAlgEquiv' A₀) ^ orderOf g = 1
    rw [← map_pow, hm_matrix, map_one]
  have hA : A ^ d = 1 := by
    change A ^ (2 * orderOf g) = 1
    rw [Nat.mul_comm 2 (orderOf g), pow_mul, hm, one_pow]
  let B : End n := -A
  have hd_even : Even d := even_two_mul (orderOf g)
  have hB : B ^ d = 1 := (hd_even.neg_pow A).trans hA
  let P := average B d
  obtain ⟨hBP, hPB⟩ := average_mul_eq B hB
  have hAP : A * P = -P := by
    have h : -(A * P) = P := (neg_mul A P).symm.trans hBP
    exact (neg_neg (A * P)).symm.trans (congrArg (fun f : End n => -f) h)
  have hPA : P * A = -P := by
    have h : -(P * A) = P := (mul_neg P A).symm.trans hPB
    exact (neg_neg (P * A)).symm.trans (congrArg (fun f : End n => -f) h)
  have hPP : P * P = P := by
    apply LinearMap.ext
    intro v
    exact average_apply_fixed B d hd (P v) (LinearMap.congr_fun hBP v)
  have hproj : LinearMap.IsProj (LinearMap.range P) P :=
    (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hPP
  let N := Module.finrank ℝ (LinearMap.range P)

  let S : End n := 1 - (2 : ℝ) • P
  let R : End n := A + (2 : ℝ) • P
  have hAS : A * S = R := by
    simp only [S, R, mul_sub, mul_one, mul_smul_comm, hAP, smul_neg, sub_neg_eq_add]
  have hPR : P * R = P := by
    simp only [R, mul_add, hPA, mul_smul_comm, hPP, two_smul, ← add_assoc, neg_add_cancel, zero_add]
  have hR (c : ℝ) (hc : c ≤ 0) (v : Fin n → ℝ) (hv : R v = c • v) : v = 0 := by
    by_contra hv0
    have hPv_eq : c • P v = (1 : ℝ) • P v := by
      rw [one_smul, ← P.map_smul, ← hv]
      exact LinearMap.congr_fun hPR v
    have hPv : P v = 0 := by
      by_contra hPv0
      have hc1 : c = 1 := (smul_left_inj hPv0).mp hPv_eq
      rw [hc1] at hc
      exact (not_le_of_gt zero_lt_one) hc
    have hAv : A v = c • v := by
      simpa only [R, LinearMap.add_apply, LinearMap.smul_apply, hPv, smul_zero, add_zero] using hv
    have hcPow : c ^ d = 1 := by
      have he := pow_apply_of_eigenvector A c v hAv d
      rw [hA, Module.End.one_apply] at he
      exact (smul_left_inj hv0).mp (he.symm.trans (one_smul ℝ v).symm)
    have hcNeg : c = -1 := by
      rcases (pow_eq_one_iff_of_ne_zero hd).mp hcPow with hc1 | ⟨hc1, _⟩
      · rw [hc1] at hc
        exact ((not_le_of_gt zero_lt_one) hc).elim
      · exact hc1
    have hBv : B v = v := by
      simp only [B, LinearMap.neg_apply, hAv, hcNeg, neg_one_smul, neg_neg]
    exact hv0 ((average_apply_fixed B d hd v hBv).symm.trans hPv)
  have hdetS : LinearMap.det S = (-1 : ℝ) ^ N := det_of_projection_reflection P hproj
  have hdetS_sq : (LinearMap.det S) ^ 2 = 1 := by
    rw [hdetS, ← pow_mul, Nat.mul_comm N 2]
    exact (even_two_mul N).neg_one_pow
  have hdetR_pow : (LinearMap.det R) ^ d = 1 := by
    have hdetA_pow : (LinearMap.det A) ^ d = 1 := by rw [← map_pow, hA, map_one]
    rw [← hAS, map_mul, mul_pow, hdetA_pow, one_mul]
    change (LinearMap.det S) ^ (2 * orderOf g) = 1
    rw [pow_mul, hdetS_sq, one_pow]
  have hdetR : LinearMap.det R = 1 :=
    (pow_eq_one_iff_of_nonneg (det_pos_of_no_nonpositive_eigenvector R hR).le hd).mp hdetR_pow
  have hdet_prod : LinearMap.det A * LinearMap.det S = 1 := by
    rw [← map_mul, hAS, hdetR]
  have hdetA : LinearMap.det A = (-1 : ℝ) ^ N := calc
    LinearMap.det A = LinearMap.det A * (LinearMap.det S) ^ 2 := by rw [hdetS_sq, mul_one]
    _ = LinearMap.det S := by rw [pow_two, ← mul_assoc, hdet_prod, one_mul]
    _ = _ := hdetS

  let tr := LinearMap.trace ℝ (Fin n → ℝ)
  have htraceP : tr P = (N : ℝ) := hproj.trace
  have htrace_pow (k : ℕ) : tr (B ^ k) = (-1 : ℝ) ^ k *
      Matrix.trace ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    have hlin : A ^ k = Matrix.toLin' ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      change (Matrix.toLinAlgEquiv' A₀) ^ k = Matrix.toLinAlgEquiv' _
      rw [hmatrix_pow, map_pow]
    have hB_smul : B = (-1 : ℝ) • A := (neg_one_smul ℝ A).symm
    rw [hB_smul, smul_pow, map_smul, hlin]
    change (-1 : ℝ) ^ k * LinearMap.trace ℝ _ (Matrix.toLin' _) = _
    rw [Matrix.trace_toLin'_eq]
  have hsum : (d : ℝ) * (N : ℝ) = ∑ k ∈ Finset.range d,
      (-1 : ℝ) ^ k * Matrix.trace ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := calc
    (d : ℝ) * (N : ℝ) = (d : ℝ) * tr P := by rw [htraceP]
    _ = ∑ k ∈ Finset.range d, tr (B ^ k) := by
      simp only [P, average, map_smul, map_sum, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hd_cast, one_mul]
    _ = _ := Finset.sum_congr rfl (fun k _ => htrace_pow k)
  refine ⟨N, ?_, ?_⟩
  · simpa only [d, Nat.cast_mul, Nat.cast_ofNat] using hsum
  · exact (LinearMap.det_toLin' A₀).symm.trans hdetA

end FiniteRealRepresentationProof

theorem OMA.solution : type_of% @OMA.S_mo_52643.main := FiniteRealRepresentationProof.main_proof
