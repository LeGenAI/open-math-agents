import OMAStatements.S_mo_237668

namespace SpatialSquareProof

open OMA.S_mo_237668
open Filter
open scoped TensorProduct InnerProductSpace Topology

universe u

private theorem spatial_norm
    {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (j : (A ⊗[ℂ] A) →⋆ₙₐ[ℂ] B) (hj : IsSpatialTensorSquare A B j)
    (a b : A) : ‖j (a ⊗ₜ[ℂ] b)‖ = ‖a‖ * ‖b‖ := by
  unfold IsSpatialTensorSquare at hj
  obtain ⟨_, _, H, K, nH, iH, cH, nK, iK, cK, π, σ, v, hπ, hσ, hd, hi, ha⟩ := hj
  letI := nH
  letI := iH
  letI := cH
  letI := nK
  letI := iK
  letI := cK
  have hs (x y : H) (q : H ⊗[ℂ] H) :
      ⟪v (x ⊗ₜ[ℂ] y), v q⟫_ℂ = ⟪x ⊗ₜ[ℂ] y, q⟫_ℂ := by
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero, inner_zero_right]
    | tmul x' y' =>
      rw [TensorProduct.inner_tmul]
      exact hi x y x' y'
    | add p q hp hq => simp only [map_add, inner_add_right, hp, hq]
  have hp (p q : H ⊗[ℂ] H) : ⟪v p, v q⟫_ℂ = ⟪p, q⟫_ℂ := by
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero, inner_zero_left]
    | tmul x y => exact hs x y q
    | add p p' hp hp' => simp only [map_add, inner_add_left, hp, hp']
  have hn (p : H ⊗[ℂ] H) : ‖v p‖ = ‖p‖ := (v.isometryOfInner hp).norm_map p
  let U : K →L[ℂ] K := σ (j (a ⊗ₜ[ℂ] b))
  let W : (H ⊗[ℂ] H) →L[ℂ] (H ⊗[ℂ] H) := TensorProduct.mapL (π a) (π b)
  have hact (p : H ⊗[ℂ] H) : U (v p) = v (W p) := by
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      change U (v (x ⊗ₜ[ℂ] y)) = v (TensorProduct.mapL (π a) (π b) (x ⊗ₜ[ℂ] y))
      rw [TensorProduct.mapL_tmul]
      exact ha a b x y
    | add p q hp hq => simp only [map_add, hp, hq]
  have hUpper : ‖U‖ ≤ ‖π a‖ * ‖π b‖ := by
    refine U.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    intro k
    refine hd.induction_on k
      (isClosed_le U.continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro p
    rw [hact, hn (W p), hn p]
    exact W.le_of_opNorm_le (TensorProduct.norm_mapL_le (π a) (π b)) p
  have hTest (x y : H) : ‖π a x‖ * ‖π b y‖ ≤ ‖U‖ * (‖x‖ * ‖y‖) := by
    simpa only [hact, hn, W, TensorProduct.mapL_tmul, TensorProduct.norm_tmul] using
      U.le_opNorm (v (x ⊗ₜ[ℂ] y))
  have hFirst (x : H) : ‖π a x‖ * ‖π b‖ ≤ ‖U‖ * ‖x‖ := by
    have h := ((‖π a x‖ : ℂ) • π b).opNorm_le_bound
      (M := ‖U‖ * ‖x‖) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun y => by
        rw [smul_apply, norm_smul, Complex.norm_of_nonneg (norm_nonneg (π a x)), mul_assoc]
        exact hTest x y)
    simpa only [norm_smul, Complex.norm_of_nonneg (norm_nonneg (π a x))] using h
  have hLower : ‖π a‖ * ‖π b‖ ≤ ‖U‖ := by
    have h := ((‖π b‖ : ℂ) • π a).opNorm_le_bound
      (M := ‖U‖) (norm_nonneg _) (fun x => by
        rw [smul_apply, norm_smul, Complex.norm_of_nonneg (norm_nonneg (π b)), mul_comm ‖π b‖]
        exact hFirst x)
    rw [norm_smul, Complex.norm_of_nonneg (norm_nonneg (π b)), mul_comm ‖π b‖ ‖π a‖] at h
    exact h
  have h := le_antisymm hUpper hLower
  change ‖σ (j (a ⊗ₜ[ℂ] b))‖ = ‖π a‖ * ‖π b‖ at h
  simpa only [NonUnitalStarAlgHom.norm_map σ hσ, NonUnitalStarAlgHom.norm_map π hπ] using h

section CompleteSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem solve_sub_smul (L : E →L[ℂ] E) (z : ℂ) (hz : ‖L‖ < ‖z‖) (y : E) :
    ∃ w, L w - z • w = y := by
  have hzpos : 0 < ‖z‖ := (norm_nonneg L).trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hsmall : ‖z⁻¹ • L‖ < 1 := by
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_lt_one₀ hzpos]
    exact hz
  let q := Units.oneSub (z⁻¹ • L) hsmall
  let w := (↑q⁻¹ : E →L[ℂ] E) (z⁻¹ • (-y))
  have hw : w - z⁻¹ • L w = z⁻¹ • (-y) := by
    have h := congrArg (fun f : E →L[ℂ] E => f (z⁻¹ • (-y))) (Units.mul_inv q)
    change w - z⁻¹ • L w = z⁻¹ • (-y) at h
    exact h
  have h := congrArg (fun t : E => z • t) hw
  change z • (w - z⁻¹ • L w) = z • (z⁻¹ • (-y)) at h
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul] at h
  exact ⟨w, by simpa only [neg_sub, neg_neg] using congrArg Neg.neg h⟩

private theorem range_of_limit
    (M : E →L[ℂ] E →L[ℂ] E) (T : E →ₗ[ℂ] E)
    (hm : ∀ a b, ‖M a b‖ = ‖a‖ * ‖b‖)
    (hT : ∀ a b, T (M a b) = M (T a) (T b))
    {a : ℕ → E} {b : E} (hb : b ≠ 0)
    (ha : Tendsto a atTop (𝓝 0)) (hab : Tendsto (T ∘ a) atTop (𝓝 b)) :
    ∀ x, ∃ y, M b y = T x := by
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let K : NNReal := ⟨‖b‖⁻¹, inv_nonneg.mpr (norm_nonneg b)⟩
  have hanti : AntilipschitzWith K (M b) := (M b).antilipschitz_of_bound (fun y => by
    change ‖y‖ ≤ ‖b‖⁻¹ * ‖M b y‖
    simp only [hm, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hbpos), one_mul, le_refl])
  have hclosed := hanti.isClosed_range (M b).uniformContinuous
  intro x
  suffices h : T x ∈ closure (Set.range (M b)) by
    rw [hclosed.closure_eq] at h
    exact h
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  let R : ℝ := ‖T x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let r : ℝ := min (‖b‖ / 4) (ε * ‖b‖ / (4 * R))
  have h4R : 0 < 4 * R := mul_pos (by norm_num) hR
  have hr : 0 < r :=
    lt_min (div_pos hbpos (by norm_num)) (div_pos (mul_pos hε hbpos) h4R)
  have hrc : 4 * r ≤ ‖b‖ := by
    have h : r ≤ ‖b‖ / 4 := min_le_left _ _
    linarith only [h]
  have hre : 4 * r * R ≤ ε * ‖b‖ := by
    have h : r ≤ ε * ‖b‖ / (4 * R) := min_le_right _ _
    calc
      4 * r * R = r * (4 * R) := by ring
      _ ≤ ε * ‖b‖ := (le_div_iff₀ h4R).mp h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha r hr
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp hab r hr
  let n := max N P
  have han : ‖a n‖ < r := by simpa only [dist_zero_right] using hN n (le_max_left N P)
  have hbn : ‖T (a n) - b‖ < r := by
    simpa only [Function.comp_apply, dist_eq_norm] using hP n (le_max_right N P)
  have hL : ‖M (a n)‖ < ‖(r : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hr.le]
    exact ((M (a n)).opNorm_le_bound (norm_nonneg _) (fun z => (hm (a n) z).le)).trans_lt han
  obtain ⟨w, hw⟩ := solve_sub_smul (M (a n)) (r : ℂ) hL x
  let y := T w
  have hy : M (T (a n)) y - (r : ℂ) • y = T x := by
    have h := congrArg T hw
    simpa only [map_sub, map_smul, hT, y] using h
  have hdiff : M b y - T x = M (b - T (a n)) y + (r : ℂ) • y := by
    rw [← hy, map_sub, sub_apply]
    abel
  have herr : ‖M b y - T x‖ ≤ 2 * r * ‖y‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [hm, norm_smul, Complex.norm_of_nonneg hr.le, norm_sub_rev b (T (a n))]
    have h := mul_le_mul_of_nonneg_right hbn.le (norm_nonneg y)
    nlinarith only [h]
  have hsize : ‖b‖ * ‖y‖ ≤ 2 * ‖T x‖ := by
    have h : ‖M b y‖ ≤ ‖M b y - T x‖ + ‖T x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (M b y - T x) (T x)
    rw [hm] at h
    have h' := mul_le_mul_of_nonneg_right hrc (norm_nonneg y)
    nlinarith only [h, h', herr]
  refine ⟨M b y, ⟨y, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ (norm_nonneg b)
  calc
    ‖b‖ * ‖M b y - T x‖ ≤ ‖b‖ * (2 * r * ‖y‖) :=
      mul_le_mul_of_nonneg_left herr (norm_nonneg b)
    _ = (2 * r) * (‖b‖ * ‖y‖) := by ring
    _ ≤ (2 * r) * (2 * ‖T x‖) := mul_le_mul_of_nonneg_left hsize (mul_nonneg (by norm_num) hr.le)
    _ = (4 * r) * ‖T x‖ := by ring
    _ < (4 * r) * R := mul_lt_mul_of_pos_left (by dsimp [R]; linarith) (mul_pos (by norm_num) hr)
    _ ≤ ‖b‖ * ε := by rw [mul_comm ‖b‖ ε]; exact hre

private theorem zero_limit
    (M : E →L[ℂ] E →L[ℂ] E) (T : E →ₗ[ℂ] E)
    (hm : ∀ a b, ‖M a b‖ = ‖a‖ * ‖b‖)
    (hT : ∀ a b, T (M a b) = M (T a) (T b))
    (hline : ∀ b : E, b ≠ 0 → ∀ x y, M b x = M y b → ∃ c : ℂ, c • M b b = M b x)
    {a : ℕ → E} {b : E} (ha : Tendsto a atTop (𝓝 0)) (hab : Tendsto (T ∘ a) atTop (𝓝 b)) :
    b = 0 := by
  classical
  by_contra hb
  have hleft := range_of_limit M T hm hT hb ha hab
  have hright := range_of_limit M.flip T
    (fun x y => by rw [ContinuousLinearMap.flip_apply, hm, mul_comm])
    (fun x y => hT y x) hb ha hab
  have hspan (x : E) : ∃ c : ℂ, c • M b b = T x := by
    obtain ⟨l, hl⟩ := hleft x
    obtain ⟨r, hr⟩ := hright x
    obtain ⟨c, hc⟩ := hline b hb l r (hl.trans hr.symm)
    exact ⟨c, hc.trans hl⟩
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hhalf : 0 < ‖b‖ / 2 := div_pos hbpos (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (‖b‖ / 2) hhalf
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.mp hab (‖b‖ / 2) hhalf
  let n := max N P
  have hsmall : ‖a n‖ < ‖b‖ / 2 := by
    simpa only [dist_zero_right] using hN n (le_max_left N P)
  have hnear : ‖T (a n) - b‖ < ‖b‖ / 2 := by
    simpa only [Function.comp_apply, dist_eq_norm] using hP n (le_max_right N P)
  have hlarge : ‖a n‖ < ‖T (a n)‖ := by
    have h := norm_add_le (b - T (a n)) (T (a n))
    rw [sub_add_cancel, norm_sub_rev b (T (a n))] at h
    linarith only [h, hsmall, hnear]
  let w := T (a n)
  have hw : 0 < ‖w‖ := (norm_nonneg _).trans_lt hlarge
  obtain ⟨c, hc⟩ := hspan (a n)
  change c • M b b = w at hc
  have hc0 : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    exact (norm_pos_iff.mp hw) hc.symm
  have hspan' (x : E) : ∃ d : ℂ, d • w = T x := by
    obtain ⟨d, hd⟩ := hspan x
    refine ⟨d * c⁻¹, ?_⟩
    rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, hd]
  obtain ⟨z, hz⟩ := hspan' (M (a n) (a n))
  rw [hT] at hz
  change z • w = M w w at hz
  have hzNorm : ‖z‖ = ‖w‖ := by
    have h := congrArg (fun v : E => ‖v‖) hz
    change ‖z • w‖ = ‖M w w‖ at h
    rw [norm_smul, hm] at h
    exact (mul_left_inj' (ne_of_gt hw)).mp h
  have hL : ‖M (a n)‖ < ‖z‖ := by
    rw [hzNorm]
    exact ((M (a n)).opNorm_le_bound (norm_nonneg _) (fun y => (hm (a n) y).le)).trans_lt hlarge
  obtain ⟨v, hv⟩ := solve_sub_smul (M (a n)) z hL (a n)
  obtain ⟨d, hd⟩ := hspan' v
  have hzAct : M w (T v) = z • T v := by
    rw [← hd, map_smul, ← hz, smul_comm d z]
  have hzero : (0 : E) = w := by
    have h := congrArg T hv
    change T (M (a n) v - z • v) = w at h
    rw [map_sub, map_smul, hT] at h
    change M w (T v) - z • T v = w at h
    rw [hzAct, sub_self] at h
    exact h
  exact (norm_pos_iff.mp hw) hzero.symm

end CompleteSpace

theorem main_proof :
    ∀ (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (j : (A ⊗[ℂ] A) →⋆ₙₐ[ℂ] B) (_ : IsSpatialTensorSquare A B j)
      (e : B →⋆ₙₐ[ℂ] A) (_ : Function.Bijective e) (T : A →ₗ[ℂ] A),
      (∀ a b : A, T (e (j (a ⊗ₜ[ℂ] b))) = e (j (T a ⊗ₜ[ℂ] T b))) →
      (∀ a : A, T (star a) = star (T a)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, ‖T a‖ ≤ C * ‖a‖ := by
  intro A B _ _ j hj e he T hT _
  let m : A →ₗ[ℂ] A →ₗ[ℂ] A :=
    LinearMap.mk₂ ℂ (fun a b => e (j (a ⊗ₜ[ℂ] b)))
      (fun a a' b => by simp only [TensorProduct.add_tmul, map_add])
      (fun c a b => by
        calc
          e (j ((c • a) ⊗ₜ[ℂ] b)) = e (j (c • (a ⊗ₜ[ℂ] b))) :=
            congrArg (fun p => e (j p)) (TensorProduct.smul_tmul' c a b).symm
          _ = c • e (j (a ⊗ₜ[ℂ] b)) := by simp only [map_smul])
      (fun a b b' => by simp only [TensorProduct.tmul_add, map_add])
      (fun c a b => by simp only [TensorProduct.tmul_smul, map_smul])
  have hm (a b : A) : ‖m a b‖ = ‖a‖ * ‖b‖ := by
    change ‖e (j (a ⊗ₜ[ℂ] b))‖ = _
    rw [NonUnitalStarAlgHom.norm_map e he.1, spatial_norm j hj]
  have hmBound (a b : A) : ‖m a b‖ ≤ 1 * ‖a‖ * ‖b‖ := by
    simp only [hm, one_mul, le_refl]
  let M := m.mkContinuous₂ 1 hmBound
  have hMk (a b : A) : M a b = m a b := m.mkContinuous₂_apply (C := 1) hmBound a b
  have hM (a b : A) : M a b = e (j (a ⊗ₜ[ℂ] b)) := hMk a b
  have hMn (a b : A) : ‖M a b‖ = ‖a‖ * ‖b‖ := by rw [hMk, hm]
  have hjInj : Function.Injective j := by
    unfold IsSpatialTensorSquare at hj
    exact hj.1
  have hline (b : A) (hb : b ≠ 0) (x y : A) (h : M b x = M y b) :
      ∃ c : ℂ, c • M b b = M b x := by
    have hxy : b ⊗ₜ[ℂ] x = y ⊗ₜ[ℂ] b :=
      hjInj (he.1 (by simpa only [hM] using h))
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hb
    have hx : x = f y • b := by
      have h' := congrArg (fun p : A ⊗[ℂ] A => TensorProduct.lid ℂ A (f.rTensor A p)) hxy
      simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hf, one_smul] using h'
    exact ⟨f y, by rw [← map_smul, ← hx]⟩
  have hcont : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro a x y hax hay
    have hzero : Tendsto (fun n => a n - x) atTop (𝓝 0) := by
      simpa only [sub_self] using hax.sub (tendsto_const_nhds (x := x))
    have hy : Tendsto (T ∘ (fun n => a n - x)) atTop (𝓝 (y - T x)) := by
      have hseq : (T ∘ (fun n : ℕ => a n - x)) = (fun n => T (a n) - T x) :=
        funext (fun n => T.map_sub (a n) x)
      rw [hseq]
      exact hay.sub (tendsto_const_nhds (x := T x))
    exact sub_eq_zero.mp
      (zero_limit M T hMn (fun a b => by simpa only [hM] using hT a b)
        hline hzero hy)
  let S : A →L[ℂ] A := ⟨T, hcont⟩
  exact ⟨‖S‖, norm_nonneg _, S.le_opNorm⟩

end SpatialSquareProof

theorem OMA.solution : type_of% @OMA.S_mo_237668.main := SpatialSquareProof.main_proof
