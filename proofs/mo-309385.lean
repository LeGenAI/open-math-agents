import OMAStatements.S_mo_309385
import Mathlib

open Filter Topology

namespace Sol

theorem deriv_lim_atTop {g g' : ℝ → ℝ} {a L : ℝ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (ha : Tendsto g atTop (𝓝 a)) (hL : Tendsto g' atTop (𝓝 L)) : L = 0 := by
  have hmvt : ∀ t : ℝ, ∃ ξ ∈ Set.Ioo t (t + 1), g' ξ = (g (t + 1) - g t) / ((t + 1) - t) :=
    fun t => exists_hasDerivAt_eq_slope g g' (by linarith)
      (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  choose ξ hξ hξeq using hmvt
  have hξt : Tendsto ξ atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun t ht => by linarith [(hξ t).1]
  have h1 : Tendsto (fun t => g' (ξ t)) atTop (𝓝 L) := hL.comp hξt
  have hs : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun t ht => by linarith
  have h2 : Tendsto (fun t => g (t + 1) - g t) atTop (𝓝 (a - a)) := (ha.comp hs).sub ha
  have h3 : (fun t => g' (ξ t)) = fun t => g (t + 1) - g t := by
    funext t
    rw [hξeq t]
    have e : t + 1 - t = 1 := by ring
    rw [e, div_one]
  rw [h3] at h1
  have := tendsto_nhds_unique h1 h2
  linarith

theorem deriv_lim_atBot {g g' : ℝ → ℝ} {a L : ℝ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (ha : Tendsto g atBot (𝓝 a)) (hL : Tendsto g' atBot (𝓝 L)) : L = 0 := by
  have hmvt : ∀ t : ℝ, ∃ ξ ∈ Set.Ioo t (t + 1), g' ξ = (g (t + 1) - g t) / ((t + 1) - t) :=
    fun t => exists_hasDerivAt_eq_slope g g' (by linarith)
      (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  choose ξ hξ hξeq using hmvt
  have hξt : Tendsto ξ atBot atBot :=
    tendsto_atBot.2 fun b => (eventually_le_atBot (b - 1)).mono fun t ht => by
      linarith [(hξ t).2]
  have h1 : Tendsto (fun t => g' (ξ t)) atBot (𝓝 L) := hL.comp hξt
  have hs : Tendsto (fun t : ℝ => t + 1) atBot atBot :=
    tendsto_atBot.2 fun b => (eventually_le_atBot (b - 1)).mono fun t ht => by linarith
  have h2 : Tendsto (fun t => g (t + 1) - g t) atBot (𝓝 (a - a)) := (ha.comp hs).sub ha
  have h3 : (fun t => g' (ξ t)) = fun t => g (t + 1) - g t := by
    funext t
    rw [hξeq t]
    have e : t + 1 - t = 1 := by ring
    rw [e, div_one]
  rw [h3] at h1
  have := tendsto_nhds_unique h1 h2
  linarith

theorem system_part (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ) (u v w : ℝ → Fin n → ℝ)
    (hC : Continuous C) (hD : Continuous D) (hR : Continuous R)
    (h : OMA.S_mo_309385.SystemFront n C D R c uL uR u v w) : R uL = 0 ∧ R uR = 0 := by
  unfold OMA.S_mo_309385.SystemFront at h
  obtain ⟨_, hg, heq, huL, huR, hvL, hvR⟩ := h
  have hmv : Continuous
      (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => Matrix.mulVec p.1 p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hw : ∀ s, w s = -(c • v s + Matrix.mulVec (C (u s)) (v s) + R (u s)) := by
    intro s
    funext i
    have := congrFun (heq s) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply]
      at this ⊢
    linarith
  have key : ∀ (l : Filter ℝ) (u0 : Fin n → ℝ), Tendsto u l (𝓝 u0) → Tendsto v l (𝓝 0) →
      Tendsto (fun s => Matrix.mulVec (D (u s)) (v s)) l (𝓝 0) ∧
      Tendsto w l (𝓝 (-(R u0))) := by
    intro l u0 hu0 hv0
    have h1 : Tendsto (fun s => Matrix.mulVec (D (u s)) (v s)) l
        (𝓝 (Matrix.mulVec (D u0) 0)) :=
      (hmv.tendsto (D u0, 0)).comp (((hD.tendsto u0).comp hu0).prodMk_nhds hv0)
    have h2 : Tendsto (fun s => Matrix.mulVec (C (u s)) (v s)) l
        (𝓝 (Matrix.mulVec (C u0) 0)) :=
      (hmv.tendsto (C u0, 0)).comp (((hC.tendsto u0).comp hu0).prodMk_nhds hv0)
    have h3 : Tendsto (fun s => R (u s)) l (𝓝 (R u0)) := (hR.tendsto u0).comp hu0
    have h4 := ((hv0.const_smul c).add h2).add h3
    have e : c • (0 : Fin n → ℝ) + Matrix.mulVec (C u0) 0 + R u0 = R u0 := by simp
    rw [e] at h4
    have e2 : Matrix.mulVec (D u0) (0 : Fin n → ℝ) = 0 := by simp
    rw [e2] at h1
    exact ⟨h1, h4.neg.congr (fun s => (hw s).symm)⟩
  obtain ⟨hDvL, hwL⟩ := key atBot uL huL hvL
  obtain ⟨hDvR, hwR⟩ := key atTop uR huR hvR
  have hgi : ∀ i θ, HasDerivAt (fun s => Matrix.mulVec (D (u s)) (v s) i) (w θ i) θ :=
    fun i θ => hasDerivAt_pi.1 (hg θ) i
  constructor
  · funext i
    have := deriv_lim_atBot (hgi i) (tendsto_pi_nhds.1 hDvL i) (tendsto_pi_nhds.1 hwL i)
    simpa using this
  · funext i
    have := deriv_lim_atTop (hgi i) (tendsto_pi_nhds.1 hDvR i) (tendsto_pi_nhds.1 hwR i)
    simpa using this

theorem lt_of_deriv {G G' : ℝ → ℝ} {a b θ0 : ℝ} (hG : ∀ θ, HasDerivAt G (G' θ) θ)
    (hnn : ∀ θ, 0 ≤ G' θ) (hpos : 0 < G' θ0) (ha : Tendsto G atBot (𝓝 a))
    (hb : Tendsto G atTop (𝓝 b)) : a < b := by
  have hmono : Monotone G := monotone_of_hasDerivAt_nonneg hG hnn
  have h1 : a ≤ G (θ0 - 1) := hmono.le_of_tendsto ha (θ0 - 1)
  have h2 : G (θ0 + 1) ≤ b := hmono.ge_of_tendsto hb (θ0 + 1)
  have h3 : G (θ0 - 1) < G (θ0 + 1) := by
    by_contra hcon
    push_neg at hcon
    have hloc : G =ᶠ[𝓝 θ0] fun _ => G θ0 := by
      have hI : Set.Ioo (θ0 - 1) (θ0 + 1) ∈ 𝓝 θ0 := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hI] with x hx
      show G x = G θ0
      have e1 := hmono (show θ0 - 1 ≤ x from hx.1.le)
      have e2 := hmono (show x ≤ θ0 + 1 from hx.2.le)
      have e3 := hmono (show θ0 - 1 ≤ θ0 by linarith)
      have e4 := hmono (show θ0 ≤ θ0 + 1 by linarith)
      linarith
    have hd0 : HasDerivAt G 0 θ0 := (hasDerivAt_const θ0 (G θ0)).congr_of_eventuallyEq hloc
    have := (hG θ0).unique hd0
    linarith
  linarith

theorem energy_sign {E V : ℝ → ℝ} {s I θ0 : ℝ} (hE : ∀ θ, HasDerivAt E (s * (V θ * V θ)) θ)
    (ha : Tendsto E atBot (𝓝 0)) (hb : Tendsto E atTop (𝓝 I)) (hV : V θ0 ≠ 0) :
    (s = 0 → I = 0) ∧ (s ≠ 0 → 0 < s * I) := by
  constructor
  · intro hs
    have hc : ∀ x, E x = E 0 := fun x =>
      is_const_of_deriv_eq_zero (fun y => (hE y).differentiableAt)
        (fun y => by rw [(hE y).deriv, hs, zero_mul]) x 0
    have h1 : Tendsto (fun _ : ℝ => E 0) atBot (𝓝 0) := ha.congr hc
    have h2 : Tendsto (fun _ : ℝ => E 0) atTop (𝓝 I) := hb.congr hc
    have e1 : E 0 = 0 := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 : E 0 = I := tendsto_nhds_unique tendsto_const_nhds h2
    linarith
  · intro hs
    have hG : ∀ θ, HasDerivAt (fun t => s * E t) (s * (s * (V θ * V θ))) θ :=
      fun θ => (hE θ).const_mul s
    have hnn : ∀ θ, 0 ≤ s * (s * (V θ * V θ)) := fun θ => by
      have e : s * (s * (V θ * V θ)) = (s * V θ) * (s * V θ) := by ring
      rw [e]
      exact mul_self_nonneg _
    have hpos : 0 < s * (s * (V θ0 * V θ0)) := by
      have e : s * (s * (V θ0 * V θ0)) = (s * V θ0) * (s * V θ0) := by ring
      rw [e]
      exact mul_self_pos.2 (mul_ne_zero hs hV)
    have := lt_of_deriv hG hnn hpos (ha.const_mul s) (hb.const_mul s)
    rw [mul_zero] at this
    exact this

noncomputable def prim (f : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, f t

theorem scalar_part (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ)
    (hd : 0 < d) (hf : Continuous f) (hne : uL ≠ uR)
    (h : OMA.S_mo_309385.Front κ d c f uL uR U V W) :
    f uL = 0 ∧ f uR = 0 ∧
      (0 < c + κ ↔ 0 < ∫ t in uL..uR, f t) ∧
      (c + κ = 0 ↔ ∫ t in uL..uR, f t = 0) ∧
      (c + κ < 0 ↔ ∫ t in uL..uR, f t < 0) := by
  unfold OMA.S_mo_309385.Front at h
  obtain ⟨hU, hV, heq, hUL, hUR, hVL, hVR⟩ := h
  have hW : ∀ θ, W θ = ((c + κ) * V θ - f (U θ)) / d := by
    intro θ
    rw [eq_div_iff hd.ne']
    have := heq θ
    linear_combination -this
  have hWf : W = fun θ => ((c + κ) * V θ - f (U θ)) / d := funext hW
  have hfL : f uL = 0 := by
    have hlim : Tendsto W atBot (𝓝 (((c + κ) * 0 - f uL) / d)) := by
      rw [hWf]
      exact ((hVL.const_mul (c + κ)).sub ((hf.tendsto uL).comp hUL)).div_const d
    have h0 := deriv_lim_atBot hV hVL hlim
    rcases div_eq_zero_iff.mp h0 with h | h
    · linarith
    · linarith
  have hfR : f uR = 0 := by
    have hlim : Tendsto W atTop (𝓝 (((c + κ) * 0 - f uR) / d)) := by
      rw [hWf]
      exact ((hVR.const_mul (c + κ)).sub ((hf.tendsto uR).comp hUR)).div_const d
    have h0 := deriv_lim_atTop hV hVR hlim
    rcases div_eq_zero_iff.mp h0 with h | h
    · linarith
    · linarith
  have hFd : ∀ x, HasDerivAt (prim f uL) (f x) x :=
    fun x => (hf.integral_hasStrictDerivAt uL x).hasDerivAt
  have hFc : Continuous (prim f uL) :=
    continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  have hE : ∀ θ, HasDerivAt (fun t => prim f uL (U t) + d / 2 * (V t * V t))
      ((c + κ) * (V θ * V θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun t => prim f uL (U t)) (f (U θ) * V θ) θ :=
      (hFd (U θ)).comp θ (hU θ)
    have h2 : HasDerivAt (fun t => d / 2 * (V t * V t)) (d / 2 * (W θ * V θ + V θ * W θ)) θ :=
      ((hV θ).mul (hV θ)).const_mul (d / 2)
    have h3 : HasDerivAt (fun t => prim f uL (U t) + d / 2 * (V t * V t))
        (f (U θ) * V θ + d / 2 * (W θ * V θ + V θ * W θ)) θ := h1.add h2
    have e : (c + κ) * (V θ * V θ) = f (U θ) * V θ + d / 2 * (W θ * V θ + V θ * W θ) := by
      have := heq θ
      linear_combination V θ * this
    rw [e]
    exact h3
  have ha : Tendsto (fun t => prim f uL (U t) + d / 2 * (V t * V t)) atBot (𝓝 0) := by
    have h1 := ((hFc.tendsto uL).comp hUL).add ((hVL.mul hVL).const_mul (d / 2))
    have e : prim f uL uL + d / 2 * ((0 : ℝ) * 0) = 0 := by simp [prim]
    rw [e] at h1
    exact h1
  have hb : Tendsto (fun t => prim f uL (U t) + d / 2 * (V t * V t)) atTop
      (𝓝 (∫ t in uL..uR, f t)) := by
    have h1 := ((hFc.tendsto uR).comp hUR).add ((hVR.mul hVR).const_mul (d / 2))
    have e : prim f uL uR + d / 2 * ((0 : ℝ) * 0) = ∫ t in uL..uR, f t := by simp [prim]
    rw [e] at h1
    exact h1
  have hV0 : ∃ θ0, V θ0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hc : ∀ x, U x = U 0 := fun x =>
      is_const_of_deriv_eq_zero (fun y => (hU y).differentiableAt)
        (fun y => by rw [(hU y).deriv, hcon y]) x 0
    have h1 : Tendsto (fun _ : ℝ => U 0) atBot (𝓝 uL) := hUL.congr hc
    have h2 : Tendsto (fun _ : ℝ => U 0) atTop (𝓝 uR) := hUR.congr hc
    have e1 : U 0 = uL := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 : U 0 = uR := tendsto_nhds_unique tendsto_const_nhds h2
    exact hne (e1.symm.trans e2)
  obtain ⟨θ0, hθ0⟩ := hV0
  obtain ⟨hz, hnz⟩ := energy_sign hE ha hb hθ0
  have hpos : 0 < c + κ → 0 < ∫ t in uL..uR, f t := fun hs => by
    have := hnz hs.ne'
    nlinarith
  have hneg : c + κ < 0 → ∫ t in uL..uR, f t < 0 := fun hs => by
    have := hnz hs.ne
    nlinarith
  refine ⟨hfL, hfR, ?_, ?_, ?_⟩
  · constructor
    · exact hpos
    · intro hI
      rcases lt_trichotomy (c + κ) 0 with hs | hs | hs
      · linarith [hneg hs]
      · linarith [hz hs]
      · exact hs
  · constructor
    · exact hz
    · intro hI
      rcases lt_trichotomy (c + κ) 0 with hs | hs | hs
      · linarith [hneg hs]
      · exact hs
      · linarith [hpos hs]
  · constructor
    · exact hneg
    · intro hI
      rcases lt_trichotomy (c + κ) 0 with hs | hs | hs
      · exact hs
      · linarith [hz hs]
      · linarith [hpos hs]

noncomputable def kk : ℝ := Real.sqrt 2 / 2

noncomputable def lg (θ : ℝ) : ℝ := (1 + Real.exp (-(kk * θ)))⁻¹

noncomputable def lgV (θ : ℝ) : ℝ := kk * (lg θ * (1 - lg θ))

noncomputable def lgW (θ : ℝ) : ℝ := kk * (lgV θ * (1 - lg θ) + lg θ * (-lgV θ))

theorem kk_pos : 0 < kk := by
  unfold kk
  positivity

theorem lg_deriv (θ : ℝ) : HasDerivAt lg (lgV θ) θ := by
  have h1 : HasDerivAt (fun y => 1 + Real.exp (-(kk * y)))
      (Real.exp (-(kk * θ)) * (-(kk * 1))) θ :=
    (((hasDerivAt_id' θ).const_mul kk).neg.exp).const_add 1
  have hpos : (1 + Real.exp (-(kk * θ))) ≠ 0 := by positivity
  have h2 : HasDerivAt lg (-(Real.exp (-(kk * θ)) * (-(kk * 1))) /
      (1 + Real.exp (-(kk * θ))) ^ 2) θ := h1.inv hpos
  have hL : (1 + Real.exp (-(kk * θ))) * (1 + Real.exp (-(kk * θ)))⁻¹ = 1 :=
    mul_inv_cancel₀ hpos
  have e : lgV θ = -(Real.exp (-(kk * θ)) * (-(kk * 1))) /
      (1 + Real.exp (-(kk * θ))) ^ 2 := by
    simp only [lgV, lg]
    rw [div_eq_mul_inv, ← inv_pow]
    linear_combination (-kk * (1 + Real.exp (-(kk * θ)))⁻¹) * hL
  rw [e]
  exact h2

theorem lgV_deriv (θ : ℝ) : HasDerivAt lgV (lgW θ) θ := by
  have h : HasDerivAt (fun t => kk * (lg t * (1 - lg t)))
      (kk * (lgV θ * (1 - lg θ) + lg θ * (-lgV θ))) θ :=
    ((lg_deriv θ).mul ((lg_deriv θ).const_sub 1)).const_mul kk
  exact h

theorem lg_atBot : Tendsto lg atBot (𝓝 0) := by
  have h1 : Tendsto (fun θ => -(kk * θ)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot kk_pos)
  have h2 : Tendsto (fun θ => 1 + Real.exp (-(kk * θ))) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp h1)
  exact tendsto_inv_atTop_zero.comp h2

theorem lg_atTop : Tendsto lg atTop (𝓝 1) := by
  have h1 : Tendsto (fun θ => -(kk * θ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop kk_pos)
  have h2 : Tendsto (fun θ => 1 + Real.exp (-(kk * θ))) atTop (𝓝 (1 + 0)) :=
    (Real.tendsto_exp_atBot.comp h1).const_add 1
  have h3 := h2.inv₀ (by norm_num)
  have e : ((1 : ℝ) + 0)⁻¹ = 1 := by norm_num
  rw [e] at h3
  exact h3

theorem lgV_atBot : Tendsto lgV atBot (𝓝 0) := by
  have h := (lg_atBot.mul (lg_atBot.const_sub 1)).const_mul kk
  have e : kk * ((0 : ℝ) * (1 - 0)) = 0 := by ring
  rw [e] at h
  exact h

theorem lgV_atTop : Tendsto lgV atTop (𝓝 0) := by
  have h := (lg_atTop.mul (lg_atTop.const_sub 1)).const_mul kk
  have e : kk * ((1 : ℝ) * (1 - 1)) = 0 := by ring
  rw [e] at h
  exact h

theorem front_lg (a κ : ℝ) :
    OMA.S_mo_309385.Front κ 1 (Real.sqrt 2 * (1 / 2 - a) - κ) (OMA.S_mo_309385.cubic a) 0 1
      lg lgV lgW := by
  unfold OMA.S_mo_309385.Front
  refine ⟨lg_deriv, lgV_deriv, ?_, lg_atBot, lg_atTop, lgV_atBot, lgV_atTop⟩
  intro θ
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [lgW, lgV, kk, OMA.S_mo_309385.cubic]
  linear_combination ((1 / 2) * (1 / 2 - a) * lg θ * (1 - lg θ)
    - (1 / 4) * lg θ * (1 - lg θ) * (1 - 2 * lg θ)) * h2

theorem cubic_cont (a : ℝ) : Continuous (OMA.S_mo_309385.cubic a) := by
  show Continuous (fun u : ℝ => u * (1 - u) * (u - a))
  fun_prop

noncomputable def antider (a s : ℝ) : ℝ :=
  -(s * s * s * s) / 4 + (1 + a) * (s * s * s) / 3 - a * (s * s) / 2

theorem antider_deriv (a x : ℝ) :
    HasDerivAt (antider a) (OMA.S_mo_309385.cubic a x) x := by
  have h1 : HasDerivAt (fun s : ℝ => s) 1 x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun s : ℝ => s * s) (1 * x + x * 1) x := h1.mul h1
  have h3 : HasDerivAt (fun s : ℝ => s * s * s) ((1 * x + x * 1) * x + x * x * 1) x :=
    h2.mul h1
  have h4 : HasDerivAt (fun s : ℝ => s * s * s * s)
      (((1 * x + x * 1) * x + x * x * 1) * x + x * x * x * 1) x := h3.mul h1
  have h5 := ((h4.neg.div_const 4).add ((h3.const_mul (1 + a)).div_const 3)).sub
    ((h2.const_mul a).div_const 2)
  exact h5.congr_deriv (by simp only [OMA.S_mo_309385.cubic]; ring)

theorem cubic_integral (a : ℝ) :
    ∫ s in (0 : ℝ)..1, OMA.S_mo_309385.cubic a s = (1 - 2 * a) / 12 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => antider_deriv a x)
    ((cubic_cont a).intervalIntegrable 0 1)]
  simp only [antider]
  ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_309385.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n C D R c uL uR u v w hC hD hR h
    exact Sol.system_part n C D R c uL uR u v w hC hD hR h
  · intro κ d c f uL uR U V W hd hf hne h
    exact Sol.scalar_part κ d c f uL uR U V W hd hf hne h
  · intro a κ
    exact ⟨Sol.lg, Sol.lgV, Sol.lgW, Sol.front_lg a κ⟩
  · intro a κ
    constructor
    · rintro ⟨c, U, V, W, hc, hF⟩
      have h := (Sol.scalar_part κ 1 c _ 0 1 U V W one_pos (Sol.cubic_cont a) zero_ne_one
        hF).2.2.1
      rw [Sol.cubic_integral] at h
      have := h.1 hc
      linarith
    · intro ha
      refine ⟨Real.sqrt 2 * (1 / 2 - a) - κ, Sol.lg, Sol.lgV, Sol.lgW, ?_, Sol.front_lg a κ⟩
      have h1 : 0 < Real.sqrt 2 := by positivity
      have h2 : 0 < 1 / 2 - a := by linarith
      have h3 := mul_pos h1 h2
      linarith
