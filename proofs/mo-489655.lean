import OMAStatements.S_mo_489655
import Mathlib

namespace Sol

open OMA.S_mo_489655

-- Basic evaluation lemmas

theorem J_apply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E × E) :
    almostTangentJ E p = (0, p.1) := by
  simp [almostTangentJ]

theorem mem_vertical_iff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E × E) :
    p ∈ verticalSubspace E ↔ p.1 = 0 := by
  simp [verticalSubspace, tauPush]

theorem dombrowskiK_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (p : E × E) (u w : E) :
    dombrowskiK Γ p (u, w) = w + Γ p.1 u p.2 := by
  simp [dombrowskiK]

theorem KJ_apply (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : E × E →ₗ[ℝ] E)
    (hK : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E))
    (u : E) : K (0, u) = u := by
  have h := LinearMap.congr_fun hK (u, 0)
  simpa [J_apply, tauPush] using h

-- Part 1

theorem part1 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (almostTangentJ E).comp (almostTangentJ E) = 0 ∧
    LinearMap.range (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
    LinearMap.ker (almostTangentJ E : E × E →ₗ[ℝ] E × E) = verticalSubspace E ∧
    (∀ K : E × E →ₗ[ℝ] E,
      K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
      IsCompl (LinearMap.ker K) (verticalSubspace E)) ∧
    (∀ H : Submodule ℝ (E × E), IsCompl H (verticalSubspace E) →
      ∃! K : E × E →ₗ[ℝ] E,
        K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) ∧
        LinearMap.ker K = H) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun p => ?_
    simp [J_apply]
  · ext p
    rw [LinearMap.mem_range, mem_vertical_iff]
    constructor
    · rintro ⟨y, rfl⟩
      simp [J_apply]
    · intro h
      refine ⟨(p.2, 0), ?_⟩
      simp only [ContinuousLinearMap.coe_coe, J_apply]
      exact Prod.ext h.symm rfl
  · ext p
    rw [LinearMap.mem_ker, mem_vertical_iff, ContinuousLinearMap.coe_coe, J_apply]
    simp
  · intro K hK
    have hKJ := KJ_apply E K hK
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro p hpK hpV
      rw [mem_vertical_iff] at hpV
      rw [LinearMap.mem_ker] at hpK
      have hp : p = (0, p.2) := Prod.ext hpV rfl
      rw [hp, hKJ] at hpK
      exact Prod.ext hpV hpK
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      rw [Submodule.mem_sup]
      refine ⟨p - (0, K p), ?_, (0, K p), ?_, sub_add_cancel p (0, K p)⟩
      · rw [LinearMap.mem_ker, map_sub, hKJ, sub_self]
      · rw [mem_vertical_iff]
  · intro H hH
    have hV : IsCompl (verticalSubspace E) H := hH.symm
    obtain ⟨P, hPmem, hPleft, hPzero⟩ : ∃ P : E × E →ₗ[ℝ] E × E,
        (∀ p, P p ∈ verticalSubspace E) ∧ (∀ y ∈ verticalSubspace E, P y = y) ∧
        (∀ y, P y = 0 ↔ y ∈ H) :=
      ⟨Submodule.projection (verticalSubspace E) H hV, Submodule.projection_apply_mem hV,
        fun y hy => Submodule.projection_apply_of_mem_left hV hy,
        fun y => Submodule.projection_apply_eq_zero_iff hV⟩
    have hK₀J : ((LinearMap.snd ℝ E E).comp P).comp
        (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) := by
      apply LinearMap.ext
      intro p
      have hm : almostTangentJ E p ∈ verticalSubspace E := by
        rw [mem_vertical_iff, J_apply]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.snd_apply]
      rw [hPleft _ hm, J_apply]
      simp [tauPush]
    have hker : LinearMap.ker ((LinearMap.snd ℝ E E).comp P) = H := by
      ext p
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply, ← hPzero]
      constructor
      · intro h
        exact Prod.ext ((mem_vertical_iff E _).mp (hPmem p)) h
      · intro h
        simp [h]
    have huniq : ∀ K : E × E →ₗ[ℝ] E,
        K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
        LinearMap.ker K = H → K = (LinearMap.snd ℝ E E).comp P := by
      intro K hK hkerK
      have hKJ := KJ_apply E K hK
      apply LinearMap.ext
      intro p
      have hH' : p - P p ∈ H := by
        rw [← hPzero, map_sub, hPleft _ (hPmem p), sub_self]
      have h1 : K (p - P p) = 0 := by
        rw [← LinearMap.mem_ker, hkerK]
        exact hH'
      have h2 : P p = (0, (P p).2) := Prod.ext ((mem_vertical_iff E _).mp (hPmem p)) rfl
      have h3 : K (P p) = (P p).2 := by
        have h4 := hKJ (P p).2
        rwa [← h2] at h4
      rw [LinearMap.comp_apply, LinearMap.snd_apply]
      calc K p = K (p - P p) + K (P p) := by rw [← map_add, sub_add_cancel]
        _ = (P p).2 := by rw [h1, h3, zero_add]
    exact ⟨(LinearMap.snd ℝ E E).comp P, ⟨hK₀J, hker⟩,
      fun K hK => huniq K hK.1 hK.2⟩

-- Part 2

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (p W : E × E) :
    (dombrowskiK Γ p).comp (almostTangentJ E) = tauPush E ∧
    tauPush E (vertLift X p) = 0 ∧
    dombrowskiK Γ p (vertLift X p) = X p.1 ∧
    tauPush E (horizLift Γ X p) = X p.1 ∧
    dombrowskiK Γ p (horizLift Γ X p) = 0 ∧
    W = horizLift Γ (fun _ => tauPush E W) p + vertLift (fun _ => dombrowskiK Γ p W) p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun q => ?_
    rw [ContinuousLinearMap.comp_apply, J_apply, dombrowskiK_apply]
    simp [tauPush]
  · simp [tauPush, vertLift]
  · rw [vertLift, dombrowskiK_apply]
    simp
  · simp [tauPush, horizLift]
  · rw [horizLift, dombrowskiK_apply]
    simp
  · obtain ⟨a, b⟩ := W
    rw [dombrowskiK_apply]
    have ht : tauPush E (a, b) = a := by simp [tauPush]
    rw [ht]
    simp only [horizLift, vertLift, Prod.mk_add_mk, add_zero]
    congr 1
    abel

-- Part 3

theorem dombrowskiK_part3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ × ℝ → E) (hγ : ContDiffAt ℝ 2 γ (0, 0))
    (hsym : ∀ u w : E, Γ (γ (0, 0)) u w = Γ (γ (0, 0)) w u) :
    fderiv ℝ (fun st => fderiv ℝ γ st (1, 0)) (0, 0) (0, 1) +
        Γ (γ (0, 0)) (fderiv ℝ γ (0, 0) (0, 1)) (fderiv ℝ γ (0, 0) (1, 0)) =
      dombrowskiK Γ (γ (0, 0), fderiv ℝ γ (0, 0) (0, 1))
        (fderiv ℝ γ (0, 0) (1, 0), fderiv ℝ (fun st => fderiv ℝ γ st (0, 1)) (0, 0) (1, 0)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ γ) (0, 0) :=
    (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ γ (0, 0) := hγ.isSymmSndFDerivAt (by simp)
  have hpart : ∀ w h : ℝ × ℝ, fderiv ℝ (fun st => fderiv ℝ γ st w) (0, 0) h =
      fderiv ℝ (fderiv ℝ γ) (0, 0) h w := by
    intro w h
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  simp only [dombrowskiK_apply]
  rw [hpart (1, 0) (0, 1), hpart (0, 1) (1, 0), hsymm (0, 1) (1, 0), hsym]

-- Part 4: derivative formulas

theorem fderiv_vertLift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : E → E) (x v : E) (hY : DifferentiableAt ℝ Y x) (a b : E) :
    fderiv ℝ (vertLift Y) (x, v) (a, b) = (0, fderiv ℝ Y x a) := by
  have h : HasFDerivAt (vertLift Y)
      ((0 : E × E →L[ℝ] E).prod ((fderiv ℝ Y x).comp (ContinuousLinearMap.fst ℝ E E))) (x, v) :=
    (hasFDerivAt_const (0 : E) (x, v)).prodMk (hY.hasFDerivAt.comp (x, v) hasFDerivAt_fst)
  rw [h.fderiv]
  simp

theorem fderiv_horizLift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (a b : E) :
    fderiv ℝ (horizLift Γ X) (x, v) (a, b) =
      (fderiv ℝ X x a, -(fderiv ℝ Γ x a (X x) v + Γ x (fderiv ℝ X x a) v + Γ x (X x) b)) := by
  have hfst : HasFDerivAt (Prod.fst : E × E → E) (ContinuousLinearMap.fst ℝ E E) (x, v) :=
    hasFDerivAt_fst
  have hX1 := (hX.hasFDerivAt : HasFDerivAt X (fderiv ℝ X x) (Prod.fst (x, v))).comp (x, v) hfst
  have hc := hΓ.hasFDerivAt.clm_apply hX.hasFDerivAt
  have hc1 := (hc : HasFDerivAt (fun y => Γ y (X y)) _ (Prod.fst (x, v))).comp (x, v) hfst
  have h2 := hc1.clm_apply (hasFDerivAt_snd (p := (x, v)))
  have h3 := hX1.prodMk h2.neg
  have h4 : HasFDerivAt (horizLift Γ X) _ (x, v) := h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply]
  rw [Prod.mk.injEq]
  exact ⟨rfl, by abel⟩

theorem fderiv_covDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x) (h : E) :
    fderiv ℝ (covDeriv Γ Y Z) x h =
      fderiv ℝ (fderiv ℝ Z) x h (Y x) + fderiv ℝ Z x (fderiv ℝ Y x h) +
        (fderiv ℝ Γ x h (Y x) (Z x) + Γ x (fderiv ℝ Y x h) (Z x) +
          Γ x (Y x) (fderiv ℝ Z x h)) := by
  have h1 := (hZ'.hasFDerivAt.clm_apply hY.hasFDerivAt).add
    ((hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt)
  have h2 : HasFDerivAt (covDeriv Γ Y Z) _ x := h1
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

theorem covDeriv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X W : E → E) (x : E) :
    covDeriv Γ X W x = fderiv ℝ W x (X x) + Γ x (X x) (W x) := rfl

theorem riemann_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) :
    riemannCurv Γ X Y Z x = fderiv ℝ Γ x (X x) (Y x) (Z x) - fderiv ℝ Γ x (Y x) (X x) (Z x) +
      Γ x (X x) (Γ x (Y x) (Z x)) - Γ x (Y x) (Γ x (X x) (Z x)) := by
  have hZd : DifferentiableAt ℝ Z x := hZ.differentiableAt two_ne_zero
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ Z x := hZ.isSymmSndFDerivAt (by simp)
  have e1 := fderiv_covDeriv Γ Y Z x hΓ hY hZd hZ' (X x)
  have e2 := fderiv_covDeriv Γ X Z x hΓ hX hZd hZ' (Y x)
  have e3 := hsymm (X x) (Y x)
  unfold riemannCurv
  rw [covDeriv_apply Γ X (covDeriv Γ Y Z) x, covDeriv_apply Γ Y (covDeriv Γ X Z) x, e1, e2,
    covDeriv_apply Γ Y Z x, covDeriv_apply Γ X Z x, covDeriv_apply Γ (lieBracket X Y) Z x, e3]
  simp only [lieBracket, map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  abel

theorem part4 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y Z : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) (hv : Z x = v) :
    lieBracket (vertLift X) (vertLift Y) (x, v) = 0 ∧
    tauPush E (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) = lieBracket X Y x ∧
    lieBracket (horizLift Γ X) (vertLift Y) (x, v) = vertLift (covDeriv Γ X Y) (x, v) ∧
    dombrowskiK Γ (x, v) (lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v)) =
      -riemannCurv Γ X Y Z x ∧
    lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
      horizLift Γ (lieBracket X Y) (x, v) - vertLift (riemannCurv Γ X Y Z) (x, v) := by
  have hbr : lieBracket (horizLift Γ X) (horizLift Γ Y) (x, v) =
      (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x),
        -(fderiv ℝ Γ x (X x) (Y x) v + Γ x (fderiv ℝ Y x (X x)) v + Γ x (Y x) (-Γ x (X x) v)) -
        -(fderiv ℝ Γ x (Y x) (X x) v + Γ x (fderiv ℝ X x (Y x)) v +
          Γ x (X x) (-Γ x (Y x) v))) := by
    show fderiv ℝ (horizLift Γ Y) (x, v) (X x, -Γ x (X x) v) -
      fderiv ℝ (horizLift Γ X) (x, v) (Y x, -Γ x (Y x) v) = _
    rw [fderiv_horizLift Γ Y x v hΓ hY, fderiv_horizLift Γ X x v hΓ hX, Prod.mk_sub_mk]
  have hR := riemann_eq Γ X Y Z x hΓ hX hY hZ
  rw [hv] at hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show fderiv ℝ (vertLift Y) (x, v) (0, X x) - fderiv ℝ (vertLift X) (x, v) (0, Y x) = 0
    rw [fderiv_vertLift Y x v hY, fderiv_vertLift X x v hX]
    simp
  · rw [hbr]
    simp [tauPush, lieBracket]
  · show fderiv ℝ (vertLift Y) (x, v) (X x, -Γ x (X x) v) -
      fderiv ℝ (horizLift Γ X) (x, v) (0, Y x) = (0, covDeriv Γ X Y x)
    rw [fderiv_vertLift Y x v hY, fderiv_horizLift Γ X x v hΓ hX]
    simp [covDeriv]
  · rw [hbr, hR, dombrowskiK_apply]
    simp only [map_add, map_sub, map_neg, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    abel
  · rw [hbr]
    simp only [horizLift, vertLift, lieBracket, Prod.mk_sub_mk, hR]
    rw [Prod.mk.injEq]
    refine ⟨by abel, ?_⟩
    simp only [map_add, map_sub, map_neg, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
    abel

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_489655.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _
    exact Sol.part1 E
  · intro E _ _ Γ X p W
    exact Sol.part2 E Γ X p W
  · intro E _ _ Γ γ hγ hsym
    exact Sol.dombrowskiK_part3 Γ γ hγ hsym
  · intro E _ _ Γ X Y Z x v hΓ hX hY hZ hv
    exact Sol.part4 E Γ X Y Z x v hΓ hX hY hZ hv
