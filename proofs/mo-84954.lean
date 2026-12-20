import OMAStatements.S_mo_84954
import Mathlib

namespace Sol

open OMA.S_mo_84954

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lineDeriv_gen {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G)
    (x a : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • a)) (fderiv ℝ f x a) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • a) := by simpa using hf.hasFDerivAt
  exact hx.comp_hasDerivAt (0 : ℝ) hl

theorem variation_eq (Γ : E → Symbols E) (x v : E) (hΓ : DifferentiableAt ℝ Γ x)
    (p q : E × E) :
    variation Γ x v p q = -(fderiv ℝ Γ x p.1 q.1 v + Γ x q.1 (p.2 - Γ x p.1 v)) := by
  have hw : HasDerivAt (fun t : ℝ => v + t • (p.2 - Γ x p.1 v)) (p.2 - Γ x p.1 v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p.2 - Γ x p.1 v)).const_add v
  have h1 : HasDerivAt (fun t : ℝ => Γ (x + t • p.1)) (fderiv ℝ Γ x p.1) 0 :=
    lineDeriv_gen Γ x p.1 hΓ
  have h4 := ((h1.clm_apply (hasDerivAt_const (0 : ℝ) q.1)).clm_apply hw).const_sub q.2
  have key : deriv (fun t : ℝ => q.2 - Γ (x + t • p.1) q.1 (v + t • (p.2 - Γ x p.1 v))) 0 = _ :=
    h4.deriv
  unfold variation
  rw [key]
  simp

theorem bracket_eq (Γ : E → Symbols E) (x v : E) (hΓ : DifferentiableAt ℝ Γ x)
    (p q : E × E) :
    bracket Γ x v p q = (0, -curvature Γ x p.1 q.1 v + Γ x p.1 q.2 - Γ x q.1 p.2) := by
  unfold bracket
  rw [variation_eq Γ x v hΓ, variation_eq Γ x v hΓ]
  unfold curvature
  simp only [map_sub]
  congr 1
  abel

theorem curvature_neg_left (Γ : E → Symbols E) (x X Y v : E) :
    curvature Γ x (-X) Y v = -curvature Γ x X Y v := by
  simp only [curvature, map_neg, ContinuousLinearMap.neg_apply]
  abel

theorem curvature_neg_right (Γ : E → Symbols E) (x X Y v : E) :
    curvature Γ x X (-Y) v = -curvature Γ x X Y v := by
  simp only [curvature, map_neg, ContinuousLinearMap.neg_apply]
  abel

theorem curvature_zero_left (Γ : E → Symbols E) (x Y v : E) :
    curvature Γ x 0 Y v = 0 := by
  simp [curvature]

theorem nij_eq (Γ : E → Symbols E) (x : E) (hΓ : DifferentiableAt ℝ Γ x)
    (hs : ∀ a b, Γ x a b = Γ x b a) (v : E) (p q : E × E) :
    nij Γ x v p q = (curvature Γ x p.2 q.1 v + curvature Γ x p.1 q.2 v,
      curvature Γ x p.1 q.1 v - curvature Γ x p.2 q.2 v) := by
  unfold nij
  rw [bracket_eq Γ x v hΓ, bracket_eq Γ x v hΓ, bracket_eq Γ x v hΓ, bracket_eq Γ x v hΓ]
  simp only [J, curvature_neg_left, curvature_neg_right, neg_neg, map_neg,
    ContinuousLinearMap.neg_apply]
  rw [hs q.1 p.1, hs q.2 p.2]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    abel
  · simp only [Prod.snd_sub]
    rw [hs p.2 q.1, hs q.2 p.1]
    abel

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_84954.main := by
  intro E _ _ Γ x hΓ hs
  constructor
  · intro h X Y v
    have h2 := congrArg Prod.snd (h v (X, 0) (Y, 0))
    rw [Sol.nij_eq Γ x hΓ hs] at h2
    simpa [Sol.curvature_zero_left] using h2
  · intro h v p q
    rw [Sol.nij_eq Γ x hΓ hs]
    simp [h]
