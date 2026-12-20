import OMAStatements.S_mo_130696
import Mathlib

open OMA.S_mo_130696

theorem OMA.solution : type_of% @OMA.S_mo_130696.main := by
  intro t hex
  obtain ⟨B, hB⟩ := hex
  have e1 : tensorCoeff (fun _ => (1 : ℂ)) (fun _ => t) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ))
      = fun _ => t := by
    funext z
    simp only [tensorCoeff]
    ring
  have e2 : tensorCoeff (fun _ => (1 : ℂ)) id (fun z => t - z) (fun _ => (1 : ℂ))
      = fun _ => t := by
    funext z
    simp only [tensorCoeff, id]
    ring
  have hsub : Differentiable ℂ (fun z : ℂ => t - z) := by
    first
      | fun_prop
      | exact (differentiable_const t).sub differentiable_id
  have v1 : B (fun _ => t) = 0 := by
    have h := hB (fun _ => (1 : ℂ)) (fun _ => t) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ))
      (differentiable_const _) (differentiable_const _) (differentiable_const _)
      (differentiable_const _) e1
    rw [e1] at h
    simpa [deriv_const] using h
  have v2 : B (fun _ => t) = -1 := by
    have h := hB (fun _ => (1 : ℂ)) id (fun z => t - z) (fun _ => (1 : ℂ))
      (differentiable_const _) differentiable_id hsub (differentiable_const _) e2
    rw [e2] at h
    simpa [deriv_id, deriv_const] using h
  rw [v1] at v2
  norm_num at v2
