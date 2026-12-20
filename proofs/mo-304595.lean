import OMAStatements.S_mo_304595
import Mathlib

namespace Sol

open OMA.S_mo_304595

theorem toric_ne_zero {n : ℕ} {x : Fin n → ℂ} (hx : toric n x) (i : Fin n) : x i ≠ 0 := by
  unfold toric at hx
  exact hx.1 i

theorem affine_of_lift {n : ℕ} (x z : Fin n → ℂ) (hx : toric n x)
    (hz : ∀ i, Complex.exp (z i) = x i) : affine n z := by
  unfold toric at hx
  unfold affine
  intro i j hij m
  refine And.intro (fun heq => ?_) (fun heq => ?_)
  · apply (hx.2 i j hij).1
    rw [← hz i, ← hz j]
    exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, heq⟩
  · apply (hx.2 i j hij).2
    rw [← hz i, ← hz j, ← Complex.exp_add]
    exact Complex.exp_eq_one_iff.mpr ⟨m, heq⟩

theorem toric_exp {n : ℕ} (w : Fin n → ℂ) (hw : affine n w) :
    toric n (fun i => Complex.exp (w i)) := by
  unfold affine at hw
  unfold toric
  refine And.intro (fun i => Complex.exp_ne_zero (w i)) (fun i j hij => And.intro ?_ ?_)
  · intro heq
    have h' : Complex.exp (w i) = Complex.exp (w j) := heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h'
    exact (hw i j hij m).1 hm
  · intro heq
    have h' : Complex.exp (w i + w j) = 1 := by
      rw [Complex.exp_add]
      exact heq
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h'
    exact (hw i j hij m).2 hm

end Sol

open OMA.S_mo_304595 in
theorem OMA.solution : type_of% @OMA.S_mo_304595.main := by
  intro n hyp A _ _ _ f hf hfx
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  have hlift : ∀ i : Fin n, ∃ F : C(A, ℂ), ∀ a, Complex.exp (F a) = f a i := by
    intro i
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨fun a => f a i, (continuous_apply i).comp hf⟩ : C(A, ℂ)) (a₀ := a₀)
      (e₀ := Complex.log (f a₀ i)) (Complex.exp_log (Sol.toric_ne_zero (hfx a₀) i))
      (fun a => Set.mem_compl_singleton_iff.mpr (Sol.toric_ne_zero (hfx a) i))
    exact ⟨F, fun a => congrFun hF a⟩
  choose F hF using hlift
  have hz : Continuous (fun a i => F i a) := continuous_pi fun i => (F i).continuous
  have hzaff : ∀ a, affine n ((fun a i => F i a) a) := fun a =>
    Sol.affine_of_lift (f a) (fun i => F i a) (hfx a) (fun i => hF i a)
  obtain ⟨H, c, hH, h0, h1, hHaff⟩ := hyp A (fun a i => F i a) hz hzaff
  refine ⟨fun p i => Complex.exp (H p i), fun i => Complex.exp (c i), ?_, ?_, ?_, ?_⟩
  · first
    | exact continuous_pi fun i => Complex.continuous_exp.comp ((continuous_apply i).comp hH)
    | fun_prop
  · intro x
    have hx0 := h0 x
    funext i
    show Complex.exp (H (0, x) i) = f x i
    rw [hx0]
    exact hF i x
  · intro x
    have hx1 := h1 x
    funext i
    show Complex.exp (H (1, x) i) = Complex.exp (c i)
    rw [hx1]
  · intro p
    exact Sol.toric_exp (H p) (hHaff p)
