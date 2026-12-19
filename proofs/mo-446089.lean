import OMAStatements.S_mo_446089
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

namespace Sol

open OMA.S_mo_446089

theorem shear_add {g : Nat} (γ : SurfHom g) (x y : BundleHom g) :
    pushShear γ (bundleAdd x y) = bundleAdd (pushShear γ x) (pushShear γ y) := by
  refine Prod.ext rfl (funext fun i => ?_)
  show x.2 i + y.2 i + (x.1 + y.1) * γ i = (x.2 i + x.1 * γ i) + (y.2 i + y.1 * γ i)
  ring

theorem shear_inv_left {g : Nat} (γ : SurfHom g) (x : BundleHom g) :
    pushShear (fun i => -γ i) (pushShear γ x) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  show x.2 i + x.1 * γ i + x.1 * -γ i = x.2 i
  ring

theorem shear_inv_right {g : Nat} (γ : SurfHom g) (x : BundleHom g) :
    pushShear γ (pushShear (fun i => -γ i) x) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  show x.2 i + x.1 * -γ i + x.1 * γ i = x.2 i
  ring

theorem shear_euler (g : Nat) (γ : SurfHom g) :
    pushShear (fun i => -γ i) (trivVerticalEuler g) =
      (2 - 2 * (g : Int), fun i => (2 * (g : Int) - 2) * γ i) := by
  refine Prod.ext rfl (funext fun i => ?_)
  show (0 : Int) + (2 - 2 * (g : Int)) * -γ i = (2 * (g : Int) - 2) * γ i
  ring

theorem shear_nonpure (g : Nat) (hg : 1 < g) :
    ∃ γ : SurfHom g, pushShear (fun i => -γ i) (trivVerticalEuler g) ≠ trivVerticalEuler g := by
  refine ⟨fun _ => 1, fun h => ?_⟩
  have h2 := congrArg (fun p : BundleHom g => p.2 ⟨0, by omega⟩) h
  have h3 : (0 : Int) + (2 - 2 * (g : Int)) * -1 = 0 := h2
  have h4 : 2 * (g : Int) - 2 = 0 := by linear_combination h3
  omega

theorem act_sub {G : Type} [Group G] {H : Type} [AddCommGroup H] (M : GroupMod G H)
    (g : G) (a b : H) : M.act g (a - b) = M.act g a - M.act g b := by
  have h := M.act_add g (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem cocycle_add_cobdry {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (k : G → H) (v : H) (hk : IsCrossedHom M k) :
    IsCrossedHom M (fun g => k g + (M.act g v - v)) := by
  intro g h
  show k (g * h) + (M.act (g * h) v - v) =
    (k g + (M.act g v - v)) + M.act g (k h + (M.act h v - v))
  rw [hk g h, M.act_mul, M.act_add, act_sub M g]
  abel

theorem coinv_cobdry {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (k : G → H) (v : H) (h : G) :
    CoinvEq M h (k h + (M.act h v - v)) (k h) :=
  ⟨v, by abel⟩

theorem not_principal {G : Type} [Group G] {H : Type} [AddCommGroup H]
    (M : GroupMod G H) (k : G → H) (h : G) (hh : ∀ v : H, M.act h v = v) (hk : k h ≠ 0) :
    ¬ IsPrincipalCrossedHom M k := by
  rintro ⟨v, hv⟩
  apply hk
  rw [hv h, hh v, sub_self]

theorem hyper (g : Nat) (γ : SurfHom g) :
    ∃ w : SurfHom g, ∀ i, (2 * (g : Int) - 2) * γ i = (-w i) - w i := by
  refine ⟨fun i => (1 - (g : Int)) * γ i, fun i => ?_⟩
  show (2 * (g : Int) - 2) * γ i = -((1 - (g : Int)) * γ i) - (1 - (g : Int)) * γ i
  ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_446089.main := by
  refine ⟨fun g γ => ⟨Sol.shear_add γ, Sol.shear_inv_left γ, Sol.shear_inv_right γ,
    Sol.shear_euler g γ⟩, Sol.shear_nonpure, ?_, ?_, Sol.hyper⟩
  · intro G _ H _ M k v hk
    exact ⟨Sol.cocycle_add_cobdry M k v hk, fun h => Sol.coinv_cobdry M k v h⟩
  · intro G _ H _ M k h hh hk
    exact Sol.not_principal M k h hh hk
