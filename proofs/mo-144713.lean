import OMAStatements.S_mo_144713
import Mathlib.Analysis.Complex.Liouville

open Filter Bornology
open scoped Topology Classical

namespace Sol

/-- A single principal-part term `c / (z - w)^2` vanishes at infinity. -/
theorem term_tendsto (c w : ℂ) :
    Tendsto (fun z : ℂ => c / (z - w) ^ 2) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  have h1 : Tendsto (fun z : ℂ => (z - w)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded w)
  have h2 := (h1.pow 2).const_mul c
  rw [zero_pow two_ne_zero, mul_zero] at h2
  exact h2.congr (fun z => by rw [div_eq_mul_inv, inv_pow])

/-- A finite sum of principal-part terms vanishes at infinity. -/
theorem sum_tendsto (S : Finset ℂ) (c : ℂ → ℂ) :
    Tendsto (fun z : ℂ => ∑ w ∈ S, c w / (z - w) ^ 2) (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => ∑ w ∈ S, c w / (z - w) ^ 2) (cocompact ℂ)
      (𝓝 (∑ w ∈ S, (0 : ℂ))) :=
    tendsto_finsetSum S (fun w _ => term_tendsto (c w) w)
  rwa [Finset.sum_const_zero] at h

/-- Liouville: the entire remainder vanishes identically. -/
theorem H_zero (F : Finset ℂ → ℂ) (S : Finset ℂ) (H : ℂ → ℂ) (hHd : Differentiable ℂ H)
    (hH : ∀ z ∉ S, F (insert z S) = (∑ w ∈ S, F (S.erase w) / (z - w) ^ 2) + H z)
    (hT : Tendsto (fun z => F (insert z S)) (cocompact ℂ) (𝓝 0)) : ∀ z, H z = 0 := by
  have h1 : Tendsto (fun z => F (insert z S) - ∑ w ∈ S, F (S.erase w) / (z - w) ^ 2)
      (cocompact ℂ) (𝓝 (0 - 0)) := hT.sub (sum_tendsto S (fun w => F (S.erase w)))
  rw [sub_zero] at h1
  have hev : (↑S : Set ℂ)ᶜ ∈ cocompact ℂ :=
    S.finite_toSet.isCompact.compl_mem_cocompact
  have h2 : Tendsto H (cocompact ℂ) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [hev] with z hz
    have hz' : z ∉ S := by simpa using hz
    rw [hH z hz']
    ring
  intro z
  exact hHd.apply_eq_of_tendsto_cocompact z h2

/-- The recursion determines `F`, and agrees with `wick` for any fuel at least `|S|`. -/
theorem eq_wick (F : Finset ℂ → ℂ) (h0 : F ∅ = 1)
    (hrec : ∀ S : Finset ℂ, ∀ z ∉ S, F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z - w) ^ 2) :
    ∀ k : ℕ, ∀ S : Finset ℂ, S.card ≤ k → F S = OMA.S_mo_144713.wick k S := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hS0
    rw [OMA.S_mo_144713.wick, if_pos rfl, h0]
  | succ k ih =>
    intro S hS
    by_cases hne : S.Nonempty
    · rw [OMA.S_mo_144713.wick, dif_pos hne]
      show F S = ∑ w ∈ S.erase hne.choose,
        OMA.S_mo_144713.wick k ((S.erase hne.choose).erase w) / (hne.choose - w) ^ 2
      obtain ⟨z, hz⟩ : ∃ z, z = hne.choose := ⟨_, rfl⟩
      rw [← hz]
      have hzS : z ∈ S := hz ▸ hne.choose_spec
      have hzT : z ∉ S.erase z := Finset.notMem_erase z S
      have hS' : F S = F (insert z (S.erase z)) := by rw [Finset.insert_erase hzS]
      rw [hS', hrec (S.erase z) z hzT]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      congr 1
      apply ih
      have h1 : ((S.erase z).erase w).card = (S.erase z).card - 1 := Finset.card_erase_of_mem hw
      have h2 : (S.erase z).card = S.card - 1 := Finset.card_erase_of_mem hzS
      omega
    · rw [OMA.S_mo_144713.wick, dif_neg hne, Finset.not_nonempty_iff_eq_empty.mp hne, h0]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_144713.main := by
  intro F h0 hH hT
  have hrec : ∀ S : Finset ℂ, ∀ z ∉ S,
      F (insert z S) = ∑ w ∈ S, F (S.erase w) / (z - w) ^ 2 := by
    intro S z hz
    obtain ⟨H, hHd, hHeq⟩ := hH S
    have hz0 := Sol.H_zero F S H hHd hHeq (hT S) z
    rw [hHeq z hz, hz0, add_zero]
  exact ⟨hrec, fun S => Sol.eq_wick F h0 hrec S.card S le_rfl⟩
