import OMAStatements.S_mo_376700
import Mathlib

namespace Sol

open OMA.S_mo_376700

theorem pi_nontrivial_iff (X : Type) : Nontrivial (X → ℂ) ↔ Nonempty X := by
  constructor
  · intro h
    by_contra hX
    rw [not_nonempty_iff] at hX
    obtain ⟨f, g, hfg⟩ := exists_pair_ne (X → ℂ)
    exact hfg (funext fun a => (IsEmpty.false a).elim)
  · intro h
    infer_instance

theorem dual_nontrivial_iff (X : Type) :
    Nontrivial (Module.Dual ℂ (X → ℂ)) ↔ Nonempty X := by
  constructor
  · intro h
    by_contra hX
    rw [not_nonempty_iff] at hX
    obtain ⟨f, g, hfg⟩ := exists_pair_ne (Module.Dual ℂ (X → ℂ))
    apply hfg
    apply LinearMap.ext
    intro v
    have hv : v = 0 := funext fun a => (IsEmpty.false a).elim
    rw [hv, map_zero, map_zero]
  · rintro ⟨x⟩
    refine ⟨⟨0, (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ), ?_⟩⟩
    intro h
    have h1 := LinearMap.congr_fun h (fun _ => (1 : ℂ))
    simp at h1

theorem index_nonempty_iff (r s : ℕ) (j : ℤ) :
    Nonempty {i : Fin (r+1) // 2*(i.val : ℤ) = (r : ℤ) + s + 1 + j} ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
  constructor
  · rintro ⟨⟨i, hi⟩⟩
    have hlt := i.isLt
    exact ⟨i.val, by omega, by omega⟩
  · rintro ⟨i, hi, hj⟩
    refine ⟨⟨⟨i, by omega⟩, ?_⟩⟩
    show 2*((i : ℕ) : ℤ) = (r : ℤ) + s + 1 + j
    omega

theorem stalk_iff (r s : ℕ) (j : ℤ) :
    Nontrivial (stalk r s j) ↔ ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) :=
  (pi_nontrivial_iff _).trans (index_nonempty_iff r s j)

theorem costalk_iff (r s : ℕ) (j : ℤ) :
    Nontrivial (costalk r s j) ↔ ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
  refine (dual_nontrivial_iff _).trans ((index_nonempty_iff r s (-j)).trans ?_)
  constructor
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, hi, by omega⟩

theorem fibre_eq {r s : ℕ} (A : Fin (s+1) → V r) (i0 : Fin (s+1)) (hi0 : A i0 ≠ 0)
    (L : Submodule ℂ (V r)) (hL : L ∈ fibre A) : L = Submodule.span ℂ {A i0} := by
  obtain ⟨⟨v, hv, rfl⟩, hA⟩ := hL
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hA i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hi0
    rw [← hc, zero_smul]
  rw [← hc, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hrs
  refine ⟨?_, ?_, by omega, fun j => Sol.stalk_iff r s j, fun j => Sol.costalk_iff r s j, ?_⟩
  · ext L
    exact ⟨fun h => h.1, fun h => ⟨h, fun i => Submodule.zero_mem _⟩⟩
  · intro A hA hne
    obtain ⟨i0, hi0⟩ : ∃ i, A i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hA (funext h)
    obtain ⟨L, hL⟩ := hne
    refine ⟨L, hL, fun L' hL' => ?_⟩
    rw [Sol.fibre_eq A i0 hi0 L' hL', Sol.fibre_eq A i0 hi0 L hL]
  · intro k
    refine ⟨?_, ?_⟩
    · by_cases hk : -((r : ℤ) + s + 1) = k
      · exact ⟨2 - ((r : ℤ) + s + 1), by omega,
          (Sol.stalk_iff r s _).mpr ⟨1, hr, by push_cast; ring⟩⟩
      · exact ⟨_, hk, (Sol.stalk_iff r s _).mpr ⟨0, Nat.zero_le _, by push_cast; ring⟩⟩
    · by_cases hk : (r : ℤ) + s + 1 = k
      · exact ⟨(r : ℤ) + s + 1 - 2, by omega,
          (Sol.costalk_iff r s _).mpr ⟨1, hr, by push_cast; ring⟩⟩
      · exact ⟨_, hk, (Sol.costalk_iff r s _).mpr ⟨0, Nat.zero_le _, by push_cast; ring⟩⟩
