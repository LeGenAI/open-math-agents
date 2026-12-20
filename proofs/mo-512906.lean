import OMAStatements.S_mo_512906
import Mathlib

open OMA.S_mo_512906

namespace Sol

theorem part1 (x y z : ℂ) (hxy : x * y = 0) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃! r : ℂ, r ≠ 0 ∧ ∃ p : Regular, p.val = (r * x, r * y, r * z) := by
  have hs : x + y ≠ 0 := by
    rcases mul_eq_zero.mp hxy with hx | hy
    · rw [hx, zero_add]
      exact hne.resolve_left (fun h => h hx)
    · rw [hy, add_zero]
      exact hne.resolve_right (fun h => h hy)
  refine ExistsUnique.intro (x + y)⁻¹
    ⟨inv_ne_zero hs, ⟨((x + y)⁻¹ * x, (x + y)⁻¹ * y, (x + y)⁻¹ * z), ?_, ?_⟩, rfl⟩ ?_
  · show (x + y)⁻¹ * x * ((x + y)⁻¹ * y) = 0
    rw [mul_mul_mul_comm, hxy, mul_zero]
  · show (x + y)⁻¹ * x + (x + y)⁻¹ * y = 1
    rw [← mul_add, inv_mul_cancel₀ hs]
  · rintro r ⟨-, p, hp⟩
    have h2 := p.property.2
    rw [hp] at h2
    have h2' : r * (x + y) = 1 := by
      rw [mul_add]
      exact h2
    exact eq_inv_of_mul_eq_one_left h2'

theorem classes_left (a b : ℤ) (z : ℂ) : classes a b (left z) = a := by
  unfold classes
  exact if_neg (show (left z).val.1 ≠ 0 from one_ne_zero)

theorem classes_right (a b : ℤ) (z : ℂ) : classes a b (right z) = b := by
  unfold classes
  exact if_pos (show (right z).val.1 = 0 from rfl)

theorem regular_dich (p : Regular) : p.val.1 = 0 ∨ p.val.1 = 1 := by
  rcases mul_eq_zero.mp p.property.1 with hx | hy
  · exact Or.inl hx
  · right
    have h2 := p.property.2
    rw [hy, add_zero] at h2
    exact h2

theorem classes_const (a b : ℤ) (γ : unitInterval → Regular) (hγ : Continuous γ)
    (s t : unitInterval) : classes a b (γ s) = classes a b (γ t) := by
  have hφ : Continuous (fun u => (γ u).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp hγ)
  have hS : IsClopen {u : unitInterval | (γ u).val.1 = 0} := by
    refine ⟨isClosed_eq hφ continuous_const, ?_⟩
    have hset : {u : unitInterval | (γ u).val.1 = 0} = {u | (γ u).val.1 ≠ 1} := by
      ext u
      constructor
      · intro h0 h1
        have h0' : (γ u).val.1 = 0 := h0
        have h1' : (γ u).val.1 = 1 := h1
        rw [h0'] at h1'
        exact zero_ne_one h1'
      · intro h1
        have h1' : (γ u).val.1 ≠ 1 := h1
        rcases regular_dich (γ u) with h | h
        · exact h
        · exact absurd h h1'
    rw [hset]
    exact isOpen_ne_fun hφ continuous_const
  have key : ((γ s).val.1 = 0 ↔ (γ t).val.1 = 0) := by
    rcases isClopen_iff.mp hS with h | h
    · have e0 : s ∉ {u : unitInterval | (γ u).val.1 = 0} := by
        rw [h]
        exact Set.notMem_empty _
      have e1 : t ∉ {u : unitInterval | (γ u).val.1 = 0} := by
        rw [h]
        exact Set.notMem_empty _
      exact ⟨fun h0 => absurd h0 e0, fun h1 => absurd h1 e1⟩
    · have e0 : s ∈ {u : unitInterval | (γ u).val.1 = 0} := by
        rw [h]
        exact Set.mem_univ _
      have e1 : t ∈ {u : unitInterval | (γ u).val.1 = 0} := by
        rw [h]
        exact Set.mem_univ _
      exact ⟨fun _ => e1, fun _ => e0⟩
  unfold classes
  by_cases h0 : (γ s).val.1 = 0
  · rw [if_pos h0, if_pos (key.mp h0)]
  · have h1 : ¬ (γ t).val.1 = 0 := fun h1 => h0 (key.mpr h1)
    rw [if_neg h0, if_neg h1]

theorem classes_cocycle (a b : ℤ) : cocycle (classes a b) :=
  fun γ hγ => classes_const a b γ hγ _ _

theorem seg_path {X : Type} [TopologicalSpace X] (g : X → ℤ) (hg : cocycle g) (F : ℂ → X)
    (hF : Continuous F) (a b : ℂ) : g (F a) = g (F b) := by
  have hc : Continuous (fun t : unitInterval => a + ((t : ℝ) : ℂ) * (b - a)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
      continuous_const)
  have h : g (F (a + (((0 : unitInterval) : ℝ) : ℂ) * (b - a))) =
      g (F (a + (((1 : unitInterval) : ℝ) : ℂ) * (b - a))) :=
    hg (fun t => F (a + ((t : ℝ) : ℂ) * (b - a))) (hF.comp hc)
  have e0 : a + (((0 : unitInterval) : ℝ) : ℂ) * (b - a) = a := by simp
  have e1 : a + (((1 : unitInterval) : ℝ) : ℂ) * (b - a) = b := by simp
  rw [e0, e1] at h
  exact h

theorem left_cont : Continuous left := by
  apply Continuous.subtype_mk
  fun_prop

theorem right_cont : Continuous right := by
  apply Continuous.subtype_mk
  fun_prop

theorem part3 (f : Regular → ℤ) (hf : cocycle f) :
    f = classes (f (left 0)) (f (right 0)) := by
  funext p
  have hp1 := p.property.1
  have hp2 := p.property.2
  rcases mul_eq_zero.mp hp1 with hx | hy
  · have hy : p.val.2.1 = 1 := by
      rw [hx, zero_add] at hp2
      exact hp2
    have hpe : p = right p.val.2.2 := Subtype.ext (Prod.ext hx (Prod.ext hy rfl))
    unfold classes
    rw [if_pos hx, hpe]
    exact (seg_path f hf right right_cont 0 _).symm
  · have hx : p.val.1 = 1 := by
      rw [hy, add_zero] at hp2
      exact hp2
    have hpe : p = left p.val.2.2 := Subtype.ext (Prod.ext hx (Prod.ext hy rfl))
    have hne : p.val.1 ≠ 0 := by
      rw [hx]
      exact one_ne_zero
    unfold classes
    rw [if_neg hne, hpe]
    exact (seg_path f hf left left_cont 0 _).symm

theorem ne001 (x y : ℂ) : (x, y, (1 : ℂ)) ≠ (0, 0, 0) :=
  fun h => one_ne_zero (congrArg (fun q : ℂ × ℂ × ℂ => q.2.2) h)

noncomputable def coneA (s : ℂ) : Cone := ⟨(s, 0, 1), mul_zero s, ne001 s 0⟩

noncomputable def coneB (s : ℂ) : Cone := ⟨(0, s, 1), zero_mul s, ne001 0 s⟩

theorem coneA_cont : Continuous coneA := by
  apply Continuous.subtype_mk
  fun_prop

theorem coneB_cont : Continuous coneB := by
  apply Continuous.subtype_mk
  fun_prop

theorem part4 : ¬ ∃ g : Cone → ℤ, cocycle g ∧
    ∀ (p : Regular) (q : Cone), q.val = p.val → g q = classes 1 0 p := by
  rintro ⟨g, hg, hcl⟩
  have h1 : g (coneA 1) = 1 := by
    rw [hcl (left 1) (coneA 1) rfl]
    exact classes_left 1 0 1
  have h2 : g (coneB 1) = 0 := by
    rw [hcl (right 1) (coneB 1) rfl]
    exact classes_right 1 0 1
  have h3 : g (coneA 1) = g (coneA 0) := seg_path g hg coneA coneA_cont 1 0
  have h4 : g (coneB 0) = g (coneB 1) := seg_path g hg coneB coneB_cont 0 1
  have h5 : coneA 0 = coneB 0 := rfl
  rw [h3, h5, h4, h2] at h1
  omega

end Sol

open Sol

theorem OMA.solution : type_of% @OMA.S_mo_512906.main :=
  ⟨part1, fun a b => ⟨classes_cocycle a b, classes_left a b 0, classes_right a b 0⟩,
    part3, part4⟩
