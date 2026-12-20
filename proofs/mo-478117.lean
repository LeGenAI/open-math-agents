import OMAStatements.S_mo_478117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC hC hD gf hg cA cB cC
  have k1 : ∀ a, (g + lB) ((f + lA) a) = 0 := by
    intro a
    have e1 : g (tB (f a + lA a)) = tC (g (f a + lA a) + lB (f a + lA a)) := cB _
    rw [← cA a, gf] at e1
    apply hC
    simp only [AddMonoidHom.add_apply, map_zero]
    exact e1.symm
  have k2 : ∀ b, (h + lC) ((g + lB) b) = 0 := by
    intro b
    have e1 : h (tC (g b + lB b)) = tD (h (g b + lB b) + lC (g b + lB b)) := cC _
    rw [← cB b, hg] at e1
    apply hD
    simp only [AddMonoidHom.add_apply, map_zero]
    exact e1.symm
  have k3 : ∀ a, f (tA a) ∈ tB.range := fun a =>
    AddMonoidHom.mem_range.mpr ⟨f a + lA a, (cA a).symm⟩
  have k4 : ∀ b, g (tB b) ∈ tC.range := fun b =>
    AddMonoidHom.mem_range.mpr ⟨g b + lB b, (cB b).symm⟩
  have k5 : ∀ x, g x ∈ tC.range ↔ ∃! y, OMA.S_mo_478117.coneCycle g (h + lC) tC x y := by
    intro x
    unfold OMA.S_mo_478117.coneCycle
    rw [AddMonoidHom.mem_range]
    constructor
    · rintro ⟨z, hz⟩
      have hz2 : h z + lC z = 0 := by
        apply hD
        rw [map_zero, ← cC z, hz, hg]
      refine ⟨-z, ⟨?_, ?_⟩, ?_⟩
      · rw [map_neg, hz, add_neg_cancel]
      · rw [map_neg, AddMonoidHom.add_apply, hz2, neg_zero]
      · rintro y ⟨hy1, -⟩
        apply hC
        rw [map_neg, hz]
        exact eq_neg_of_add_eq_zero_right hy1
    · rintro ⟨y, ⟨hy1, -⟩, -⟩
      refine ⟨-y, ?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hy1).symm
  have k6 : ∀ x y, OMA.S_mo_478117.coneCycle g (h + lC) tC x y →
      (OMA.S_mo_478117.coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range) := by
    intro x y hxy
    unfold OMA.S_mo_478117.coneCycle at hxy
    unfold OMA.S_mo_478117.coneBoundary
    obtain ⟨hxy1, -⟩ := hxy
    constructor
    · rintro ⟨a, b, hx, -⟩
      refine ⟨a, AddMonoidHom.mem_range.mpr ⟨b, ?_⟩⟩
      rw [hx, add_sub_cancel_left]
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.mp ha
      have e : tC (g b + lB b + y) = 0 := by
        rw [map_add, ← cB b, hb, map_sub, gf, sub_zero]
        exact hxy1
      have e2 : g b + lB b + y = 0 := by
        apply hC
        rw [e, map_zero]
      refine ⟨a, b, ?_, ?_⟩
      · rw [hb, add_sub_cancel]
      · rw [AddMonoidHom.add_apply]
        exact eq_neg_of_add_eq_zero_right e2
  have k7 : ∀ x y x' y', OMA.S_mo_478117.coneCycle g (h + lC) tC x y →
      OMA.S_mo_478117.coneCycle g (h + lC) tC x' y' →
      (OMA.S_mo_478117.coneBoundary f (g + lB) tB (x - x') (y - y') ↔
        ∃ a, x - x' - f a ∈ tB.range) := by
    intro x y x' y' h1 h2
    apply k6
    unfold OMA.S_mo_478117.coneCycle at h1 h2 ⊢
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    constructor
    · rw [map_sub, map_sub, sub_add_sub_comm, h1a, h2a, sub_zero]
    · rw [map_sub, h1b, h2b, sub_zero]
  exact ⟨k1, k2, k3, k4, k5, k6, k7⟩
