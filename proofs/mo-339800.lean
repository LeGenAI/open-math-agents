import OMAStatements.S_mo_339800
import Mathlib.Tactic

namespace Sol

open OMA.S_mo_339800

theorem form_eq {d : ℕ} (a : Fin d → ℂ) (A B C D s t : ℂ) :
    form a (A*s+B*t) (C*s+D*t) = ∏ i, ((C - a i * A) * s + (D - a i * B) * t) := by
  unfold form
  refine Finset.prod_congr rfl ?_
  intro i _
  ring

theorem kernel_zero {d : ℕ} (a : Fin d → ℂ) (A B C D : ℂ) (i : Fin d) :
    form a (A*(D - a i * B) + B*(-(C - a i * A))) (C*(D - a i * B) + D*(-(C - a i * A))) = 0 := by
  rw [form_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)

theorem forward {d : ℕ} (a : Fin d → ℂ) (i j : Fin d) (hij : a i ≠ a j) (A B C D c l m : ℂ)
    (hc : c ≠ 0) (hlm : l ≠ 0 ∨ m ≠ 0) (hd : d ≠ 0)
    (hF : ∀ s t, form a (A*s+B*t) (C*s+D*t) = c * (l*s+m*t)^d) :
    A*D-B*C = 0 := by
  by_contra hdet
  have key : ∀ k : Fin d, l * (D - a k * B) + m * (-(C - a k * A)) = 0 := by
    intro k
    have h0 := kernel_zero a A B C D k
    have h2 : (0:ℂ) = c * (l * (D - a k * B) + m * (-(C - a k * A))) ^ d :=
      h0.symm.trans (hF (D - a k * B) (-(C - a k * A)))
    have h3 := (mul_eq_zero.mp h2.symm).resolve_left hc
    exact (pow_eq_zero_iff hd).mp h3
  have k0 := key i
  have k1 := key j
  have e1 : (a j - a i) * (l * B - m * A) = 0 := by linear_combination k0 - k1
  have e2 : l * B - m * A = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm hij
    · exact h
  have e3 : l * D - m * C = 0 := by linear_combination k0 + a i * e2
  have hl : l * (A*D - B*C) = 0 := by linear_combination A * e3 - C * e2
  have hm : m * (A*D - B*C) = 0 := by linear_combination B * e3 - D * e2
  have hl0 : l = 0 := (mul_eq_zero.mp hl).resolve_right hdet
  have hm0 : m = 0 := (mul_eq_zero.mp hm).resolve_right hdet
  rcases hlm with h | h
  · exact h hl0
  · exact h hm0

theorem exists_mu (A B C D : ℂ) (hAB : ¬ (A = 0 ∧ B = 0)) (hdet : A*D-B*C = 0) :
    ∃ μ : ℂ, C = μ * A ∧ D = μ * B := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := fun hB => hAB ⟨hA, hB⟩
    have hBi : B * B⁻¹ = 1 := mul_inv_cancel₀ hB
    have hBC : B * C = 0 := by
      subst hA
      linear_combination -hdet
    have hC : C = 0 := (mul_eq_zero.mp hBC).resolve_left hB
    refine ⟨D * B⁻¹, ?_, ?_⟩
    · subst hA
      linear_combination hC
    · linear_combination (-D) * hBi
  · have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
    refine ⟨C * A⁻¹, ?_, ?_⟩
    · linear_combination (-C) * hAi
    · linear_combination A⁻¹ * hdet - D * hAi

theorem backward {d : ℕ} (a : Fin d → ℂ) (i0 : Fin d) (A B C D : ℂ)
    (hne : ∃ s t : ℂ, form a (A*s+B*t) (C*s+D*t) ≠ 0) (hdet : A*D-B*C = 0) :
    single d (fun s t => form a (A*s+B*t) (C*s+D*t)) := by
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := hAB
    refine ⟨1, C, D, one_ne_zero, ?_, ?_⟩
    · by_contra h
      push_neg at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s, t, hst⟩ := hne
      apply hst
      rw [form_eq]
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by ring)
    · intro s t
      show form a (0*s+0*t) (C*s+D*t) = 1 * (C*s+D*t)^d
      rw [form_eq]
      have h : ∀ i : Fin d, ((C - a i * 0) * s + (D - a i * 0) * t) = C*s+D*t := by
        intro i
        ring
      rw [Finset.prod_congr rfl (fun i _ => h i), Fin.prod_const, one_mul]
  · obtain ⟨μ, hC, hD⟩ := exists_mu A B C D hAB hdet
    have hF : ∀ s t, form a (A*s+B*t) (C*s+D*t) = (∏ i, (μ - a i)) * (A*s+B*t)^d := by
      intro s t
      rw [form_eq]
      have h : ∀ i : Fin d, ((C - a i * A) * s + (D - a i * B) * t) = (μ - a i) * (A*s+B*t) := by
        intro i
        linear_combination s * hC + t * hD
      rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_mul_distrib, Fin.prod_const]
    refine ⟨∏ i, (μ - a i), A, B, ?_, not_and_or.mp hAB, ?_⟩
    · obtain ⟨s, t, hst⟩ := hne
      rw [hF] at hst
      exact left_ne_zero_of_mul hst
    · intro s t
      exact hF s t

end Sol

open OMA.S_mo_339800 in
theorem OMA.solution : type_of% @OMA.S_mo_339800.main := by
  intro d hd a ha
  have hij : a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ := by
    intro h
    have h' := ha h
    simp [Fin.ext_iff] at h'
  refine ⟨?_, ?_, ?_⟩
  · intro A B C D hne
    constructor
    · rintro ⟨c, l, m, hc, hlm, hF⟩
      exact Sol.forward a ⟨0, by omega⟩ ⟨1, by omega⟩ hij A B C D c l m hc hlm (by omega)
        (fun s t => hF s t)
    · intro hdet
      exact Sol.backward a ⟨0, by omega⟩ A B C D hne hdet
  · intro s t
    simp [form, Fin.prod_const]
  · rintro ⟨c, l, m, hc, hlm, hF⟩
    have key : ∀ j : Fin d, l + m * a j = 0 := by
      intro j
      have h1 : form a 1 (a j) = 0 := by
        unfold form
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by ring)
      have h2 : (0:ℂ) = c * (l * 1 + m * a j) ^ d := h1.symm.trans (hF 1 (a j))
      have h3 := (mul_eq_zero.mp h2.symm).resolve_left hc
      have h4 := (pow_eq_zero_iff (by omega : d ≠ 0)).mp h3
      linear_combination h4
    have k0 := key ⟨0, by omega⟩
    have k1 := key ⟨1, by omega⟩
    have e1 : m * (a ⟨0, by omega⟩ - a ⟨1, by omega⟩) = 0 := by linear_combination k0 - k1
    have hm : m = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hij
    have hl : l = 0 := by linear_combination k0 - a ⟨0, by omega⟩ * hm
    rcases hlm with h | h
    · exact h hl
    · exact h hm
