import OMAStatements.S_mo_68623
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Sol
open OMA.S_mo_68623

theorem tree_count (V : Type) [Fintype V] (d val : V → ℕ)
    (hd : (∑ v, d v) = 1) (h2 : (∑ v, val v) + 2 = 2 * Fintype.card V)
    (hval : ∀ v, d v = 0 → 3 ≤ val v) : Fintype.card V = 1 := by
  have h3 : ∀ v, 3 ≤ val v + 3 * d v := by
    intro v
    by_cases hv : d v = 0
    · have := hval v hv
      omega
    · omega
  have hsum : (∑ _v : V, 3) ≤ ∑ v, (val v + 3 * d v) :=
    Finset.sum_le_sum (fun v _ => h3 v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hd] at hsum
  omega

theorem sup_eq (a : ℤ) :
    leftChart ⊔ rightChart a = Finsupp.supported ℂ ℂ (Set.Ici 0 ∪ Set.Iic a) :=
  (Finsupp.supported_union (Set.Ici 0) (Set.Iic a)).symm

theorem mk_ne_zero (a : ℤ) (ha : a ≤ -2) :
    (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) : H1 a) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, sup_eq, Finsupp.mem_supported'] at h
  have hz := h (-1) (by
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, not_or, not_le]
    omega)
  simp at hz

theorem H0_neg_one_eq_zero (x : H0 (-1)) : x = 0 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  have h1' : ∀ i ∉ Set.Ici (0 : ℤ), x i = 0 := (Finsupp.mem_supported' ℂ x).1 h1
  have h2' : ∀ i ∉ Set.Iic (-1 : ℤ), x i = 0 := (Finsupp.mem_supported' ℂ x).1 h2
  apply Subtype.ext
  ext i
  show x i = 0
  by_cases hi : 0 ≤ i
  · exact h2' i (by
      simp only [Set.mem_Iic, not_le]
      omega)
  · exact h1' i (by
      simp only [Set.mem_Ici]
      exact hi)

theorem not_surj (f : H0 (-1) × H0 (-1) →ₗ[ℂ] H0 0) : ¬ Function.Surjective f := by
  intro hf
  have hmem : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ leftChart ⊓ rightChart 0 := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · show Finsupp.single (0 : ℤ) (1 : ℂ) ∈ Finsupp.supported ℂ ℂ (Set.Ici (0 : ℤ))
      exact Finsupp.single_mem_supported ℂ _ (Set.mem_Ici.2 le_rfl)
    · show Finsupp.single (0 : ℤ) (1 : ℂ) ∈ Finsupp.supported ℂ ℂ (Set.Iic (0 : ℤ))
      exact Finsupp.single_mem_supported ℂ _ (Set.mem_Iic.2 le_rfl)
  obtain ⟨p, hp⟩ := hf ⟨Finsupp.single 0 1, hmem⟩
  have hp0 : p = 0 := Prod.ext (H0_neg_one_eq_zero _) (H0_neg_one_eq_zero _)
  rw [hp0, map_zero] at hp
  have hz := congrArg (fun z : H0 0 => (z : Laurent) 0) hp
  simp at hz

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  refine ⟨Sol.tree_count, Sol.mk_ne_zero (-2) le_rfl, ?_, Sol.not_surj⟩
  intro a
  show Nontrivial (OMA.S_mo_68623.Laurent ⧸
      (OMA.S_mo_68623.leftChart ⊔ OMA.S_mo_68623.rightChart a)) ↔ a ≤ -2
  rw [Submodule.Quotient.nontrivial_iff, Sol.sup_eq]
  constructor
  · intro hne
    by_contra hlt
    apply hne
    have hU : Set.Ici (0 : ℤ) ∪ Set.Iic a = Set.univ := by
      ext i
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      omega
    rw [hU, Finsupp.supported_univ]
  · intro ha htop
    apply Sol.mk_ne_zero a ha
    rw [Submodule.Quotient.mk_eq_zero, Sol.sup_eq, htop]
    exact Submodule.mem_top
