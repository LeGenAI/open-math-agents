import OMAStatements.S_mo_391516
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_391516.main := by
  intro X _ _ _ _ _ _ f J d h g hJ hex hloc hh hg hcov
  have hJne : ∀ x, J x ≠ 0 := by
    obtain ⟨x0, hx0⟩ := hex
    intro x
    rw [hJ.apply_eq_of_compactSpace x x0]
    exact hx0
  have hlh : IsLocalHomeomorph f := fun x => hloc x (hJne x)
  have hc : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hlh
  refine ⟨hc, ?_⟩
  obtain ⟨c, l, hc1, hl1, hbij⟩ := hcov hc
  have hli : ∀ i, l i = c i * d := by
    intro i
    obtain ⟨e⟩ := hbij i
    have := Fintype.card_congr e
    simpa [Fintype.card_fin, Fintype.card_prod] using this
  have halt : OMA.S_mo_391516.alt l = (d : ℤ) * OMA.S_mo_391516.alt c := by
    simp only [OMA.S_mo_391516.alt, hli]
    push_cast
    ring
  have hE : OMA.S_mo_391516.bettiEuler h g = 2 * (h : ℤ) := by
    unfold OMA.S_mo_391516.bettiEuler
    omega
  have h2 : ((d : ℤ) - 1) * (2 * (h : ℤ)) = 0 := by
    linear_combination (-1 : ℤ) * halt + hl1 - (d : ℤ) * hc1 - ((d : ℤ) - 1) * hE
  rcases mul_eq_zero.mp h2 with h3 | h3
  · omega
  · omega
