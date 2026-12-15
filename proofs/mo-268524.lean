import OMAStatements.S_mo_268524

namespace BidegreeStability

open OMA.S_mo_268524

lemma variable_nonneg (i : Fin 2 ⊕ Fin 2) : 0 ≤ weight i := by
  cases i with
  | inl _ =>
    change (0 : Bidegree) ≤ (1, 0)
    decide
  | inr _ =>
    change (0 : Bidegree) ≤ (0, 1)
    decide

lemma section_nonneg {d : Bidegree} (h : hasSection d) : 0 ≤ d := by
  obtain ⟨p, hp, hhom⟩ := h
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have he : Finsupp.weight weight m = d := hhom hm
  rw [← he, Finsupp.weight_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  exact nsmul_nonneg (variable_nonneg i) (m i)

lemma multiple_nonneg {d : Bidegree} {n : ℕ} (hn : 0 < n)
    (h : hasSection (n • d)) : 0 ≤ d := by
  have hnd := section_nonneg h
  change (0 ≤ n • d.1) ∧ (0 ≤ n • d.2) at hnd
  have hn' : n ≠ 0 := by omega
  exact ⟨(nsmul_nonneg_iff (x := d.1) hn').mp hnd.1,
    (nsmul_nonneg_iff (x := d.2) hn').mp hnd.2⟩

lemma stable_pair : tStable (1, 0) (0, 1) := by
  intro D hD n hn h
  have hbound := multiple_nonneg hn h
  rw [two_nsmul D] at hbound
  change (0 ≤ D.1 + D.1 - (1 + 0)) ∧ (0 ≤ D.2 + D.2 - (0 + 1)) at hbound
  rcases hD with ha | hb
  · have hy : 0 ≤ (0 : ℤ) - D.2 := (section_nonneg ha).2
    omega
  · have hx : 0 ≤ (0 : ℤ) - D.1 := (section_nonneg hb).1
    omega

lemma not_mumford_pair : ¬ mumfordStable (1, 0) (0, 1) := by
  intro h
  have hA : subDet (1, 0) (0, 1) (1, 0) := by
    left
    rw [sub_self]
    exact ⟨1, one_ne_zero, MvPolynomial.isWeightedHomogeneous_one ℂ weight⟩
  have hlt := h (1, 0) hA
  change (2 : ℤ) * (1 + 0) < (1 + 0) + (0 + 1) at hlt
  omega

theorem main_proof : ∃ A B : Bidegree, tStable A B ∧ ¬ mumfordStable A B := by
  exact ⟨(1, 0), (0, 1), stable_pair, not_mumford_pair⟩

end BidegreeStability

theorem OMA.solution : type_of% @OMA.S_mo_268524.main := BidegreeStability.main_proof
