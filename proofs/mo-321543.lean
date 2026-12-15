import OMAStatements.S_mo_321543

namespace CardinalLimitProof

open OMA.S_mo_321543
open Cardinal Ordinal Order

lemma aleph_omega_le_of_limit {c : Cardinal.{0}} (hc : ℵ₀ < c)
    (hlim : IsSuccLimit c) : ℵ_ (ω : Ordinal.{0}) ≤ c := by
  obtain ⟨o, rfl⟩ := mem_range_aleph_iff.2 (le_of_lt hc)
  obtain rfl | ⟨a, rfl⟩ | ho := zero_or_succ_or_isSuccLimit o
  · exact (ne_of_lt hc aleph_zero.symm).elim
  · exact (hlim.succ_ne (ℵ_ a) (succ_aleph a)).elim
  · exact aleph_le_aleph.2 (omega0_le_of_isSuccLimit ho)

lemma continuum_gt_aleph_omega (hlim : IsSuccLimit ((2 : Cardinal.{0}) ^ ℵ₀)) :
    ℵ_ (ω : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀ := by
  refine lt_of_le_of_ne (aleph_omega_le_of_limit (Cardinal.cantor ℵ₀) hlim) ?_
  intro heq
  have hcof : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
    Cardinal.lt_cof_ord_power le_rfl Cardinal.one_lt_two
  rw [← heq, ord_aleph, Ordinal.cof_omega isSuccLimit_omega0, Ordinal.cof_omega0] at hcof
  exact lt_irrefl _ hcof

lemma cof_beth_omega : (ℶ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
  calc
    (ℶ_ (ω : Ordinal.{0})).ord.cof = (ω : Ordinal.{0}).cof :=
      Ordinal.cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) isSuccLimit_omega0
    _ = ℵ₀ := Ordinal.cof_omega0

lemma singular_beth_omega : IsSingular (ℶ_ (ω : Ordinal.{0})) := by
  refine ⟨aleph0_le_beth _, ?_⟩
  rw [cof_beth_omega]
  exact ne_of_lt (lt_of_lt_of_le (aleph0_lt_aleph.2 omega0_pos) (aleph_le_beth _))

theorem main_proof :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (IsSuccLimit κ ↔ IsSuccLimit ((2 : Cardinal.{0}) ^ κ))) →
    (ℵ_ (ω : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀) ∧
    (∃ κ : Cardinal.{0}, IsStrongLimit κ ∧ IsSingular κ ∧ succ κ < (2 : Cardinal.{0}) ^ κ) := by
  intro h
  have hstrong : IsStrongLimit (ℶ_ (ω : Ordinal.{0})) :=
    isStrongLimit_beth.2 isSuccLimit_omega0.isSuccPrelimit
  refine ⟨continuum_gt_aleph_omega ((h ℵ₀ le_rfl).1 isSuccLimit_aleph0),
    ℶ_ (ω : Ordinal.{0}), hstrong, singular_beth_omega, ?_⟩
  have hlim := (h _ (aleph0_le_beth ω)).1 hstrong.isSuccLimit
  exact hlim.succ_lt (Cardinal.cantor _)

end CardinalLimitProof

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := CardinalLimitProof.main_proof
