import OMAStatements.S_mo_283443

namespace CofinalityCHProof

open OMA.S_mo_283443
open Cardinal Ordinal Order

theorem lt_cof_two_pow (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    κ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
  Cardinal.lt_cof_ord_power hκ Cardinal.one_lt_two

theorem cof_aleph_omega0 : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
  rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

theorem two_pow_aleph0_ne_aleph_omega0 :
    (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω : Ordinal.{0}) := by
  intro h
  have hlt : ℵ₀ < ((2 : Cardinal.{0}) ^ ℵ₀).ord.cof :=
    lt_cof_two_pow ℵ₀ le_rfl
  rw [h, cof_aleph_omega0] at hlt
  exact lt_irrefl ℵ₀ hlt

theorem cof_aleph_ord_succ (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    (ℵ_ (succ κ).ord).ord.cof = succ κ := by
  have hsucc : ℵ₀ ≤ succ κ := hκ.trans (Order.le_succ κ)
  have hlim : IsSuccLimit (succ κ).ord := Cardinal.isSuccLimit_ord hsucc
  have hreg : (succ κ).IsRegular := Cardinal.isRegular_succ hκ
  rw [Cardinal.ord_aleph, Ordinal.cof_omega hlim, hreg.cof_ord]

theorem lt_cof_aleph_ord_succ (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    κ < (ℵ_ (succ κ).ord).ord.cof := by
  rw [cof_aleph_ord_succ κ hκ]
  exact Order.lt_succ κ

theorem main_proof :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < ((2 : Cardinal.{0}) ^ κ).ord.cof) ∧
    ((ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ ∧ (2 : Cardinal.{0}) ^ ℵ₀ ≠ ℵ_ (ω : Ordinal.{0})) ∧
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ →
      (ℵ_ (succ κ).ord).ord.cof = succ κ ∧ κ < (ℵ_ (succ κ).ord).ord.cof) :=
  ⟨lt_cof_two_pow,
    ⟨cof_aleph_omega0, two_pow_aleph0_ne_aleph_omega0⟩,
    fun κ hκ => ⟨cof_aleph_ord_succ κ hκ, lt_cof_aleph_ord_succ κ hκ⟩⟩

end CofinalityCHProof

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := CofinalityCHProof.main_proof
