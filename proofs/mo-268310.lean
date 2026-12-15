import OMAStatements.S_mo_268310

namespace CountableSubsetsProof

open OMA.S_mo_268310
open Cardinal Ordinal

theorem upper_bound (α : Type) (hα : ℵ₀ ≤ #α) :
    #(CountableSubsets α) ≤ (#α) ^ ℵ₀ := by
  letI : Infinite α := Cardinal.infinite_iff.mpr hα
  unfold CountableSubsets
  refine le_trans ?_ (Cardinal.mk_bounded_set_le_of_infinite α ℵ₀)
  apply Cardinal.mk_subtype_le_of_subset
  intro S hS
  exact le_of_eq hS

def codedGraph {α : Type} (e : (ℕ × α) ≃ α) (f : ℕ → α) : CountableSubsets α := by
  refine ⟨Set.range (fun n : ℕ => e (n, f n)), ?_⟩
  have hinj : Function.Injective (fun n : ℕ => e (n, f n)) := by
    intro m n h
    exact congrArg Prod.fst (e.injective h)
  exact (Cardinal.mk_range_eq _ hinj).trans Cardinal.mk_nat

theorem codedGraph_injective {α : Type} (e : (ℕ × α) ≃ α) :
    Function.Injective (codedGraph e) := by
  intro f g h
  have hr : Set.range (fun n : ℕ => e (n, f n)) = Set.range (fun n : ℕ => e (n, g n)) :=
    congrArg (fun S : CountableSubsets α => S.1) h
  funext n
  have hmem : e (n, f n) ∈ Set.range (fun i : ℕ => e (i, f i)) := ⟨n, rfl⟩
  rw [hr] at hmem
  obtain ⟨m, hm⟩ := Set.mem_range.mp hmem
  have hp : (m, g m) = (n, f n) := e.injective hm
  have hmn : m = n := congrArg Prod.fst hp
  subst m
  exact congrArg Prod.snd hp.symm

theorem lower_bound (α : Type) (hα : ℵ₀ ≤ #α) :
    (#α) ^ ℵ₀ ≤ #(CountableSubsets α) := by
  have hprod : #(ℕ × α) = #α := by
    rw [← Cardinal.mul_def, Cardinal.mk_nat, Cardinal.aleph0_mul_eq hα]
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  rw [← Cardinal.mk_nat, Cardinal.power_def]
  exact Cardinal.mk_le_of_injective (codedGraph_injective e)

theorem countable_union_lt {β : Type} {κ : Cardinal.{0}} (hc : ℵ₀ < κ.ord.cof)
    (f : ℕ → Set β) (hf : ∀ n, #(f n) < κ) : #(⋃ n, f n) < κ := by
  have hκ : ℵ₀ < κ := lt_of_lt_of_le hc (Ordinal.cof_ord_le κ)
  have hsup : (⨆ n, #(f n)) < κ := by
    apply Cardinal.iSup_lt_of_lt_cof_ord (f := fun n : ℕ => #(f n))
    · rw [Cardinal.mk_nat]
      exact hc
    · exact hf
  refine lt_of_le_of_lt (Cardinal.mk_iUnion_le f) ?_
  rw [Cardinal.mk_nat]
  exact Cardinal.mul_lt_of_lt (le_of_lt hκ) hκ hsup

theorem main_proof :
    ∀ (α : Type), ℵ₀ ≤ #α →
      #(CountableSubsets α) = (#α) ^ ℵ₀ ∧
      ℵ₀ < ((#α) ^ ℵ₀).ord.cof ∧
      Set.univ ∉ NonMaximalFamily α ∧
      (∀ X Y : Set (CountableSubsets α), X ⊆ Y → Y ∈ NonMaximalFamily α → X ∈ NonMaximalFamily α) ∧
      (∀ f : ℕ → Set (CountableSubsets α),
        (∀ n, f n ∈ NonMaximalFamily α) → (⋃ n, f n) ∈ NonMaximalFamily α) := by
  intro α hα
  have hsize := le_antisymm (upper_bound α hα) (lower_bound α hα)
  have hc : ℵ₀ < ((#α) ^ ℵ₀).ord.cof :=
    Cardinal.lt_cof_ord_power le_rfl (lt_of_lt_of_le Cardinal.one_lt_aleph0 hα)
  refine ⟨hsize, hc, ?_, ?_, ?_⟩
  · change ¬ #(Set.univ : Set (CountableSubsets α)) < (#α) ^ ℵ₀
    rw [Cardinal.mk_univ, hsize]
    exact lt_irrefl _
  · intro X Y hXY hY
    change #X < (#α) ^ ℵ₀
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hXY) hY
  · intro f hf
    exact countable_union_lt hc f hf

end CountableSubsetsProof

theorem OMA.solution : type_of% @OMA.S_mo_268310.main := CountableSubsetsProof.main_proof
