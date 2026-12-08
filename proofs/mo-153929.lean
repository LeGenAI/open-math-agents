import OMAStatements.S_mo_153929

namespace RestrictionMeetProof

open OMA.S_mo_153929

/-- The one-entry condition fixing coordinate `(m, 0)` to `b`. -/
def single (m : ℕ) (b : Bool) : P :=
  ⟨{((m, 0), b)}, fun i a c ha hc => by
    rw [Finset.mem_singleton, Prod.mk.injEq] at ha hc
    rw [ha.2, hc.2]⟩

theorem single_incompatible (m : ℕ) :
    ¬ ∃ r : P, (single m true).val ⊆ r.val ∧ (single m false).val ⊆ r.val := by
  rintro ⟨r, hpr, hqr⟩
  have h := r.property (m, 0) true false (hpr (Finset.mem_singleton_self _))
    (hqr (Finset.mem_singleton_self _))
  exact absurd h (by decide)

theorem restrict_single (e : Finset ℕ) (m : ℕ) (hm : m ∉ e) :
    restrict e (single m true) = restrict e (single m false) := by
  apply Subtype.ext
  apply Subtype.ext
  simp [restrict, single, Finset.filter_singleton, hm]

theorem main_proof : ∀ (e : Finset ℕ) {B C : Type*} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] (j : P → B) (k : Pe e → C),
    (∀ p q : P, (¬ ∃ r : P, p.val ⊆ r.val ∧ q.val ⊆ r.val) → Disjoint (j p) (j q)) →
    (∀ p, k p ≠ ⊥) →
    ¬ ∃ f : B → C, f ⊥ = ⊥ ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
      ∀ p, f (j p) = k (restrict e p) := by
  intro e B C _ _ j k hdis hk ⟨f, hf0, hfm, hfj⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset e
  have h1 := hfm (j (single m true)) (j (single m false))
  rw [(hdis _ _ (single_incompatible m)).eq_bot, hf0, hfj, hfj, restrict_single e m hm,
    inf_idem] at h1
  exact hk _ h1.symm

end RestrictionMeetProof

theorem OMA.solution : type_of% @OMA.S_mo_153929.main := RestrictionMeetProof.main_proof
