import OMAStatements.S_mo_236784

namespace MomentMapProof

theorem main_proof : ∀ (A : Type*) [Ring A] (d i : A →+ A) (θ : A),
    (∀ x : A, i (θ * x) = i θ * x - θ * i x) →
    let nabla := fun x => d x + θ * x
    let L := fun x => d (i x) + i (d x)
    ∀ x : A, L x - (i (nabla x) + nabla (i x)) = -(i θ) * x := by
  intro A _ d i θ hi
  intro nabla L x
  show d (i x) + i (d x) - (i (d x + θ * x) + (d (i x) + θ * i x)) = -(i θ) * x
  rw [map_add, hi, neg_mul]
  abel

end MomentMapProof

theorem OMA.solution : type_of% @OMA.S_mo_236784.main := MomentMapProof.main_proof
