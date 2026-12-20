import OMAStatements.S_mo_345725
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Rat.Encodable

namespace Sol

theorem part3 (B : Type) [CommRing B] [Nontrivial B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] :
    ¬ Nonempty (ℝ →ₐ[ℚ] B) := by
  rintro ⟨f⟩
  obtain ⟨n, g, hg⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℚ B)
  have hc : Countable (MvPolynomial (Fin n) ℚ) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (MvPolynomial.cardinalMk_le_max (σ := Fin n) (R := ℚ)).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  have hB : Countable B := hg.countable
  have hR : Countable ℝ := (RingHom.injective f.toRingHom).countable
  exact (not_countable (α := ℝ)) hR

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_345725.main :=
  ⟨inferInstance, ⟨AlgHom.id ℚ ℝ⟩, fun B _ _ _ _ => Sol.part3 B⟩
