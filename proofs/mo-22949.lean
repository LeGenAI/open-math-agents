import OMAStatements.S_mo_22949

namespace AdjointMatrixProof

open OMA.S_mo_22949

section

variable {k : Type} [Field k]

lemma mem_sl2_iff (X : Matrix (Fin 2) (Fin 2) k) :
    X ∈ sl2 k ↔ X.trace = 0 := by
  exact LinearMap.mem_ker (f := Matrix.traceLinearMap (Fin 2) k k) (y := X)

lemma ad_preserves (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k)
    (hX : X ∈ sl2 k) : Ad g X ∈ sl2 k ∧ (Ad g X).det = X.det := by
  refine ⟨(mem_sl2_iff _).mpr ?_, Matrix.det_units_conj g X⟩
  exact (Matrix.trace_units_conj g X).trans ((mem_sl2_iff X).mp hX)

lemma ad_product (g h : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) :
    Ad (g * h) X = Ad g (Ad h X) := by
  simp only [Ad, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]

lemma ad_linear (g : GL (Fin 2) k) (c : k) (X Y : Matrix (Fin 2) (Fin 2) k) :
    Ad g (c • X + Y) = c • Ad g X + Ad g Y := by
  unfold Ad
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul]

lemma ad_fixed_iff (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) :
    Ad g X = X ↔ g.val * X = X * g.val := by
  exact Units.mul_inv_eq_iff_eq_mul g (a := g.val * X) (c := X)

lemma ad_kernel (g : GL (Fin 2) k) :
    (∀ X ∈ sl2 k, Ad g X = X) ↔ g ∈ Subgroup.center (GL (Fin 2) k) := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · intro h
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j hij
    have hE : Matrix.single i j (1 : k) ∈ sl2 k :=
      (mem_sl2_iff _).mpr (Matrix.trace_single_eq_of_ne i j (1 : k) hij)
    exact ((ad_fixed_iff g _).mp (h _ hE)).symm
  · rintro ⟨a, ha⟩ X _
    apply (ad_fixed_iff g X).mpr
    rw [← ha]
    exact Matrix.scalar_comm a (Commute.all a) X

end

theorem main_proof :
    ∀ (k : Type) [Field k],
      (∀ (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k),
          X ∈ sl2 k → Ad g X ∈ sl2 k ∧ (Ad g X).det = X.det) ∧
      (∀ (g h : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k), Ad (g * h) X = Ad g (Ad h X)) ∧
      (∀ (g : GL (Fin 2) k) (c : k) (X Y : Matrix (Fin 2) (Fin 2) k),
          Ad g (c • X + Y) = c • Ad g X + Ad g Y) ∧
      (∀ g : GL (Fin 2) k,
          (∀ X ∈ sl2 k, Ad g X = X) ↔ g ∈ Subgroup.center (GL (Fin 2) k)) := by
  intro k inst
  exact ⟨ad_preserves, ad_product, ad_linear, ad_kernel⟩

end AdjointMatrixProof

theorem OMA.solution : type_of% @OMA.S_mo_22949.main := AdjointMatrixProof.main_proof
