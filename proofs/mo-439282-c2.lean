import OMAStatements.S_mo_439282_c2

namespace OMA.S_mo_439282_c2

universe u

noncomputable section

/- The exponential solves the linear differential equation with generator δ.
   Applying the exponential for -δ to any solution recovers its initial value. -/

section Exponential

variable {A : Type u} [CStarAlgebra A]

private def flow (δ : A →L[ℂ] A) (z : ℂ) : A →L[ℂ] A :=
  NormedSpace.exp (z • δ)

private lemma flow_zero (δ : A →L[ℂ] A) (a : A) : flow δ 0 a = a := by
  have h0 : ((0 : ℂ) • δ) = 0 := zero_smul ℂ δ
  have h : flow δ 0 = 1 := by
    unfold flow
    erw [h0]
    exact NormedSpace.exp_zero
  rw [h]
  rfl

set_option maxHeartbeats 400000 in
private lemma flow_deriv (δ : A →L[ℂ] A) (a : A) (z : ℂ) :
    HasDerivAt (fun w : ℂ => flow δ w a) (δ (flow δ z a)) z := by
  have h := (hasDerivAt_exp_smul_const' δ z).clm_apply (hasDerivAt_const z a)
  change HasDerivAt (fun w : ℂ => flow δ w a)
    (δ (flow δ z a) + flow δ z 0) z at h
  rw [map_zero, add_zero] at h
  exact h

set_option maxHeartbeats 400000 in
private lemma undo_deriv (δ : A →L[ℂ] A) (f : ℂ → A) (z : ℂ)
    (hf : HasDerivAt f (δ (f z)) z) :
    HasDerivAt (fun w : ℂ => flow (-δ) w (f w)) 0 z := by
  have h := (hasDerivAt_exp_smul_const (-δ) z).clm_apply hf
  change HasDerivAt (fun w : ℂ => flow (-δ) w (f w))
    (flow (-δ) z (-(δ (f z))) + flow (-δ) z (δ (f z))) z at h
  rw [map_neg, neg_add_cancel] at h
  exact h

private lemma undo_solution (δ : A →L[ℂ] A) (f : ℂ → A)
    (hf : ∀ z, HasDerivAt f (δ (f z)) z) (z : ℂ) :
    flow (-δ) z (f z) = f 0 := by
  have h := fun w => undo_deriv δ f w (hf w)
  exact (is_const_of_deriv_eq_zero (f := fun w : ℂ => flow (-δ) w (f w))
    (fun w => (h w).differentiableAt) (fun w => (h w).deriv) z 0).trans
    (flow_zero (-δ) (f 0))

private lemma flow_left_inv (δ : A →L[ℂ] A) (z : ℂ) (a : A) :
    flow (-δ) z (flow δ z a) = a :=
  (undo_solution δ (fun w => flow δ w a) (flow_deriv δ a) z).trans (flow_zero δ a)

private lemma flow_right_inv (δ : A →L[ℂ] A) (z : ℂ) (a : A) :
    flow δ z (flow (-δ) z a) = a := by
  have h := flow_left_inv (-δ) z a
  rw [neg_neg] at h
  exact h

private lemma flow_product_deriv (δ : A →L[ℂ] A) (hd : IsDerivation δ)
    (a b : A) (z : ℂ) :
    HasDerivAt (fun w : ℂ => flow δ w a * flow δ w b)
      (δ (flow δ z a * flow δ z b)) z := by
  rw [hd (flow δ z a) (flow δ z b)]
  exact (flow_deriv δ a z).mul (flow_deriv δ b z)

private lemma flow_mul (δ : A →L[ℂ] A) (hd : IsDerivation δ)
    (z : ℂ) (a b : A) : flow δ z (a * b) = flow δ z a * flow δ z b := by
  have h : flow (-δ) z (flow δ z a * flow δ z b) = flow δ 0 a * flow δ 0 b :=
    undo_solution δ (fun w => flow δ w a * flow δ w b) (flow_product_deriv δ hd a b) z
  rw [flow_zero δ a, flow_zero δ b] at h
  exact (congrArg (flow δ z) h.symm).trans (flow_right_inv δ z _)

private lemma flow_one (δ : A →L[ℂ] A) (hd : IsDerivation δ) (z : ℂ) :
    flow δ z 1 = 1 := by
  have h := flow_mul δ hd z 1 (flow (-δ) z 1)
  rw [one_mul, flow_right_inv, mul_one] at h
  exact h.symm

private def flowEquiv (δ : A →L[ℂ] A) (hd : IsDerivation δ) (z : ℂ) : A ≃ₐ[ℂ] A where
  toFun := flow δ z
  invFun := flow (-δ) z
  left_inv := flow_left_inv δ z
  right_inv := flow_right_inv δ z
  map_add' := (flow δ z).map_add
  map_mul' := flow_mul δ hd z
  commutes' r := by
    change flow δ z (algebraMap ℂ A r) = algebraMap ℂ A r
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.map_smul, flow_one δ hd]

set_option maxHeartbeats 400000 in
private lemma flow_series (δ : A →L[ℂ] A) (hd : IsDerivation δ) :
    IsExp δ (flowEquiv δ hd 1) := by
  intro a
  change HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (δ ^ n) a)
    (NormedSpace.exp ((1 : ℂ) • δ) a)
  rw [one_smul]
  have h := (ContinuousLinearMap.apply ℂ A a).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) δ)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] at h
  exact h

private lemma flow_map_zero (δ : A →L[ℂ] A) (hd : IsDerivation δ) (e : Idem A) :
    e.map (flowEquiv δ hd 0 : A →+* A) = e := by
  have h : (flowEquiv δ hd 0 : A →+* A) = RingHom.id A :=
    RingHom.ext fun a => flow_zero δ a
  rw [h] <;> rfl

end Exponential

/- For idempotents p and q, the element below intertwines p with q.
   It is a unit whenever q is sufficiently close to p. -/

section Intertwiner

variable {R : Type u} [Ring R]

private def inter (p q : R) : R := q * p + (1 - q) * (1 - p)

private lemma inter_self (p : R) (hp : p * p = p) : inter p p = 1 := by
  have h : p * (1 - p) = 0 := by rw [mul_one_sub, hp, sub_self]
  rw [inter, hp, one_sub_mul, h, sub_zero, add_sub_cancel]

private lemma inter_mul (p q : R) (hp : p * p = p) : inter p q * p = q * p := by
  have h : (1 - p) * p = 0 := by rw [one_sub_mul, hp, sub_self]
  rw [inter, add_mul, mul_assoc, hp, mul_assoc, h, mul_zero, add_zero]

private lemma mul_inter (p q : R) (hq : q * q = q) : q * inter p q = q * p := by
  have h : q * (1 - q) = 0 := by rw [mul_one_sub, hq, sub_self]
  rw [inter, mul_add, ← mul_assoc, hq, ← mul_assoc, h, zero_mul, add_zero]

private lemma inter_factors (p q : R) (hp : p * p = p) (hq : q * q = q)
    (hu : IsUnit (inter p q)) : ∃ x y : R, x * y = q ∧ y * x = p := by
  obtain ⟨u, hu⟩ := hu
  have h : (u : R) * p = q * (u : R) := by
    rw [hu, inter_mul p q hp, mul_inter p q hq]
  refine ⟨(u : R) * p, (↑u⁻¹ : R), ?_, ?_⟩
  · rw [h, mul_assoc, Units.mul_inv, mul_one]
  · exact Units.inv_mul_cancel_left u p

end Intertwiner

private lemma inter_open {R : Type u} [NormedRing R] [CompleteSpace R]
    (p : R) (q : ℂ → R) (hc : Continuous q) :
    IsOpen {z : ℂ | IsUnit (inter p (q z))} := by
  have h1 : Continuous (fun _ : ℂ => (1 : R)) := continuous_const
  have h : Continuous (fun z => inter p (q z)) :=
    (hc.mul_const p).add ((h1.sub hc).mul_const (1 - p))
  exact Units.isOpen.preimage h

/- Work on generators of the quotient, keeping the size of each matrix fixed
   along the path. The matrix norm here also works on the empty index type. -/

section Generators

variable {A : Type u} [Ring A]

private def gen (e : Idem A) : K0 A :=
  QuotientAddGroup.mk (FreeAbelianGroup.of e)

private lemma gen_rel (e f : Idem A)
    (x : Matrix (Fin e.1) (Fin f.1) A) (y : Matrix (Fin f.1) (Fin e.1) A)
    (hx : x * y = e.2.1) (hy : y * x = f.2.1) : gen e = gen f := by
  unfold gen
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact AddSubgroup.subset_closure (Or.inr ⟨e, f, rfl, x, y, hx, hy⟩)

private lemma gen_inter {n : ℕ} (p q : Matrix (Fin n) (Fin n) A)
    (hp : p * p = p) (hq : q * q = q) (hu : IsUnit (inter p q)) :
    gen (A := A) ⟨n, q, hq⟩ = gen (A := A) ⟨n, p, hp⟩ := by
  obtain ⟨x, y, hx, hy⟩ := inter_factors p q hp hq hu
  exact gen_rel (A := A) ⟨n, q, hq⟩ ⟨n, p, hp⟩ x y hx hy

private lemma gen_map (φ : A →+* A) (e : Idem A) : K0.map φ (gen e) = gen (e.map φ) := by
  unfold K0.map gen
  rw [QuotientAddGroup.map_mk, FreeAbelianGroup.map_of_apply]

private lemma map_eq_id (φ : A →+* A) (h : ∀ e : Idem A, gen (e.map φ) = gen e) :
    K0.map φ = AddMonoidHom.id (K0 A) := by
  refine QuotientAddGroup.addMonoidHom_ext (AddSubgroup.closure (Rel A)) ?_
  refine FreeAbelianGroup.lift_ext _ _ ?_
  intro e
  change K0.map φ (gen e) = gen e
  exact (gen_map φ e).trans (h e)

end Generators

section Homotopy

variable {A : Type u} [CStarAlgebra A]

set_option maxHeartbeats 400000 in
private lemma matrix_inter_open {n : ℕ} (p : ℂ → Matrix (Fin n) (Fin n) A)
    (hc : Continuous p) (z : ℂ) :
    IsOpen {w : ℂ | IsUnit (inter (p z) (p w))} := by
  have hcomp : CompleteSpace (Matrix (Fin n) (Fin n) A) := inferInstance
  exact @inter_open (Matrix (Fin n) (Fin n) A) Matrix.linftyOpNormedRing hcomp (p z) p hc

private lemma gen_locally_constant {n : ℕ} (p : ℂ → Matrix (Fin n) (Fin n) A)
    (hp : ∀ z, p z * p z = p z) (hc : Continuous p) :
    IsLocallyConstant (fun z => gen (A := A) ⟨n, p z, hp z⟩) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr ?_
  intro z
  refine ⟨{w | IsUnit (inter (p z) (p w))}, matrix_inter_open p hc z, ?_, ?_⟩
  · change IsUnit (inter (p z) (p z))
    rw [inter_self (p z) (hp z)]
    exact isUnit_one
  · intro w hw
    exact gen_inter (p z) (p w) (hp z) (hp w) hw

private lemma gen_flow (δ : A →L[ℂ] A) (hd : IsDerivation δ) (e : Idem A) :
    gen (e.map (flowEquiv δ hd 1 : A →+* A)) = gen e := by
  let p : ℂ → Matrix (Fin e.1) (Fin e.1) A :=
    fun z => e.2.1.map (flowEquiv δ hd z : A →+* A)
  have hp : ∀ z, p z * p z = p z := fun z => (e.map (flowEquiv δ hd z : A →+* A)).2.2
  have hc : Continuous p := by
    apply continuous_matrix
    intro i j
    change Continuous (fun z : ℂ => flow δ z (e.2.1 i j))
    exact continuous_iff_continuousAt.mpr fun z => (flow_deriv δ (e.2.1 i j) z).continuousAt
  have h : gen (e.map (flowEquiv δ hd 1 : A →+* A)) =
      gen (e.map (flowEquiv δ hd 0 : A →+* A)) :=
    (gen_locally_constant p hp hc).apply_eq_of_preconnectedSpace 1 0
  rw [flow_map_zero] at h
  exact h

private lemma flow_K0 (δ : A →L[ℂ] A) (hd : IsDerivation δ) :
    K0.map (flowEquiv δ hd 1 : A →+* A) = AddMonoidHom.id (K0 A) :=
  map_eq_id _ (gen_flow δ hd)

end Homotopy

/- The trace of a block matrix over M₂(ℂ) is computed by taking two traces.
   First check additivity under the precise reindexing used by Idem.sum. -/

private lemma trace_blocks {A : Type u} [Ring A] {m n : ℕ}
    (x : Matrix (Fin m) (Fin m) A) (y : Matrix (Fin n) (Fin n) A) :
    Matrix.trace ((Matrix.fromBlocks x 0 0 y).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) = Matrix.trace x + Matrix.trace y := by
  let d := fun i : Fin m ⊕ Fin n => Matrix.fromBlocks x 0 0 y i i
  calc
    _ = ∑ i : Fin m ⊕ Fin n, d i := finSumFinEquiv.symm.sum_comp d
    _ = _ := Fintype.sum_sum_type d

section Trace

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

private def value (e : Idem Mat₂) : ℂ := Matrix.trace (Matrix.trace e.2.1)

private lemma value_sum (e f : Idem Mat₂) : value (e.sum f) = value e + value f := by
  have h := trace_blocks (A := Mat₂) e.2.1 f.2.1
  unfold value Idem.sum
  dsimp only
  erw [h]
  exact Matrix.trace_add _ _

private lemma trace_product {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) Mat₂) (y : Matrix (Fin n) (Fin m) Mat₂) :
    Matrix.trace (Matrix.trace (x * y)) =
      ∑ i : Fin m, ∑ j : Fin n, Matrix.trace (x i j * y j i) := by
  change Matrix.trace (∑ i : Fin m, (x * y) i i) = _
  simp only [Matrix.trace_sum, Matrix.mul_apply]

private lemma trace_exchange {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) Mat₂) (y : Matrix (Fin n) (Fin m) Mat₂) :
    Matrix.trace (Matrix.trace (x * y)) = Matrix.trace (Matrix.trace (y * x)) := by
  rw [trace_product, trace_product, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  exact Matrix.trace_mul_comm (x i j) (y j i)

private lemma value_rel (e f : Idem Mat₂)
    (x : Matrix (Fin e.1) (Fin f.1) Mat₂) (y : Matrix (Fin f.1) (Fin e.1) Mat₂)
    (hx : x * y = e.2.1) (hy : y * x = f.2.1) : value e = value f := by
  unfold value
  rw [← hx, ← hy]
  exact trace_exchange x y

private lemma trace_kernel :
    AddSubgroup.closure (Rel Mat₂) ≤ (FreeAbelianGroup.lift value).ker := by
  rw [AddSubgroup.closure_le]
  rintro z (⟨e, f, rfl⟩ | ⟨e, f, rfl, x, y, hx, hy⟩)
  · apply AddMonoidHom.mem_ker.mpr
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, value_sum, sub_self]
  · apply AddMonoidHom.mem_ker.mpr
    rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      value_rel e f x y hx hy, sub_self]

private def traceK : K0 Mat₂ →+ ℂ :=
  QuotientAddGroup.lift (AddSubgroup.closure (Rel Mat₂)) (FreeAbelianGroup.lift value)
    trace_kernel

private lemma traceK_gen (e : Idem Mat₂) : traceK (gen e) = value e := by
  unfold traceK gen
  rw [QuotientAddGroup.lift_mk', FreeAbelianGroup.lift_apply_of]

private def unitIdem : Idem Mat₂ := ⟨1, 1, Matrix.one_mul _⟩

private lemma unit_value : value unitIdem = 2 := by
  change Matrix.trace (Matrix.trace (1 : Matrix (Fin 1) (Fin 1) Mat₂)) = 2
  rw [Matrix.trace_fin_one, Matrix.one_apply_eq, Matrix.trace_fin_two,
    Matrix.one_apply_eq, Matrix.one_apply_eq, one_add_one_eq_two]

private lemma id_ne_zero : AddMonoidHom.id (K0 Mat₂) ≠ 0 := by
  intro h
  have hz : gen unitIdem = 0 := DFunLike.congr_fun h (gen unitIdem)
  have ht := congrArg traceK hz
  rw [traceK_gen, unit_value, map_zero] at ht
  exact two_ne_zero ht

end Trace

/- The inner derivation given by the first diagonal matrix unit fixes the
   upper right matrix unit, so it is nonzero. -/

private def commDer {A : Type u} [CStarAlgebra A] (a : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A a - (ContinuousLinearMap.mul ℂ A).flip a

private lemma commDer_rule {A : Type u} [CStarAlgebra A] (a : A) :
    IsDerivation (commDer a) := by
  intro x y
  change a * (x * y) - x * y * a = (a * x - x * a) * y + x * (a * y - y * a)
  simp only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]

section Example

open scoped Matrix.Norms.L2Operator

private def corner : Mat₂ := Matrix.single 0 0 1

private def upper : Mat₂ := Matrix.single 0 1 1

private lemma corner_upper : corner * upper = upper := by
  unfold corner upper
  rw [Matrix.single_mul_single_same, one_mul]

private lemma upper_corner : upper * corner = 0 := by
  have h : (1 : Fin 2) ≠ 0 := by omega
  unfold upper corner
  rw [Matrix.single_mul_single_of_ne _ _ _ _ h]

private lemma upper_ne_zero : upper ≠ 0 := by
  intro h
  have h' := congrArg (fun M : Mat₂ => M 0 1) h
  change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) 0 1 = 0 at h'
  rw [Matrix.single_apply_same] at h'
  exact one_ne_zero h'

private lemma commDer_ne_zero : commDer corner ≠ 0 := by
  intro h
  have he : corner * upper - upper * corner = 0 := DFunLike.congr_fun h upper
  rw [corner_upper, upper_corner, sub_zero] at he
  exact upper_ne_zero he

set_option maxHeartbeats 400000 in
private lemma concrete_example :
    ∃ (A : Type) (_ : CStarAlgebra A) (δ : A →L[ℂ] A) (φ : A ≃ₐ[ℂ] A),
      δ ≠ 0 ∧ IsDerivation δ ∧ IsExp δ φ ∧ K0.map (φ : A →+* A) ≠ 0 := by
  have hd := commDer_rule corner
  refine ⟨Mat₂, inferInstance, commDer corner, flowEquiv (commDer corner) hd 1,
    commDer_ne_zero, hd, flow_series _ hd, ?_⟩
  intro he
  exact id_ne_zero ((flow_K0 (commDer corner) hd).symm.trans he)

end Example

end

theorem main_proof :
    (∀ (A : Type u) [CStarAlgebra A] (δ : A →L[ℂ] A), IsDerivation δ →
      ∃ φ : A ≃ₐ[ℂ] A, IsExp δ φ ∧ K0.map (φ : A →+* A) = AddMonoidHom.id (K0 A)) ∧
    (∃ (A : Type) (_ : CStarAlgebra A) (δ : A →L[ℂ] A) (φ : A ≃ₐ[ℂ] A),
      δ ≠ 0 ∧ IsDerivation δ ∧ IsExp δ φ ∧ K0.map (φ : A →+* A) ≠ 0) := by
  refine ⟨?_, concrete_example⟩
  intro A inst δ hd
  exact ⟨flowEquiv δ hd 1, flow_series δ hd, flow_K0 δ hd⟩

end OMA.S_mo_439282_c2

theorem OMA.solution : type_of% @OMA.S_mo_439282_c2.main := OMA.S_mo_439282_c2.main_proof
