import OMAStatements.S_mo_272110

open Polynomial LaurentPolynomial

namespace Sol

/-- Clearing denominators: some power of `T` times a Laurent matrix is polynomial. -/
theorem exists_poly (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) :
    ∃ (N : ℕ) (P : Matrix (Fin n) (Fin n) ℂ[X]),
      P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) = (T (N : ℤ) : ℂ[T;T⁻¹]) • M := by
  choose e f hf using fun (p : Fin n × Fin n) => LaurentPolynomial.exists_T_pow (M p.1 p.2)
  refine ⟨∑ p, e p, Matrix.of fun i j => f (i, j) * X ^ ((∑ p, e p) - e (i, j)), ?_⟩
  ext i j
  have hle : e (i, j) ≤ ∑ p, e p :=
    Finset.single_le_sum (fun p _ => Nat.zero_le (e p)) (Finset.mem_univ (i, j))
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hf,
    toLaurent_X_pow, mul_T_assoc, T_mul,
    show ((e (i, j) : ℕ) : ℤ) + ((∑ p, e p - e (i, j) : ℕ) : ℤ) = ((∑ p, e p : ℕ) : ℤ) by
      rw [Nat.cast_sub hle]; ring]

/-- Smith normal form (without divisibility) for a polynomial matrix with a left
quasi-inverse `Q * P = c • 1`, `c ≠ 0`. -/
theorem snf (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℂ[X]) (c : ℂ[X]) (hc : c ≠ 0)
    (hQP : Q * P = Matrix.diagonal (fun _ => c)) :
    ∃ (A C : Matrix (Fin n) (Fin n) ℂ[X]) (d : Fin n → ℂ[X]),
      IsUnit A ∧ IsUnit C ∧ P = A * Matrix.diagonal d * C := by
  have hinj : Function.Injective P.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [Matrix.mulVecLin_apply] at hv
    have h1 : Matrix.mulVec (Q * P) v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [hQP] at h1
    funext i
    have h2 := congrFun h1 i
    rw [Matrix.mulVec_diagonal, Pi.zero_apply] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc
  have hrank : Module.finrank ℂ[X] (LinearMap.range P.mulVecLin) =
      Module.finrank ℂ[X] (Fin n → ℂ[X]) := LinearMap.finrank_range_of_inj hinj
  obtain ⟨b', a, ab', hab⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℂ[X] (Fin n)) hrank
  let e : (Fin n → ℂ[X]) ≃ₗ[ℂ[X]] LinearMap.range P.mulVecLin :=
    LinearEquiv.ofInjective _ hinj
  let bN : Module.Basis (Fin n) ℂ[X] (LinearMap.range P.mulVecLin) :=
    (Pi.basisFun ℂ[X] (Fin n)).map e
  have hbN : ∀ j, ((bN j : LinearMap.range P.mulVecLin) : Fin n → ℂ[X]) =
      Matrix.mulVec P (Pi.single j 1) := by
    intro j
    simp only [bN, e, Module.Basis.map_apply, LinearEquiv.ofInjective_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply]
  refine ⟨(Pi.basisFun ℂ[X] (Fin n)).toMatrix b', ab'.toMatrix bN, a, ?_, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _))
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _))
  · refine Matrix.ext fun k j => ?_
    have h1 := congrArg (fun x : LinearMap.range P.mulVecLin => (x : Fin n → ℂ[X]) k)
      (ab'.sum_repr (bN j))
    simp only [Submodule.coe_sum, Submodule.coe_smul, hab, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hbN j, Matrix.mulVec_single_one] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [show P k j = P.col j k from rfl, ← h1]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal entries divide `c` when `Q * (A * D * C) = c • 1` and `C` is invertible. -/
theorem diag_dvd (n : ℕ) (A C Q : Matrix (Fin n) (Fin n) ℂ[X]) (d : Fin n → ℂ[X]) (c : ℂ[X])
    (hC : IsUnit C) (h : Q * (A * Matrix.diagonal d * C) = Matrix.diagonal (fun _ => c))
    (i : Fin n) : d i ∣ c := by
  obtain ⟨w, rfl⟩ := hC
  have hE : ((w : Matrix (Fin n) (Fin n) ℂ[X]) * Q * A) * Matrix.diagonal d =
      c • (1 : Matrix (Fin n) (Fin n) ℂ[X]) := by
    calc ((w : Matrix (Fin n) (Fin n) ℂ[X]) * Q * A) * Matrix.diagonal d
        = (w : Matrix (Fin n) (Fin n) ℂ[X]) * (Q * (A * Matrix.diagonal d * w)) *
            ((w⁻¹ : (Matrix (Fin n) (Fin n) ℂ[X])ˣ) : Matrix (Fin n) (Fin n) ℂ[X]) := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = c • (1 : Matrix (Fin n) (Fin n) ℂ[X]) := by
          rw [h, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul,
            Units.mul_inv]
  have h2 := congrFun (congrFun hE i) i
  rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  exact Dvd.intro_left _ h2

/-- Divisors of `X ^ K` are unit multiples of powers of `X`. -/
theorem assoc_X_pow (p : ℂ[X]) (K : ℕ) (h : p ∣ X ^ K) :
    ∃ (k : ℕ) (v : ℂ[X]), IsUnit v ∧ p = v * X ^ k := by
  obtain ⟨k, -, hk⟩ := (dvd_prime_pow Polynomial.prime_X K).mp h
  obtain ⟨w, hw⟩ := hk.symm
  exact ⟨k, (w : ℂ[X]), w.isUnit, by rw [← hw, mul_comm]⟩

/-- Every integer tuple can be permuted into antitone order. -/
theorem exists_antitone (n : ℕ) (l : Fin n → ℤ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (l ∘ σ) := by
  refine ⟨Tuple.sort (fun i => -l i), fun i j hij => ?_⟩
  have h := Tuple.monotone_sort (fun i => -l i) hij
  simp only [Function.comp_apply] at h ⊢
  linarith

/-- Permuting the diagonal entries changes the outer factors by permutations. -/
theorem perm_diag (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℂ[X]) (d : Fin n → ℂ[X])
    (σ : Equiv.Perm (Fin n)) (hA : IsUnit A) (hC : IsUnit C) :
    ∃ A' C' : Matrix (Fin n) (Fin n) ℂ[X], IsUnit A' ∧ IsUnit C' ∧
      A * Matrix.diagonal d * C = A' * Matrix.diagonal (d ∘ σ) * C' := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨w, rfl⟩ := hC
  refine ⟨(u : Matrix (Fin n) (Fin n) ℂ[X]).submatrix id σ,
    (w : Matrix (Fin n) (Fin n) ℂ[X]).submatrix σ id, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    apply Matrix.isUnit_det_of_right_inverse
      (B := ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ[X])ˣ) : Matrix (Fin n) (Fin n) ℂ[X]).submatrix σ id)
    rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_id_id]
  · rw [Matrix.isUnit_iff_isUnit_det]
    apply Matrix.isUnit_det_of_left_inverse
      (B := ((w⁻¹ : (Matrix (Fin n) (Fin n) ℂ[X])ˣ) : Matrix (Fin n) (Fin n) ℂ[X]).submatrix id σ)
    rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_diagonal_equiv d σ, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_272110.main := by
  intro n M hM
  obtain ⟨u, rfl⟩ := hM
  obtain ⟨N1, P, hP⟩ := Sol.exists_poly n (u : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹])
  obtain ⟨N2, Q, hQ⟩ := Sol.exists_poly n
    ((u⁻¹ : (Matrix (Fin n) (Fin n) ℂ[T;T⁻¹])ˣ) : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹])
  have hQP : Q * P = Matrix.diagonal (fun _ => (X : ℂ[X]) ^ (N2 + N1)) := by
    apply Matrix.map_injective (Polynomial.toLaurent_injective (R := ℂ))
    simp only [Matrix.map_mul, hP, hQ, Matrix.diagonal_map, map_zero, toLaurent_X_pow,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul]
    simp only [Matrix.smul_one_eq_diagonal, ← T_add, Nat.cast_add, add_comm]
  obtain ⟨A, C, d, hA, hC, hPdec⟩ :=
    Sol.snf n P Q ((X : ℂ[X]) ^ (N2 + N1)) (pow_ne_zero _ Polynomial.X_ne_zero) hQP
  have hd : ∀ i, d i ∣ (X : ℂ[X]) ^ (N2 + N1) := fun i =>
    Sol.diag_dvd n A C Q d _ hC (by rw [← hPdec]; exact hQP) i
  choose k v hv hdv using fun i => Sol.assoc_X_pow (d i) _ (hd i)
  obtain ⟨σ, hσ⟩ := Sol.exists_antitone n (fun i => (k i : ℤ) - N1)
  have hA1 : IsUnit (A * Matrix.diagonal v) :=
    hA.mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr hv))
  obtain ⟨A', C', hA', hC', hperm⟩ :=
    Sol.perm_diag n (A * Matrix.diagonal v) C (fun i => (X : ℂ[X]) ^ k i) σ hA1 hC
  have hP2 : P = A' * Matrix.diagonal ((fun i => (X : ℂ[X]) ^ k i) ∘ σ) * C' := by
    rw [← hperm, hPdec, show d = (fun i => v i * X ^ k i) from funext hdv,
      Matrix.mul_assoc A (Matrix.diagonal v), Matrix.diagonal_mul_diagonal]
  have hu : (u : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) =
      (T (-(N1 : ℤ)) : ℂ[T;T⁻¹]) • P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
    rw [hP, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  refine ⟨fun i => (k (σ i) : ℤ) - N1, A', C', hσ, hA', hC', ?_⟩
  have hD : (T (-(N1 : ℤ)) : ℂ[T;T⁻¹]) •
      (Matrix.diagonal ((fun i => (X : ℂ[X]) ^ k i) ∘ σ)).map
        (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) =
      Matrix.diagonal (fun i => (T ((k (σ i) : ℤ) - N1) : ℂ[T;T⁻¹])) := by
    rw [Matrix.diagonal_map (map_zero (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹])),
      ← Matrix.diagonal_smul]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    simp only [Pi.smul_apply, Function.comp_apply, toLaurent_X_pow, smul_eq_mul, ← T_add]
    exact congrArg T (by ring)
  rw [hu, hP2, Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact congrArg (fun D => A'.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) * D *
    C'.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹])) hD
