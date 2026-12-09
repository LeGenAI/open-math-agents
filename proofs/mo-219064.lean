import OMAStatements.S_mo_219064

namespace HypersurfaceActionProof

open OMA.S_mo_219064

private theorem aeval_scale {k : Type} [Field k] {m d : ℕ}
    {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous d)
    (p : Fin m → MvPolynomial (Fin m) k) (t : k) :
    MvPolynomial.aeval (fun i => MvPolynomial.C t * p i) f =
      t ^ d • MvPolynomial.aeval p f := by
  rw [MvPolynomial.smul_eq_C_mul, f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hprod : (∏ i ∈ s.support, (MvPolynomial.C t * p i) ^ s i) =
      MvPolynomial.C (t ^ d) * ∏ i ∈ s.support, p i ^ s i := by
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum s.support (fun i => s i)
      (MvPolynomial.C t : MvPolynomial (Fin m) k), ← hf.degree_eq_sum_deg_support hs, map_pow]
  simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  rw [hprod, mul_left_comm]

private theorem act_scale {k : Type} [Field k] {m d : ℕ}
    (A : Matrix (Fin m) (Fin m) k) (t : k)
    {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous d) :
    act (t • A) f = t ^ d • act A f := by
  have hrow (i : Fin m) : (∑ j, MvPolynomial.C ((t • A) i j) * MvPolynomial.X j) =
      MvPolynomial.C t * ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j := by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  unfold act
  simp only [hrow]
  exact aeval_scale hf (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) t

private theorem act_identity {k : Type} [Field k] {m : ℕ}
    (f : MvPolynomial (Fin m) k) : act (1 : Matrix (Fin m) (Fin m) k) f = f := by
  have hrow (i : Fin m) :
      (∑ j, MvPolynomial.C ((1 : Matrix (Fin m) (Fin m) k) i j) * MvPolynomial.X j) =
        MvPolynomial.X (R := k) i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [Matrix.one_apply_eq, map_one, one_mul]
    · intro j _ hj
      simp only [Matrix.one_apply_ne' hj, map_zero, zero_mul]
  simpa only [act, hrow] using MvPolynomial.aeval_X_left_apply f

private theorem act_scalar {k : Type} [Field k] {m d : ℕ}
    (z : k) {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous d) :
    act (z • (1 : Matrix (Fin m) (Fin m) k)) f = z ^ d • f := by
  rw [act_scale _ z hf, act_identity]

private theorem det_scalar {k : Type} [Field k] (m : ℕ) (z : k) :
    (z • (1 : Matrix (Fin m) (Fin m) k)).det = z ^ m := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

theorem main_proof : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d : ℕ),
    (∀ f g : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous d → g.IsHomogeneous d →
      ((∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) k, IsUnit A.det ∧
          ∃ c : k, c ≠ 0 ∧ act A f = c • g) ↔
        (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) k, A.det = 1 ∧
          ∃ c : k, c ≠ 0 ∧ act A f = c • g))) ∧
    ((n + 1) ∣ d ↔
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) k, A.det = 1 → (∃ z : k, A = z • 1) →
        ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous d → act A f = f) := by
  intro k _ _ _ n d
  constructor
  · intro f g hf _hg
    constructor
    · rintro ⟨A, hA, c, hc, hfg⟩
      have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
      have hpos : 0 < n + 1 := Nat.succ_pos n
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((A.det)⁻¹) hpos
      have ht0 : t ≠ 0 := by
        intro h
        apply inv_ne_zero hdet
        rw [← ht, h, zero_pow (Nat.succ_ne_zero n)]
      refine ⟨t • A, ?_, t ^ d * c, mul_ne_zero (pow_ne_zero d ht0) hc, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, ht, inv_mul_cancel₀ hdet]
      · rw [act_scale A t hf, hfg, smul_smul]
    · rintro ⟨A, hA, c, hc, hfg⟩
      have hunit : IsUnit A.det := by
        rw [hA]
        exact isUnit_one
      exact ⟨A, hunit, c, hc, hfg⟩
  · constructor
    · rintro ⟨e, he⟩ A hA ⟨z, rfl⟩ f hf
      have hz : z ^ (n + 1) = 1 := (det_scalar (n + 1) z).symm.trans hA
      have hzd : z ^ d = 1 := by rw [he, pow_mul, hz, one_pow]
      rw [act_scalar z hf, hzd, one_smul]
    · intro h
      letI : NeZero ((n + 1 : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)⟩
      obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n + 1)
      have hdet : (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)).det = 1 :=
        (det_scalar (n + 1) z).trans hz.pow_eq_one
      let f : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X 0 ^ d
      have hf : f.IsHomogeneous d := MvPolynomial.isHomogeneous_X_pow 0 d
      have hf0 : f ≠ 0 := pow_ne_zero d (MvPolynomial.X_ne_zero (0 : Fin (n + 1)))
      have hfix := h (z • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) hdet ⟨z, rfl⟩ f hf
      rw [act_scalar z hf] at hfix
      exact hz.dvd_of_pow_eq_one d (smul_left_injective k hf0 (hfix.trans (one_smul k f).symm))

end HypersurfaceActionProof

theorem OMA.solution : type_of% @OMA.S_mo_219064.main := HypersurfaceActionProof.main_proof
