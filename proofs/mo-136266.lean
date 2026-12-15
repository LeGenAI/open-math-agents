import OMAStatements.S_mo_136266

namespace ProductFieldsProof

open OMA.S_mo_136266

theorem field_projective (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Module.Projective K V := by
  obtain ⟨b, _, hspan, hli⟩ := exists_linearIndependent K (Set.univ : Set V)
  have htop : Submodule.span K (Set.range ((↑) : b → V)) = ⊤ := by
    rw [Subtype.range_coe, hspan, Submodule.span_univ]
  exact Module.Projective.of_basis (Module.Basis.mk hli (ge_of_eq htop))

theorem regular_sequence {K : Type} [Field K] (f : ℕ → K) :
    ∃ g : ℕ → K, f * g * f = f := by
  refine ⟨fun n => (f n)⁻¹, ?_⟩
  funext n
  exact mul_inv_mul_cancel (f n)

theorem one_not_mem (K : Type) [Field K] : (1 : ℕ → K) ∉ finSuppIdeal K := by
  intro h
  change (Function.support (fun _ : ℕ => (1 : K))).Finite at h
  rw [Function.support_const (ι := ℕ) (one_ne_zero : (1 : K) ≠ 0)] at h
  exact Set.infinite_univ h

theorem annihilated_eq_zero {K : Type} [Field K] (x : ℕ → K)
    (h : ∀ e ∈ finSuppIdeal K, e * x = 0) : x = 0 := by
  funext n
  let e : ℕ → K := fun m => if m = n then 1 else 0
  have he : e ∈ finSuppIdeal K := by
    change (Function.support e).Finite
    refine (Set.finite_singleton n).subset ?_
    intro m hm
    apply Set.mem_singleton_iff.mpr
    by_contra hmn
    have hzero : e m = 0 := if_neg hmn
    exact (Function.mem_support.mp hm) hzero
  have hen : e n = 1 := if_pos (rfl : n = n)
  have hn := congrFun (h e he) n
  change e n * x n = (0 : K) at hn
  rw [hen, one_mul] at hn
  exact hn

theorem quotient_zero_iff {K : Type} [Field K] (f : ℕ → K) :
    (Submodule.mkQ (finSuppIdeal K)) f = 0 ↔ f ∈ finSuppIdeal K :=
  Submodule.Quotient.mk_eq_zero (finSuppIdeal K) (x := f)

theorem no_section (K : Type) [Field K] :
    ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
        (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  let q := Submodule.mkQ (finSuppIdeal K)
  let t : (ℕ → K) →ₗ[ℕ → K] (ℕ → K) := s.comp q
  have hz : t 1 = 0 := by
    apply annihilated_eq_zero
    intro e he
    have hq : q e = 0 := (quotient_zero_iff e).mpr he
    have ht : t e = 0 := (congrArg s hq).trans s.map_zero
    have hmul : t (e * 1) = e * t 1 := t.map_smul e 1
    rw [mul_one, ht] at hmul
    exact hmul.symm
  have hid : q (t 1) = q 1 := LinearMap.congr_fun hs (q 1)
  have hone : q 1 = 0 := hid.symm.trans ((congrArg q hz).trans q.map_zero)
  exact one_not_mem K ((quotient_zero_iff (1 : ℕ → K)).mp hone)

theorem main_proof :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V], Module.Projective K V) ∧
    (∀ (K : Type) [Field K],
      (∀ f : ℕ → K, ∃ g : ℕ → K, f * g * f = f) ∧
      ¬ ∃ s : ((ℕ → K) ⧸ finSuppIdeal K) →ₗ[ℕ → K] (ℕ → K),
          (Submodule.mkQ (finSuppIdeal K)).comp s = LinearMap.id) := by
  constructor
  · intro K V _ _ _
    exact field_projective K V
  · intro K _
    exact ⟨regular_sequence, no_section K⟩

end ProductFieldsProof

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := ProductFieldsProof.main_proof
