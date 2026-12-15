import OMAStatements.S_mo_110910

namespace PadicReductionCounterexample

open OMA.S_mo_110910

theorem square_decomposable (R K : Type) [Ring R] [Field K] [Module R K] :
    Decomposable R (K × K) := by
  refine ⟨LinearMap.range (LinearMap.inl R K K), LinearMap.range (LinearMap.inr R K K),
    ?_, ?_, LinearMap.isCompl_range_inl_inr⟩
  · apply (Submodule.ne_bot_iff _).mpr
    refine ⟨(1, 0), ⟨1, rfl⟩, ?_⟩
    intro h
    exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  · apply (Submodule.ne_bot_iff _).mpr
    refine ⟨(0, 1), ⟨1, rfl⟩, ?_⟩
    intro h
    exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem square_divisible (K : Type) [Field K] [CharZero K] (n : ℕ) (hn : n ≠ 0) :
    ∀ v : K × K, ∃ w : K × K, n • w = v := by
  have h (x : K) : n • (x / (n : K)) = x := by
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ x (Nat.cast_ne_zero.mpr hn)
  intro v
  refine ⟨(v.1 / (n : K), v.2 / (n : K)), ?_⟩
  apply Prod.ext
  · exact h v.1
  · exact h v.2

theorem reduction_subsingleton (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    (p k : ℕ) (h : ∀ v : A, ∃ w : A, (p ^ k) • w = v) :
    Subsingleton (Reduction R A p k) := by
  have htop : pPowerSubmodule R A p k = ⊤ := by
    unfold pPowerSubmodule
    apply LinearMap.range_eq_top.mpr
    intro v
    obtain ⟨w, hw⟩ := h v
    refine ⟨w, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    exact hw
  exact Submodule.Quotient.subsingleton_iff.mpr htop

theorem not_decomposable (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    [Subsingleton A] : ¬ Decomposable R A := by
  rintro ⟨U, _, hU, _, _⟩
  obtain ⟨x, _, hx⟩ := (Submodule.ne_bot_iff U).mp hU
  exact hx (Subsingleton.elim x 0)

abbrev R0 : Type := MonoidAlgebra ℤ_[2] PUnit.{1}

noncomputable def scalarMap : R0 →+* ℚ_[2] :=
  (MonoidAlgebra.lift ℤ_[2] ℚ_[2] PUnit.{1} (1 : PUnit.{1} →* ℚ_[2])).toRingHom

def M0 : Type := ℚ_[2] × ℚ_[2]

noncomputable instance m0AddCommGroup : AddCommGroup M0 :=
  inferInstanceAs (AddCommGroup (ℚ_[2] × ℚ_[2]))

noncomputable instance m0Module : Module R0 M0 :=
  letI : Module R0 ℚ_[2] := Module.compHom ℚ_[2] scalarMap
  inferInstanceAs (Module R0 (ℚ_[2] × ℚ_[2]))

theorem m0_decomposable : Decomposable R0 M0 := by
  letI : Module R0 ℚ_[2] := Module.compHom ℚ_[2] scalarMap
  exact square_decomposable R0 ℚ_[2]

theorem m0_reduction_subsingleton (k : ℕ) : Subsingleton (Reduction R0 M0 2 k) := by
  have hn : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  exact reduction_subsingleton R0 M0 2 k (square_divisible ℚ_[2] (2 ^ k) hn)

theorem main_disproof : ¬ (
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
      (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ_[p] G) M],
      (Decomposable (MonoidAlgebra ℤ_[p] G) M ↔
        ∃ k : ℕ, 0 < k ∧ Decomposable (MonoidAlgebra ℤ_[p] G)
          (Reduction (MonoidAlgebra ℤ_[p] G) M p k)) ∧
      (Indecomposable (MonoidAlgebra ℤ_[p] G) M ↔
        ∃ k : ℕ, 0 < k ∧ Indecomposable (MonoidAlgebra ℤ_[p] G)
          (Reduction (MonoidAlgebra ℤ_[p] G) M p k))) := by
  intro h
  obtain ⟨k, _, hk⟩ := (h 2 PUnit.{1} M0).1.mp m0_decomposable
  letI : Subsingleton (Reduction R0 M0 2 k) := m0_reduction_subsingleton k
  exact not_decomposable R0 (Reduction R0 M0 2 k) hk

end PadicReductionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := PadicReductionCounterexample.main_disproof
