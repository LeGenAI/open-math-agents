import OMAStatements.S_mo_88967

namespace TranscendentalPowerProof

open OMA.S_mo_88967

private noncomputable def powerCandidate (b c : ℂ) (k : ℤ) : ℂ :=
  Complex.exp ((Complex.log c + k * (2 * Real.pi * Complex.I)) / b)

private theorem exists_power_candidate {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ k : ℤ, powerCandidate b (a ^ b) k = a := by
  have hc : a ^ b ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hb).2 ha
  have hexp : Complex.exp (Complex.log a * b) = Complex.exp (Complex.log (a ^ b)) :=
    (Complex.cpow_def_of_ne_zero ha b).symm.trans (Complex.exp_log hc).symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiv : Complex.log a =
      (Complex.log (a ^ b) + k * (2 * Real.pi * Complex.I)) / b :=
    (eq_div_iff hb).2 hk
  refine ⟨k, ?_⟩
  unfold powerCandidate
  rw [← hdiv, Complex.exp_log ha]

private theorem countable_typeII : {a : ℂ | TypeII a}.Countable := by
  letI : Countable {z : ℂ // IsAlgebraic ℤ z} := (Algebraic.countable ℤ ℂ).to_subtype
  let candidate : {z : ℂ // IsAlgebraic ℤ z} × {z : ℂ // IsAlgebraic ℤ z} × ℤ → ℂ :=
    fun p => powerCandidate p.1.val p.2.1.val p.2.2
  refine (Set.countable_range candidate).mono ?_
  intro a hType
  change TypeII a at hType
  unfold TypeII at hType
  obtain ⟨ha, b, hb, hb_alg, hc_alg⟩ := hType
  have ha0 : a ≠ 0 := by
    change ¬ IsAlgebraic ℤ a at ha
    intro h
    subst a
    exact ha (isAlgebraic_zero (R := ℤ))
  obtain ⟨k, hk⟩ := exists_power_candidate ha0 hb
  exact Set.mem_range.mpr ⟨(⟨b, hb_alg⟩, ⟨a ^ b, hc_alg⟩, k), hk⟩

private theorem countable_not_typeI : {a : ℂ | ¬ TypeI a}.Countable := by
  classical
  refine ((Algebraic.countable ℤ ℂ).union countable_typeII).mono ?_
  intro a hType
  change ¬ TypeI a at hType
  rw [Set.mem_union]
  by_cases ha : IsAlgebraic ℤ a
  · exact Or.inl ha
  · apply Or.inr
    change TypeII a
    unfold TypeI at hType
    unfold TypeII
    have hbad : ¬ ∀ b : ℂ, b ≠ 0 → IsAlgebraic ℤ b → Transcendental ℤ (a ^ b) :=
      fun hall => hType ⟨ha, hall⟩
    obtain ⟨b, hb⟩ := not_forall.mp hbad
    obtain ⟨hb0, hb⟩ := Classical.not_imp.mp hb
    obtain ⟨hb_alg, hc⟩ := Classical.not_imp.mp hb
    change ¬ ¬ IsAlgebraic ℤ (a ^ b) at hc
    exact ⟨ha, b, hb0, hb_alg, Classical.not_not.mp hc⟩

private theorem uncountable_typeI : ¬ {a : ℂ | TypeI a}.Countable := by
  intro h
  apply not_countable_complex
  refine (h.union countable_not_typeI).mono ?_
  intro a _
  rw [Set.mem_union]
  exact Classical.em (TypeI a)

theorem main_proof :
    {a : ℂ | TypeII a}.Countable ∧ ¬ {a : ℂ | TypeI a}.Countable ∧
      MeasureTheory.volume {a : ℂ | ¬ TypeI a} = 0 := by
  exact ⟨countable_typeII, uncountable_typeI,
    countable_not_typeI.measure_zero MeasureTheory.volume⟩

end TranscendentalPowerProof

theorem OMA.solution : type_of% @OMA.S_mo_88967.main := TranscendentalPowerProof.main_proof
