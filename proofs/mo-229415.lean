import OMAStatements.S_mo_229415

namespace FourierIndexProof

open OMA.S_mo_229415

lemma measurable_partial_norm (c : ℤ → ℂ) (N : ℕ) :
    Measurable (fun x : ℝ => ‖fourierPartialSum c N x‖) := by
  have h : Continuous (fun x : ℝ => fourierPartialSum c N x) := by
    unfold fourierPartialSum
    refine continuous_finsetSum (f := fun (k : ℤ) (x : ℝ) =>
      c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) (Finset.Icc (-(N : ℤ)) (N : ℤ)) ?_
    intro k _
    exact (Complex.continuous_ofReal.const_mul (Complex.I * (k : ℂ))).cexp.const_mul (c k)
  exact h.norm.measurable

lemma measurable_maximizers (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j)) (k : ℕ) :
    MeasurableSet {x : ℝ | k ∈ s ∧ ∀ j ∈ s, f j x ≤ f k x} := by
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.const (k ∈ s)) ?_
  apply MeasurableSet.iInter
  intro j
  exact MeasurableSet.imp (MeasurableSet.const (j ∈ s)) (measurableSet_le (hf j) (hf k))

lemma measurable_max_index (s : Finset ℕ) (hs : s.Nonempty)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j, Measurable (f j)) :
    ∃ n : ℝ → ℕ, Measurable n ∧ ∀ x, n x ∈ s ∧ ∀ j ∈ s, f j x ≤ f (n x) x := by
  classical
  let p : ℝ → ℕ → Prop := fun x k => k ∈ s ∧ ∀ j ∈ s, f j x ≤ f k x
  have hp : ∀ x, ∃ k, p x k := fun x => s.exists_max_image (fun j => f j x) hs
  have hm : ∀ k, MeasurableSet {x | p x k} := measurable_maximizers s f hf
  exact ⟨fun x => Nat.find (hp x), measurable_find (p := p) hp hm,
    fun x => Nat.find_spec (hp x)⟩

theorem main_proof :
    ∀ (c : ℤ → ℂ) (M : ℕ), 1 ≤ M →
      ∃ n : ℝ → ℕ, Measurable n ∧
        ∀ x : ℝ, 1 ≤ n x ∧ n x ≤ M ∧
          ∀ N : ℕ, 1 ≤ N → N ≤ M →
            ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c (n x) x‖ := by
  intro c M hM
  obtain ⟨n, hn, hmax⟩ := measurable_max_index (Finset.Icc 1 M)
    (Finset.nonempty_Icc.mpr hM) (fun N x => ‖fourierPartialSum c N x‖)
    (measurable_partial_norm c)
  refine ⟨n, hn, ?_⟩
  intro x
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hmax x).1
  exact ⟨hlo, hhi, fun N hN hNM => (hmax x).2 N (Finset.mem_Icc.mpr ⟨hN, hNM⟩)⟩

end FourierIndexProof

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := FourierIndexProof.main_proof
