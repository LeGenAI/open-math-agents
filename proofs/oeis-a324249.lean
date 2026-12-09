import OMAStatements.S_oeis_a324249

namespace OEISA324249Proof

open OMA.S_oeis_a324249

theorem main_proof :
    ((List.range 399).map (fun j => 2 * j + 3)).filter
      (fun n => (List.range 6).all (fun k => n ≤ trajectory n k)) = starts ∧
    starts.length = 59 ∧ times.length = 59 ∧
    (∀ i : Fin 59, 5 < times[i.val]! ∧ DropsAt starts[i.val]! times[i.val]!) ∧
    (∃ n m k l : ℕ, n % 2 = 1 ∧ m % 2 = 1 ∧ n % 256 = m % 256 ∧ 5 < k ∧ 5 < l ∧
      DropsAt n k ∧ DropsAt m l ∧ k ≠ l) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · unfold DropsAt
    decide +kernel
  · -- `27` and `283 = 27 + 256` first drop after `37` and `15` reduced steps.
    refine ⟨27, 283, 37, 15, ?_⟩
    unfold DropsAt
    decide +kernel

end OEISA324249Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main := OEISA324249Proof.main_proof
