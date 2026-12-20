import OMAStatements.S_mo_454256
import Mathlib

open OMA.S_mo_454256

namespace Sol

theorem part1 (k : Nat) :
    ∀ i j : Fin k, ((i.val,0) : Nat × Nat) = (j.val,0) → i = j := by
  intro i j h
  exact Fin.ext (congrArg Prod.fst h)

theorem ends_count (w : List Piece) : (ends w).count true = (ends w).count false := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | circle => simpa [ends] using ih
    | interval b => cases b <;> simp [ends, List.count_cons, ih]

theorem count_tf (q : List Bool) : q.count true + q.count false = q.length := by
  induction q with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [List.count_cons] <;> omega

theorem part2 (k : Nat) (q : List Bool)
    (h : OrientedBordism (List.replicate k true) q) : k ≤ q.length := by
  obtain ⟨w, hw⟩ := h
  have h1 := hw.count_eq true
  have h2 := hw.count_eq false
  have h3 := ends_count w
  have hlen := count_tf q
  have hm : (List.replicate k true).map Bool.not = List.replicate k false := by
    rw [List.map_replicate]
    rfl
  rw [hm, List.count_append, List.count_replicate] at h1 h2
  simp at h1 h2
  omega

theorem part3 (k : Nat) (hk : 2 ≤ k) (q : List Bool)
    (h : OrientedBordism (List.replicate k true) q) :
    ¬ ∃ f : Fin q.length → Unit, ∀ i j, f i = f j → i = j := by
  rintro ⟨f, hf⟩
  have hl := part2 k q h
  have h01 := hf ⟨0, by omega⟩ ⟨1, by omega⟩ (Subsingleton.elim _ _)
  have h' := congrArg Fin.val h01
  simp at h'

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_454256.main :=
  fun k => ⟨Sol.part1 k, fun q h => Sol.part2 k q h, fun hk q h => Sol.part3 k hk q h⟩
