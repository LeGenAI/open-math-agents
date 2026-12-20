import OMAStatements.S_mo_355655
import Mathlib.Tactic.Choose

open OMA.S_mo_355655 in
theorem OMA.solution : type_of% @OMA.S_mo_355655.main := by
  intro K hK
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro V _ hne
      refine ⟨(() : Unit), fun i => ?_⟩
      obtain ⟨y, hy⟩ := hne i
      exact hy
    | succ n ih =>
      intro V hthin hne
      have hthin' : ∀ i, (∀ t : K, thin n (fun x => V i (t, x))) ∧
          (∀ x : Coeff K n, (∃ t : K, ¬V i (t, x)) →
            ∃ roots : Nat → K, ∀ t : K, V i (t, x) → ∃ j, t = roots j) :=
        fun i => hthin i
      have h1 : ∀ i, ∃ t : K, ∃ x : Coeff K n, ¬ V i (t, x) := by
        intro i
        obtain ⟨y, hy⟩ := hne i
        exact ⟨(y : K × Coeff K n).1, (y : K × Coeff K n).2, hy⟩
      choose t x0 hx0 using h1
      obtain ⟨x, hx⟩ := ih (fun i y => V i (t i, y)) (fun i => (hthin' i).1 (t i))
        (fun i => ⟨x0 i, hx0 i⟩)
      have h2 : ∀ i, ∃ roots : Nat → K, ∀ s : K, V i (s, x) → ∃ j, s = roots j :=
        fun i => (hthin' i).2 x ⟨t i, hx i⟩
      choose roots hroots using h2
      obtain ⟨a, ha⟩ := hK roots
      refine ⟨(Prod.mk a x : K × Coeff K n), fun i hv => ?_⟩
      obtain ⟨j, hj⟩ := hroots i a hv
      exact ha i j hj
  · intro n S
    obtain ⟨a', ha'⟩ := hK (fun _ _ => S.1)
    exact ⟨S.1, rfl, (a', S.2), ha' 0 0⟩
