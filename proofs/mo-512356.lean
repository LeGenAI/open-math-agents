import OMAStatements.S_mo_512356

namespace Sol

open OMA.S_mo_512356

theorem chart_eq {A : Type} (p q : Chart A) (hx : ∀ i, p.x i = q.x i)
    (hy : ∀ i, p.y i = q.y i) : p = q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  have h1 : px = qx := funext fun i => hx i
  have h2 : py = qy := funext fun i => hy i
  subst h1
  subst h2
  rfl

theorem part1 (A : Type) (z : A) (mul : A → A → A) (p q : Chart A) :
    glue z mul p q ↔ ∃ a, mul a a = z ∧ p = constantChart z a ∧ q = constantChart z a := by
  constructor
  · rintro ⟨_, _, h3, h4, h5, h6⟩
    have hp0 : p.x 0 = q.x 0 := (h3 0).trans (if_pos rfl)
    refine ⟨q.x 0, ?_, ?_, ?_⟩
    · have h := h6 0
      rw [if_pos rfl, hp0] at h
      exact h
    · refine chart_eq p _ (fun i => h3 i) (fun i => ?_)
      have h := h6 (i + 1)
      simp at h
      exact h
    · refine chart_eq q _ (fun i => ?_) (fun i => h5 i)
      rcases i with _ | j
      · simp [constantChart]
      · simpa [constantChart] using h4 j
  · rintro ⟨a, ha, rfl, rfl⟩
    refine ⟨⟨1, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_,
      fun i => ?_⟩
    · have hi0 : i ≠ 0 := by omega
      simp [constantChart, hi0]
    · have hi0 : i ≠ 0 := by omega
      simp [constantChart, hi0]
    · by_cases hi : i = 0 <;> simp [constantChart, hi]
    · simp [constantChart]
    · simp [constantChart]
    · by_cases hi : i = 0 <;> simp [constantChart, hi, ha]

theorem part2 (A : Type) (z u : A) (add mul : A → A → A) (hu : u ≠ z)
    (h1 : add z z = z) (h2 : mul z z = z) (h3 : mul z u = z) (h4 : mul u z = z) :
    ∃ p : Chart (A × A), glue (z, z) (dualMul add mul) p p ∧ p.x 0 ≠ (z, z) := by
  refine ⟨constantChart (z, z) (z, u), ?_, ?_⟩
  · refine (part1 (A × A) (z, z) (dualMul add mul) _ _).2 ⟨(z, u), ?_, rfl, rfl⟩
    simp [dualMul, h1, h2, h3, h4]
  · intro h
    apply hu
    simpa [constantChart] using h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_512356.main :=
  ⟨fun A z mul p q => Sol.part1 A z mul p q,
    fun A z u add mul hu h1 h2 h3 h4 => Sol.part2 A z u add mul hu h1 h2 h3 h4⟩
