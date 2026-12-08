import OMAStatements.S_mo_414384

namespace LeGenAI414384

open OMA.S_mo_414384

/-- Truth value of a formula under an assignment of the variables. -/
def ev (v : ℕ → Prop) : Form → Prop
  | .var n => v n
  | .top => True
  | .bot => False
  | .neg A => ¬ ev v A
  | .disj A B => ev v A ∨ ev v B
  | .conj A B => ev v A ∧ ev v B

/-- Soundness: under any assignment, if every formula on the left of a derivable sequent is true,
then some formula on the right is true. -/
theorem sound (v : ℕ → Prop) {Γ Δ : List Form} (h : Deriv Γ Δ) :
    (∀ A ∈ Γ, ev v A) → ∃ B ∈ Δ, ev v B := by
  induction h with
  | ax_bot =>
    intro hΓ
    exact absurd (hΓ Form.bot (List.mem_singleton_self _)) id
  | ax_top =>
    intro _
    exact ⟨Form.top, List.mem_singleton_self _, trivial⟩
  | ax_atom n =>
    intro hΓ
    exact ⟨Form.var n, List.mem_singleton_self _, hΓ _ (List.mem_singleton_self _)⟩
  | wl A _ ih =>
    intro hΓ
    exact ih (fun C hC => hΓ C (List.mem_cons_of_mem _ hC))
  | wr A _ ih =>
    intro hΓ
    obtain ⟨B, hB, hv⟩ := ih hΓ
    exact ⟨B, List.mem_append_left _ hB, hv⟩
  | xl A B _ ih =>
    intro hΓ
    refine ih (fun C hC => hΓ C ?_)
    simp only [List.mem_append, List.mem_cons] at hC ⊢
    tauto
  | xr A B _ ih =>
    intro hΓ
    obtain ⟨C, hC, hv⟩ := ih hΓ
    refine ⟨C, ?_, hv⟩
    simp only [List.mem_append, List.mem_cons] at hC ⊢
    tauto
  | cl A _ ih =>
    intro hΓ
    refine ih (fun C hC => hΓ C ?_)
    simp only [List.mem_cons] at hC ⊢
    tauto
  | cr A _ ih =>
    intro hΓ
    obtain ⟨C, hC, hv⟩ := ih hΓ
    refine ⟨C, ?_, hv⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC ⊢
    tauto
  | negl A _ ih =>
    intro hΓ
    have hn : ¬ ev v A := hΓ (Form.neg A) (List.mem_cons_self ..)
    obtain ⟨C, hC, hv⟩ := ih (fun C hC => hΓ C (List.mem_cons_of_mem _ hC))
    rcases List.mem_append.mp hC with hC | hC
    · exact ⟨C, hC, hv⟩
    · rw [List.mem_singleton] at hC
      subst hC
      exact absurd hv hn
  | negr A _ ih =>
    intro hΓ
    by_cases ha : ev v A
    · obtain ⟨C, hC, hv⟩ := ih (fun C hC => by
        rcases List.mem_cons.mp hC with rfl | hC
        · exact ha
        · exact hΓ C hC)
      exact ⟨C, List.mem_append_left _ hC, hv⟩
    · exact ⟨Form.neg A, List.mem_append_right _ (List.mem_singleton_self _), ha⟩
  | conjl A B _ ih =>
    intro hΓ
    have hab : ev v A ∧ ev v B := hΓ (Form.conj A B) (List.mem_cons_self ..)
    refine ih (fun C hC => ?_)
    rcases List.mem_cons.mp hC with rfl | hC
    · exact hab.1
    rcases List.mem_cons.mp hC with rfl | hC
    · exact hab.2
    · exact hΓ C (List.mem_cons_of_mem _ hC)
  | conjr A B _ _ ih1 ih2 =>
    intro hΓ
    obtain ⟨C, hC, hv⟩ := ih1 hΓ
    rcases List.mem_append.mp hC with hC | hC
    · exact ⟨C, List.mem_append_left _ hC, hv⟩
    rw [List.mem_singleton] at hC
    have ha : ev v A := hC ▸ hv
    obtain ⟨D, hD, hw⟩ := ih2 hΓ
    rcases List.mem_append.mp hD with hD | hD
    · exact ⟨D, List.mem_append_left _ hD, hw⟩
    rw [List.mem_singleton] at hD
    have hb : ev v B := hD ▸ hw
    exact ⟨Form.conj A B, List.mem_append_right _ (List.mem_singleton_self _), ha, hb⟩
  | disjl A B _ _ ih1 ih2 =>
    intro hΓ
    have hab : ev v A ∨ ev v B := hΓ (Form.disj A B) (List.mem_cons_self ..)
    rcases hab with ha | hb
    · refine ih1 (fun C hC => ?_)
      rcases List.mem_cons.mp hC with rfl | hC
      · exact ha
      · exact hΓ C (List.mem_cons_of_mem _ hC)
    · refine ih2 (fun C hC => ?_)
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hb
      · exact hΓ C (List.mem_cons_of_mem _ hC)
  | disjr A B _ ih =>
    intro hΓ
    obtain ⟨C, hC, hv⟩ := ih hΓ
    rcases List.mem_append.mp hC with hC | hC
    · exact ⟨C, List.mem_append_left _ hC, hv⟩
    refine ⟨Form.disj A B, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    rcases List.mem_cons.mp hC with hC | hC
    · exact Or.inl (hC ▸ hv)
    · rw [List.mem_singleton] at hC
      exact Or.inr (hC ▸ hv)
  | cut A _ _ ih1 ih2 =>
    intro hΓ
    by_cases ha : ev v A
    · exact ih2 (fun C hC => by
        rcases List.mem_cons.mp hC with rfl | hC
        · exact ha
        · exact hΓ C hC)
    · obtain ⟨C, hC, hv⟩ := ih1 hΓ
      rcases List.mem_append.mp hC with hC | hC
      · exact ⟨C, hC, hv⟩
      · rw [List.mem_singleton] at hC
        subst hC
        exact absurd hv ha

theorem main_proof : ¬ Deriv [] [] := by
  intro h
  obtain ⟨B, hB, _⟩ := sound (fun _ => True) h (fun A hA => absurd hA (List.not_mem_nil))
  exact absurd hB (List.not_mem_nil)

end LeGenAI414384

theorem OMA.solution : type_of% @OMA.S_mo_414384.main := LeGenAI414384.main_proof
