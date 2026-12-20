import OMAStatements.S_mo_144256

namespace Sol

theorem one_add_ne_zero (x : Cardinal.{0}) : (1 : Cardinal.{0}) + x ≠ 0 := by
  intro h
  have h1 : (1 : Cardinal.{0}) ≤ 1 + x := le_self_add
  rw [h] at h1
  exact absurd h1 (not_le.mpr zero_lt_one)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_144256.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    refine ⟨div_pos (by exact_mod_cast hk) (by norm_num), ?_, ?_⟩
    · constructor
      · intro h
        rcases Nat.even_or_odd k with he | ho
        · left
          by_contra hne
          have h3 : 3 ≤ k := by
            obtain ⟨j, hj⟩ := id he
            omega
          rw [ModularForm.rank_eq_one_add_rank_cuspForm h3 he] at h
          exact Sol.one_add_ne_zero _ h
        · exact Or.inr ho
      · rintro (h2 | ho)
        · subst h2
          exact ModularForm.levelOne_weight_two_rank_zero
        · apply ModularForm.levelOne_odd_weight_rank_zero
          obtain ⟨j, hj⟩ := ho
          exact ⟨(j : ℤ), by omega⟩
    · have h3 : 3 ≤ 12 * k := by omega
      have he : Even (12 * k) := ⟨6 * k, by ring⟩
      rw [ModularForm.rank_eq_one_add_rank_cuspForm h3 he]
      exact Sol.one_add_ne_zero _
  · intro n m a ha
    dsimp only
    intro hdeg
    have hnn : ∀ i, 0 ≤ (m i : ℚ) / (a i : ℚ) := fun i => by positivity
    obtain ⟨i, hi⟩ : ∃ i, 0 < (m i : ℚ) / (a i : ℚ) := by
      by_contra hcon
      push_neg at hcon
      have hle : ∑ i, (m i : ℚ) / (a i : ℚ) ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
      linarith
    have hm : (1 : ℚ) ≤ m i := by
      have hne : m i ≠ 0 := by
        intro h0
        rw [h0] at hi
        simp at hi
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have ha1 : (1 : ℚ) ≤ a i := by exact_mod_cast (ha i).1
    have ha6 : (a i : ℚ) ≤ 6 := by exact_mod_cast (ha i).2
    have hterm : (1 : ℚ) / 6 ≤ (m i : ℚ) / (a i : ℚ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hsum : (m i : ℚ) / (a i : ℚ) ≤ ∑ j, (m j : ℚ) / (a j : ℚ) :=
      Finset.single_le_sum (f := fun j => (m j : ℚ) / (a j : ℚ)) (fun j _ => hnn j)
        (Finset.mem_univ i)
    linarith
