import OMAStatements.S_mo_289889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  intro n G F x hG hhom hGx
  constructor
  · constructor
    · rintro ⟨hx, t, ht, ha⟩
      choose a ha using ha
      have hx' : x = fun i => 1 / t * (a i : ℝ) := by
        funext i
        refine mul_left_cancel₀ ht.ne' ?_
        rw [ha i, ← mul_assoc, mul_one_div_cancel ht.ne', one_mul]
      refine ⟨a, 1 / t, ?_, one_div_pos.mpr ht, ?_⟩
      · intro hm
        apply hx
        funext i
        have h := ha i
        have hai : a i = 0 := by simp [hm]
        rw [hai, Int.cast_zero] at h
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h ht.ne'
        · simpa using h
      · rw [← hGx, hx']
        exact hhom (1 / t) (fun j => (a j : ℝ))
    · rintro ⟨m, s, hm, hs, hF⟩
      have hx : x = fun i => s * (m i : ℝ) := by
        refine hG ?_
        rw [hGx, hF]
        exact (hhom s (fun j => (m j : ℝ))).symm
      subst hx
      refine ⟨?_, 1 / s, one_div_pos.mpr hs, fun i => ⟨m i, ?_⟩⟩
      · intro h0
        apply hm
        funext i
        have h1 : s * (m i : ℝ) = 0 := congrFun h0 i
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hs.ne'
        · show m i = 0
          exact_mod_cast h
      · show 1 / s * (s * (m i : ℝ)) = m i
        rw [← mul_assoc, one_div_mul_cancel hs.ne', one_mul]
  · constructor
    · rintro ⟨hx, t, ht, ha⟩
      choose a ha using ha
      refine ⟨hx, 1 / t, one_div_pos.mpr ht, fun i => ⟨a i, 1, Nat.one_pos, ?_⟩⟩
      rw [Nat.cast_one, one_mul, ← ha i, ← mul_assoc, one_div_mul_cancel ht.ne', one_mul]
    · rintro ⟨hx, s, hs, hab⟩
      choose a b hb hab using hab
      have hB : 0 < ∏ j, b j := Finset.prod_pos (fun j _ => hb j)
      refine ⟨hx, ((∏ j, b j : ℕ) : ℝ) / s, div_pos (Nat.cast_pos.mpr hB) hs, fun i => ?_⟩
      obtain ⟨c, hc⟩ : b i ∣ ∏ j, b j := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
      refine ⟨(c : ℤ) * a i, ?_⟩
      calc ((∏ j, b j : ℕ) : ℝ) / s * x i = (c : ℝ) * ((b i : ℝ) * x i) / s := by
            rw [hc, Nat.cast_mul]; ring
        _ = (c : ℝ) * (s * (a i : ℝ)) / s := by rw [hab i]
        _ = (c : ℝ) * (a i : ℝ) := by
            rw [mul_comm s, ← mul_assoc, mul_div_assoc, div_self hs.ne', mul_one]
        _ = (((c : ℤ) * a i : ℤ) : ℝ) := by
            first
            | norm_cast
            | (push_cast; ring)
