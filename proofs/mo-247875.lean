import OMAStatements.S_mo_247875
import Mathlib

namespace Sol

open OMA.S_mo_247875

theorem s_odd (n : ℕ) (h : n % 2 = 1) : s n = 1 := by
  unfold s
  split_ifs <;> first | rfl | (exfalso; omega)

theorem s_even (n k : ℕ) (h : n = 2 * k) : s n = (k : ℚ) := by
  unfold s
  split_ifs <;> first | rw [show n / 2 = k by omega] | (exfalso; omega)

theorem s_ne_zero (n : ℕ) (hn : n ≠ 0) : s n ≠ 0 := by
  unfold s
  split_ifs with h
  · have h2 : n / 2 ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr h2
  · exact one_ne_zero

theorem sc_zero (i j : ℕ) (hi : i % 2 = 1) (hj : j % 2 = 1) : structureCoeff i j = 0 := by
  unfold structureCoeff
  split_ifs <;> first | rfl | (exfalso; omega)

theorem sc_one (i j : ℕ) (h : i % 2 = 0 ∨ j % 2 = 0) : structureCoeff i j = 1 := by
  unfold structureCoeff
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The signed Leibniz identity on positive basis elements. -/
theorem leibniz (i j : ℕ) : structureCoeff (i+1) (j+1) * s (i+1+(j+1)) =
      s (i+1) * structureCoeff i (j+1) +
      (if (i+1)%2 = 0 then 1 else -1) * s (j+1) * structureCoeff (i+1) j := by
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rw [sc_zero (i+1) (j+1) (by omega) (by omega), s_odd (i+1) (by omega),
      sc_one i (j+1) (Or.inl hi), s_odd (j+1) (by omega), sc_one (i+1) j (Or.inr hj)]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · rw [sc_one (i+1) (j+1) (Or.inr (by omega)), s_odd (i+1+(j+1)) (by omega),
      s_odd (i+1) (by omega), sc_one i (j+1) (Or.inl hi), sc_zero (i+1) j (by omega) hj]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · rw [sc_one (i+1) (j+1) (Or.inl (by omega)), s_odd (i+1+(j+1)) (by omega),
      sc_zero i (j+1) hi (by omega), s_odd (j+1) (by omega), sc_one (i+1) j (Or.inr hj)]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · rw [sc_one (i+1) (j+1) (Or.inl (by omega)),
      s_even (i+1+(j+1)) ((i+1)/2 + (j+1)/2) (by omega),
      s_even (i+1) ((i+1)/2) (by omega), sc_one i (j+1) (Or.inr (by omega)),
      s_even (j+1) ((j+1)/2) (by omega), sc_one (i+1) j (Or.inl (by omega))]
    split_ifs <;> first | (push_cast; ring1) | (exfalso; omega)

theorem diff_times (n : ℕ) (a b : A) : diff n (times a b) = times a (diff n b) := by
  simp only [diff, times, Prod.mk.injEq]
  constructor <;> ring

theorem diff_diff (n : ℕ) (a : A) : diff n (diff (n+1) a) = 0 :=
  Prod.ext (by simp [diff]) (by simp [diff])

theorem exact_iff (n : ℕ) (a : A) :
    (if n = 0 then a.1 = 0 else diff n a = 0) ↔ ∃ b : A, diff (n+1) b = a := by
  have hs : s (n+1) ≠ 0 := s_ne_zero (n+1) (Nat.succ_ne_zero n)
  have key : (if n = 0 then a.1 = 0 else diff n a = 0) ↔ a.1 = 0 := by
    split_ifs with hn
    · exact Iff.rfl
    · have hsn := s_ne_zero n hn
      constructor
      · intro h
        have h2 : s n * a.1 = 0 := congrArg Prod.snd h
        exact (mul_eq_zero.1 h2).resolve_left hsn
      · intro h
        refine Prod.ext (by simp [diff]) ?_
        show s n * a.1 = 0
        rw [h, mul_zero]
  rw [key]
  constructor
  · intro h
    refine ⟨(a.2 / s (n+1), 0), Prod.ext ?_ ?_⟩
    · show (0 : ℚ) = a.1
      rw [h]
    · show s (n+1) * (a.2 / s (n+1)) = a.2
      exact mul_div_cancel₀ a.2 hs
  · rintro ⟨b, rfl⟩
    rfl

theorem deriv_forward (p : ℕ) (t : ℚ) (hd : derivation p t) : p = 1 ∨ p = 2 ∨ t = 0 := by
  unfold derivation at hd
  obtain rfl | rfl | rfl | hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ 3 ≤ p := by omega
  · right; right
    have h := hd 0 0
    unfold structureCoeff at h
    split_ifs at h <;> first | linarith | (exfalso; omega)
  · left; rfl
  · right; left; rfl
  · right; right
    have h := hd 2 (p - 2)
    rw [sc_one 2 (p - 2) (Or.inl rfl), if_pos (show 2 + (p - 2) = p by omega),
      if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (p - 2 = 0) by omega)] at h
    simpa using h

theorem deriv_one (t : ℚ) : derivation 1 t := by
  unfold derivation
  intro i j
  unfold structureCoeff
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem deriv_two (t : ℚ) : derivation 2 t := by
  unfold derivation
  intro i j
  unfold structureCoeff
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem deriv_zero (p : ℕ) : derivation p 0 := by
  unfold derivation
  intro i j
  simp

theorem derivation_iff (p : ℕ) (t : ℚ) : derivation p t ↔ (p = 1 ∨ p = 2 ∨ t = 0) := by
  constructor
  · exact deriv_forward p t
  · rintro (rfl | rfl | rfl)
    · exact deriv_one t
    · exact deriv_two t
    · exact deriv_zero p

theorem evalAt_diff (p : ℕ) (t : ℚ) (a : A) : evalAt p t p (diff (p+1) a) = 0 := by
  simp [evalAt, diff]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_247875.main := by
  refine ⟨⟨⟨(0, 1), ?_, rfl⟩, ?_⟩, Sol.leibniz, Sol.diff_times, Sol.diff_diff, Sol.exact_iff,
    Sol.derivation_iff, Sol.evalAt_diff⟩
  · intro h
    exact one_ne_zero (congrArg Prod.snd h : (1 : ℚ) = 0)
  · intro a ha
    refine ⟨(0, 1), ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrArg Prod.snd h : (1 : ℚ) = 0)
    · refine Prod.ext ?_ ?_
      · show a.1 * 0 = 0
        exact mul_zero _
      · show a.1 * 1 + a.2 * 0 = 0
        rw [ha]
        ring
