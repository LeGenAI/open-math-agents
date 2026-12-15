import OMAStatements.S_mo_176798

namespace NegabinaryProof

open OMA.S_mo_176798

def value {R : Type*} [Ring R] (x : R) (s : Finset ℕ) : R :=
  ∑ i ∈ s, x ^ i

def shift (s : Finset ℕ) : Finset ℕ :=
  s.map ⟨Nat.succ, Nat.succ_injective⟩

lemma zero_not_shift (s : Finset ℕ) : 0 ∉ shift s := by
  intro h
  unfold shift at h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Nat.succ_ne_zero i hi

lemma succ_mem_shift (i : ℕ) (s : Finset ℕ) :
    i.succ ∈ shift s ↔ i ∈ s :=
  Finset.mem_map' ⟨Nat.succ, Nat.succ_injective⟩ (a := i) (s := s)

lemma value_empty {R : Type*} [Ring R] (x : R) : value x ∅ = 0 := by
  unfold value
  rw [Finset.sum_empty]

lemma value_shift {R : Type*} [Ring R] (x : R) (s : Finset ℕ) :
    value x (shift s) = value x s * x := by
  unfold value shift
  rw [Finset.sum_map]
  change (∑ i ∈ s, x ^ (i + 1)) = (∑ i ∈ s, x ^ i) * x
  simp only [pow_succ, Finset.sum_mul]

lemma value_insert_shift {R : Type*} [Ring R] (x : R) (s : Finset ℕ) :
    value x (insert 0 (shift s)) = 1 + value x s * x := by
  rw [← value_shift]
  unfold value
  rw [Finset.sum_insert (zero_not_shift s), pow_zero]

-- Removing the low digit and lowering the remaining exponents.
noncomputable def upper (s : Finset ℕ) : Finset ℕ :=
  s.preimage Nat.succ Nat.succ_injective.injOn

lemma mem_upper (i : ℕ) (s : Finset ℕ) :
    i ∈ upper s ↔ i.succ ∈ s := by
  unfold upper
  exact Finset.mem_preimage

lemma shift_upper (s : Finset ℕ) : shift (upper s) = s.erase 0 := by
  apply Finset.ext
  intro i
  cases i with
  | zero =>
    exact iff_of_false (zero_not_shift _) (Finset.notMem_erase _ _)
  | succ i =>
    rw [succ_mem_shift, mem_upper, Finset.mem_erase]
    exact ⟨fun h => ⟨Nat.succ_ne_zero i, h⟩, fun h => h.2⟩

lemma low_digit (s : Finset ℕ) :
    value (-2 : ℤ) s =
      (if 0 ∈ s then 1 else 0) + value (-2 : ℤ) (upper s) * (-2) := by
  rw [← value_shift, shift_upper]
  by_cases h : 0 ∈ s
  · rw [if_pos h]
    unfold value
    simpa only [pow_zero] using
      (Finset.add_sum_erase s (fun i => (-2 : ℤ) ^ i) h).symm
  · rw [if_neg h, Finset.erase_eq_of_notMem h, zero_add]

lemma digits_agree (s t : Finset ℕ) (h : value (-2 : ℤ) s = value (-2 : ℤ) t) :
    (0 ∈ s ↔ 0 ∈ t) ∧ value (-2 : ℤ) (upper s) = value (-2 : ℤ) (upper t) := by
  rw [low_digit s, low_digit t] at h
  simp only [mul_neg, mul_two] at h
  by_cases hs : 0 ∈ s
  · rw [if_pos hs] at h
    by_cases ht : 0 ∈ t
    · rw [if_pos ht] at h
      exact ⟨iff_of_true hs ht, by omega⟩
    · rw [if_neg ht] at h
      exfalso
      omega
  · rw [if_neg hs] at h
    by_cases ht : 0 ∈ t
    · rw [if_pos ht] at h
      exfalso
      omega
    · rw [if_neg ht] at h
      exact ⟨iff_of_false hs ht, by omega⟩

lemma unique_expansion : Function.Injective (value (-2 : ℤ)) := by
  intro s t h
  apply Finset.ext
  intro i
  induction i generalizing s t with
  | zero => exact (digits_agree s t h).1
  | succ i ih =>
    rw [← mem_upper i s, ← mem_upper i t]
    apply ih
    exact (digits_agree s t h).2

lemma expand_bounded (n : ℕ) (z : ℤ) (hz : -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ)) :
    ∃ s, value (-2 : ℤ) s = z := by
  induction n generalizing z with
  | zero =>
    have h : z = 0 := by omega
    exact ⟨∅, (value_empty (-2 : ℤ)).trans h.symm⟩
  | succ n ih =>
    by_cases he : z = -1
    · refine ⟨insert 0 (shift (insert 0 (shift ∅))), ?_⟩
      rw [value_insert_shift, value_insert_shift, value_empty, he] <;> norm_num
    obtain ⟨k, hk⟩ := Int.even_or_odd' z
    have hb : -(n : ℤ) ≤ -k ∧ -k ≤ (n : ℤ) := by
      rcases hk with h | h <;> omega
    obtain ⟨s, hs⟩ := ih (-k) hb
    rcases hk with h | h
    · refine ⟨shift s, ?_⟩
      rw [value_shift, hs, neg_mul_neg, mul_comm k, h]
    · refine ⟨insert 0 (shift s), ?_⟩
      rw [value_insert_shift, hs, neg_mul_neg, mul_comm k, add_comm, h]

lemma integer_generator : IsSGenerator (-2 : ℤ) := by
  change Function.Bijective (value (-2 : ℤ))
  refine ⟨unique_expansion, ?_⟩
  intro z
  apply expand_bounded z.natAbs z
  rcases Int.natAbs_eq z with h | h <;> omega

lemma shift_fixed_empty (s : Finset ℕ) (h : shift s = s) : s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i
  induction i with
  | zero =>
    rw [← h]
    exact zero_not_shift s
  | succ i ih =>
    rw [← h, succ_mem_shift]
    exact ih

lemma fixed_zero {R : Type*} [Ring R] (x : R) (hx : Function.Bijective (value x))
    (y : R) (hy : y * x = y) : y = 0 := by
  obtain ⟨s, hs⟩ := hx.2 y
  have h : shift s = s := by
    apply hx.1
    rw [value_shift, hs, hy]
  rw [← hs, shift_fixed_empty s h, value_empty]

lemma generator_eq {R : Type*} [Ring R] (x : R) (hx : Function.Bijective (value x))
    (hc : 1 + 1 = x + x ^ 2) : x = -2 := by
  apply eq_neg_of_add_eq_zero_left
  apply fixed_zero x hx (x + 2)
  rw [add_mul, two_mul, ← pow_two, add_comm (x ^ 2) (x + x), add_assoc,
    ← hc, one_add_one_eq_two]

lemma cast_bijective (R : Type*) [Ring R] (x : R) (hx : Function.Bijective (value x))
    (hcast : Int.castRingHom R (-2) = x) : Function.Bijective (Int.castRingHom R) := by
  have hz : Function.Bijective (value (-2 : ℤ)) := integer_generator
  have compat (s : Finset ℕ) :
      Int.castRingHom R (value (-2 : ℤ) s) = value x s := by
    unfold value
    simp only [map_sum, map_pow, hcast]
  constructor
  · intro a b hab
    obtain ⟨s, rfl⟩ := hz.2 a
    obtain ⟨t, rfl⟩ := hz.2 b
    rw [compat, compat] at hab
    exact congrArg (value (-2 : ℤ)) (hx.1 hab)
  · intro y
    obtain ⟨s, hs⟩ := hx.2 y
    exact ⟨value (-2 : ℤ) s, (compat s).trans hs⟩

theorem main_proof :
    IsSGenerator (-2 : ℤ) ∧
    (1 : ℤ) + 1 = (-2) + (-2) ^ 2 ∧
    ∀ (R : Type*) [Ring R] (x : R), IsSGenerator x → 1 + 1 = x + x ^ 2 →
      ∃ e : ℤ ≃+* R, e (-2) = x := by
  refine ⟨integer_generator, by norm_num, ?_⟩
  intro R inst x hx hc
  change Function.Bijective (value x) at hx
  have hcast : Int.castRingHom R (-2) = x := by
    rw [map_neg, map_ofNat]
    exact (generator_eq x hx hc).symm
  refine ⟨RingEquiv.ofBijective (Int.castRingHom R) (cast_bijective R x hx hcast), ?_⟩
  rw [RingEquiv.ofBijective_apply]
  exact hcast

end NegabinaryProof

theorem OMA.solution : type_of% @OMA.S_mo_176798.main := NegabinaryProof.main_proof
