import OMAStatements.S_mo_283135
import Mathlib

namespace Sol

open OMA.S_mo_283135

/-! Part 1: the weighted quadratic-form identity -/

theorem key_identity {ι : Type*} [Fintype ι] (B : ι → ι → ℚ) (hB : ∀ i j, B i j = B j i)
    (u y : ι → ℚ) :
    2 * ∑ i, ∑ j, B i j * (u i * y i) * (u j * y j) =
      2 * ∑ i, (∑ j, B i j * u j) * u i * y i ^ 2
        - ∑ i, ∑ j, B i j * u i * u j * (y i - y j) ^ 2 := by
  have h2 : ∑ i, ∑ j, B i j * u i * u j * y j ^ 2 = ∑ i, ∑ j, B i j * u i * u j * y i ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hB j i]
    ring
  have e1 : ∑ i, (∑ j, B i j * u j) * u i * y i ^ 2 = ∑ i, ∑ j, B i j * u i * u j * y i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have e2 : ∑ i, ∑ j, B i j * u i * u j * (y i - y j) ^ 2 =
      (∑ i, ∑ j, B i j * u i * u j * y i ^ 2 + ∑ i, ∑ j, B i j * u i * u j * y j ^ 2)
        - 2 * ∑ i, ∑ j, B i j * (u i * y i) * (u j * y j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e1, e2, h2]
  ring

theorem symmForm_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hd : IsSymmetrizable A d) (u : Fin n → ℚ) (hu : ∀ i, 0 < u i) (x : Fin n → ℚ) :
    2 * symmForm A d x =
      2 * ∑ i, ((d i : ℚ) * ∑ j, (A i j : ℚ) * u j) * u i * (x i / u i) ^ 2
        - ∑ i, ∑ j, ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
  have hB : ∀ i j, ((d i * A i j : ℤ) : ℚ) = ((d j * A j i : ℤ) : ℚ) := by
    intro i j
    rw [hd.2 i j]
  have key := key_identity (fun i j => ((d i * A i j : ℤ) : ℚ)) hB u (fun i => x i / u i)
  beta_reduce at key
  have h1 : symmForm A d x =
      ∑ i, ∑ j, ((d i * A i j : ℤ) : ℚ) * (u i * (x i / u i)) * (u j * (x j / u j)) := by
    unfold symmForm
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_div_cancel₀ _ (hu i).ne', mul_div_cancel₀ _ (hu j).ne']
  have h2 : ∀ i, ∑ j, ((d i * A i j : ℤ) : ℚ) * u j = (d i : ℚ) * ∑ j, (A i j : ℚ) * u j := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    push_cast
    ring
  rw [h1, key]
  simp only [h2]

theorem term_nonpos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hA : IsGCM A)
    (hd : IsSymmetrizable A d) (u x : Fin n → ℚ) (hu : ∀ i, 0 < u i) (i j : Fin n) :
    ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · have h1 : d i * A i j ≤ 0 := by
      have := hd.1 i
      have := hA.2.1 i j hij
      nlinarith
    have h1' : ((d i * A i j : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h1
    have h3 : 0 ≤ u i * u j * (x i / u i - x j / u j) ^ 2 :=
      mul_nonneg (mul_nonneg (hu i).le (hu j).le) (sq_nonneg _)
    calc ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2
        = ((d i * A i j : ℤ) : ℚ) * (u i * u j * (x i / u i - x j / u j) ^ 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1' h3

theorem cross_nonpos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hA : IsGCM A)
    (hd : IsSymmetrizable A d) (u x : Fin n → ℚ) (hu : ∀ i, 0 < u i) :
    ∑ i, ∑ j, ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 :=
  Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => term_nonpos A d hA hd u x hu i j))

theorem symmForm_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (x : Fin n → ℚ) :
    symmForm A d x = ∑ i, ((d i : ℚ) * ∑ j, (A i j : ℚ) * x j) * x i := by
  unfold symmForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  ring

theorem finite_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hA : IsGCM A)
    (hd : IsSymmetrizable A d) (hF : IsFiniteGCM A) (x : Fin n → ℚ) (hx : ∃ i, x i ≠ 0) :
    0 < symmForm A d x := by
  obtain ⟨u, hu, hAu⟩ := hF
  have hs := symmForm_split A d hd u hu x
  have hc := cross_nonpos A d hA hd u x hu
  obtain ⟨i0, hi0⟩ := hx
  have hpos : 0 < ∑ i, ((d i : ℚ) * ∑ j, (A i j : ℚ) * u j) * u i * (x i / u i) ^ 2 := by
    apply Finset.sum_pos'
    · intro i _
      have hdi : (0 : ℚ) < d i := by exact_mod_cast hd.1 i
      exact mul_nonneg (mul_nonneg (mul_pos hdi (hAu i)).le (hu i).le) (sq_nonneg _)
    · refine ⟨i0, Finset.mem_univ _, ?_⟩
      have hdi : (0 : ℚ) < d i0 := by exact_mod_cast hd.1 i0
      have hy : x i0 / u i0 ≠ 0 := div_ne_zero hi0 (hu i0).ne'
      exact mul_pos (mul_pos (mul_pos hdi (hAu i0)) (hu i0))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy)))
  linarith

theorem affine_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hA : IsGCM A)
    (hd : IsSymmetrizable A d) (hAf : IsAffineGCM A) (x : Fin n → ℚ) :
    0 ≤ symmForm A d x := by
  obtain ⟨u, hu, hAu⟩ := hAf
  have hs := symmForm_split A d hd u hu x
  have hc := cross_nonpos A d hA hd u x hu
  have h0 : ∑ i, ((d i : ℚ) * ∑ j, (A i j : ℚ) * u j) * u i * (x i / u i) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hAu i]
    ring
  linarith

theorem indef_witness_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hn : 0 < n)
    (hd : IsSymmetrizable A d) (u : Fin n → ℚ) (hu : ∀ i, 0 < u i)
    (hAu : ∀ i, ∑ j, (A i j : ℚ) * u j < 0) : symmForm A d u < 0 := by
  rw [symmForm_self]
  apply Finset.sum_neg
  · intro i _
    have hdi : (0 : ℚ) < d i := by exact_mod_cast hd.1 i
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hdi (hAu i)) (hu i)
  · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem indec_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsIndecomposable A)
    (y : Fin n → ℚ) (hy : ∀ i j, A i j ≠ 0 → y i = y j) (i0 : Fin n) : ∀ i, y i = y i0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨k, hk⟩ := hcon
  obtain ⟨i, hi, j, hj, hij⟩ := hA (Finset.univ.filter (fun i => y i = y i0)) ⟨i0, by simp⟩
    (by
      intro he
      have hmem : k ∈ Finset.univ.filter (fun i => y i = y i0) := by
        rw [he]
        exact Finset.mem_univ _
      simp at hmem
      exact hk hmem)
  simp at hi hj
  exact hj ((hy i j hij).symm.trans hi)

theorem affine_kernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hn : 0 < n)
    (hA : IsGCM A) (hd : IsSymmetrizable A d) (hAf : IsAffineGCM A) (hInd : IsIndecomposable A) :
    ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
      (∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i) ∧
      (∀ x : Fin n → ℚ, (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * x j = 0) ↔
        ∃ c : ℚ, ∀ i : Fin n, x i = c * u i) := by
  obtain ⟨u, hu, hAu⟩ := hAf
  have hform : ∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i := by
    intro x
    have hs := symmForm_split A d hd u hu x
    have h0 : ∑ i, ((d i : ℚ) * ∑ j, (A i j : ℚ) * u j) * u i * (x i / u i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hAu i]
      ring
    constructor
    · intro hx
      have hS : ∑ i, ∑ j, ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2
          = 0 := by linarith
      have hnp : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j, ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 :=
        fun i _ => Finset.sum_nonpos (fun j _ => term_nonpos A d hA hd u x hu i j)
      have hall : ∀ i j, ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2
          = 0 := by
        intro i j
        have h1 := ((Finset.sum_eq_zero_iff_of_nonpos hnp).mp hS) i (Finset.mem_univ _)
        have hnp2 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 :=
          fun j _ => term_nonpos A d hA hd u x hu i j
        exact ((Finset.sum_eq_zero_iff_of_nonpos hnp2).mp h1) j (Finset.mem_univ _)
      have hyy : ∀ i j, A i j ≠ 0 → x i / u i = x j / u j := by
        intro i j hij
        have hB : ((d i * A i j : ℤ) : ℚ) ≠ 0 := by
          have : d i * A i j ≠ 0 := mul_ne_zero (hd.1 i).ne' hij
          exact_mod_cast this
        have hne : ((d i * A i j : ℤ) : ℚ) * u i * u j ≠ 0 :=
          mul_ne_zero (mul_ne_zero hB (hu i).ne') (hu j).ne'
        have h2 : (x i / u i - x j / u j) ^ 2 = 0 := (mul_eq_zero.mp (hall i j)).resolve_left hne
        have h3 : x i / u i - x j / u j = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
        linarith
      have hconst := indec_const A hInd (fun i => x i / u i) hyy ⟨0, hn⟩
      refine ⟨x ⟨0, hn⟩ / u ⟨0, hn⟩, fun i => ?_⟩
      have hi := hconst i
      exact (div_eq_iff (hu i).ne').mp hi
    · rintro ⟨c, hc⟩
      have hy : ∀ i, x i / u i = c := fun i => by
        rw [hc i, mul_div_cancel_right₀ c (hu i).ne']
      have hz : ∑ i, ∑ j, ((d i * A i j : ℤ) : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2
          = 0 := by
        simp [hy]
      linarith
  refine ⟨u, hu, hform, fun x => ?_⟩
  constructor
  · intro hx
    apply (hform x).mp
    rw [symmForm_self]
    simp [hx]
  · rintro ⟨c, hc⟩ i
    have h : ∑ j, (A i j : ℚ) * x j = c * ∑ j, (A i j : ℚ) * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hc j]
      ring
    rw [h, hAu i, mul_zero]

theorem part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hn : 0 < n) (hA : IsGCM A) (hd : IsSymmetrizable A d) :
      (IsFiniteGCM A → ∀ x : Fin n → ℚ, (∃ i : Fin n, x i ≠ 0) → 0 < symmForm A d x) ∧
      (IsAffineGCM A → IsIndecomposable A →
        (∀ x : Fin n → ℚ, 0 ≤ symmForm A d x) ∧
        ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
          (∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i) ∧
          (∀ x : Fin n → ℚ, (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * x j = 0) ↔
            ∃ c : ℚ, ∀ i : Fin n, x i = c * u i)) ∧
      (IsIndefiniteGCM A → ∃ x : Fin n → ℚ, symmForm A d x < 0) ∧
      ¬ (IsFiniteGCM A ∧ IsAffineGCM A) ∧
      ¬ (IsFiniteGCM A ∧ IsIndefiniteGCM A) ∧
      ¬ (IsAffineGCM A ∧ IsIndefiniteGCM A) := by
  refine ⟨fun hF x hx => finite_pos A d hA hd hF x hx,
    fun hAf hI => ⟨affine_nonneg A d hA hd hAf, affine_kernel A d hn hA hd hAf hI⟩,
    fun hI => ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hAu⟩ := hI
    exact ⟨u, indef_witness_neg A d hn hd u hu hAu⟩
  · rintro ⟨hF, u, hu, hAu⟩
    have h1 := finite_pos A d hA hd hF u ⟨⟨0, hn⟩, (hu _).ne'⟩
    have h2 : symmForm A d u = 0 := by
      rw [symmForm_self]
      simp [hAu]
    linarith
  · rintro ⟨hF, u, hu, hAu⟩
    have h1 := finite_pos A d hA hd hF u ⟨⟨0, hn⟩, (hu _).ne'⟩
    have h2 := indef_witness_neg A d hn hd u hu hAu
    linarith
  · rintro ⟨hAf, u, hu, hAu⟩
    have h1 := affine_nonneg A d hA hd hAf u
    have h2 := indef_witness_neg A d hn hd u hu hAu
    linarith

/-! Part 2: explicit witnesses -/

theorem symm_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, A i j = A j i) :
    IsSymmetrizable A (fun _ => 1) :=
  ⟨fun _ => one_pos, fun i j => by simp only [h i j]⟩

theorem indec_of_path {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j : Fin n, (i : ℕ) + 1 = j → A i j ≠ 0 ∧ A j i ≠ 0) : IsIndecomposable A := by
  intro S hS1 hS2
  by_contra hcon
  push_neg at hcon
  have hstep : ∀ k (hk : k + 1 < n),
      ((⟨k, by omega⟩ : Fin n) ∈ S ↔ (⟨k + 1, hk⟩ : Fin n) ∈ S) := by
    intro k hk
    have e := h ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
    constructor
    · intro h1
      by_contra h2
      exact e.1 (hcon _ h1 _ h2)
    · intro h1
      by_contra h2
      exact e.2 (hcon _ h1 _ h2)
  obtain ⟨s, hs⟩ := hS1
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hall : ∀ k (hk : k < n), ((⟨k, hk⟩ : Fin n) ∈ S ↔ (⟨0, hn⟩ : Fin n) ∈ S) := by
    intro k
    induction k with
    | zero => intro hk; exact Iff.rfl
    | succ k ih =>
      intro hk
      rw [← hstep k hk]
      exact ih (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra hh
    push_neg at hh
    exact hS2 (Finset.eq_univ_of_forall hh)
  exact ht ((hall t t.isLt).mpr ((hall s s.isLt).mp hs))

theorem sum_ind (n k : ℕ) (g : ℕ → ℚ) :
    ∑ j : Fin n, (if (j : ℕ) = k then g j else 0) = if k < n then g k else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h
    exact hk (by have := j.isLt; omega)

theorem sum_ind1 (n k : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = k then (1 : ℚ) else 0) = if k < n then 1 else 0 :=
  sum_ind n k (fun _ => 1)

theorem sum_ind_pred (n i : ℕ) (g : ℕ → ℚ) (hi : i ≤ n) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = i then g j else 0) = if 0 < i then g (i - 1) else 0 := by
  rcases i with _ | m
  · simp
  · have hc : ∀ j : Fin n, (if (j : ℕ) + 1 = m + 1 then g j else 0) =
        (if (j : ℕ) = m then g j else 0) := by
      intro j
      split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl (fun j _ => hc j), sum_ind, if_pos (by omega : m < n),
      if_pos (by omega : 0 < m + 1), Nat.add_sub_cancel]

/-- The Cartan matrix of type `A_n` (a path). -/
def pathM (n : ℕ) (i j : Fin n) : ℤ :=
  2 * (if (j : ℕ) = (i : ℕ) then 1 else 0) - (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    - (if (j : ℕ) + 1 = (i : ℕ) then 1 else 0)

theorem pathM_symm (n : ℕ) (i j : Fin n) : pathM n i j = pathM n j i := by
  unfold pathM
  split_ifs <;> omega

theorem pathM_gcm (n : ℕ) : IsGCM (pathM n) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => by rw [pathM_symm]⟩
  · show pathM n i i = 2
    unfold pathM
    split_ifs <;> omega
  · show pathM n i j ≤ 0
    have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    unfold pathM
    split_ifs <;> omega

theorem pathM_indec (n : ℕ) : IsIndecomposable (pathM n) := by
  apply indec_of_path
  intro i j h
  show pathM n i j ≠ 0 ∧ pathM n j i ≠ 0
  unfold pathM
  constructor <;> split_ifs <;> omega

theorem path_sum (n : ℕ) (i : Fin n) (g : ℕ → ℚ) :
    ∑ j : Fin n, ((pathM n i j : ℤ) : ℚ) * g j =
      2 * g i - (if (i : ℕ) + 1 < n then g ((i : ℕ) + 1) else 0)
        - (if 0 < (i : ℕ) then g ((i : ℕ) - 1) else 0) := by
  have hpt : ∀ j : Fin n, ((pathM n i j : ℤ) : ℚ) * g j =
      2 * (if (j : ℕ) = (i : ℕ) then g j else 0) - (if (j : ℕ) = (i : ℕ) + 1 then g j else 0)
        - (if (j : ℕ) + 1 = (i : ℕ) then g j else 0) := by
    intro j
    unfold pathM
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_ind, sum_ind, sum_ind_pred n i g i.isLt.le, if_pos i.isLt]

/-- The positive weight `(k + 1) (n - k)`. -/
def quadW (n k : ℕ) : ℚ := ((k : ℚ) + 1) * ((n : ℚ) - k)

theorem quadW_rel (n i : ℕ) (hi : i < n) :
    2 * quadW n i - (if i + 1 < n then quadW n (i + 1) else 0)
      - (if 0 < i then quadW n (i - 1) else 0) = 2 := by
  unfold quadW
  split_ifs with h1 h2 h2
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  · obtain rfl : i = 0 := by omega
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    obtain rfl : n = m + 2 := by omega
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  · obtain rfl : i = 0 := by omega
    obtain rfl : n = 1 := by omega
    push_cast
    ring

theorem pathM_finite (n : ℕ) : IsFiniteGCM (pathM n) := by
  refine ⟨fun j => quadW n j, fun j => ?_, fun i => ?_⟩
  · have h : ((j : ℕ) : ℚ) < n := by exact_mod_cast j.isLt
    show 0 < quadW n j
    unfold quadW
    exact mul_pos (by positivity) (by linarith)
  · show 0 < ∑ j : Fin n, ((pathM n i j : ℤ) : ℚ) * quadW n j
    rw [path_sum, quadW_rel n i i.isLt]
    norm_num

theorem part2a (n : ℕ) (_hn : 1 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsFiniteGCM A :=
  ⟨pathM n, fun _ => 1, pathM_gcm n, pathM_indec n, symm_one _ (pathM_symm n), pathM_finite n⟩

/-- Successor and predecessor on the cycle `0, 1, ..., n - 1`. -/
def succV (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

def predV (n i : ℕ) : ℕ := if 0 < i then i - 1 else n - 1

theorem succV_spec (n i : ℕ) (hi : i < n) :
    (succV n i = i + 1 ∧ i + 1 < n) ∨ (succV n i = 0 ∧ i + 1 = n) := by
  unfold succV
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, by omega⟩

theorem predV_spec (n i : ℕ) (hi : i < n) :
    predV n i + 1 = i ∨ (predV n i + 1 = n ∧ i = 0) := by
  unfold predV
  split_ifs with h
  · left
    omega
  · right
    omega

/-- The Cartan matrix of affine type `A_{n-1}^{(1)}` (a cycle). -/
def cycM (n : ℕ) (i j : Fin n) : ℤ :=
  2 * (if (j : ℕ) = (i : ℕ) then 1 else 0) - (if (j : ℕ) = succV n i then 1 else 0)
    - (if (j : ℕ) = predV n i then 1 else 0)

theorem cycM_symm (n : ℕ) (i j : Fin n) : cycM n i j = cycM n j i := by
  have h1 := succV_spec n i i.isLt
  have h2 := predV_spec n i i.isLt
  have h3 := succV_spec n j j.isLt
  have h4 := predV_spec n j j.isLt
  unfold cycM
  split_ifs <;> omega

theorem cycM_gcm (n : ℕ) (hn : 2 ≤ n) : IsGCM (cycM n) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => by rw [cycM_symm]⟩
  · show cycM n i i = 2
    have h1 := succV_spec n i i.isLt
    have h2 := predV_spec n i i.isLt
    unfold cycM
    split_ifs <;> omega
  · show cycM n i j ≤ 0
    have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    unfold cycM
    split_ifs <;> omega

theorem cycM_indec (n : ℕ) : IsIndecomposable (cycM n) := by
  apply indec_of_path
  intro i j h
  show cycM n i j ≠ 0 ∧ cycM n j i ≠ 0
  have h1 := succV_spec n i i.isLt
  have h2 := predV_spec n i i.isLt
  have h3 := succV_spec n j j.isLt
  have h4 := predV_spec n j j.isLt
  unfold cycM
  constructor <;> split_ifs <;> omega

theorem cycM_affine (n : ℕ) (hn : 2 ≤ n) : IsAffineGCM (cycM n) := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  show ∑ j : Fin n, ((cycM n i j : ℤ) : ℚ) * 1 = 0
  have hpt : ∀ j : Fin n, ((cycM n i j : ℤ) : ℚ) * 1 =
      2 * (if (j : ℕ) = (i : ℕ) then (1 : ℚ) else 0) - (if (j : ℕ) = succV n i then (1 : ℚ) else 0)
        - (if (j : ℕ) = predV n i then (1 : ℚ) else 0) := by
    intro j
    unfold cycM
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_ind1, sum_ind1, sum_ind1]
  have h1 := succV_spec n i i.isLt
  have h2 := predV_spec n i i.isLt
  rw [if_pos i.isLt, if_pos (by omega : succV n i < n), if_pos (by omega : predV n i < n)]
  norm_num

theorem part2b (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsAffineGCM A :=
  ⟨cycM n, fun _ => 1, cycM_gcm n hn, cycM_indec n, symm_one _ (cycM_symm n), cycM_affine n hn⟩

/-- The matrix with `a` on the diagonal and `b` everywhere else (a complete graph). -/
def compM (n : ℕ) (a b : ℤ) (i j : Fin n) : ℤ := if i = j then a else b

theorem compM_symm (n : ℕ) (a b : ℤ) (i j : Fin n) : compM n a b i j = compM n a b j i := by
  unfold compM
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem compM_symm1 (n : ℕ) (a b : ℤ) : IsSymmetrizable (compM n a b) (fun _ => 1) :=
  symm_one _ (compM_symm n a b)

theorem compM_gcm (n : ℕ) (b : ℤ) (hb : b ≤ 0) : IsGCM (compM n 2 b) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j => by rw [compM_symm]⟩
  · show compM n 2 b i i = 2
    unfold compM
    rw [if_pos rfl]
  · show compM n 2 b i j ≤ 0
    unfold compM
    rw [if_neg h]
    exact hb

theorem compM_bc (n : ℕ) (a b : ℤ) (ha : a ≤ 2) (hb : b ≤ 0) :
    IsBorcherdsCartan (compM n a b) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j => by rw [compM_symm]⟩
  · show compM n a b i i ≤ 2
    unfold compM
    rw [if_pos rfl]
    exact ha
  · show compM n a b i j ≤ 0
    unfold compM
    rw [if_neg h]
    exact hb

theorem compM_indec (n : ℕ) (a b : ℤ) (hb : b ≠ 0) : IsIndecomposable (compM n a b) := by
  intro S hS1 hS2
  obtain ⟨s, hs⟩ := hS1
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra hh
    push_neg at hh
    exact hS2 (Finset.eq_univ_of_forall hh)
  refine ⟨s, hs, t, ht, ?_⟩
  have hst : s ≠ t := fun h => ht (h ▸ hs)
  show compM n a b s t ≠ 0
  unfold compM
  rw [if_neg hst]
  exact hb

theorem compM_rowsum (n : ℕ) (a b : ℤ) (i : Fin n) :
    ∑ j : Fin n, ((compM n a b i j : ℤ) : ℚ) * 1 = (n : ℚ) * b + ((a : ℚ) - b) := by
  have hpt : ∀ j, ((compM n a b i j : ℤ) : ℚ) * 1 =
      (b : ℚ) + (if i = j then ((a : ℚ) - b) else 0) := by
    intro j
    unfold compM
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem compM_indef (n : ℕ) (b : ℤ) (hn : 2 ≤ n) (hb : b ≤ -3) :
    IsIndefiniteGCM (compM n 2 b) := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  show ∑ j : Fin n, ((compM n 2 b i j : ℤ) : ℚ) * 1 < 0
  rw [compM_rowsum]
  have h1 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (b : ℚ) ≤ -3 := by exact_mod_cast hb
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℚ) ≤ -3 - b)]

theorem part2c : ∃ f : ℕ → Matrix (Fin 2) (Fin 2) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsHyperbolicGCM (f k) ∧ ∃ d : Fin 2 → ℤ, IsSymmetrizable (f k) d := by
  refine ⟨fun k => compM 2 2 (-((k : ℤ) + 3)), ?_, fun k => ⟨?_, fun _ => 1, compM_symm1 _ _ _⟩⟩
  · intro k1 k2 h
    have h01 := congrFun (congrFun h 0) 1
    simp [compM] at h01
    omega
  · show IsHyperbolicGCM (compM 2 2 (-((k : ℤ) + 3)))
    refine ⟨compM_gcm 2 _ (by omega), compM_indec 2 _ _ (by omega),
      compM_indef 2 _ le_rfl (by omega), ?_⟩
    intro m hm1 hm2 e _
    obtain rfl : m = 1 := by omega
    left
    refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [principalSubmatrix, compM, Fin.sum_univ_one]

theorem part2d (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsGCM (f k) ∧ IsIndecomposable (f k) ∧
        (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧
        IsIndefiniteGCM (f k) ∧ ¬ IsHyperbolicGCM (f k) := by
  refine ⟨fun k => compM n 2 (-((k : ℤ) + 3)), ?_, fun k => ⟨compM_gcm n _ (by omega),
    compM_indec n _ _ (by omega), ⟨fun _ => 1, compM_symm1 _ _ _⟩,
    compM_indef n _ (by omega) (by omega), ?_⟩⟩
  · intro k1 k2 h
    have h01 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [compM] at h01
    omega
  · intro hh
    have hh' : IsHyperbolicGCM (compM n 2 (-((k : ℤ) + 3))) := hh
    have h2n : 2 ≤ n := by omega
    have hsub : principalSubmatrix (compM n 2 (-((k : ℤ) + 3))) (Fin.castLEEmb h2n) =
        compM 2 2 (-((k : ℤ) + 3)) := by
      ext i j
      simp [principalSubmatrix, compM]
    have hI : IsIndecomposable
        (principalSubmatrix (compM n 2 (-((k : ℤ) + 3))) (Fin.castLEEmb h2n)) := by
      rw [hsub]
      exact compM_indec 2 _ _ (by omega)
    have hG : IsGCM (compM 2 2 (-((k : ℤ) + 3))) := compM_gcm 2 _ (by omega)
    have hD : IsSymmetrizable (compM 2 2 (-((k : ℤ) + 3))) (fun _ => 1) := compM_symm1 _ _ _
    have hIn : IsIndefiniteGCM (compM 2 2 (-((k : ℤ) + 3))) :=
      compM_indef 2 _ le_rfl (by omega)
    have hP := part1 2 _ _ (by norm_num) hG hD
    rcases hh'.2.2.2 2 (by norm_num) (by omega) _ hI with hf | ha
    · rw [hsub] at hf
      exact hP.2.2.2.2.1 ⟨hf, hIn⟩
    · rw [hsub] at ha
      exact hP.2.2.2.2.2 ⟨ha, hIn⟩

theorem part2e (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsGCM A) : IsBorcherdsCartan A :=
  ⟨fun i => (hA.1 i).le, hA.2.1, hA.2.2⟩

theorem part2f (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsBorcherdsCartan (f k) ∧ IsIndecomposable (f k) ∧
        (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧ ¬ IsGCM (f k) := by
  refine ⟨fun k => compM n (-(k : ℤ)) (-1), ?_, fun k => ⟨compM_bc n _ _ (by omega) (by omega),
    compM_indec n _ _ (by omega), ⟨fun _ => 1, compM_symm1 _ _ _⟩, ?_⟩⟩
  · intro k1 k2 h
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [compM] at h00
    omega
  · intro hG
    have h0 : compM n (-(k : ℤ)) (-1) ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := hG.1 ⟨0, by omega⟩
    unfold compM at h0
    rw [if_pos rfl] at h0
    omega

/-! Part 3: relabeling invariance -/

theorem relabel_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    relabelMatrix σ⁻¹ (relabelMatrix σ A) = A := by
  ext i j
  simp [relabelMatrix]

theorem iff_of_relabel {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ → Prop)
    (hP : ∀ (τ : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) ℤ), P B → P (relabelMatrix τ B))
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    P (relabelMatrix σ A) ↔ P A := by
  constructor
  · intro h
    have h' := hP σ⁻¹ _ h
    rwa [relabel_inv] at h'
  · exact hP σ A

theorem gcm_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsGCM A) : IsGCM (relabelMatrix σ A) :=
  ⟨fun i => h.1 (σ i), fun i j hij => h.2.1 (σ i) (σ j) (fun e => hij (σ.injective e)),
    fun i j => h.2.2 (σ i) (σ j)⟩

theorem bc_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsBorcherdsCartan A) : IsBorcherdsCartan (relabelMatrix σ A) :=
  ⟨fun i => h.1 (σ i), fun i j hij => h.2.1 (σ i) (σ j) (fun e => hij (σ.injective e)),
    fun i j => h.2.2 (σ i) (σ j)⟩

theorem indec_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsIndecomposable A) : IsIndecomposable (relabelMatrix σ A) := by
  intro S hS1 hS2
  obtain ⟨s, hs⟩ := hS1
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra hh
    push_neg at hh
    exact hS2 (Finset.eq_univ_of_forall hh)
  obtain ⟨i, hi, j, hj, hij⟩ := h (Finset.univ.filter (fun x => σ.symm x ∈ S))
    ⟨σ s, by simp [hs]⟩
    (by
      intro he
      have hmem : σ t ∈ Finset.univ.filter (fun x => σ.symm x ∈ S) := by
        rw [he]
        exact Finset.mem_univ _
      simp at hmem
      exact ht hmem)
  refine ⟨σ.symm i, by simpa using hi, σ.symm j, by simpa using hj, ?_⟩
  show A (σ (σ.symm i)) (σ (σ.symm j)) ≠ 0
  simpa using hij

theorem symm_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (d : Fin n → ℤ) (h : IsSymmetrizable A d) :
    IsSymmetrizable (relabelMatrix σ A) (fun i => d (σ i)) :=
  ⟨fun i => h.1 (σ i), fun i j => h.2 (σ i) (σ j)⟩

theorem rowsum_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ℚ) (i : Fin n) :
    ∑ j, ((relabelMatrix σ A i j : ℤ) : ℚ) * u (σ j) = ∑ j, (A (σ i) j : ℚ) * u j :=
  Equiv.sum_comp σ (fun j => (A (σ i) j : ℚ) * u j)

theorem fin_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsFiniteGCM A) : IsFiniteGCM (relabelMatrix σ A) := by
  obtain ⟨u, hu, hAu⟩ := h
  refine ⟨fun i => u (σ i), fun i => hu (σ i), fun i => ?_⟩
  show 0 < ∑ j, ((relabelMatrix σ A i j : ℤ) : ℚ) * u (σ j)
  rw [rowsum_relabel]
  exact hAu (σ i)

theorem aff_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsAffineGCM A) : IsAffineGCM (relabelMatrix σ A) := by
  obtain ⟨u, hu, hAu⟩ := h
  refine ⟨fun i => u (σ i), fun i => hu (σ i), fun i => ?_⟩
  show ∑ j, ((relabelMatrix σ A i j : ℤ) : ℚ) * u (σ j) = 0
  rw [rowsum_relabel]
  exact hAu (σ i)

theorem indef_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsIndefiniteGCM A) : IsIndefiniteGCM (relabelMatrix σ A) := by
  obtain ⟨u, hu, hAu⟩ := h
  refine ⟨fun i => u (σ i), fun i => hu (σ i), fun i => ?_⟩
  show ∑ j, ((relabelMatrix σ A i j : ℤ) : ℚ) * u (σ j) < 0
  rw [rowsum_relabel]
  exact hAu (σ i)

theorem sub_relabel {n m : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin m ↪ Fin n) :
    principalSubmatrix (relabelMatrix σ A) e = principalSubmatrix A (e.trans σ.toEmbedding) := by
  ext i j
  rfl

theorem hyp_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsHyperbolicGCM A) : IsHyperbolicGCM (relabelMatrix σ A) := by
  refine ⟨gcm_relabel σ A h.1, indec_relabel σ A h.2.1, indef_relabel σ A h.2.2.1, ?_⟩
  intro m hm1 hm2 e he
  rw [sub_relabel] at he ⊢
  exact h.2.2.2 m hm1 hm2 (e.trans σ.toEmbedding) he

theorem part3 (n : ℕ) (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
      (IsGCM (relabelMatrix σ A) ↔ IsGCM A) ∧
      (IsBorcherdsCartan (relabelMatrix σ A) ↔ IsBorcherdsCartan A) ∧
      (IsIndecomposable (relabelMatrix σ A) ↔ IsIndecomposable A) ∧
      ((∃ d, IsSymmetrizable (relabelMatrix σ A) d) ↔ (∃ d, IsSymmetrizable A d)) ∧
      (IsFiniteGCM (relabelMatrix σ A) ↔ IsFiniteGCM A) ∧
      (IsAffineGCM (relabelMatrix σ A) ↔ IsAffineGCM A) ∧
      (IsIndefiniteGCM (relabelMatrix σ A) ↔ IsIndefiniteGCM A) ∧
      (IsHyperbolicGCM (relabelMatrix σ A) ↔ IsHyperbolicGCM A) :=
  ⟨iff_of_relabel (fun B => IsGCM B) (fun τ B hB => gcm_relabel τ B hB) σ A,
   iff_of_relabel (fun B => IsBorcherdsCartan B) (fun τ B hB => bc_relabel τ B hB) σ A,
   iff_of_relabel (fun B => IsIndecomposable B) (fun τ B hB => indec_relabel τ B hB) σ A,
   iff_of_relabel (fun B => ∃ d, IsSymmetrizable B d)
     (fun τ B hB => by
       obtain ⟨d, hd⟩ := hB
       exact ⟨_, symm_relabel τ B d hd⟩) σ A,
   iff_of_relabel (fun B => IsFiniteGCM B) (fun τ B hB => fin_relabel τ B hB) σ A,
   iff_of_relabel (fun B => IsAffineGCM B) (fun τ B hB => aff_relabel τ B hB) σ A,
   iff_of_relabel (fun B => IsIndefiniteGCM B) (fun τ B hB => indef_relabel τ B hB) σ A,
   iff_of_relabel (fun B => IsHyperbolicGCM B) (fun τ B hB => hyp_relabel τ B hB) σ A⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_283135.main := by
  exact ⟨fun n A d hn hA hd => Sol.part1 n A d hn hA hd, fun n hn => Sol.part2a n hn,
    fun n hn => Sol.part2b n hn, Sol.part2c, fun n hn => Sol.part2d n hn,
    fun n A hA => Sol.part2e n A hA, fun n hn => Sol.part2f n hn,
    fun n σ A => Sol.part3 n σ A⟩
