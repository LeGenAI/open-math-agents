import OMAStatements.S_mo_178876
import Mathlib

namespace Sol

open OMA.S_mo_178876 Filter Topology
open scoped Matrix

/-! Sums over finite paths. -/

theorem psum_cons {α : Type} [Fintype α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ ω, F ω = ∑ x, ∑ ω' : Fin n → α, F (Fin.cons x ω') := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp F, Fintype.sum_prod_type]
  rfl

theorem psum_snoc {α : Type} [Fintype α] {n : ℕ} (F : (Fin (n + 1) → α) → ℝ) :
    ∑ ω, F ω = ∑ ω' : Fin n → α, ∑ x, F (Fin.snoc ω' x) := by
  rw [← (Fin.snocEquiv (fun _ => α)).sum_comp F, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The window of length `n` starting at position `a`. -/
def wnd {ι : Type} {N : ℕ} (ω : Fin N → ι) (a n : ℕ) (h : a + n ≤ N) : Fin n → ι :=
  fun t => ω ⟨a + t, by have := t.isLt; omega⟩

theorem wnd_full {ι : Type} {N : ℕ} (ω : Fin N → ι) (h : 0 + N ≤ N) : wnd ω 0 N h = ω := by
  funext t
  show ω ⟨0 + t.val, _⟩ = ω t
  exact congrArg ω (Fin.ext (Nat.zero_add t.val))

section Markov

variable {ι : Type} [Fintype ι]

theorem mp_nonneg (P : ι → ι → ℝ) (π : ι → ℝ) (hP : ∀ i j, 0 ≤ P i j) (hπ : ∀ i, 0 ≤ π i) :
    ∀ {n : ℕ} (ω : Fin n → ι), 0 ≤ markovProb P π ω
  | 0, _ => by show (0 : ℝ) ≤ 1; norm_num
  | _ + 1, ω => mul_nonneg (hπ _) (Finset.prod_nonneg fun j _ => hP _ _)

theorem mp_cons (P : ι → ι → ℝ) (π : ι → ℝ) (x : ι) : ∀ {n : ℕ} (ω : Fin n → ι),
    markovProb P π (Fin.cons x ω : Fin (n + 1) → ι) = π x * markovProb P (P x) ω
  | 0, ω => by simp [markovProb]
  | k + 1, ω => by
    simp only [markovProb, Fin.prod_univ_succ, Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]

theorem mp_snoc (P : ι → ι → ℝ) (π : ι → ℝ) {k : ℕ} (ω : Fin (k + 1) → ι) (x : ι) :
    markovProb P π (Fin.snoc ω x : Fin (k + 1 + 1) → ι) =
      markovProb P π ω * P (ω (Fin.last k)) x := by
  simp only [markovProb, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.snoc_apply_zero, Fin.succ_last, Fin.snoc_last, mul_assoc]

theorem mp_trunc (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π) :
    ∀ (k : ℕ) (H : (Fin k → ι) → ℝ),
    ∑ ω : Fin (k + 1) → ι, markovProb P π ω * H (fun j => ω j.castSucc) =
      ∑ ω : Fin k → ι, markovProb P π ω * H ω
  | 0, H => by
    have hs : ∀ f : Fin 0 → ι, f = Fin.elim0 := fun f => funext fun j => j.elim0
    have hL : ∀ ω : Fin (0 + 1) → ι,
        markovProb P π ω * H (fun j => ω j.castSucc) = π (ω 0) * H Fin.elim0 := by
      intro ω
      have e : H (fun j => ω j.castSucc) = H Fin.elim0 := congrArg H (hs _)
      rw [e]
      simp [markovProb]
    have hR : ∀ ω : Fin 0 → ι, markovProb P π ω * H ω = H Fin.elim0 := by
      intro ω
      rw [hs ω]
      exact one_mul _
    calc ∑ ω : Fin (0 + 1) → ι, markovProb P π ω * H (fun j => ω j.castSucc)
        = ∑ ω : Fin (0 + 1) → ι, π (ω 0) * H Fin.elim0 := Finset.sum_congr rfl fun ω _ => hL ω
      _ = (∑ x, π x) * H Fin.elim0 := by
        rw [← Finset.sum_mul, psum_cons]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_unique]
        rfl
      _ = ∑ ω : Fin 0 → ι, markovProb P π ω * H ω := by
        rw [hst.2.2.2.1, one_mul, Fintype.sum_unique, hR]
  | k + 1, H => by
    rw [psum_snoc]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp only [mp_snoc, Fin.snoc_castSucc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hst.2.1, mul_one]

theorem mix_stat (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π) :
    ∀ {k : ℕ} (ω : Fin k → ι), ∑ x, π x * markovProb P (P x) ω = markovProb P π ω
  | 0, ω => by
    simp only [markovProb, mul_one]
    exact hst.2.2.2.1
  | k + 1, ω => by
    simp only [markovProb]
    rw [← hst.2.2.2.2 (ω 0), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

theorem mp_shift1 (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π) (k : ℕ)
    (H : (Fin k → ι) → ℝ) :
    ∑ ω : Fin (k + 1) → ι, markovProb P π ω * H (fun j => ω j.succ) =
      ∑ ω : Fin k → ι, markovProb P π ω * H ω := by
  rw [psum_cons]
  simp only [mp_cons, Fin.cons_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_mul, mix_stat P π hst ω]

theorem window_sum (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π) :
    ∀ (N a n : ℕ) (h : a + n ≤ N) (G : (Fin n → ι) → ℝ),
    ∑ ω : Fin N → ι, markovProb P π ω * G (wnd ω a n h) =
      ∑ ω : Fin n → ι, markovProb P π ω * G ω
  | 0, a, n, h, G => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ n = 0 := by omega
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [show wnd ω 0 0 h = ω from funext fun t => t.elim0]
  | N + 1, a, n, h, G => by
    by_cases h' : a + n ≤ N
    · calc ∑ ω : Fin (N + 1) → ι, markovProb P π ω * G (wnd ω a n h)
            = ∑ ω : Fin (N + 1) → ι, markovProb P π ω *
                (fun w : Fin N → ι => G (wnd w a n h')) (fun j => ω j.castSucc) := rfl
          _ = ∑ ω : Fin N → ι, markovProb P π ω * G (wnd ω a n h') :=
            mp_trunc P π hst N (fun w => G (wnd w a n h'))
          _ = ∑ ω : Fin n → ι, markovProb P π ω * G ω := window_sum P π hst N a n h' G
    · rcases a with _ | a
      · obtain rfl : n = N + 1 := by omega
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [wnd_full]
      · have h2 : a + n ≤ N := by omega
        calc ∑ ω : Fin (N + 1) → ι, markovProb P π ω * G (wnd ω (a + 1) n h)
            = ∑ ω : Fin (N + 1) → ι, markovProb P π ω * G (wnd (fun j => ω j.succ) a n h2) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              refine congrArg (fun w => markovProb P π ω * G w) ?_
              funext t
              show ω ⟨a + 1 + t.val, _⟩ = ω (Fin.succ ⟨a + t.val, _⟩)
              exact congrArg ω (Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega))
          _ = ∑ ω : Fin N → ι, markovProb P π ω * G (wnd ω a n h2) :=
              mp_shift1 P π hst N (fun w => G (wnd w a n h2))
          _ = ∑ ω : Fin n → ι, markovProb P π ω * G ω := window_sum P π hst N a n h2 G

theorem sum_fin1 (P : ι → ι → ℝ) (π : ι → ℝ) (F : ι → ℝ) :
    ∑ w : Fin 1 → ι, markovProb P π w * F (w 0) = ∑ x, π x * F x := by
  rw [psum_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_unique, mp_cons]
  show π x * 1 * F x = π x * F x
  ring

theorem marg1 (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π) {N : ℕ}
    (t : Fin N) (f : ι → ℝ) :
    ∑ ω : Fin N → ι, markovProb P π ω * f (ω t) = ∑ x, π x * f x := by
  have ht : t.val + 1 ≤ N := t.isLt
  have h := window_sum P π hst N t 1 ht (fun w => f (w 0))
  have e : ∀ ω : Fin N → ι, wnd ω t 1 ht 0 = ω t := fun ω => by
    show ω ⟨t.val + (0 : Fin 1).val, _⟩ = ω t
    exact congrArg ω (Fin.ext (by simp))
  simp only [e] at h
  rw [h, sum_fin1]

theorem sum_fin2 (P : ι → ι → ℝ) (π : ι → ℝ) (F : ι → ι → ℝ) :
    ∑ w : Fin 2 → ι, markovProb P π w * F (w 0) (w 1) = ∑ i, ∑ j, π i * P i j * F i j := by
  rw [psum_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [psum_cons]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique, mp_cons, mp_cons]
  show π i * (P i j * 1) * F i j = π i * P i j * F i j
  ring

theorem marg2 (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π) (n : ℕ)
    (f : ι → ι → ℝ) :
    ∑ ω : Fin (n + 2) → ι, markovProb P π ω * f (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))) =
      ∑ i, ∑ j, π i * P i j * f i j := by
  have hle : n + 2 ≤ n + 2 := le_rfl
  have h := window_sum P π hst (n + 2) n 2 hle (fun w => f (w 0) (w 1))
  have e0 : ∀ ω : Fin (n + 2) → ι, wnd ω n 2 hle 0 = ω (Fin.last n).castSucc := fun ω => by
    show ω ⟨n + (0 : Fin 2).val, _⟩ = ω (Fin.last n).castSucc
    exact congrArg ω (Fin.ext (by simp))
  have e1 : ∀ ω : Fin (n + 2) → ι, wnd ω n 2 hle 1 = ω (Fin.last (n + 1)) := fun ω => by
    show ω ⟨n + (1 : Fin 2).val, _⟩ = ω (Fin.last (n + 1))
    exact congrArg ω (Fin.ext (by simp))
  simp only [e0, e1] at h
  rw [h, sum_fin2]

end Markov

/-! The induced norm. -/

section Norm

variable {d : ℕ}

theorem col_le_l1 (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∑ i, |M i j| ≤ matL1Norm hd M :=
  Finset.le_sup' (fun j => ∑ i, |M i j|) (Finset.mem_univ j)

theorem l1_le_iff (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    matL1Norm hd M ≤ r ↔ ∀ j, ∑ i, |M i j| ≤ r := by
  unfold matL1Norm
  rw [Finset.sup'_le_iff]
  simp

theorem l1_nonneg (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matL1Norm hd M :=
  (Finset.sum_nonneg fun i _ => abs_nonneg (M i ⟨0, hd⟩)).trans (col_le_l1 hd M ⟨0, hd⟩)

theorem mulVec_l1_le (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ∑ i, |(M *ᵥ v) i| ≤ matL1Norm hd M * ∑ k, |v k| := by
  calc ∑ i, |(M *ᵥ v) i| ≤ ∑ i, ∑ k, |M i k| * |v k| := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ k, (∑ i, |M i k|) * |v k| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ k, matL1Norm hd M * |v k| :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (col_le_l1 hd M k) (abs_nonneg _)
    _ = matL1Norm hd M * ∑ k, |v k| := (Finset.mul_sum _ _ _).symm

theorem l1_mul_le (hd : 0 < d) (M N : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm hd (M * N) ≤ matL1Norm hd M * matL1Norm hd N := by
  rw [l1_le_iff]
  intro j
  have e : ∀ i, (M * N) i j = (M *ᵥ fun k => N k j) i := fun i => rfl
  simp only [e]
  exact (mulVec_l1_le hd M _).trans
    (mul_le_mul_of_nonneg_left (col_le_l1 hd N j) (l1_nonneg hd M))

theorem l1_one_le (hd : 0 < d) : matL1Norm hd (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 := by
  rw [l1_le_iff]
  intro j
  refine le_of_eq ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [Matrix.one_apply_ne hij, abs_zero])
    (fun h => absurd (Finset.mem_univ j) h), Matrix.one_apply_eq, abs_one]

theorem l1_pow_le (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, matL1Norm hd (M ^ k) ≤ matL1Norm hd M ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact l1_one_le hd
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (l1_mul_le hd _ _).trans
      (mul_le_mul_of_nonneg_right (l1_pow_le hd M k) (l1_nonneg hd M))

theorem one_le_l1 (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det = 1) :
    1 ≤ matL1Norm hd M := by
  by_contra hlt
  push_neg at hlt
  have r0 := l1_nonneg hd M
  have key : ∀ k : ℕ, (1 : ℝ) ≤ (d.factorial : ℝ) * (matL1Norm hd M ^ d) ^ k := by
    intro k
    have hent : ∀ i j, AbsoluteValue.abs ((M ^ k) i j) ≤ matL1Norm hd M ^ k := by
      intro i j
      rw [AbsoluteValue.abs_apply]
      exact (Finset.single_le_sum (f := fun i => |(M ^ k) i j|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)).trans ((col_le_l1 hd _ j).trans (l1_pow_le hd M k))
    have hdet := Matrix.det_le hent
    rw [Matrix.det_pow, hM, one_pow, AbsoluteValue.abs_apply, abs_one, Fintype.card_fin,
      nsmul_eq_mul, ← pow_mul, mul_comm k d, pow_mul] at hdet
    exact hdet
  have hrd : matL1Norm hd M ^ d < 1 := pow_lt_one₀ r0 hlt hd.ne'
  have hf : (0 : ℝ) < d.factorial := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / d.factorial by positivity) hrd
  rw [lt_div_iff₀ hf, mul_comm] at hk
  linarith [key k]

theorem det_matProd {ι : Type} (A : ι → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).det = 1) :
    ∀ {n : ℕ} (ω : Fin n → ι), (matProd A ω).det = 1
  | 0, _ => Matrix.det_one
  | n + 1, ω => by
    show (A (ω (Fin.last n)) * matProd A (fun j => ω j.castSucc)).det = 1
    rw [Matrix.det_mul, hA, det_matProd A hA (fun j => ω j.castSucc), one_mul]

theorem prod_l1_le_one {ι : Type} (hd : 0 < d) (A : ι → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, matL1Norm hd (A i) ≤ 1) : ∀ {n : ℕ} (ω : Fin n → ι), matL1Norm hd (matProd A ω) ≤ 1
  | 0, _ => l1_one_le hd
  | n + 1, ω => by
    show matL1Norm hd (A (ω (Fin.last n)) * matProd A (fun j => ω j.castSucc)) ≤ 1
    have h1 := hA (ω (Fin.last n))
    have h2 := prod_l1_le_one hd A hA (fun j => ω j.castSucc)
    have h0 := l1_nonneg hd (matProd A (fun j => ω j.castSucc))
    calc _ ≤ _ := l1_mul_le hd _ _
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h0 zero_le_one
      _ = 1 := one_mul 1

theorem mp_split {ι : Type} (A : ι → Matrix (Fin d) (Fin d) ℝ) {N : ℕ} (ω : Fin N → ι)
    (a n : ℕ) : ∀ (k : ℕ) (h : a + (n + k) ≤ N),
    matProd A (wnd ω a (n + k) h) =
      matProd A (wnd ω (a + n) k (by omega)) * matProd A (wnd ω a n (by omega))
  | 0, h => (one_mul _).symm
  | k + 1, h => by
    have ih := mp_split A ω a n k (by omega)
    have e1 : matProd A (wnd ω a (n + (k + 1)) h) =
        A (ω ⟨a + (n + k), by omega⟩) * matProd A (wnd ω a (n + k) (by omega)) := rfl
    have e2 : matProd A (wnd ω (a + n) (k + 1) (by omega)) =
        A (ω ⟨a + n + k, by omega⟩) * matProd A (wnd ω (a + n) k (by omega)) := rfl
    have e3 : ω ⟨a + (n + k), by omega⟩ = ω ⟨a + n + k, by omega⟩ :=
      congrArg ω (Fin.ext (Nat.add_assoc a n k).symm)
    rw [e1, e2, ih, e3]
    exact (mul_assoc _ _ _).symm

end Norm

/-! Part 1: Fekete. -/

theorem u_nonneg {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (hst : IsStationaryMarkov P π)
    (hA : ∀ i, (A i).det = 1) (n : ℕ) : 0 ≤ lyapExpected hd P π A n :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (mp_nonneg P π hst.1 hst.2.2.1 ω)
    (Real.log_nonneg (one_le_l1 hd _ (det_matProd A hA ω)))

theorem u_subadd {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (hst : IsStationaryMarkov P π)
    (hA : ∀ i, (A i).det = 1) : Subadditive (lyapExpected hd P π A) := by
  intro m n
  have hpos : ∀ {k : ℕ} (w : Fin k → ι), 0 < matL1Norm hd (matProd A w) := fun w =>
    lt_of_lt_of_le one_pos (one_le_l1 hd _ (det_matProd A hA w))
  have key : ∀ ω : Fin (m + n) → ι, Real.log (matL1Norm hd (matProd A ω)) ≤
      Real.log (matL1Norm hd (matProd A (wnd ω (0 + m) n (by omega)))) +
        Real.log (matL1Norm hd (matProd A (wnd ω 0 m (by omega)))) := by
    intro ω
    have hs := mp_split A ω 0 m n (by omega)
    rw [wnd_full] at hs
    have h0 := hpos ω
    rw [hs] at h0 ⊢
    rw [← Real.log_mul (hpos _).ne' (hpos _).ne']
    exact Real.log_le_log h0 (l1_mul_le hd _ _)
  calc lyapExpected hd P π A (m + n)
      ≤ ∑ ω : Fin (m + n) → ι, markovProb P π ω *
          (Real.log (matL1Norm hd (matProd A (wnd ω (0 + m) n (by omega)))) +
            Real.log (matL1Norm hd (matProd A (wnd ω 0 m (by omega))))) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (key ω) (mp_nonneg P π hst.1 hst.2.2.1 ω)
    _ = ∑ ω : Fin (m + n) → ι, markovProb P π ω *
          Real.log (matL1Norm hd (matProd A (wnd ω (0 + m) n (by omega)))) +
        ∑ ω : Fin (m + n) → ι, markovProb P π ω *
          Real.log (matL1Norm hd (matProd A (wnd ω 0 m (by omega)))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _
    _ = lyapExpected hd P π A n + lyapExpected hd P π A m := by
        congr 1
        · exact window_sum P π hst (m + n) (0 + m) n (by omega)
            (fun w => Real.log (matL1Norm hd (matProd A w)))
        · exact window_sum P π hst (m + n) 0 m (by omega)
            (fun w => Real.log (matL1Norm hd (matProd A w)))
    _ = lyapExpected hd P π A m + lyapExpected hd P π A n := add_comm _ _

theorem part1_gen {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (hst : IsStationaryMarkov P π)
    (hA : ∀ i, (A i).det = 1) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ => lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) ∧
      ∀ n : ℕ, L ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hsub := u_subadd hd P π A hst hA
  have hnn : ∀ n, 0 ≤ lyapExpected hd P π A n := u_nonneg hd P π A hst hA
  have hbdd : BddBelow (Set.range fun n => lyapExpected hd P π A n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hnn n) (Nat.cast_nonneg n)
  have ht := hsub.tendsto_lim hbdd
  refine ⟨hsub.lim, ?_, (Filter.tendsto_add_atTop_iff_nat 1).2 ht,
    fun n => hsub.lim_le_div hbdd (Nat.succ_ne_zero n)⟩
  exact ge_of_tendsto' ht fun n => div_nonneg (hnn n) (Nat.cast_nonneg n)

/-! Part 2: cone bounds. -/

theorem sum_abs_pos {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < ∑ k, |v k| := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (abs_pos.mpr hk)
    (Finset.single_le_sum (f := fun k => |v k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))

theorem cone1 {ι : Type} {d : ℕ} (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ))
    (c : ι → ℝ) (hC : ∀ i v, v ∈ C → A i *ᵥ v ∈ C) (hc : ∀ i, 0 < c i)
    (hexp : ∀ i v, v ∈ C → c i * ∑ k, |v k| ≤ ∑ k, |(A i *ᵥ v) k|) :
    ∀ {n : ℕ} (ω : Fin n → ι) (v : Fin d → ℝ), v ∈ C →
      matProd A ω *ᵥ v ∈ C ∧ (∏ t, c (ω t)) * ∑ k, |v k| ≤ ∑ k, |(matProd A ω *ᵥ v) k|
  | 0, ω, v, hv => by
    have e : matProd A ω = 1 := rfl
    rw [e, Matrix.one_mulVec, Fin.prod_univ_zero, one_mul]
    exact ⟨hv, le_rfl⟩
  | n + 1, ω, v, hv => by
    obtain ⟨h1, h2⟩ := cone1 A C c hC hc hexp (fun j => ω j.castSucc) v hv
    have e : matProd A ω = A (ω (Fin.last n)) * matProd A (fun j => ω j.castSucc) := rfl
    rw [e, ← Matrix.mulVec_mulVec, Fin.prod_univ_castSucc]
    refine ⟨hC _ _ h1, ?_⟩
    have h3 := hexp (ω (Fin.last n)) _ h1
    calc (∏ t : Fin n, c (ω t.castSucc)) * c (ω (Fin.last n)) * ∑ k, |v k|
        = c (ω (Fin.last n)) * ((∏ t : Fin n, c (ω t.castSucc)) * ∑ k, |v k|) := by ring
      _ ≤ c (ω (Fin.last n)) * ∑ k, |(matProd A (fun j => ω j.castSucc) *ᵥ v) k| :=
        mul_le_mul_of_nonneg_left h2 (hc _).le
      _ ≤ _ := h3

theorem ex1 {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π)
    (c : ι → ℝ) (N : ℕ) :
    ∑ ω : Fin N → ι, markovProb P π ω * ∑ t, Real.log (c (ω t)) =
      N * ∑ x, π x * Real.log (c x) := by
  calc ∑ ω : Fin N → ι, markovProb P π ω * ∑ t, Real.log (c (ω t))
      = ∑ t : Fin N, ∑ ω : Fin N → ι, markovProb P π ω * Real.log (c (ω t)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
    _ = ∑ t : Fin N, ∑ x, π x * Real.log (c x) :=
        Finset.sum_congr rfl fun t _ => marg1 P π hst t (fun x => Real.log (c x))
    _ = N * ∑ x, π x * Real.log (c x) := by simp

theorem part2a_gen {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ)) (c : ι → ℝ)
    (hst : IsStationaryMarkov P π) (hv0 : ∃ v ∈ C, v ≠ 0)
    (hC : ∀ i v, v ∈ C → A i *ᵥ v ∈ C) (hc : ∀ i, 0 < c i)
    (hexp : ∀ i v, v ∈ C → c i * ∑ k, |v k| ≤ ∑ k, |(A i *ᵥ v) k|) (n : ℕ) :
    ∑ i, π i * Real.log (c i) ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨v, hvC, hv⟩ := hv0
  have hs := sum_abs_pos hv
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hN]
  have hle : ∑ ω : Fin (n + 1) → ι, markovProb P π ω * ∑ t, Real.log (c (ω t)) ≤
      lyapExpected hd P π A (n + 1) := by
    refine Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left ?_ (mp_nonneg P π hst.1 hst.2.2.1 ω)
    obtain ⟨_, h⟩ := cone1 A C c hC hc hexp ω v hvC
    have h' := le_of_mul_le_mul_right (h.trans (mulVec_l1_le hd _ v)) hs
    rw [← Real.log_prod (fun t _ => (hc _).ne')]
    exact Real.log_le_log (Finset.prod_pos fun t _ => hc _) h'
  rw [ex1 P π hst c (n + 1)] at hle
  calc (∑ i, π i * Real.log (c i)) * ((n + 1 : ℕ) : ℝ)
      = ((n + 1 : ℕ) : ℝ) * ∑ i, π i * Real.log (c i) := mul_comm _ _
    _ ≤ _ := hle

/-- Product of the two-step expansion factors along consecutive pairs. -/
def pp {ι : Type} (c₂ : ι → ι → ℝ) : ∀ {n : ℕ}, (Fin n → ι) → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, ω => c₂ (ω (Fin.last n).castSucc) (ω (Fin.last (n + 1))) *
      pp c₂ (fun j : Fin n => ω j.castSucc.castSucc)

theorem pp_pos {ι : Type} (c₂ : ι → ι → ℝ) (hc : ∀ i j, 0 < c₂ i j) :
    ∀ {n : ℕ} (ω : Fin n → ι), 0 < pp c₂ ω
  | 0, _ => one_pos
  | 1, _ => one_pos
  | _ + 2, _ => mul_pos (hc _ _) (pp_pos c₂ hc _)

theorem cone2 {ι : Type} {d : ℕ} (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ))
    (c₂ : ι → ι → ℝ) (hC : ∀ i j v, v ∈ C → (A j * A i) *ᵥ v ∈ C) (hc : ∀ i j, 0 < c₂ i j)
    (hexp : ∀ i j v, v ∈ C → c₂ i j * ∑ k, |v k| ≤ ∑ k, |((A j * A i) *ᵥ v) k|) :
    ∀ (k : ℕ) (ω : Fin (2 * k) → ι) (v : Fin d → ℝ), v ∈ C →
      matProd A ω *ᵥ v ∈ C ∧ pp c₂ ω * ∑ i, |v i| ≤ ∑ i, |(matProd A ω *ᵥ v) i|
  | 0 => fun ω v hv => by
    have e : matProd A ω = 1 := rfl
    have e' : pp c₂ ω = 1 := rfl
    rw [e, e', Matrix.one_mulVec, one_mul]
    exact ⟨hv, le_rfl⟩
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    intro ω v hv
    obtain ⟨h1, h2⟩ := cone2 A C c₂ hC hc hexp k (fun j => ω j.castSucc.castSucc) v hv
    have e : matProd A ω = (A (ω (Fin.last (2 * k + 1))) * A (ω (Fin.last (2 * k)).castSucc)) *
        matProd A (fun j : Fin (2 * k) => ω j.castSucc.castSucc) := by
      rw [mul_assoc]; rfl
    have e' : pp c₂ ω = c₂ (ω (Fin.last (2 * k)).castSucc) (ω (Fin.last (2 * k + 1))) *
        pp c₂ (fun j : Fin (2 * k) => ω j.castSucc.castSucc) := rfl
    rw [e, e', ← Matrix.mulVec_mulVec]
    refine ⟨hC _ _ _ h1, ?_⟩
    have h3 := hexp (ω (Fin.last (2 * k)).castSucc) (ω (Fin.last (2 * k + 1))) _ h1
    calc c₂ (ω (Fin.last (2 * k)).castSucc) (ω (Fin.last (2 * k + 1))) *
          pp c₂ (fun j : Fin (2 * k) => ω j.castSucc.castSucc) * ∑ i, |v i|
        = c₂ (ω (Fin.last (2 * k)).castSucc) (ω (Fin.last (2 * k + 1))) *
          (pp c₂ (fun j : Fin (2 * k) => ω j.castSucc.castSucc) * ∑ i, |v i|) := mul_assoc _ _ _
      _ ≤ c₂ (ω (Fin.last (2 * k)).castSucc) (ω (Fin.last (2 * k + 1))) *
          ∑ i, |(matProd A (fun j : Fin (2 * k) => ω j.castSucc.castSucc) *ᵥ v) i| :=
        mul_le_mul_of_nonneg_left h2 (hc _ _).le
      _ ≤ _ := h3

theorem ex2 {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (π : ι → ℝ) (hst : IsStationaryMarkov P π)
    (c₂ : ι → ι → ℝ) (hc : ∀ i j, 0 < c₂ i j) :
    ∀ k : ℕ, ∑ ω : Fin (2 * k) → ι, markovProb P π ω * Real.log (pp c₂ ω) =
      k * ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)
  | 0 => by
    rw [Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun ω _ => by
      rw [show pp c₂ ω = 1 from rfl, Real.log_one, mul_zero]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    have e : ∀ ω : Fin (2 * k + 2) → ι, Real.log (pp c₂ ω) =
        Real.log (c₂ (ω (Fin.last (2 * k)).castSucc) (ω (Fin.last (2 * k + 1)))) +
          Real.log (pp c₂ (fun j : Fin (2 * k) => ω j.castSucc.castSucc)) := fun ω =>
      Real.log_mul (hc _ _).ne' (pp_pos c₂ hc _).ne'
    simp only [e, mul_add, Finset.sum_add_distrib]
    rw [marg2 P π hst (2 * k) (fun i j => Real.log (c₂ i j))]
    have htr := (mp_trunc P π hst (2 * k + 1)
      (fun w => Real.log (pp c₂ (fun j : Fin (2 * k) => w j.castSucc)))).trans
        (mp_trunc P π hst (2 * k) (fun w => Real.log (pp c₂ w)))
    rw [htr, ex2 P π hst c₂ hc k]
    push_cast
    ring

theorem part2b_gen {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ)) (c₂ : ι → ι → ℝ)
    (hst : IsStationaryMarkov P π) (hv0 : ∃ v ∈ C, v ≠ 0)
    (hC : ∀ i j v, v ∈ C → (A j * A i) *ᵥ v ∈ C) (hc : ∀ i j, 0 < c₂ i j)
    (hexp : ∀ i j v, v ∈ C → c₂ i j * ∑ k, |v k| ≤ ∑ k, |((A j * A i) *ᵥ v) k|) (m : ℕ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)) ≤
      lyapExpected hd P π A (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) := by
  obtain ⟨v, hvC, hv⟩ := hv0
  have hs := sum_abs_pos hv
  have hN : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hN]
  have hle : ∑ ω : Fin (2 * (m + 1)) → ι, markovProb P π ω * Real.log (pp c₂ ω) ≤
      lyapExpected hd P π A (2 * (m + 1)) := by
    refine Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left ?_ (mp_nonneg P π hst.1 hst.2.2.1 ω)
    obtain ⟨_, h⟩ := cone2 A C c₂ hC hc hexp (m + 1) ω v hvC
    have h' := le_of_mul_le_mul_right (h.trans (mulVec_l1_le hd _ v)) hs
    exact Real.log_le_log (pp_pos c₂ hc ω) h'
  rw [ex2 P π hst c₂ hc (m + 1)] at hle
  have e : ((2 * (m + 1) : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  calc (1 / 2 : ℝ) * (∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)) * (2 * ((m + 1 : ℕ) : ℝ))
      = ((m + 1 : ℕ) : ℝ) * ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j) := by ring
    _ ≤ _ := hle

/-! Part 2c: the Sanov generators. -/

theorem fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide

theorem fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

theorem fin4_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

theorem exp2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : Fin 2 → ℝ) (hv : ∀ k, 0 ≤ v k)
    (h0 : c ≤ M 0 0 + M 1 0) (h1 : c ≤ M 0 1 + M 1 1) :
    c * ∑ k, |v k| ≤ ∑ k, |(M *ᵥ v) k| := by
  have e0 : (M *ᵥ v) 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (M *ᵥ v) 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, abs_of_nonneg (hv 0), abs_of_nonneg (hv 1), e0, e1]
  have a0 := le_abs_self (M 0 0 * v 0 + M 0 1 * v 1)
  have a1 := le_abs_self (M 1 0 * v 0 + M 1 1 * v 1)
  nlinarith [mul_le_mul_of_nonneg_right h0 (hv 0), mul_le_mul_of_nonneg_right h1 (hv 1)]

/-- Two-step expansion constants for the Sanov chain. -/
def sc (i j : Fin 2) : ℝ := if i = j then 1 else 3

theorem sanov_col : ∀ i j : Fin 2,
    sc i j ≤ (sanovMatrices j * sanovMatrices i) 0 0 + (sanovMatrices j * sanovMatrices i) 1 0 ∧
    sc i j ≤ (sanovMatrices j * sanovMatrices i) 0 1 + (sanovMatrices j * sanovMatrices i) 1 1 := by
  intro i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    norm_num [sc, sanovMatrices, Matrix.mul_apply, Fin.sum_univ_two]

theorem part2c : ∃ L : ℝ, (1 / 4 : ℝ) * Real.log 3 ≤ L ∧ 0 < L ∧
      (∀ i, (sanovMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) ∧
      Tendsto (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
          sanovMatrices (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) := by
  have hdet : ∀ i, (sanovMatrices i).det = 1 := by
    intro i
    rcases fin2_cases i with rfl | rfl <;> norm_num [sanovMatrices, Matrix.det_fin_two_of]
  have hst : IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ))
      (fun (_ : Fin 2) => (1 / 2 : ℝ)) := by
    unfold IsStationaryMarkov
    refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num,
      fun _ => by norm_num⟩
  have hnn : ∀ i r s, 0 ≤ sanovMatrices i r s := by
    intro i r s
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;>
      rcases fin2_cases s with rfl | rfl <;> norm_num [sanovMatrices]
  have hC : ∀ i j (v : Fin 2 → ℝ), v ∈ {v : Fin 2 → ℝ | ∀ k, 0 ≤ v k} →
      (sanovMatrices j * sanovMatrices i) *ᵥ v ∈ {v : Fin 2 → ℝ | ∀ k, 0 ≤ v k} := by
    intro i j v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    intro k
    have hB : ∀ r s, 0 ≤ (sanovMatrices j * sanovMatrices i) r s := fun r s => by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun t _ => mul_nonneg (hnn _ _ _) (hnn _ _ _)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hB k s) (hv s)
  have hc : ∀ i j, 0 < sc i j := by
    intro i j
    unfold sc
    split_ifs <;> norm_num
  have hexp : ∀ i j (v : Fin 2 → ℝ), v ∈ {v : Fin 2 → ℝ | ∀ k, 0 ≤ v k} →
      sc i j * ∑ k, |v k| ≤ ∑ k, |((sanovMatrices j * sanovMatrices i) *ᵥ v) k| := by
    intro i j v hv
    exact exp2x2 _ _ v hv (sanov_col i j).1 (sanov_col i j).2
  have hv1 : ∃ v ∈ {v : Fin 2 → ℝ | ∀ k, 0 ≤ v k}, v ≠ 0 := by
    refine ⟨fun _ => 1, by simp, fun h => ?_⟩
    have := congrFun h 0
    simp at this
  have h2b := part2b_gen (by decide : 0 < 2) (fun (_ _ : Fin 2) => (1 / 2 : ℝ))
    (fun (_ : Fin 2) => (1 / 2 : ℝ)) sanovMatrices {v : Fin 2 → ℝ | ∀ k, 0 ≤ v k} sc hst hv1
    hC hc hexp
  have hK : (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2, (1 / 2 : ℝ) * (1 / 2 : ℝ) *
      Real.log (sc i j)) = (1 / 4) * Real.log 3 := by
    simp only [Fin.sum_univ_two, sc]
    norm_num
    ring
  obtain ⟨L, -, hT, -⟩ := part1_gen (by decide : 0 < 2) (fun (_ _ : Fin 2) => (1 / 2 : ℝ))
    (fun (_ : Fin 2) => (1 / 2 : ℝ)) sanovMatrices hst hdet
  have hge : (1 / 4 : ℝ) * Real.log 3 ≤ L := by
    have hmono : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id
    have hsub : Tendsto (fun m : ℕ => lyapExpected (by decide : 0 < 2)
        (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
        sanovMatrices (2 * m + 1 + 1) / ((2 * m + 1 + 1 : ℕ) : ℝ)) atTop (𝓝 L) := hT.comp hmono
    refine ge_of_tendsto' hsub fun m => ?_
    show (1 / 4 : ℝ) * Real.log 3 ≤ lyapExpected (by decide : 0 < 2)
        (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
        sanovMatrices (2 * m + 1 + 1) / ((2 * m + 1 + 1 : ℕ) : ℝ)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, ← hK]
    exact h2b m
  exact ⟨L, hge, lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hge,
    hdet, hst, hT⟩

/-! Part 3a: rotations. -/

theorem part3a : (∀ i, (rotMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ)) ∧
      Tendsto (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ))
          rotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hdet : ∀ i, (rotMatrices i).det = 1 := by
    intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [rotMatrices, Matrix.det_fin_two_of]
  have hst : IsStationaryMarkov (fun (_ _ : Fin 4) => (1 / 4 : ℝ))
      (fun (_ : Fin 4) => (1 / 4 : ℝ)) := by
    unfold IsStationaryMarkov
    refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num,
      fun _ => by norm_num⟩
  have hnorm : ∀ i, matL1Norm (by decide : 0 < 2) (rotMatrices i) ≤ 1 := by
    intro i
    rw [l1_le_iff]
    intro j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      norm_num [rotMatrices, Fin.sum_univ_two]
  have hu : ∀ n, lyapExpected (by decide : 0 < 2) (fun (_ _ : Fin 4) => (1 / 4 : ℝ))
      (fun (_ : Fin 4) => (1 / 4 : ℝ)) rotMatrices n = 0 := by
    intro n
    refine Finset.sum_eq_zero fun ω _ => ?_
    have h1 := one_le_l1 (by decide : 0 < 2) _ (det_matProd rotMatrices hdet ω)
    have h2 := prod_l1_le_one (by decide : 0 < 2) rotMatrices hnorm ω
    rw [le_antisymm h2 h1, Real.log_one, mul_zero]
  refine ⟨hdet, hst, ?_⟩
  simp only [hu, zero_div]
  exact tendsto_const_nhds

/-! Part 3b: the diagonal and rotation chain. -/

/-- One step of the integer walk followed by the exponent. -/
def stepf (x : Fin 3) (w : ℝ) : ℝ := if x = 0 then w + 1 else if x = 1 then w - 1 else -w

/-- The exponent walk along a path. -/
def wf : ∀ {n : ℕ}, (Fin n → Fin 3) → ℝ
  | 0, _ => 0
  | n + 1, ω => stepf (ω (Fin.last n)) (wf (fun j => ω j.castSucc))

/-- Column shape: one coordinate vanishes, the other has size a power of two. -/
def VS (v : Fin 2 → ℝ) (s : ℝ) : Prop :=
  (v 1 = 0 ∧ |v 0| = (2 : ℝ) ^ s) ∨ (v 0 = 0 ∧ |v 1| = (2 : ℝ) ^ (-s))

theorem stepf0 (w : ℝ) : stepf 0 w = w + 1 := if_pos rfl

theorem stepf1 (w : ℝ) : stepf 1 w = w - 1 := by
  unfold stepf
  rw [if_neg (by decide), if_pos rfl]

theorem stepf2 (w : ℝ) : stepf 2 w = -w := by
  unfold stepf
  rw [if_neg (by decide), if_neg (by decide)]

theorem two_rpow_add_one (s : ℝ) : (2 : ℝ) ^ (s + 1) = 2 * 2 ^ s := by
  rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]

theorem two_rpow_sub_one (s : ℝ) : (2 : ℝ) ^ (s - 1) = 2⁻¹ * 2 ^ s := by
  rw [Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]

theorem drmv (x : Fin 3) (v : Fin 2 → ℝ) (i : Fin 2) :
    (diagRotMatrices x *ᵥ v) i = diagRotMatrices x i 0 * v 0 + diagRotMatrices x i 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem stepVS0 (v : Fin 2 → ℝ) (s : ℝ) (h : VS v s) : VS (diagRotMatrices 0 *ᵥ v) (s + 1) := by
  have e0 : (diagRotMatrices 0 *ᵥ v) 0 = 2 * v 0 := by rw [drmv]; norm_num [diagRotMatrices]
  have e1 : (diagRotMatrices 0 *ᵥ v) 1 = 2⁻¹ * v 1 := by rw [drmv]; norm_num [diagRotMatrices]
  unfold VS at h ⊢
  rw [e0, e1]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by rw [h1, mul_zero], ?_⟩
    rw [abs_mul, h2, two_rpow_add_one, abs_two]
  · right
    refine ⟨by rw [h1, mul_zero], ?_⟩
    rw [abs_mul, h2, show -(s + 1) = -s - 1 by ring, two_rpow_sub_one, abs_inv, abs_two]

theorem stepVS1 (v : Fin 2 → ℝ) (s : ℝ) (h : VS v s) : VS (diagRotMatrices 1 *ᵥ v) (s - 1) := by
  have e0 : (diagRotMatrices 1 *ᵥ v) 0 = 2⁻¹ * v 0 := by rw [drmv]; norm_num [diagRotMatrices]
  have e1 : (diagRotMatrices 1 *ᵥ v) 1 = 2 * v 1 := by rw [drmv]; norm_num [diagRotMatrices]
  unfold VS at h ⊢
  rw [e0, e1]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by rw [h1, mul_zero], ?_⟩
    rw [abs_mul, h2, two_rpow_sub_one, abs_inv, abs_two]
  · right
    refine ⟨by rw [h1, mul_zero], ?_⟩
    rw [abs_mul, h2, show -(s - 1) = -s + 1 by ring, two_rpow_add_one, abs_two]

theorem stepVS2 (v : Fin 2 → ℝ) (s : ℝ) (h : VS v s) : VS (diagRotMatrices 2 *ᵥ v) (-s) := by
  have e0 : (diagRotMatrices 2 *ᵥ v) 0 = -v 1 := by rw [drmv]; norm_num [diagRotMatrices]
  have e1 : (diagRotMatrices 2 *ᵥ v) 1 = v 0 := by rw [drmv]; norm_num [diagRotMatrices]
  unfold VS at h ⊢
  rw [e0, e1]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    refine ⟨by rw [h1, neg_zero], ?_⟩
    rw [neg_neg, h2]
  · left
    exact ⟨h1, by rw [abs_neg, h2]⟩

theorem stepVS (x : Fin 3) (v : Fin 2 → ℝ) (s : ℝ) (h : VS v s) :
    VS (diagRotMatrices x *ᵥ v) (stepf x s) := by
  rcases fin3_cases x with rfl | rfl | rfl
  · rw [stepf0]; exact stepVS0 v s h
  · rw [stepf1]; exact stepVS1 v s h
  · rw [stepf2]; exact stepVS2 v s h

theorem colVS : ∀ {n : ℕ} (ω : Fin n → Fin 3) (j : Fin 2),
    VS (fun i => matProd diagRotMatrices ω i j) (wf ω)
  | 0, ω, j => by
    have e : wf ω = 0 := rfl
    have e' : matProd diagRotMatrices ω = 1 := rfl
    rw [e, e']
    unfold VS
    rcases fin2_cases j with rfl | rfl
    · left
      simp
    · right
      simp
  | n + 1, ω, j => stepVS (ω (Fin.last n)) _ _ (colVS (fun k => ω k.castSucc) j)

theorem normVS (v : Fin 2 → ℝ) (s : ℝ) (h : VS v s) : ∑ i, |v i| ≤ (2 : ℝ) ^ |s| := by
  rw [Fin.sum_univ_two]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, abs_zero, add_zero, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self s)
  · rw [h1, abs_zero, zero_add, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_abs s)

theorem drdet : ∀ i, (diagRotMatrices i).det = 1 := by
  intro i
  rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [diagRotMatrices, Matrix.det_fin_two_of]

theorem drstat : IsStationaryMarkov (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
    (fun (_ : Fin 3) => (1 / 3 : ℝ)) := by
  unfold IsStationaryMarkov
  refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num,
    fun _ => by norm_num⟩

theorem dr_log {n : ℕ} (ω : Fin n → Fin 3) :
    Real.log (matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω)) ≤
      |wf ω| * Real.log 2 := by
  rw [← Real.log_rpow two_pos]
  refine Real.log_le_log (lt_of_lt_of_le one_pos (one_le_l1 _ _ (det_matProd _ drdet ω))) ?_
  exact (l1_le_iff _ _ _).2 fun j => normVS _ _ (colVS ω j)

theorem mp_unif3 : ∀ {N : ℕ} (ω : Fin N → Fin 3),
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω =
      (1 / 3 : ℝ) ^ N
  | 0, _ => (pow_zero _).symm
  | k + 1, _ => by
    show (1 / 3 : ℝ) * ∏ _j : Fin k, (1 / 3 : ℝ) = (1 / 3 : ℝ) ^ (k + 1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]

theorem wf_snoc {N : ℕ} (ω : Fin N → Fin 3) (x : Fin 3) :
    wf (Fin.snoc ω x : Fin (N + 1) → Fin 3) = stepf x (wf ω) := by
  simp only [wf, Fin.snoc_last, Fin.snoc_castSucc]

theorem sq_step (w : ℝ) : ∑ x : Fin 3, stepf x w ^ 2 = 3 * w ^ 2 + 2 := by
  rw [Fin.sum_univ_three, stepf0, stepf1, stepf2]
  ring

theorem sum_const3 (N : ℕ) (c : ℝ) : ∑ _ω : Fin N → Fin 3, c = 3 ^ N * c := by
  simp

theorem T_closed : ∀ N : ℕ, 3 * ∑ ω : Fin N → Fin 3, wf ω ^ 2 = 2 * N * 3 ^ N
  | 0 => by simp [wf]
  | N + 1 => by
    rw [psum_snoc]
    simp only [wf_snoc, sq_step]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const3]
    have ih := T_closed N
    push_cast
    linear_combination 3 * ih

theorem dr_bound (N : ℕ) :
    lyapExpected (by decide : 0 < 2) (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
      (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices N ≤
      (1 / 3 : ℝ) ^ N * Real.log 2 * ∑ ω : Fin N → Fin 3, |wf ω| := by
  unfold lyapExpected
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mp_unif3]
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ N := by positivity
  calc (1 / 3 : ℝ) ^ N * Real.log (matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω))
      ≤ (1 / 3 : ℝ) ^ N * (|wf ω| * Real.log 2) := mul_le_mul_of_nonneg_left (dr_log ω) h3
    _ = (1 / 3 : ℝ) ^ N * Real.log 2 * |wf ω| := by ring

theorem dr_sq (N : ℕ) (hN : 0 < N) :
    (lyapExpected (by decide : 0 < 2) (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
      (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices N / N) ^ 2 ≤
      Real.log 2 ^ 2 * (2 / 3) / N := by
  have hU0 := u_nonneg (by decide : 0 < 2) _ _ _ drstat drdet N
  have hUX := dr_bound N
  have hCS : (∑ ω : Fin N → Fin 3, |wf ω|) ^ 2 ≤ (3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2 := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N → Fin 3 => (1 : ℝ))
      (fun ω => |wf ω|)
    simp only [one_mul, one_pow, sq_abs] at cs
    rw [sum_const3 N 1, mul_one] at cs
    exact cs
  have hTc := T_closed N
  have hqt : (1 / 3 : ℝ) ^ N * 3 ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  have hqT : (1 / 3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2 = 2 * N / 3 := by
    have h : 3 * ((1 / 3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2) =
        2 * N * ((1 / 3 : ℝ) ^ N * 3 ^ N) := by
      calc 3 * ((1 / 3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2)
          = (1 / 3 : ℝ) ^ N * (3 * ∑ ω : Fin N → Fin 3, wf ω ^ 2) := by ring
        _ = (1 / 3 : ℝ) ^ N * (2 * N * 3 ^ N) := by rw [hTc]
        _ = 2 * N * ((1 / 3 : ℝ) ^ N * 3 ^ N) := by ring
    rw [hqt, mul_one] at h
    linarith
  have hU2 : (lyapExpected (by decide : 0 < 2) (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
      (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices N) ^ 2 ≤ Real.log 2 ^ 2 * (2 / 3) * N := by
    have h1 := pow_le_pow_left₀ hU0 hUX 2
    have h2 : ((1 / 3 : ℝ) ^ N * Real.log 2 * ∑ ω : Fin N → Fin 3, |wf ω|) ^ 2 ≤
        ((1 / 3 : ℝ) ^ N) ^ 2 * Real.log 2 ^ 2 *
          ((3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2) := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left hCS (by positivity)
    have h3 : ((1 / 3 : ℝ) ^ N) ^ 2 * Real.log 2 ^ 2 *
          ((3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2) =
        Real.log 2 ^ 2 * ((1 / 3 : ℝ) ^ N * 3 ^ N) *
          ((1 / 3 : ℝ) ^ N * ∑ ω : Fin N → Fin 3, wf ω ^ 2) := by ring
    rw [h3, hqt, hqT] at h2
    nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow, div_le_div_iff₀ (by positivity) hNpos]
  calc _ ≤ Real.log 2 ^ 2 * (2 / 3) * N * N := mul_le_mul_of_nonneg_right hU2 hNpos.le
    _ = _ := by ring

theorem dr_diag : ∀ n : ℕ, matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)) 0 0 = 2 ^ n
  | 0 => by
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 2 ^ 0
    simp
  | n + 1 => by
    show (diagRotMatrices 0 * matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3))) 0 0 =
      2 ^ (n + 1)
    rw [Matrix.mul_apply, Fin.sum_univ_two, dr_diag n,
      show diagRotMatrices 0 0 0 = 2 by norm_num [diagRotMatrices],
      show diagRotMatrices 0 0 1 = 0 by norm_num [diagRotMatrices], zero_mul, add_zero, pow_succ']

theorem part3b : (∀ i, (diagRotMatrices i).det = 1) ∧
      IsStationaryMarkov (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ∧
      (∀ B : ℝ, ∃ (n : ℕ) (ω : Fin n → Fin 3),
        B < matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω)) ∧
      (¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        ∀ i : Fin 3, ∃ c : ℝ, Matrix.mulVec (diagRotMatrices i) v = c • v) ∧
      Tendsto (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
          diagRotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine ⟨drdet, drstat, ?_, ?_, ?_⟩
  · intro B
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, fun _ => 0, lt_of_lt_of_le hn ?_⟩
    rw [← dr_diag n]
    calc matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)) 0 0
        ≤ |matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)) 0 0| := le_abs_self _
      _ ≤ ∑ i, |matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)) i 0| :=
        Finset.single_le_sum (f := fun i => |matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)) i 0|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ 0)
      _ ≤ _ := col_le_l1 _ _ 0
  · rintro ⟨v, hv, h⟩
    obtain ⟨c, hc⟩ := h 2
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    rw [drmv, Pi.smul_apply, smul_eq_mul] at e0 e1
    norm_num [diagRotMatrices] at e0 e1
    have h0 : v 0 * (1 + c ^ 2) = 0 := by linear_combination e1 - c * e0
    have hv0 : v 0 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h (by positivity)
    have hv1 : v 1 = 0 := by
      rw [hv0, mul_zero] at e0
      linarith
    exact hv (funext fun i => by rcases fin2_cases i with rfl | rfl <;> simp [hv0, hv1])
  · have hlim : Tendsto (fun n : ℕ => Real.sqrt (Real.log 2 ^ 2 * (2 / 3) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log 2 ^ 2 * (2 / 3) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 ^ 2 * (2 / 3))).comp
          (tendsto_add_atTop_nat 1)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      exact h2
    refine squeeze_zero (fun n => div_nonneg (u_nonneg _ _ _ _ drstat drdet _) (Nat.cast_nonneg _))
      (fun n => ?_) hlim
    exact (le_abs_self _).trans (Real.abs_le_sqrt (dr_sq (n + 1) (Nat.succ_pos n)))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_178876.main := by
  refine ⟨?_, ?_, ?_, Sol.part2c, Sol.part3a, Sol.part3b⟩
  · intro ι _ d hd P π A hst hA
    exact Sol.part1_gen hd P π A hst hA
  · intro ι _ d hd P π A C c hst _ hv hC hc hexp n
    exact Sol.part2a_gen hd P π A C c hst hv hC hc hexp n
  · intro ι _ d hd P π A C c₂ hst _ hv hC hc hexp m
    exact Sol.part2b_gen hd P π A C c₂ hst hv hC hc hexp m
