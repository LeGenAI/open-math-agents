import OMAStatements.S_mo_285581
import Mathlib

namespace Sol

open Finset

noncomputable def sumQ : ℕ → (ℕ → ℚ) → ℚ := fun n f =>
  Nat.rec 0 (fun k acc => acc + f k) n

noncomputable def prodQ : ℕ → (ℕ → ℚ) → ℚ := fun n f =>
  Nat.rec 1 (fun k acc => acc * f k) n

noncomputable def iter : {α : Type} → ℕ → (α → α) → α → α := fun n f x =>
  Nat.rec x (fun _ acc => f acc) n

noncomputable def X : (ℕ → ℚ) → (ℕ → ℚ) := fun F n =>
  match n with
  | 0 => 0
  | n + 1 => F n

noncomputable def D : (ℕ → ℚ) → (ℕ → ℚ) := fun F n =>
  ((n + 1 : ℕ) : ℚ) * F (n + 1)

noncomputable def weylAct : ℕ → (ℕ → ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ) := fun k P F n =>
  sumQ (k + 1) (fun i =>
    sumQ (k + 1 - i) (fun j =>
      P i j * (iter i X (iter j D F)) n))

abbrev inBernstein : ℕ → (ℕ → ℕ → ℚ) → Prop := fun k P =>
  ∀ i j, k < i + j → P i j = 0

abbrev isNonzeroOp : ℕ → (ℕ → ℕ → ℚ) → Prop := fun k P =>
  ∃ i j, i + j ≤ k ∧ P i j ≠ 0

noncomputable def weylMul : ℕ → ℕ → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) :=
  fun a b P Q u v =>
    sumQ (a + 1) (fun i =>
      sumQ (a + 1 - i) (fun j =>
        sumQ (j + 1) (fun s =>
          if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
            ((Nat.factorial s * Nat.choose j s *
                Nat.choose (u + s - i) s : ℕ) : ℚ) *
              P i j * Q (u + s - i) (v + s - j)
          else 0)))

abbrev linDep : ℕ → (ℕ → ℕ → ℚ) → Prop := fun m v =>
  ∃ c : ℕ → ℚ, (∃ idx, idx < m ∧ c idx ≠ 0) ∧
    ∀ n : ℕ, sumQ m (fun idx => c idx * v idx n) = 0

abbrev dimLe : ℕ → (ℕ → ℚ) → ℕ → Prop := fun k F B =>
  ∀ Ps : ℕ → ℕ → ℕ → ℚ, linDep (B + 1) (fun idx => weylAct k (Ps idx) F)

theorem sumQ_eq (n : ℕ) (f : ℕ → ℚ) : sumQ n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem prodQ_eq (n : ℕ) (f : ℕ → ℚ) : prodQ n f = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rw [Finset.prod_range_zero]; rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    rfl

theorem iter_zero {α : Type} (f : α → α) (x : α) : iter 0 f x = x := rfl

theorem iter_succ {α : Type} (n : ℕ) (f : α → α) (x : α) :
    iter (n + 1) f x = f (iter n f x) := rfl

theorem X_zero (F : ℕ → ℚ) : X F 0 = 0 := rfl

theorem X_succ (F : ℕ → ℚ) (n : ℕ) : X F (n + 1) = F n := rfl

theorem D_apply (F : ℕ → ℚ) (n : ℕ) : D F n = ((n + 1 : ℕ) : ℚ) * F (n + 1) := rfl

theorem p1a : ∀ F : ℕ → ℚ, ∀ n : ℕ, D (X F) n - X (D F) n = F n := by
  intro F n
  cases n with
  | zero =>
    rw [D_apply, X_succ, X_zero]
    push_cast
    ring
  | succ m =>
    rw [D_apply, X_succ, X_succ, D_apply]
    push_cast
    ring

noncomputable def Xl : Module.End ℚ (ℕ → ℚ) where
  toFun := X
  map_add' F G := by
    funext n
    cases n with
    | zero => simp only [X_zero, Pi.add_apply, add_zero]
    | succ n => simp only [X_succ, Pi.add_apply]
  map_smul' c F := by
    funext n
    cases n with
    | zero => simp only [X_zero, Pi.smul_apply, smul_zero]
    | succ n => simp only [X_succ, Pi.smul_apply, RingHom.id_apply]

noncomputable def Dl : Module.End ℚ (ℕ → ℚ) where
  toFun := D
  map_add' F G := by
    funext n
    simp only [D_apply, Pi.add_apply]
    ring
  map_smul' c F := by
    funext n
    simp only [D_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem iter_X (i : ℕ) (F : ℕ → ℚ) : iter i X F = (Xl ^ i) F := by
  induction i with
  | zero => rw [pow_zero, Module.End.one_apply]; rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem iter_D (i : ℕ) (F : ℕ → ℚ) : iter i D F = (Dl ^ i) F := by
  induction i with
  | zero => rw [pow_zero, Module.End.one_apply]; rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem DX_comm : Dl * Xl = Xl * Dl + 1 := by
  apply LinearMap.ext
  intro F
  funext n
  show D (X F) n = X (D F) n + F n
  have := p1a F n
  linarith

theorem comm_pow_aux {R : Type*} [Ring R] (x y : R) (h : y * x = x * y + 1) (k : ℕ) :
    y * x ^ (k + 1) = x ^ (k + 1) * y + (k + 1) • x ^ k := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    calc y * x ^ (k + 1 + 1) = (y * x ^ (k + 1)) * x := by rw [pow_succ x (k + 1), mul_assoc]
      _ = (x ^ (k + 1) * y + (k + 1) • x ^ k) * x := by rw [ih]
      _ = x ^ (k + 1) * (y * x) + (k + 1) • (x ^ k * x) := by
          rw [add_mul, mul_assoc, smul_mul_assoc]
      _ = x ^ (k + 1) * (x * y + 1) + (k + 1) • x ^ (k + 1) := by rw [h, ← pow_succ]
      _ = x ^ (k + 1 + 1) * y + ((k + 1) • x ^ (k + 1) + x ^ (k + 1)) := by
          rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, add_assoc, add_comm (x ^ (k + 1))]
      _ = x ^ (k + 1 + 1) * y + (k + 1 + 1) • x ^ (k + 1) := by rw [succ_nsmul _ (k + 1)]

theorem comm_pow {R : Type*} [Ring R] (x y : R) (h : y * x = x * y + 1) (m : ℕ) :
    y * x ^ m = x ^ m * y + m • x ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m => rw [comm_pow_aux x y h m, Nat.add_sub_cancel]

theorem normal_order {R : Type*} [Ring R] (x y : R) (h : y * x = x * y + 1) (j k : ℕ) :
    y ^ j * x ^ k = ∑ s ∈ range (j + 1),
      (j.choose s * k.descFactorial s) • (x ^ (k - s) * y ^ (j - s)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : y ^ (j + 1) * x ^ k = ∑ s ∈ range (j + 1),
        ((j.choose s * k.descFactorial s) • (x ^ (k - s) * y ^ (j + 1 - s)) +
          (j.choose s * k.descFactorial (s + 1)) • (x ^ (k - (s + 1)) * y ^ (j - s))) := by
      rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have e2 : y * x ^ (k - s) * y ^ (j - s) =
          x ^ (k - s) * y ^ (j + 1 - s) + (k - s) • (x ^ (k - (s + 1)) * y ^ (j - s)) := by
        rw [comm_pow x y h, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc, Nat.sub_sub,
          show j - s + 1 = j + 1 - s by omega]
      rw [mul_smul_comm, ← mul_assoc, e2, smul_add, smul_smul, Nat.descFactorial_succ,
        show j.choose s * k.descFactorial s * (k - s) =
          j.choose s * ((k - s) * k.descFactorial s) by ring]
    rw [e1, Finset.sum_add_distrib]
    symm
    calc ∑ s ∈ range (j + 1 + 1),
          ((j + 1).choose s * k.descFactorial s) • (x ^ (k - s) * y ^ (j + 1 - s))
        = ∑ s ∈ range (j + 1), ((j + 1).choose (s + 1) * k.descFactorial (s + 1)) •
            (x ^ (k - (s + 1)) * y ^ (j + 1 - (s + 1)))
          + ((j + 1).choose 0 * k.descFactorial 0) • (x ^ (k - 0) * y ^ (j + 1 - 0)) :=
          Finset.sum_range_succ' _ _
      _ = ∑ s ∈ range (j + 1), (j.choose s * k.descFactorial (s + 1)) •
            (x ^ (k - (s + 1)) * y ^ (j - s))
          + (∑ s ∈ range (j + 1), (j.choose (s + 1) * k.descFactorial (s + 1)) •
              (x ^ (k - (s + 1)) * y ^ (j + 1 - (s + 1)))
            + (j.choose 0 * k.descFactorial 0) • (x ^ (k - 0) * y ^ (j + 1 - 0))) := by
          rw [← add_assoc, ← Finset.sum_add_distrib, Nat.choose_zero_right,
            Nat.choose_zero_right]
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          rw [Nat.choose_succ_succ', add_mul, add_smul, Nat.add_sub_add_right]
      _ = ∑ s ∈ range (j + 1), (j.choose s * k.descFactorial (s + 1)) •
            (x ^ (k - (s + 1)) * y ^ (j - s))
          + ∑ s ∈ range (j + 1 + 1), (j.choose s * k.descFactorial s) •
              (x ^ (k - s) * y ^ (j + 1 - s)) := by
          rw [Finset.sum_range_succ' (fun s => (j.choose s * k.descFactorial s) •
              (x ^ (k - s) * y ^ (j + 1 - s))) (j + 1)]
      _ = _ := by
          rw [Finset.sum_range_succ (fun s => (j.choose s * k.descFactorial s) •
              (x ^ (k - s) * y ^ (j + 1 - s))) (j + 1),
            Nat.choose_succ_self, zero_mul, zero_nsmul, add_zero, add_comm]

noncomputable def M (p : ℕ × ℕ) : Module.End ℚ (ℕ → ℚ) := Xl ^ p.1 * Dl ^ p.2

theorem M_apply (p : ℕ × ℕ) (F : ℕ → ℚ) : M p F = iter p.1 X (iter p.2 D F) := by
  rw [M, Module.End.mul_apply, iter_X, iter_D]

theorem M_mul (i j k l : ℕ) : M (i, j) * M (k, l) = ∑ s ∈ range (j + 1),
    ((s.factorial * j.choose s * k.choose s : ℕ) : ℚ) • M (i + k - s, j + l - s) := by
  simp only [M]
  rw [mul_assoc, ← mul_assoc (Dl ^ j), normal_order Xl Dl DX_comm j k, Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Nat.cast_smul_eq_nsmul ℚ, smul_mul_assoc, mul_smul_comm]
  by_cases hsk : s ≤ k
  · rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc (Xl ^ (k - s)), ← pow_add,
      ← mul_assoc (Xl ^ i), ← pow_add, show i + (k - s) = i + k - s by omega,
      show j - s + l = j + l - s by omega]
    congr 1
    ring
  · have h1 : k.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : k.descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2]
    simp

noncomputable def tri (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 1) ×ˢ range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)

theorem mem_tri (k : ℕ) (p : ℕ × ℕ) : p ∈ tri k ↔ p.1 + p.2 ≤ k := by
  simp only [tri, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem sum_tri {β : Type*} [AddCommMonoid β] (k : ℕ) (f : ℕ → ℕ → β) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i), f i j = ∑ p ∈ tri k, f p.1 p.2 := by
  rw [tri, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

noncomputable def op (k : ℕ) (P : ℕ → ℕ → ℚ) : Module.End ℚ (ℕ → ℚ) :=
  ∑ p ∈ tri k, P p.1 p.2 • M p

theorem op_apply (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    op k P F n = ∑ p ∈ tri k, P p.1 p.2 * M p F n := by
  rw [op, LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]

theorem weylAct_apply (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct k P F n = ∑ p ∈ tri k, P p.1 p.2 * M p F n := by
  simp only [weylAct, sumQ_eq]
  rw [sum_tri k (fun i j => P i j * iter i X (iter j D F) n)]
  simp only [M_apply]

theorem weylAct_eq (k : ℕ) (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) : weylAct k P F = op k P F := by
  funext n
  rw [weylAct_apply, op_apply]

theorem reindex (a b : ℕ) (P Q : ℕ → ℕ → ℚ) (p : ℕ × ℕ) (hp : p.1 + p.2 ≤ a) (s : ℕ)
    (hs : s ≤ p.2) :
    ∑ w ∈ tri (a + b), (if p.1 ≤ w.1 ∧ p.2 ≤ w.2 + s ∧ (w.1 + s - p.1) + (w.2 + s - p.2) ≤ b then
        ((s.factorial * p.2.choose s * (w.1 + s - p.1).choose s : ℕ) : ℚ) * P p.1 p.2 *
          Q (w.1 + s - p.1) (w.2 + s - p.2)
      else 0) • M w =
    ∑ q ∈ tri b, (P p.1 p.2 * Q q.1 q.2 * ((s.factorial * p.2.choose s * q.1.choose s : ℕ) : ℚ)) •
        M (p.1 + q.1 - s, p.2 + q.2 - s) := by
  classical
  simp only [ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  refine Eq.trans ?_ (Finset.sum_filter_of_ne (p := fun q : ℕ × ℕ => s ≤ q.1) ?_)
  · apply Finset.sum_nbij' (fun w => (w.1 + s - p.1, w.2 + s - p.2))
      (fun q => (p.1 + q.1 - s, p.2 + q.2 - s))
    · intro w hw
      simp only [Finset.mem_filter, mem_tri] at hw ⊢
      omega
    · intro q hq
      simp only [Finset.mem_filter, mem_tri] at hq ⊢
      omega
    · intro w hw
      simp only [Finset.mem_filter, mem_tri] at hw
      apply Prod.ext
      · dsimp only
        omega
      · dsimp only
        omega
    · intro q hq
      simp only [Finset.mem_filter, mem_tri] at hq
      apply Prod.ext
      · dsimp only
        omega
      · dsimp only
        omega
    · intro w hw
      simp only [Finset.mem_filter, mem_tri] at hw
      dsimp only
      have e1 : p.1 + (w.1 + s - p.1) - s = w.1 := by omega
      have e2 : p.2 + (w.2 + s - p.2) - s = w.2 := by omega
      rw [e1, e2]
      congr 1
      ring
  · intro q _ hne
    by_contra hlt
    apply hne
    rw [Nat.choose_eq_zero_of_lt (by omega : q.1 < s)]
    simp

theorem op_mul (a b : ℕ) (P Q : ℕ → ℕ → ℚ) :
    op (a + b) (weylMul a b P Q) = op a P * op b Q := by
  have hR : op a P * op b Q = ∑ p ∈ tri a, ∑ s ∈ range (p.2 + 1), ∑ q ∈ tri b,
      (P p.1 p.2 * Q q.1 q.2 * ((s.factorial * p.2.choose s * q.1.choose s : ℕ) : ℚ)) •
        M (p.1 + q.1 - s, p.2 + q.2 - s) := by
    rw [op, op, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [smul_mul_smul_comm, show M p * M q = M (p.1, p.2) * M (q.1, q.2) from rfl, M_mul,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [smul_smul]
  have hW : ∀ u v : ℕ, weylMul a b P Q u v = ∑ p ∈ tri a, ∑ s ∈ range (p.2 + 1),
      (if p.1 ≤ u ∧ p.2 ≤ v + s ∧ (u + s - p.1) + (v + s - p.2) ≤ b then
        ((s.factorial * p.2.choose s * (u + s - p.1).choose s : ℕ) : ℚ) * P p.1 p.2 *
          Q (u + s - p.1) (v + s - p.2)
      else 0) := by
    intro u v
    simp only [weylMul, sumQ_eq]
    exact sum_tri a (fun i j => ∑ s ∈ range (j + 1),
      (if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
        ((s.factorial * j.choose s * (u + s - i).choose s : ℕ) : ℚ) * P i j *
          Q (u + s - i) (v + s - j)
      else 0))
  rw [hR, op]
  simp only [hW, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  exact reindex a b P Q p ((mem_tri a p).1 hp) s
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))

theorem p1b : ∀ a b : ℕ, ∀ P Q : ℕ → ℕ → ℚ, inBernstein (a + b) (weylMul a b P Q) := by
  intro a b P Q u v huv
  simp only [weylMul, sumQ_eq]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro s hs
  rw [if_neg]
  simp only [Finset.mem_range] at hi hj hs
  omega

theorem p1c : ∀ a b : ℕ, ∀ P Q : ℕ → ℕ → ℚ, ∀ F : ℕ → ℚ, ∀ n : ℕ,
    weylAct (a + b) (weylMul a b P Q) F n = weylAct a P (weylAct b Q F) n := by
  intro a b P Q F n
  rw [weylAct_eq, weylAct_eq, weylAct_eq, op_mul, Module.End.mul_apply]

theorem lead (a : ℕ) (P : ℕ → ℕ → ℚ) (hP : isNonzeroOp a P) :
    ∃ i0 j0, i0 + j0 ≤ a ∧ P i0 j0 ≠ 0 ∧
      ∀ i j, i + j ≤ a → P i j ≠ 0 → i + j ≤ i0 + j0 ∧ (i + j = i0 + j0 → i ≤ i0) := by
  classical
  obtain ⟨i1, j1, h1, h1'⟩ := hP
  have hmem : ∀ q : ℕ × ℕ, q ∈ (tri a).filter (fun q => P q.1 q.2 ≠ 0) ↔
      q.1 + q.2 ≤ a ∧ P q.1 q.2 ≠ 0 := by
    intro q
    rw [Finset.mem_filter, mem_tri]
  obtain ⟨p, hp, hpmax⟩ := ((tri a).filter (fun q => P q.1 q.2 ≠ 0)).exists_max_image
    (fun q => q.1 + q.2) ⟨(i1, j1), (hmem _).2 ⟨h1, h1'⟩⟩
  obtain ⟨q, hq, hqmax⟩ := (((tri a).filter (fun q => P q.1 q.2 ≠ 0)).filter
    (fun q => q.1 + q.2 = p.1 + p.2)).exists_max_image (fun q => q.1)
    ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
  rw [Finset.mem_filter, hmem] at hq
  refine ⟨q.1, q.2, hq.1.1, hq.1.2, ?_⟩
  intro i j hij hPij
  have hijS : (i, j) ∈ (tri a).filter (fun q => P q.1 q.2 ≠ 0) := (hmem _).2 ⟨hij, hPij⟩
  have h2 : i + j ≤ p.1 + p.2 := hpmax (i, j) hijS
  refine ⟨by omega, ?_⟩
  intro heq
  have h3 : (i, j) ∈ (((tri a).filter (fun q => P q.1 q.2 ≠ 0)).filter
      (fun q => q.1 + q.2 = p.1 + p.2)) := by
    rw [Finset.mem_filter]
    refine ⟨hijS, ?_⟩
    show i + j = p.1 + p.2
    omega
  exact hqmax (i, j) h3

theorem p1d : ∀ a b : ℕ, ∀ P Q : ℕ → ℕ → ℚ,
    isNonzeroOp a P → isNonzeroOp b Q → isNonzeroOp (a + b) (weylMul a b P Q) := by
  intro a b P Q hP hQ
  obtain ⟨i0, j0, hij0, hP0, hPmax⟩ := lead a P hP
  obtain ⟨k0, l0, hkl0, hQ0, hQmax⟩ := lead b Q hQ
  refine ⟨i0 + k0, j0 + l0, by omega, ?_⟩
  have key : ∀ i j s, i + j ≤ a → s ≤ j →
      (if i ≤ i0 + k0 ∧ j ≤ j0 + l0 + s ∧ (i0 + k0 + s - i) + (j0 + l0 + s - j) ≤ b then
        ((Nat.factorial s * Nat.choose j s * Nat.choose (i0 + k0 + s - i) s : ℕ) : ℚ) *
          P i j * Q (i0 + k0 + s - i) (j0 + l0 + s - j) else 0) ≠ 0 →
      i = i0 ∧ j = j0 ∧ s = 0 := by
    intro i j s hij hsj hne
    split_ifs at hne with hc
    · have hP' : P i j ≠ 0 := by
        intro h
        apply hne
        rw [h]
        ring
      have hQ' : Q (i0 + k0 + s - i) (j0 + l0 + s - j) ≠ 0 := by
        intro h
        apply hne
        rw [h]
        ring
      obtain ⟨h1a, h1b⟩ := hPmax i j hij hP'
      obtain ⟨h2a, h2b⟩ := hQmax _ _ hc.2.2 hQ'
      have hs0 : s = 0 := by omega
      have hsum : i + j = i0 + j0 := by omega
      have hi : i ≤ i0 := h1b hsum
      have hk : i0 + k0 + s - i ≤ k0 := h2b (by omega)
      omega
    · exact absurd rfl hne
  simp only [weylMul, sumQ_eq]
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0, Finset.sum_eq_single 0]
  · rw [if_pos (by omega)]
    simp [hP0, hQ0]
  · intro s hs hs0
    by_contra hne
    simp only [Finset.mem_range] at hs
    exact hs0 (key i0 j0 s hij0 (by omega) hne).2.2
  · intro h
    simp at h
  · intro j hj hjne
    apply Finset.sum_eq_zero
    intro s hs
    by_contra hne
    simp only [Finset.mem_range] at hj hs
    exact hjne (key i0 j s (by omega) (by omega) hne).2.1
  · intro h
    simp only [Finset.mem_range] at h
    omega
  · intro i hi hine
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro s hs
    by_contra hne
    simp only [Finset.mem_range] at hi hj hs
    exact hine (key i j s (by omega) (by omega) hne).1
  · intro h
    simp only [Finset.mem_range] at h
    omega

theorem iterX_apply (i : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    iter i X F n = if i ≤ n then F (n - i) else 0 := by
  induction i generalizing n with
  | zero => simp [iter_zero]
  | succ i ih =>
    rw [iter_succ]
    cases n with
    | zero => rw [X_zero, if_neg (by omega)]
    | succ n =>
      rw [X_succ, ih, show n + 1 - (i + 1) = n - i by omega]
      split_ifs <;> first | rfl | omega

theorem p2a : ∀ F : ℕ → ℚ, (∃ n, F n ≠ 0) → ∀ k : ℕ,
    ¬ linDep (k + 1) (fun idx => iter idx X F) := by
  classical
  intro F hF k
  rintro ⟨c, hc, hsum⟩
  have hn0 : F (Nat.find hF) ≠ 0 := Nat.find_spec hF
  have hlt : ∀ n < Nat.find hF, F n = 0 := by
    intro n hn
    by_contra h
    exact Nat.find_min hF hn h
  have hi0 : Nat.find hc < k + 1 ∧ c (Nat.find hc) ≠ 0 := Nat.find_spec hc
  have hlt2 : ∀ i < Nat.find hc, ¬ (i < k + 1 ∧ c i ≠ 0) := fun i hi => Nat.find_min hc hi
  have h := hsum (Nat.find hF + Nat.find hc)
  rw [sumQ_eq] at h
  dsimp only at h
  rw [Finset.sum_eq_single (Nat.find hc)] at h
  · rw [iterX_apply, if_pos (by omega), Nat.add_sub_cancel] at h
    exact mul_ne_zero hi0.2 hn0 h
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rcases lt_or_gt_of_ne hne with hlt' | hgt
    · have h2 := hlt2 i hlt'
      have h3 : c i = 0 := by
        by_contra h4
        exact h2 ⟨hi, h4⟩
      rw [h3, zero_mul]
    · rw [iterX_apply]
      split_ifs with h5
      · rw [hlt _ (by omega), mul_zero]
      · rw [mul_zero]
  · intro h2
    exact absurd (Finset.mem_range.2 hi0.1) h2

theorem weylAct_sum (k : ℕ) (s : Finset ℕ) (c : ℕ → ℚ) (Ps : ℕ → ℕ → ℕ → ℚ)
    (F : ℕ → ℚ) (n : ℕ) :
    weylAct k (fun i j => ∑ idx ∈ s, c idx * Ps idx i j) F n =
      ∑ idx ∈ s, c idx * weylAct k (Ps idx) F n := by
  simp only [weylAct_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro idx _
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem linDep_of_mem (U : Submodule ℚ (ℕ → ℚ)) [FiniteDimensional ℚ U] (B : ℕ)
    (hU : Module.finrank ℚ U ≤ B) (v : ℕ → ℕ → ℚ) (hv : ∀ idx, idx < B + 1 → v idx ∈ U) :
    linDep (B + 1) v := by
  classical
  let w : Fin (B + 1) → U := fun i => ⟨v i, hv i i.2⟩
  have hnot : ¬ LinearIndependent ℚ w := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨fun idx => if h : idx < B + 1 then g ⟨idx, h⟩ else 0, ⟨i, i.2, ?_⟩, ?_⟩
  · show (if h : (i : ℕ) < B + 1 then g ⟨i, h⟩ else 0) ≠ 0
    rw [dif_pos i.2]
    exact hi
  · intro n
    have h2 := congrArg (fun u : U => (u : ℕ → ℚ) n) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, w] at h2
    rw [sumQ_eq, ← Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro x _
    show (if h : (x : ℕ) < B + 1 then g ⟨x, h⟩ else 0) * v x n = g x * v x n
    rw [dif_pos x.2]

noncomputable def phi (k : ℕ) (F : ℕ → ℚ) : ({p : ℕ × ℕ // p ∈ tri k} → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun c := ∑ p, c p • M p.1 F
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem weylAct_phi (k : ℕ) (Q : ℕ → ℕ → ℚ) (F : ℕ → ℚ) :
    weylAct k Q F = phi k F (fun p => Q p.1.1 p.1.2) := by
  funext n
  rw [weylAct_apply]
  show _ = (∑ p : {p : ℕ × ℕ // p ∈ tri k}, Q p.1.1 p.1.2 • M p.1 F) n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (Finset.sum_coe_sort (tri k) (fun p => Q p.1 p.2 * M p F n)).symm

theorem dimLe_of_finrank (k : ℕ) (F : ℕ → ℚ) (B : ℕ)
    (h : Module.finrank ℚ (LinearMap.range (phi k F)) ≤ B) : dimLe k F B := by
  intro Ps
  apply linDep_of_mem (LinearMap.range (phi k F)) B h
  intro idx _
  show weylAct k (Ps idx) F ∈ _
  rw [weylAct_phi]
  exact LinearMap.mem_range_self _ _

theorem finrank_phi_le (k : ℕ) (F : ℕ → ℚ) :
    Module.finrank ℚ (LinearMap.range (phi k F)) ≤ (tri k).card := by
  have := LinearMap.finrank_range_le (phi k F)
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

noncomputable def extOp (m : ℕ) (r : {p : ℕ × ℕ // p ∈ tri m} → ℚ) : ℕ → ℕ → ℚ :=
  fun i j => if h : (i, j) ∈ tri m then r ⟨(i, j), h⟩ else 0

theorem weylMul_add (a b : ℕ) (P1 P2 Q : ℕ → ℕ → ℚ) (u v : ℕ) :
    weylMul a b (fun i j => P1 i j + P2 i j) Q u v =
      weylMul a b P1 Q u v + weylMul a b P2 Q u v := by
  simp only [weylMul, sumQ_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> ring

theorem weylMul_smul (a b : ℕ) (c : ℚ) (P Q : ℕ → ℕ → ℚ) (u v : ℕ) :
    weylMul a b (fun i j => c * P i j) Q u v = c * weylMul a b P Q u v := by
  simp only [weylMul, sumQ_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> ring

noncomputable def psi (m e : ℕ) (P : ℕ → ℕ → ℚ) :
    ({p : ℕ × ℕ // p ∈ tri m} → ℚ) →ₗ[ℚ] ({p : ℕ × ℕ // p ∈ tri (m + e)} → ℚ) where
  toFun r := fun p => weylMul m e (extOp m r) P p.1.1 p.1.2
  map_add' r1 r2 := by
    funext p
    have hx : extOp m (r1 + r2) = fun i j => extOp m r1 i j + extOp m r2 i j := by
      funext i j
      by_cases h : (i, j) ∈ tri m <;> simp [extOp, h]
    simp only [Pi.add_apply]
    rw [hx, weylMul_add]
  map_smul' c r := by
    funext p
    have hx : extOp m (c • r) = fun i j => c * extOp m r i j := by
      funext i j
      by_cases h : (i, j) ∈ tri m <;> simp [extOp, h]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [hx, weylMul_smul]

theorem psi_inj (m e : ℕ) (P : ℕ → ℕ → ℚ) (hP : isNonzeroOp e P) :
    Function.Injective (psi m e P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  by_contra hne
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
  have hq2 : extOp m r q.1.1 q.1.2 = r q := by
    simp [extOp, q.2]
  have hR : isNonzeroOp m (extOp m r) := by
    refine ⟨q.1.1, q.1.2, (mem_tri m q.1).1 q.2, ?_⟩
    rw [hq2]
    exact hq
  obtain ⟨u, v, huv, hW⟩ := p1d m e (extOp m r) P hR hP
  apply hW
  have := congrFun hr ⟨(u, v), (mem_tri _ _).2 huv⟩
  exact this

theorem phi_psi (m e : ℕ) (F : ℕ → ℚ) (P : ℕ → ℕ → ℚ) (hF : ∀ n, weylAct e P F n = 0)
    (r : {p : ℕ × ℕ // p ∈ tri m} → ℚ) : phi (m + e) F (psi m e P r) = 0 := by
  have h1 : phi (m + e) F (psi m e P r) = weylAct (m + e) (weylMul m e (extOp m r) P) F := by
    rw [weylAct_phi]
    rfl
  rw [h1]
  funext n
  rw [p1c, show weylAct e P F = 0 from funext hF, weylAct_eq, map_zero]

theorem finrank_ann (m e : ℕ) (F : ℕ → ℚ) (P : ℕ → ℕ → ℚ) (hP : isNonzeroOp e P)
    (hF : ∀ n, weylAct e P F n = 0) :
    Module.finrank ℚ (LinearMap.range (phi (m + e) F)) + (tri m).card ≤ (tri (m + e)).card := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (phi (m + e) F)
  have h2 := LinearMap.finrank_range_of_inj (psi_inj m e P hP)
  have hle : LinearMap.range (psi m e P) ≤ LinearMap.ker (phi (m + e) F) := by
    rintro _ ⟨r, rfl⟩
    exact LinearMap.mem_ker.2 (phi_psi m e F P hF r)
  have h3 := Submodule.finrank_mono hle
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2
  omega

theorem tri_card_two (m : ℕ) : 2 * (tri m).card = (m + 1) * (m + 2) := by
  have h : (tri m).card = ∑ i ∈ range (m + 1), (m + 1 - i) := by
    rw [Finset.card_eq_sum_ones, ← sum_tri m (fun _ _ => 1)]
    simp
  rw [h]
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h2 : ∑ i ∈ range (m + 1), (m + 1 + 1 - i) = ∑ i ∈ range (m + 1), ((m + 1 - i) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      omega
    rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      show m + 1 + 1 - (m + 1) = 1 by omega]
    linarith

theorem tri_card (m : ℕ) : (tri m).card = (m + 1) * (m + 2) / 2 := by
  have := tri_card_two m
  omega

theorem p2b : ∀ F : ℕ → ℚ, ∀ e : ℕ, 1 ≤ e → ∀ P : ℕ → ℕ → ℚ,
    isNonzeroOp e P → (∀ n, weylAct e P F n = 0) →
    ∀ k : ℕ, e ≤ k →
      dimLe k F (((k + 1) * (k + 2)) / 2 - ((k - e + 1) * (k - e + 2)) / 2) := by
  intro F e _ P hP hF k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + e := ⟨k - e, by omega⟩
  apply dimLe_of_finrank
  have h := finrank_ann m e F P hP hF
  rw [tri_card, tri_card] at h
  rw [Nat.add_sub_cancel]
  omega

theorem p3a : ∀ F : ℕ → ℚ, ∀ c c0 : ℕ, (∀ k : ℕ, dimLe k F (c * k + c0)) →
    ∀ r d : ℕ, c * (r + d) + c0 < (r + 1) * (d + 1) →
      ∃ P : ℕ → ℕ → ℚ,
        (∀ i j, d < i → P i j = 0) ∧
        (∀ i j, r < j → P i j = 0) ∧
        (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
        (∀ n, weylAct (r + d) P F n = 0) := by
  intro F c c0 hdim r d hrd
  classical
  let Ps : ℕ → ℕ → ℕ → ℚ := fun idx i j =>
    if i = idx / (r + 1) ∧ j = idx % (r + 1) then 1 else 0
  obtain ⟨cc, ⟨i0, hi0, hci0⟩, hsum⟩ := hdim (r + d) Ps
  have hdiv : ∀ idx, idx < c * (r + d) + c0 + 1 → idx / (r + 1) ≤ d := by
    intro idx hidx
    have h3 : (r + 1) * (d + 1) = (d + 1) * (r + 1) := mul_comm _ _
    have h4 : idx < (d + 1) * (r + 1) := by omega
    have : idx / (r + 1) < d + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 h4
    omega
  have hmod : ∀ idx, idx % (r + 1) ≤ r := fun idx =>
    Nat.lt_succ_iff.mp (Nat.mod_lt idx (by omega))
  refine ⟨fun i j => ∑ idx ∈ range (c * (r + d) + c0 + 1), cc idx * Ps idx i j,
    ?_, ?_, ?_, ?_⟩
  · intro i j hi
    apply Finset.sum_eq_zero
    intro idx hidx
    rw [Finset.mem_range] at hidx
    have := hdiv idx hidx
    simp only [Ps]
    rw [if_neg, mul_zero]
    rintro ⟨h1, -⟩
    omega
  · intro i j hj
    apply Finset.sum_eq_zero
    intro idx _
    have := hmod idx
    simp only [Ps]
    rw [if_neg, mul_zero]
    rintro ⟨-, h2⟩
    omega
  · refine ⟨i0 / (r + 1), i0 % (r + 1), hdiv i0 hi0, hmod i0, ?_⟩
    show ∑ idx ∈ range (c * (r + d) + c0 + 1), cc idx * Ps idx (i0 / (r + 1)) (i0 % (r + 1)) ≠ 0
    rw [Finset.sum_eq_single i0]
    · simp [Ps, hci0]
    · intro idx _ hne
      simp only [Ps]
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      apply hne
      have e1 := Nat.div_add_mod idx (r + 1)
      have e2 := Nat.div_add_mod i0 (r + 1)
      rw [h1, h2] at e2
      omega
    · intro h
      exact absurd (Finset.mem_range.2 hi0) h
  · intro n
    rw [weylAct_sum]
    have := hsum n
    rw [sumQ_eq] at this
    exact this

theorem p2c : ∀ F : ℕ → ℚ, (∃ c c0 : ℕ, ∀ k : ℕ, dimLe k F (c * k + c0)) →
    ∃ e : ℕ, 1 ≤ e ∧ ∃ P : ℕ → ℕ → ℚ,
      inBernstein e P ∧ isNonzeroOp e P ∧ ∀ n, weylAct e P F n = 0 := by
  intro F ⟨c, c0, hd⟩
  have hineq : c * ((2 * c + c0 + 1) + (2 * c + c0 + 1)) + c0 <
      (2 * c + c0 + 1 + 1) * (2 * c + c0 + 1 + 1) := by
    nlinarith [Nat.zero_le (c * c0), Nat.zero_le (c0 * c0), Nat.zero_le c]
  obtain ⟨P, h1, h2, ⟨i, j, hi, hj, hP⟩, h4⟩ := p3a F c c0 hd _ _ hineq
  refine ⟨(2 * c + c0 + 1) + (2 * c + c0 + 1), by omega, P, ?_, ⟨i, j, by omega, hP⟩, h4⟩
  intro i' j' hij
  by_cases hi' : 2 * c + c0 + 1 < i'
  · exact h1 i' j' hi'
  · exact h2 i' j' (by omega)

theorem p3b : ∀ F : ℕ → ℚ, ∀ c c0 : ℕ, (∀ k : ℕ, dimLe k F (c * k + c0)) →
    ∀ r : ℕ, c ≤ r →
      let d := (c * r + c0) / (r + 1 - c)
      ∃ P : ℕ → ℕ → ℚ,
        (∀ i j, d < i → P i j = 0) ∧
        (∀ i j, r < j → P i j = 0) ∧
        (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
        (∀ n, weylAct (r + d) P F n = 0) := by
  intro F c c0 hd r hr d
  apply p3a F c c0 hd r d
  have h1 : c * r + c0 < (r + 1 - c) * (d + 1) := Nat.lt_mul_div_succ _ (by omega)
  obtain ⟨q, hq⟩ : ∃ q, r + 1 = q + c := ⟨r + 1 - c, by omega⟩
  rw [show r + 1 - c = q by omega] at h1
  rw [hq]
  nlinarith

theorem p3c : ∀ F : ℕ → ℚ, ∀ c c0 : ℕ, (∀ k : ℕ, dimLe k F (c * k + c0)) →
    ∀ d : ℕ, c ≤ d →
      let r := (c * d + c0) / (d + 1 - c)
      ∃ P : ℕ → ℕ → ℚ,
        (∀ i j, d < i → P i j = 0) ∧
        (∀ i j, r < j → P i j = 0) ∧
        (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
        (∀ n, weylAct (r + d) P F n = 0) := by
  intro F c c0 hd d hdc r
  apply p3a F c c0 hd r d
  have h1 : c * d + c0 < (d + 1 - c) * (r + 1) := Nat.lt_mul_div_succ _ (by omega)
  obtain ⟨q, hq⟩ : ∃ q, d + 1 = q + c := ⟨d + 1 - c, by omega⟩
  rw [show d + 1 - c = q by omega] at h1
  rw [hq]
  nlinarith

theorem weylAct_one (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct 1 P F n = P 0 0 * F n + P 0 1 * D F n + P 1 0 * X F n := by
  show 0 + (0 + P 0 0 * F n + P 0 1 * D F n) + (0 + P 1 0 * X F n) = _
  ring

theorem weylAct_two (P : ℕ → ℕ → ℚ) (F : ℕ → ℚ) (n : ℕ) :
    weylAct 2 P F n = P 0 0 * F n + P 0 1 * D F n + P 0 2 * D (D F) n +
      P 1 0 * X F n + P 1 1 * X (D F) n + P 2 0 * X (X F) n := by
  show 0 + (0 + P 0 0 * F n + P 0 1 * D F n + P 0 2 * D (D F) n) +
    (0 + P 1 0 * X F n + P 1 1 * X (D F) n) + (0 + P 2 0 * X (X F) n) = _
  ring

theorem p4a :
    let expSeries : ℕ → ℚ := fun n => 1 / ((Nat.factorial n : ℕ) : ℚ)
    let Pexp : ℕ → ℕ → ℚ := fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    (∃ n, expSeries n ≠ 0) ∧
    (∀ n, weylAct 1 Pexp expSeries n = 0) ∧
    (∀ k : ℕ, ¬ linDep (k + 1) (fun idx => iter idx X expSeries) ∧
              dimLe k expSeries (k + 1)) := by
  intro expSeries Pexp
  have hne : ∃ n, expSeries n ≠ 0 := ⟨0, by simp [expSeries]⟩
  have h0 : Pexp 0 0 = -1 := by simp [Pexp]
  have h1 : Pexp 0 1 = 1 := by simp [Pexp]
  have h2 : Pexp 1 0 = 0 := by simp [Pexp]
  have hann : ∀ n, weylAct 1 Pexp expSeries n = 0 := by
    intro n
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hnf : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := by positivity
    have key : ((n + 1 : ℕ) : ℚ) * expSeries (n + 1) = expSeries n := by
      simp only [expSeries]
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [weylAct_one, D_apply, h0, h1, h2, key]
    ring
  refine ⟨hne, hann, fun k => ⟨p2a expSeries hne k, ?_⟩⟩
  rcases k with _ | m
  · apply dimLe_of_finrank
    have h := finrank_phi_le 0 expSeries
    rw [tri_card] at h
    simpa using h
  · apply dimLe_of_finrank
    have hP : isNonzeroOp 1 Pexp := ⟨0, 1, by norm_num, by rw [h1]; norm_num⟩
    have h := finrank_ann m 1 expSeries Pexp hP hann
    have hc1 := tri_card_two m
    have hc2 := tri_card_two (m + 1)
    nlinarith

theorem p4b : ∀ cG h : ℚ, cG ≠ 0 →
    let G : ℚ → ℚ := fun _ => cG
    let f_coeff : ℕ → ℚ := fun d =>
      sumQ d (fun k0 =>
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
          ((Nat.choose (d - 1) k0 : ℕ) : ℚ) *
          prodQ d (fun i0 => G ((((i0 + 1 : ℕ) : ℚ) - ((k0 + 1 : ℕ) : ℚ)) * h)))
    let F_egf : ℕ → ℚ := fun d =>
      match d with
      | 0 => 0
      | d + 1 => f_coeff (d + 1) / ((Nat.factorial (d + 1) : ℕ) : ℚ)
    let P_egf : ℕ → ℕ → ℚ := fun i j =>
      if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
    f_coeff 1 = -cG ∧
    (∀ d : ℕ, 2 ≤ d → f_coeff d = 0) ∧
    (∃ n, F_egf n ≠ 0) ∧
    (∀ n, weylAct 2 P_egf F_egf n = 0) := by
  intro cG h hcG G f_coeff F_egf P_egf
  have hf : ∀ d, f_coeff d = (∑ k0 ∈ range d,
      (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) * ((Nat.choose (d - 1) k0 : ℕ) : ℚ)) * cG ^ d := by
    intro d
    show sumQ d _ = _
    rw [sumQ_eq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k0 _
    show _ * prodQ d (fun _ => cG) = _
    rw [prodQ_eq, Finset.prod_const, Finset.card_range]
  have hsgn : ∀ k0 : ℕ, (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) = -(-1) ^ k0 := by
    intro k0
    rcases Nat.even_or_odd k0 with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      rw [if_neg (by omega), Even.neg_one_pow ⟨t, rfl⟩]
    · subst ht
      rw [if_pos (by omega), Odd.neg_one_pow ⟨t, rfl⟩, neg_neg]
  have halt : ∀ m : ℕ, m ≠ 0 →
      (∑ k0 ∈ range (m + 1), (-1 : ℚ) ^ k0 * ((m.choose k0 : ℕ) : ℚ)) = 0 := by
    intro m hm
    have := Int.alternating_sum_range_choose_of_ne hm
    exact_mod_cast this
  have hf1 : f_coeff 1 = -cG := by
    rw [hf]
    norm_num
  have hf2 : ∀ d : ℕ, 2 ≤ d → f_coeff d = 0 := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [hf, Nat.add_sub_cancel]
    have hsum : ∑ k0 ∈ range (m + 1),
        (if (k0 + 1) % 2 = 0 then (1 : ℚ) else -1) * ((m.choose k0 : ℕ) : ℚ) = 0 := by
      simp only [hsgn, neg_mul, Finset.sum_neg_distrib, halt m (by omega), neg_zero]
    rw [hsum, zero_mul]
  have hF1 : F_egf 1 = -cG := by
    show f_coeff 1 / ((Nat.factorial 1 : ℕ) : ℚ) = -cG
    rw [hf1]
    simp
  have hFs : ∀ m, F_egf (m + 1 + 1) = 0 := by
    intro m
    show f_coeff (m + 1 + 1) / _ = 0
    rw [hf2 (m + 1 + 1) (by omega), zero_div]
  have hw : ∀ n, weylAct 2 P_egf F_egf n = -F_egf n + X (D F_egf) n := by
    intro n
    have e00 : P_egf 0 0 = -1 := by simp [P_egf]
    have e01 : P_egf 0 1 = 0 := by simp [P_egf]
    have e02 : P_egf 0 2 = 0 := by simp [P_egf]
    have e10 : P_egf 1 0 = 0 := by simp [P_egf]
    have e11 : P_egf 1 1 = 1 := by simp [P_egf]
    have e20 : P_egf 2 0 = 0 := by simp [P_egf]
    rw [weylAct_two, e00, e01, e02, e10, e11, e20]
    ring
  refine ⟨hf1, hf2, ⟨1, by rw [hF1]; exact neg_ne_zero.mpr hcG⟩, ?_⟩
  intro n
  rw [hw]
  rcases n with _ | _ | m
  · rw [X_zero]
    show -(0 : ℚ) + 0 = 0
    ring
  · rw [X_succ, D_apply]
    push_cast
    ring
  · rw [X_succ, D_apply, hFs]
    ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_285581.main :=
  ⟨⟨Sol.p1a, Sol.p1b, Sol.p1c, Sol.p1d⟩, ⟨Sol.p2a, Sol.p2b, Sol.p2c⟩,
    ⟨Sol.p3a, Sol.p3b, Sol.p3c⟩, ⟨Sol.p4a, Sol.p4b⟩⟩
