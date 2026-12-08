import OMAStatements.S_mo_397275

namespace DiscreteFeynmanKacProof

open OMA.S_mo_397275

private def consPath {d n : ℕ} (e : Dir d) (t : Fin n → Dir d) : Fin (n + 1) → Dir d
  | ⟨0, _⟩ => e
  | ⟨k + 1, hk⟩ => t ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private lemma consPath_zero {d n : ℕ} (e : Dir d) (t : Fin n → Dir d) :
    consPath e t 0 = e := by
  have h0 : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := by
    apply Fin.ext
    rw [Fin.val_zero]
  exact congrArg (consPath e t) h0

private lemma consPath_succ {d n : ℕ} (e : Dir d) (t : Fin n → Dir d) (i : Fin n) :
    consPath e t i.succ = t i := by
  rcases i with ⟨k, hk⟩
  have hs : (⟨k, hk⟩ : Fin n).succ = ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
    apply Fin.ext
    rw [Fin.val_succ]
  exact congrArg (consPath e t) hs

private def pathEquiv {d n : ℕ} : (Dir d × (Fin n → Dir d)) ≃ (Fin (n + 1) → Dir d) where
  toFun p := consPath p.1 p.2
  invFun s := (s 0, fun i => s i.succ)
  left_inv p := Prod.ext (consPath_zero p.1 p.2) (funext fun i => consPath_succ p.1 p.2 i)
  right_inv s := by
    funext i
    cases h : i.val with
    | zero =>
      have h0 : i = 0 := by
        apply Fin.ext
        rw [Fin.val_zero]
        exact h
      exact (congrArg (consPath (s 0) (fun j => s j.succ)) h0).trans
        ((consPath_zero (s 0) (fun j => s j.succ)).trans (congrArg s h0.symm))
    | succ m =>
      have hm : m < n := by
        have hi := i.isLt
        omega
      have hs : i = (⟨m, hm⟩ : Fin n).succ := by
        apply Fin.ext
        rw [Fin.val_succ]
        exact h
      exact (congrArg (consPath (s 0) (fun j => s j.succ)) hs).trans
        ((consPath_succ (s 0) (fun j => s j.succ) ⟨m, hm⟩).trans (congrArg s hs.symm))

private lemma pos_zero {d n : ℕ} (x : Fin d → ℤ) (s : Fin n → Dir d) :
    pos x s 0 = x := by
  unfold pos
  have hsum : (∑ j : Fin n, if j.val < 0 then step (s j) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (Nat.not_lt_zero j.val)
  rw [hsum, add_zero]

private lemma pos_cons_succ {d n : ℕ} (x : Fin d → ℤ) (e : Dir d) (t : Fin n → Dir d) (k : ℕ) :
    pos x (consPath e t) (k + 1) = pos (x + step e) t k := by
  unfold pos
  have h0_lt : (0 : Fin (n + 1)).val < k + 1 := by
    rw [Fin.val_zero]
    exact Nat.zero_lt_succ k
  have h0 :
      (if (0 : Fin (n + 1)).val < k + 1 then step (consPath e t 0) else 0) = step e := by
    calc
      (if (0 : Fin (n + 1)).val < k + 1 then step (consPath e t 0) else 0)
        = step (consPath e t 0) := if_pos h0_lt
      _ = step e := congrArg step (consPath_zero e t)
  have hsucc : ∀ j : Fin n,
      (if j.succ.val < k + 1 then step (consPath e t j.succ) else 0) =
        if j.val < k then step (t j) else 0 := by
    intro j
    by_cases h : j.val < k
    · have hj : j.succ.val < k + 1 := by
        rw [Fin.val_succ]
        omega
      calc
        (if j.succ.val < k + 1 then step (consPath e t j.succ) else 0)
          = step (consPath e t j.succ) := if_pos hj
        _ = step (t j) := congrArg step (consPath_succ e t j)
        _ = if j.val < k then step (t j) else 0 := Eq.symm (if_pos h)
    · have hj : ¬ j.succ.val < k + 1 := by
        rw [Fin.val_succ]
        omega
      calc
        (if j.succ.val < k + 1 then step (consPath e t j.succ) else 0)
          = 0 := if_neg hj
        _ = if j.val < k then step (t j) else 0 := Eq.symm (if_neg h)
  have hsum :
      (∑ j : Fin n, if j.succ.val < k + 1 then step (consPath e t j.succ) else 0) =
        ∑ j : Fin n, if j.val < k then step (t j) else 0 :=
    Finset.sum_congr rfl fun j _ => hsucc j
  rw [Fin.sum_univ_succ, h0, hsum, ← add_assoc]

private lemma prod_exp_cons {d n : ℕ} (V : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ)
    (e : Dir d) (t : Fin n → Dir d) :
    (∏ k : Fin (n + 1), Real.exp (-V (pos x (consPath e t) k.val))) =
      Real.exp (-V x) * ∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val)) := by
  rw [Fin.prod_univ_succ, Fin.val_zero, pos_zero]
  apply congrArg (Real.exp (-V x) * ·)
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.val_succ, pos_cons_succ]

private lemma sum_paths_succ {d n : ℕ} (g : (Fin (n + 1) → Dir d) → ℝ) :
    ∑ s : Fin (n + 1) → Dir d, g s =
      ∑ e : Dir d, ∑ t : Fin n → Dir d, g (consPath e t) := by
  calc
    ∑ s : Fin (n + 1) → Dir d, g s
      = ∑ p : Dir d × (Fin n → Dir d), g (consPath p.1 p.2) :=
          Eq.symm (Fintype.sum_equiv pathEquiv
            (fun p : Dir d × (Fin n → Dir d) => g (consPath p.1 p.2)) g (fun _ => rfl))
    _ = ∑ e : Dir d, ∑ t : Fin n → Dir d, g (consPath e t) :=
          Fintype.sum_prod_type (fun p : Dir d × (Fin n → Dir d) => g (consPath p.1 p.2))

private lemma one_div_mul_one_div_pow (a : ℝ) (n : ℕ) :
    (1 / a) * (1 / a ^ n) = 1 / a ^ (n + 1) := by
  by_cases ha : a = 0
  · subst ha
    have hne : n + 1 ≠ 0 := by omega
    rw [div_zero, zero_mul, zero_pow hne, div_zero]
  · have h1 : a ^ n ≠ 0 := pow_ne_zero n ha
    have h2 : a ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ha
    apply mul_right_cancel₀ h2
    have hpow : a ^ (n + 1) = a ^ n * a := by ring
    calc
      (1 / a) * (1 / a ^ n) * a ^ (n + 1)
        = (a⁻¹ * a) * ((a ^ n)⁻¹ * a ^ n) := by
            rw [hpow, one_div, one_div]
            ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ h1]
      _ = 1 := one_mul 1
      _ = (a ^ (n + 1))⁻¹ * a ^ (n + 1) := (inv_mul_cancel₀ h2).symm
      _ = (1 / a ^ (n + 1)) * a ^ (n + 1) := by rw [one_div]

theorem main_proof : ∀ (d : ℕ) (V : (Fin d → ℤ) → ℝ) (f : (Fin d → ℤ) → ℝ) (n : ℕ) (x : Fin d → ℤ),
    (T V)^[n] f x =
      (1 / (2 * (d : ℝ)) ^ n) *
        ∑ s : Fin n → Dir d,
          (∏ k : Fin n, Real.exp (-V (pos x s k.val))) * f (pos x s n) := by
  intro d V f n
  induction n with
  | zero =>
    intro x
    rw [Function.iterate_zero_apply, pow_zero, div_one, one_mul]
    have hsum :
        (∑ s : Fin 0 → Dir d,
          (∏ k : Fin 0, Real.exp (-V (pos x s k.val))) * f (pos x s 0)) =
        (∏ k : Fin 0, Real.exp (-V (pos x Fin.elim0 k.val))) * f (pos x Fin.elim0 0) := by
      refine Finset.sum_eq_single Fin.elim0 ?_ ?_
      · intro s _ hs
        exfalso
        apply hs
        funext i
        exact absurd i.isLt (Nat.not_lt_zero _)
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hprod : (∏ k : Fin 0, Real.exp (-V (pos x Fin.elim0 k.val))) = 1 :=
      Finset.prod_eq_one fun k _ => absurd k.isLt (Nat.not_lt_zero _)
    rw [hsum, hprod, one_mul, pos_zero]
  | succ n ih =>
    intro x
    have hih :
        (∑ e : Dir d, (T V)^[n] f (x + step e)) =
          ∑ e : Dir d,
            (1 / (2 * (d : ℝ)) ^ n) *
              ∑ t : Fin n → Dir d,
                (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
                  f (pos (x + step e) t n) :=
      Finset.sum_congr rfl fun e _ => ih (x + step e)
    have hfactor :
        (∑ e : Dir d,
          (1 / (2 * (d : ℝ)) ^ n) *
            ∑ t : Fin n → Dir d,
              (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
                f (pos (x + step e) t n)) =
        (1 / (2 * (d : ℝ)) ^ n) *
          ∑ e : Dir d, ∑ t : Fin n → Dir d,
            (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
              f (pos (x + step e) t n) := by
      rw [Finset.mul_sum]
    have hmul :
        Real.exp (-V x) *
          ∑ e : Dir d, ∑ t : Fin n → Dir d,
            (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
              f (pos (x + step e) t n) =
        ∑ e : Dir d, ∑ t : Fin n → Dir d,
          (Real.exp (-V x) * ∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
            f (pos (x + step e) t n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_assoc]
    have hterm :
        ∀ (e : Dir d) (t : Fin n → Dir d),
          (Real.exp (-V x) * ∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
            f (pos (x + step e) t n) =
          (∏ k : Fin (n + 1), Real.exp (-V (pos x (consPath e t) k.val))) *
            f (pos x (consPath e t) (n + 1)) := by
      intro e t
      rw [prod_exp_cons, pos_cons_succ]
    have hdouble :
        ∑ e : Dir d, ∑ t : Fin n → Dir d,
          (Real.exp (-V x) * ∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
            f (pos (x + step e) t n) =
        ∑ s : Fin (n + 1) → Dir d,
          (∏ k : Fin (n + 1), Real.exp (-V (pos x s k.val))) * f (pos x s (n + 1)) := by
      rw [sum_paths_succ (fun s =>
        (∏ k : Fin (n + 1), Real.exp (-V (pos x s k.val))) * f (pos x s (n + 1)))]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      exact hterm e t
    calc
      (T V)^[n + 1] f x
        = T V ((T V)^[n] f) x := congrFun (Function.iterate_succ_apply' (T V) n f) x
      _ = Real.exp (-V x) * ((1 / (2 * (d : ℝ))) * ∑ e : Dir d, (T V)^[n] f (x + step e)) := rfl
      _ = Real.exp (-V x) * ((1 / (2 * (d : ℝ))) *
            ∑ e : Dir d,
              (1 / (2 * (d : ℝ)) ^ n) *
                ∑ t : Fin n → Dir d,
                  (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
                    f (pos (x + step e) t n)) := by rw [hih]
      _ = Real.exp (-V x) * ((1 / (2 * (d : ℝ))) *
            ((1 / (2 * (d : ℝ)) ^ n) *
              ∑ e : Dir d, ∑ t : Fin n → Dir d,
                (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
                  f (pos (x + step e) t n))) := by rw [hfactor]
      _ = ((1 / (2 * (d : ℝ))) * (1 / (2 * (d : ℝ)) ^ n)) *
            (Real.exp (-V x) *
              ∑ e : Dir d, ∑ t : Fin n → Dir d,
                (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
                  f (pos (x + step e) t n)) := by ring
      _ = (1 / (2 * (d : ℝ)) ^ (n + 1)) *
            (Real.exp (-V x) *
              ∑ e : Dir d, ∑ t : Fin n → Dir d,
                (∏ k : Fin n, Real.exp (-V (pos (x + step e) t k.val))) *
                  f (pos (x + step e) t n)) := by rw [one_div_mul_one_div_pow]
      _ = (1 / (2 * (d : ℝ)) ^ (n + 1)) *
            ∑ s : Fin (n + 1) → Dir d,
              (∏ k : Fin (n + 1), Real.exp (-V (pos x s k.val))) * f (pos x s (n + 1)) := by
            rw [hmul, hdouble]

end DiscreteFeynmanKacProof

theorem OMA.solution : type_of% @OMA.S_mo_397275.main := DiscreteFeynmanKacProof.main_proof
