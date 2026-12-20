import OMAStatements.S_mo_404857
import Mathlib

namespace Sol

open OMA.S_mo_404857

variable {n : ℕ}

theorem lex_irrefl (a : Monom n) : ¬ lexLt a a := by
  rintro ⟨i, hi, _⟩
  exact lt_irrefl _ hi

theorem lex_trans (a b c : Monom n) : lexLt a b → lexLt b c → lexLt a c := by
  rintro ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact ⟨i, hi.trans_eq (hj' i h), fun k hk => (hi' k hk).trans (hj' k (hk.trans h))⟩
  · have hij : i = j := Fin.ext h
    rw [← hij] at hj hj'
    exact ⟨i, hi.trans hj, fun k hk => (hi' k hk).trans (hj' k hk)⟩
  · exact ⟨j, (hi' j h).trans_lt hj, fun k hk => (hi' k (hk.trans h)).trans (hj' k hk)⟩

theorem lex_trich (a b : Monom n) : lexLt a b ∨ a = b ∨ lexLt b a := by
  classical
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hex : ∃ k : ℕ, ∃ hk : k < n, a ⟨k, hk⟩ ≠ b ⟨k, hk⟩ := by
      by_contra hne
      push_neg at hne
      exact hab (funext fun i => hne i.val i.isLt)
    obtain ⟨hk, hne⟩ := Nat.find_spec hex
    have hmin : ∀ j : Fin n, j.val < Nat.find hex → a j = b j := by
      intro j hj
      by_contra hne'
      exact Nat.find_min hex hj ⟨j.isLt, hne'⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨⟨Nat.find hex, hk⟩, hlt, hmin⟩
    · exact Or.inr (Or.inr ⟨⟨Nat.find hex, hk⟩, hlt, fun j hj => (hmin j hj).symm⟩)

theorem lex_add (a b c : Monom n) : lexLt a b → lexLt (monomAdd a c) (monomAdd b c) := by
  rintro ⟨i, hi, hi'⟩
  refine ⟨i, ?_, fun j hj => ?_⟩
  · show a i + c i < b i + c i
    omega
  · show a j + c j = b j + c j
    rw [hi' j hj]

theorem coprime_iff (a b : Monom n) : monomCoprime a b ↔ monomLcm a b = monomAdd a b := by
  constructor
  · intro h
    funext i
    show max (a i) (b i) = a i + b i
    rcases h i with h0 | h0
    · rw [h0, Nat.zero_add]
      exact max_eq_right (Nat.zero_le _)
    · rw [h0, Nat.add_zero]
      exact max_eq_left (Nat.zero_le _)
  · intro h i
    have hi : max (a i) (b i) = a i + b i := congrFun h i
    rcases le_total (a i) (b i) with hl | hl
    · rw [max_eq_right hl] at hi
      left
      omega
    · rw [max_eq_left hl] at hi
      right
      omega

theorem sub_lcm_left (α β : Monom n) (h : monomCoprime α β) :
    monomSub (monomLcm α β) α = β := by
  funext i
  show max (α i) (β i) - α i = β i
  have h0 := h i
  rcases le_total (α i) (β i) with hl | hl
  · rw [max_eq_right hl]
    omega
  · rw [max_eq_left hl]
    omega

theorem sub_lcm_right (α β : Monom n) (h : monomCoprime α β) :
    monomSub (monomLcm α β) β = α := by
  funext i
  show max (α i) (β i) - β i = α i
  have h0 := h i
  rcases le_total (α i) (β i) with hl | hl
  · rw [max_eq_right hl]
    omega
  · rw [max_eq_left hl]
    omega

theorem evalMonom_add : ∀ (m : ℕ) (a b : Monom m) (x : Fin m → ℤ),
    evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x
  | 0, a, b, x => by
    show (1 : ℤ) = 1 * 1
    norm_num
  | m + 1, a, b, x => by
    have ih := evalMonom_add m (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)
    have e1 : evalMonom (monomAdd a b) x = x 0 ^ (a 0 + b 0) *
        evalMonom (monomAdd (fun i => a i.succ) (fun i => b i.succ)) (fun i => x i.succ) := rfl
    have e2 : evalMonom a x = x 0 ^ a 0 * evalMonom (fun i => a i.succ) (fun i => x i.succ) :=
      rfl
    have e3 : evalMonom b x = x 0 ^ b 0 * evalMonom (fun i => b i.succ) (fun i => x i.succ) :=
      rfl
    rw [e1, e2, e3, ih, pow_add]
    ring

theorem eval_mul (m : Monom n) (x : Fin n → ℤ) : ∀ p : SPoly n,
    evalSPoly (spMulMonom m p) x = evalMonom m x * evalSPoly p x
  | [] => by
    show (0 : ℤ) = evalMonom m x * 0
    ring
  | (m', c) :: p => by
    have ih := eval_mul m x p
    have e1 : evalSPoly (spMulMonom m ((m', c) :: p)) x =
        c * evalMonom (monomAdd m m') x + evalSPoly (spMulMonom m p) x := rfl
    have e2 : evalSPoly ((m', c) :: p) x = c * evalMonom m' x + evalSPoly p x := rfl
    rw [e1, e2, ih, evalMonom_add]
    ring

theorem eval_append (x : Fin n → ℤ) (q : SPoly n) : ∀ p : SPoly n,
    evalSPoly (p ++ q) x = evalSPoly p x + evalSPoly q x
  | [] => by
    show evalSPoly q x = 0 + evalSPoly q x
    ring
  | (m, c) :: p => by
    have ih := eval_append x q p
    have e1 : evalSPoly (((m, c) :: p) ++ q) x = c * evalMonom m x + evalSPoly (p ++ q) x := rfl
    have e2 : evalSPoly ((m, c) :: p) x = c * evalMonom m x + evalSPoly p x := rfl
    rw [e1, e2, ih]
    ring

theorem eval_neg (x : Fin n → ℤ) : ∀ p : SPoly n, evalSPoly (spNeg p) x = - evalSPoly p x
  | [] => by
    show (0 : ℤ) = -0
    ring
  | (m, c) :: p => by
    have ih := eval_neg x p
    have e1 : evalSPoly (spNeg ((m, c) :: p)) x = -c * evalMonom m x + evalSPoly (spNeg p) x :=
      rfl
    have e2 : evalSPoly ((m, c) :: p) x = c * evalMonom m x + evalSPoly p x := rfl
    rw [e1, e2, ih]
    ring

theorem spoly_eval (α β : Monom n) (ft gt : SPoly n) (x : Fin n → ℤ) (h : monomCoprime α β) :
    evalSPoly (sPoly α β ((α, 1) :: ft) ((β, 1) :: gt)) x =
      evalSPoly ft x * evalSPoly ((β, 1) :: gt) x -
        evalSPoly gt x * evalSPoly ((α, 1) :: ft) x := by
  have hf : evalSPoly ((α, 1) :: ft) x = 1 * evalMonom α x + evalSPoly ft x := rfl
  have hg : evalSPoly ((β, 1) :: gt) x = 1 * evalMonom β x + evalSPoly gt x := rfl
  unfold sPoly
  rw [sub_lcm_left α β h, sub_lcm_right α β h, eval_append, eval_neg, eval_mul, eval_mul, hf, hg]
  ring

theorem lt_pow (d : ℕ) (hd : 2 ≤ d) : ∀ k : ℕ, k < d ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := lt_pow d hd k
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul (show k + 1 ≤ d ^ k by omega) hd]

theorem sq_le_aux : ∀ m : ℕ, (m + 4) * (m + 4) ≤ 2 ^ (m + 4)
  | 0 => by norm_num
  | m + 1 => by
    have ih := sq_le_aux m
    have e : 2 ^ (m + 1 + 4) = 2 ^ (m + 4) * 2 := by ring
    rw [e]
    nlinarith [Nat.mul_le_mul (show 4 ≤ m + 4 by omega) (le_refl (m + 4))]

theorem sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  have h := sq_le_aux (k - 4)
  rwa [Nat.sub_add_cancel hk] at h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_404857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b c
    exact ⟨Sol.lex_irrefl a, Sol.lex_trans a b c, Sol.lex_trich a b, Sol.lex_add a b c,
      Sol.coprime_iff a b⟩
  · intro n α β ft gt x hcop
    exact Sol.spoly_eval α β ft gt x hcop
  · intro d n hd hn
    refine ⟨Sol.lt_pow d hd n, ?_⟩
    show d ^ n < d ^ (2 ^ n)
    exact Nat.pow_lt_pow_right (show 1 < d by omega) (Sol.lt_pow 2 le_rfl n)
  · intro d k hd hk
    refine ⟨k + 4, fun n hn => ?_⟩
    show (d ^ n) ^ k < d ^ (2 ^ n)
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (show 1 < d by omega)
    have h1 : n * k < n * n := by nlinarith [Nat.mul_le_mul (le_refl n) hn]
    exact lt_of_lt_of_le h1 (Sol.sq_le_two_pow n (by omega))
