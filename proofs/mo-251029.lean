import OMAStatements.S_mo_251029
import Mathlib

namespace Sol

open OMA.S_mo_251029

def tT (p d : Nat) : Nat := (if d = 1 then 1 else 0) + (if d = p then 1 else 0)

def convC (p n : Nat) : Nat := natSum (n + 1) (fun j => steenrodT p j * steenrodT p (n - j))

theorem natSum_eq (k : Nat) (f : Nat → Nat) : natSum k f = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp [natSum]
  | succ k ih => rw [natSum, ih, Finset.sum_range_succ]

theorem steenrodT_eq (p : Nat) (hp : 2 ≤ p) (d : Nat) : steenrodT p d = tT p d := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  unfold steenrodT tT
  rw [h1]
  split_ifs <;> omega

theorem convC_eq (p : Nat) (hp : 2 ≤ p) (n : Nat) :
    convC p n = (if 1 ∈ Finset.range (n + 1) then tT p (n - 1) else 0) +
      (if p ∈ Finset.range (n + 1) then tT p (n - p) else 0) := by
  have hsplit : ∀ j, steenrodT p j * steenrodT p (n - j) =
      (if j = 1 then tT p (n - j) else 0) + (if j = p then tT p (n - j) else 0) := by
    intro j
    rw [steenrodT_eq p hp j, steenrodT_eq p hp (n - j)]
    have hj : tT p j = (if j = 1 then 1 else 0) + (if j = p then 1 else 0) := rfl
    rw [hj]
    split_ifs <;> omega
  unfold convC
  rw [natSum_eq, Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

theorem convC_two (p : Nat) (hp : 2 ≤ p) : convC p 2 = 1 := by
  rw [convC_eq p hp]
  unfold tT
  simp only [Finset.mem_range] <;> split_ifs <;> omega

theorem convC_mid (p : Nat) (hp : 2 ≤ p) : convC p (p + 1) = 2 := by
  rw [convC_eq p hp]
  unfold tT
  simp only [Finset.mem_range] <;> split_ifs <;> omega

theorem convC_top (p : Nat) (hp : 2 ≤ p) : convC p (2 * p) = 1 := by
  rw [convC_eq p hp]
  unfold tT
  simp only [Finset.mem_range] <;> split_ifs <;> omega

theorem convC_other (p : Nat) (hp : 2 ≤ p) (d : Nat) (h1 : d ≠ 2) (h2 : d ≠ p + 1)
    (h3 : d ≠ 2 * p) : convC p d = 0 := by
  rw [convC_eq p hp]
  unfold tT
  simp only [Finset.mem_range] <;> split_ifs <;> omega

theorem steenrodU_eq (p d : Nat) : steenrodU p d = ((p - 1) * (convC p d % p)) % p := rfl

theorem part1 (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    steenrodU p 2 = p - 1 ∧
      steenrodU p (p + 1) = p - 2 ∧
      steenrodU p (p + 1) ≠ 0 ∧
      steenrodU p (2 * p) = p - 1 ∧
      (∀ d : Nat, d ≠ 2 → d ≠ p + 1 → d ≠ 2 * p → steenrodU p d = 0) := by
  have hp2 : 2 ≤ p := hp.1
  have hp3 : 3 ≤ p := by omega
  have hone : ∀ n, convC p n = 1 → steenrodU p n = p - 1 := by
    intro n hn
    rw [steenrodU_eq, hn, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mul_one,
      Nat.mod_eq_of_lt (show p - 1 < p by omega)]
  have hmid : steenrodU p (p + 1) = p - 2 := by
    rw [steenrodU_eq, convC_mid p hp2, Nat.mod_eq_of_lt (show 2 < p by omega),
      show (p - 1) * 2 = (p - 2) + p * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p - 2 < p by omega)]
  refine ⟨hone 2 (convC_two p hp2), hmid, ?_, hone (2 * p) (convC_top p hp2), ?_⟩
  · rw [hmid]
    omega
  · intro d h1 h2 h3
    rw [steenrodU_eq, convC_other p hp2 d h1 h2 h3, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]

theorem part2 : steenrodU 2 2 = 1 ∧ steenrodU 2 4 = 1 ∧
      (∀ d : Nat, d ≠ 2 → d ≠ 4 → steenrodU 2 d = 0) ∧
      (∀ k : Int, (k * k - k) % 2 = 0) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro d h1 h2
    by_cases h3 : d = 3
    · subst h3
      decide
    · simp [steenrodU_eq, convC_other 2 le_rfl d h1 h3 h2]
  · intro k
    have h := Int.even_mul_succ_self (k - 1)
    rw [Int.even_iff] at h
    have e : k * k - k = (k - 1) * (k - 1 + 1) := by ring
    rw [e]
    exact h

theorem part3 (k : Int) (h : ∀ p : Nat, IsPrime p → p % 2 = 1 →
        ∃ (M : ModFp p) (x1 x2 : M.Carrier),
          PairLinIndep M x1 x2 ∧
          M.smul (intModNat k p) x1 =
            M.smul ((steenrodU p (p + 1) * (intModNat k p) ^ ((p + 1) / 2)) % p) x2) :
    k = 0 ∧ ∀ m : Nat, 1 ≤ m → k ^ m = 0 := by
  have hk : k = 0 := by
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (k.natAbs + 3)
    have hodd : p % 2 = 1 := by
      by_contra hne
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h' | h' <;> omega
    have hP : IsPrime p := ⟨hp.two_le, fun d hd => hp.eq_one_or_self_of_dvd d hd⟩
    obtain ⟨M, x1, x2, hind, heq⟩ := h p hP hodd
    have hmod : intModNat k p % p = 0 := (hind _ _ heq).1
    unfold intModNat at hmod
    have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hnn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hp0.ne'
    have hlt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hp0
    have hn := Int.toNat_of_nonneg hnn
    generalize (k % (p : ℤ)).toNat = n at hn hmod
    have hnp : n < p := by
      have hnz : (n : ℤ) < (p : ℤ) := by
        rw [hn]
        exact hlt
      exact_mod_cast hnz
    have hn0 : n = 0 := by
      rw [Nat.mod_eq_of_lt hnp] at hmod
      exact hmod
    have hkp : k % (p : ℤ) = 0 := by
      rw [← hn, hn0, Nat.cast_zero]
    have hdvd : p ∣ k.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hkp)
    have habs : k.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Int.natAbs_eq_zero.mp habs
  refine ⟨hk, fun m hm => ?_⟩
  rw [hk]
  exact zero_pow (by omega)

theorem ratPow_num (r : RatPair) (m : Nat) : (ratPow r m).num = r.num ^ m := by
  induction m with
  | zero => simp [ratPow]
  | succ m ih => simp only [ratPow, ratMul, ih, pow_succ]

theorem ratPow_den (r : RatPair) (m : Nat) : (ratPow r m).den = r.den ^ m := by
  induction m with
  | zero => simp [ratPow]
  | succ m ih => simp only [ratPow, ratMul, ih, pow_succ]

theorem part4 (q : RatPair) (hq : q.num ≠ 0) : ∃ qInv : RatPair, ∀ (m : Nat) (c : RatPair),
    ratEq (ratMul (ratPow qInv m) (ratMul (ratPow q m) c)) c ∧
    ratEq (ratMul (ratPow q m) (ratMul (ratPow qInv m) c)) c := by
  refine ⟨⟨q.num * q.den, q.num.natAbs ^ 2, pow_pos (Int.natAbs_pos.mpr hq) 2⟩, ?_⟩
  intro m c
  have hsq : ((q.num.natAbs : ℤ)) ^ 2 = q.num ^ 2 := Int.natAbs_sq q.num
  constructor
  · simp only [ratEq, ratMul, ratPow_num, ratPow_den, Nat.cast_mul, Nat.cast_pow, hsq]
    ring
  · simp only [ratEq, ratMul, ratPow_num, ratPow_den, Nat.cast_mul, Nat.cast_pow, hsq]
    ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_251029.main :=
  ⟨fun p hp hodd => Sol.part1 p hp hodd, Sol.part2, fun k hk => Sol.part3 k hk,
    fun q hq => Sol.part4 q hq⟩
