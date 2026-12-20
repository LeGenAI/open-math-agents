import OMAStatements.S_mo_287146
import Mathlib

namespace Sol
open OMA.S_mo_287146


theorem pair_delta (S : SurfaceDivisorRing) (C : CanonicalTypeSetup S) (x : S.Div) :
    S.intPair (deltaDiv S C) x =
      2 * (S.intPair C.K x + (S.intPair C.D x + S.intPair C.D' x)) := by
  show S.intPair (S.smul 2 (S.add C.K (S.add C.D C.D'))) x = _
  rw [S.int_smul_left, S.int_add_left, S.int_add_left]

theorem part1 (S : SurfaceDivisorRing) (C : CanonicalTypeSetup S) :
    IsNef S (deltaDiv S C) ∧
      S.intPair (deltaDiv S C) (deltaDiv S C) = 0 ∧
      S.intPair (deltaDiv S C) C.D = 0 ∧
      S.intPair (deltaDiv S C) C.D' = 0 := by
  have hDK : S.intPair C.D C.K = 0 := by
    rewrite [S.int_symm]
    exact C.K_D
  have hD'K : S.intPair C.D' C.K = 0 := by
    rewrite [S.int_symm]
    exact C.K_D'
  have hD'D : S.intPair C.D' C.D = 0 := by
    rewrite [S.int_symm]
    exact C.D_D'
  have hΔK : S.intPair (deltaDiv S C) C.K = 0 := by
    rewrite [pair_delta, C.K_sq, hDK, hD'K]
    all_goals norm_num
  have hΔD : S.intPair (deltaDiv S C) C.D = 0 := by
    rewrite [pair_delta, C.K_D, C.D_sq, hD'D]
    all_goals norm_num
  have hΔD' : S.intPair (deltaDiv S C) C.D' = 0 := by
    rewrite [pair_delta, C.K_D', C.D_D', C.D'_sq]
    all_goals norm_num
  have hΔΔ : S.intPair (deltaDiv S C) (deltaDiv S C) = 0 := by
    rewrite [pair_delta, S.int_symm C.K, S.int_symm C.D, S.int_symm C.D', hΔK, hΔD, hΔD']
    all_goals norm_num
  have hnef : IsNef S (deltaDiv S C) := by
    show ∀ c : S.Curve, 0 ≤ S.intPair (deltaDiv S C) (S.curveToDiv c)
    intro c
    have h1 : 0 ≤ S.intPair C.K (S.curveToDiv c) := C.K_nef c
    have h2 : 0 ≤ S.intPair C.D (S.curveToDiv c) := C.D_nef c
    have h3 : 0 ≤ S.intPair C.D' (S.curveToDiv c) := C.D'_nef c
    rewrite [pair_delta]
    linarith
  exact ⟨hnef, hΔΔ, hΔD, hΔD'⟩


theorem sumSq_nonneg : ∀ l : List Nat, 0 ≤ OMA.S_mo_287146.sumSq l
  | [] => by
    show (0 : Int) ≤ 0
    exact le_refl 0
  | m :: ms => by
    have h1 := sumSq_nonneg ms
    have e : OMA.S_mo_287146.sumSq (m :: ms) = (m : Int) * (m : Int) + OMA.S_mo_287146.sumSq ms :=
      rfl
    have h2 := mul_self_nonneg (m : Int)
    rewrite [e]
    linarith

theorem sumSq_zero : ∀ l : List Nat, OMA.S_mo_287146.sumSq l = 0 → ∀ m ∈ l, m = 0
  | [] => by
    intro _ m hm
    first
    | cases hm
    | simp at hm
  | x :: xs => by
    intro h m hm
    have e : OMA.S_mo_287146.sumSq (x :: xs) = (x : Int) * (x : Int) + OMA.S_mo_287146.sumSq xs :=
      rfl
    have h1 := sumSq_nonneg xs
    have h2 := mul_self_nonneg (x : Int)
    have hx : (x : Int) * (x : Int) = 0 := by linarith
    have hxs : OMA.S_mo_287146.sumSq xs = 0 := by linarith
    rcases List.mem_cons.mp hm with h3 | h3
    · have h4 : (x : Int) = 0 := mul_self_eq_zero.mp hx
      omega
    · exact sumSq_zero xs hxs m h3

theorem part2 (S : SurfaceDivisorRing) (Dmf : MovingFixedDecomp S) :
    S.intPair Dmf.M Dmf.M = 0 ∧
      S.intPair Dmf.Delta Dmf.Phi = 0 ∧
      S.intPair Dmf.M Dmf.Phi = 0 ∧
      S.intPair Dmf.Phi Dmf.Phi = 0 ∧
      (∀ m ∈ Dmf.mults, m = 0) ∧
      (∀ D : S.Div,
        S.intPair D Dmf.Delta = 0 →
        0 ≤ S.intPair D Dmf.M →
        0 ≤ S.intPair D Dmf.Phi →
        S.intPair D Dmf.M = 0) := by
  have e1 := Dmf.delta_eq Dmf.Delta
  have e2 := Dmf.delta_eq Dmf.M
  have e3 := Dmf.delta_eq Dmf.Phi
  have s1 : S.intPair Dmf.M Dmf.Delta = S.intPair Dmf.Delta Dmf.M := S.int_symm _ _
  have s2 : S.intPair Dmf.Phi Dmf.Delta = S.intPair Dmf.Delta Dmf.Phi := S.int_symm _ _
  have s3 : S.intPair Dmf.Phi Dmf.M = S.intPair Dmf.M Dmf.Phi := S.int_symm _ _
  have hsq := Dmf.blowup_formula
  have ht := Dmf.mtilde_sq_zero
  have hnn := sumSq_nonneg Dmf.mults
  have h0 := Dmf.delta_sq_zero
  have hp1 := Dmf.delta_nef_Phi
  have hp2 := Dmf.M_nef_Phi
  have hMM : S.intPair Dmf.M Dmf.M = 0 := by linarith
  have hΔΦ : S.intPair Dmf.Delta Dmf.Phi = 0 := by linarith
  have hMΦ : S.intPair Dmf.M Dmf.Phi = 0 := by linarith
  have hΦΦ : S.intPair Dmf.Phi Dmf.Phi = 0 := by linarith
  have hs0 : OMA.S_mo_287146.sumSq Dmf.mults = 0 := by linarith
  refine ⟨hMM, hΔΦ, hMΦ, hΦΦ, sumSq_zero _ hs0, ?_⟩
  intro D hD hM hΦ
  have f1 : S.intPair D Dmf.Delta = S.intPair Dmf.Delta D := S.int_symm _ _
  have f2 := Dmf.delta_eq D
  have f3 : S.intPair Dmf.M D = S.intPair D Dmf.M := S.int_symm _ _
  have f4 : S.intPair Dmf.Phi D = S.intPair D Dmf.Phi := S.int_symm _ _
  linarith


theorem finSum_eq : ∀ (n : Nat) (f : Fin n → Int), finSum f = ∑ i, f i
  | 0, f => by
    show (0 : Int) = ∑ i, f i
    rw [Fin.sum_univ_zero]
  | m+1, f => by
    have e : finSum f = finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) := rfl
    rw [e, finSum_eq m, Fin.sum_univ_castSucc]

theorem finProd_pos : ∀ (n : Nat) (a : Fin n → Nat), (∀ i, 0 < a i) → 0 < finProd a
  | 0, a, _ => by
    show (0 : Int) < 1
    norm_num
  | m+1, a, ha => by
    have e : finProd a = finProd (fun j : Fin m => a j.castSucc) * (a (Fin.last m) : Int) := rfl
    rewrite [e]
    apply mul_pos
    · exact finProd_pos m _ (fun j => ha _)
    · have := ha (Fin.last m)
      omega

theorem prodExcept_mul : ∀ (n : Nat) (a : Fin n → Nat) (i : Fin n),
    prodExcept a i * (a i : Int) = finProd a
  | 0, a, i => (Nat.not_lt_zero _ i.isLt).elim
  | m+1, a, i => by
    have e2 : finProd a = finProd (fun j : Fin m => a j.castSucc) * (a (Fin.last m) : Int) := rfl
    by_cases hi : i.val < m
    · have e1 : prodExcept a i =
          prodExcept (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩ * (a (Fin.last m) : Int) := by
        first
        | exact dif_pos hi
        | (simp only [prodExcept, dif_pos hi])
        | (rw [prodExcept, dif_pos hi])
      have ih : prodExcept (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩ * (a i : Int) =
          finProd (fun j : Fin m => a j.castSucc) :=
        prodExcept_mul m (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩
      linear_combination (a i : Int) * e1 - e2 + (a (Fin.last m) : Int) * ih
    · have e1 : prodExcept a i = finProd (fun j : Fin m => a j.castSucc) := by
        first
        | exact dif_neg hi
        | (simp only [prodExcept, dif_neg hi])
        | (rw [prodExcept, dif_neg hi])
      have hv : i.val = m := by
        have := i.isLt
        omega
      have hlast : i = Fin.last m := Fin.ext hv
      have e4 : (a i : Int) = (a (Fin.last m) : Int) := by rw [hlast]
      linear_combination (a i : Int) * e1 - e2 + finProd (fun j : Fin m => a j.castSucc) * e4

theorem energy_identity {n : Nat} (w : Fin n → Fin n → Int) (A q z : Fin n → Int) (P : Int)
    (hsym : ∀ i j, w i j = w j i) (hq : ∀ i, q i * A i = P)
    (hfib : ∀ i, ∑ j, w i j * A j = 0) :
    2 * P * P * (∑ i, ∑ j, w i j * z i * z j) =
      -(∑ i, ∑ j, w i j * A i * A j * (q i * z i - q j * z j) * (q i * z i - q j * z j)) := by
  have hterm : ∀ i j,
      w i j * A i * A j * (q i * z i - q j * z j) * (q i * z i - q j * z j) =
        (A i * (q i * z i) * (q i * z i)) * (w i j * A j) +
          (A j * (q j * z j) * (q j * z j)) * (w j i * A i) -
          2 * P * P * (w i j * z i * z j) := by
    intro i j
    rewrite [hsym j i]
    linear_combination (-2 * w i j * z i * z j * (q j * A j)) * hq i +
      (-2 * w i j * z i * z j * P) * hq j
  have hX : ∀ i, ∑ j, (A i * (q i * z i) * (q i * z i)) * (w i j * A j) = 0 := by
    intro i
    rw [← Finset.mul_sum, hfib i, mul_zero]
  have hXs : ∑ i, ∑ j, (A i * (q i * z i) * (q i * z i)) * (w i j * A j) = 0 :=
    Finset.sum_eq_zero (fun i _ => hX i)
  have hY : ∑ i, ∑ j, (A j * (q j * z j) * (q j * z j)) * (w j i * A i) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    exact hX j
  have hin : ∀ i, ∑ j, w i j * A i * A j * (q i * z i - q j * z j) * (q i * z i - q j * z j) =
      ∑ j, (A i * (q i * z i) * (q i * z i)) * (w i j * A j) +
        ∑ j, (A j * (q j * z j) * (q j * z j)) * (w j i * A i) -
        2 * P * P * ∑ j, w i j * z i * z j := by
    intro i
    rw [Finset.sum_congr rfl (fun j _ => hterm i j), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i _ => hin i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hXs, hY]
  ring

theorem energy_nonneg {n : Nat} (w : Fin n → Fin n → Int) (A u : Fin n → Int)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j) (hA : ∀ i, 0 ≤ A i) (i j : Fin n) :
    0 ≤ w i j * A i * A j * (u i - u j) * (u i - u j) := by
  by_cases hij : i = j
  · subst hij
    simp
  · have h1 : 0 ≤ w i j * A i * A j * ((u i - u j) * (u i - u j)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hw i j hij) (hA i)) (hA j)) (mul_self_nonneg _)
    have h2 : w i j * A i * A j * (u i - u j) * (u i - u j) =
        w i j * A i * A j * ((u i - u j) * (u i - u j)) := by ring
    rewrite [h2]
    exact h1

theorem energy_zero {n : Nat} (w : Fin n → Fin n → Int) (A u : Fin n → Int)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j) (hA : ∀ i, 0 ≤ A i)
    (h0 : ∑ i, ∑ j, w i j * A i * A j * (u i - u j) * (u i - u j) = 0) (i j : Fin n) :
    w i j * A i * A j * (u i - u j) * (u i - u j) = 0 := by
  have hin : ∀ i, 0 ≤ ∑ j, w i j * A i * A j * (u i - u j) * (u i - u j) :=
    fun i => Finset.sum_nonneg (fun j _ => energy_nonneg w A u hw hA i j)
  have h1 : ∑ j, w i j * A i * A j * (u i - u j) * (u i - u j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hin i)).mp h0 i (Finset.mem_univ i)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => energy_nonneg w A u hw hA i j)).mp h1 j
    (Finset.mem_univ j)

theorem part3 (n : Nat) (w : Fin n → Fin n → Int) (a : Fin n → Nat) (z : Fin n → Int)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, i ≠ j → 0 ≤ w i j) (ha : ∀ i, 0 < a i)
    (hfib : ∀ i, finSum (fun j => w i j * (a j : Int)) = 0) :
    2 * finProd a * finProd a * fibSelf w z = -(fibEnergy w a z) ∧
      fibSelf w z ≤ 0 ∧
      (fibSelf w z = 0 → ∀ i j, i ≠ j → 0 < w i j →
        (a j : Int) * z i = (a i : Int) * z j) := by
  have hS : fibSelf w z = ∑ i, ∑ j, w i j * z i * z j := by
    first
    | (simp only [fibSelf, finSum_eq]; done)
    | (show finSum (fun i => finSum (fun j => w i j * z i * z j)) = _; simp only [finSum_eq])
    | (unfold fibSelf; simp only [finSum_eq])
  have hE : fibEnergy w a z = ∑ i, ∑ j, w i j * (a i : Int) * (a j : Int) *
      (prodExcept a i * z i - prodExcept a j * z j) *
      (prodExcept a i * z i - prodExcept a j * z j) := by
    first
    | (simp only [fibEnergy, finSum_eq]; done)
    | (unfold fibEnergy; simp only [finSum_eq])
  have hfib' : ∀ i, ∑ j, w i j * (a j : Int) = 0 := by
    intro i
    have h := hfib i
    rw [finSum_eq] at h
    exact h
  have hq : ∀ i, prodExcept a i * (a i : Int) = finProd a := fun i => prodExcept_mul n a i
  have hA : ∀ i, (0 : Int) ≤ (a i : Int) := by
    intro i
    positivity
  have hP : 0 < finProd a := finProd_pos n a ha
  have hid : 2 * finProd a * finProd a * fibSelf w z = -(fibEnergy w a z) := by
    rw [hS, hE]
    exact energy_identity w (fun i => (a i : Int)) (prodExcept a) z (finProd a) hsym hq hfib'
  have hEnn : 0 ≤ fibEnergy w a z := by
    rw [hE]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact energy_nonneg w (fun i => (a i : Int)) (fun i => prodExcept a i * z i) hw hA i j
  refine ⟨hid, ?_, ?_⟩
  · have hPP : 0 < 2 * finProd a * finProd a := mul_pos (mul_pos (by norm_num) hP) hP
    by_contra hc
    have hc' : 0 < fibSelf w z := not_le.mp hc
    have : 0 < 2 * finProd a * finProd a * fibSelf w z := mul_pos hPP hc'
    linarith
  · intro h0 i j hij hwij
    have hE0 : fibEnergy w a z = 0 := by
      have h1 : 2 * finProd a * finProd a * fibSelf w z = 0 := by
        rw [h0, mul_zero]
      linarith
    rw [hE] at hE0
    have ht : w i j * (a i : Int) * (a j : Int) * (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) = 0 :=
      energy_zero w (fun i => (a i : Int)) (fun i => prodExcept a i * z i) hw hA hE0 i j
    have hAi : (0 : Int) < (a i : Int) := by
      have := ha i
      omega
    have hAj : (0 : Int) < (a j : Int) := by
      have := ha j
      omega
    have hpos : 0 < w i j * (a i : Int) * (a j : Int) := mul_pos (mul_pos hwij hAi) hAj
    have h2 : w i j * (a i : Int) * (a j : Int) *
        ((prodExcept a i * z i - prodExcept a j * z j) *
          (prodExcept a i * z i - prodExcept a j * z j)) = 0 := by
      linear_combination ht
    have hx : prodExcept a i * z i - prodExcept a j * z j = 0 := by
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hpos.ne'
      · exact mul_self_eq_zero.mp h3
    have h4 : finProd a * ((a j : Int) * z i - (a i : Int) * z j) = 0 := by
      linear_combination ((a i : Int) * (a j : Int)) * hx - ((a j : Int) * z i) * hq i +
        ((a i : Int) * z j) * hq j
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 hP.ne'
    · linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_287146.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S C
    exact Sol.part1 S C
  · intro S Dmf
    exact Sol.part2 S Dmf
  · intro n w a z h1 h2 h3 h4
    exact Sol.part3 n w a z h1 h2 h3 h4
