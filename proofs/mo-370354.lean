import OMAStatements.S_mo_370354
import Mathlib

namespace Sol
open OMA.S_mo_370354

theorem num_len : f4PosRoots.length = 24 ∧ e6PosRoots.length = 36 ∧
    e7PosRoots.length = 63 ∧ e8PosRoots.length = 120 := by
  decide +kernel

theorem num_f4pair : ∀ i j : Fin 4, dotVec (f4Omegas i)
    (fun t => 2 * f4Simple j t / dotVec (f4Simple j) (f4Simple j)) = if i = j then 1 else 0 := by
  decide +kernel

theorem num_e6pair : ∀ i j : Fin 6, dotVec (e6Omegas i) (e6Simple j) = if i = j then 1 else 0 := by
  decide +kernel

theorem num_e7pair : ∀ i j : Fin 7, dotVec (e7Omegas i) (e7Simple j) = if i = j then 1 else 0 := by
  decide +kernel

theorem num_e8pair : ∀ i j : Fin 8, dotVec (e8Omegas i) (e8Simple j) = if i = j then 1 else 0 := by
  decide +kernel

theorem num_f4idx : ∀ i : Fin 4, dynkinIdxSU f4PosRoots f4Omegas 52 (fundWt i) =
    (![18, 882, 126, 6] : Fin 4 → ℚ) i := by
  decide +kernel

theorem num_e6idx : ∀ i : Fin 6, dynkinIdxSU e6PosRoots e6Omegas 78 (fundWt i) =
    (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℚ) i := by
  decide +kernel

theorem num_e7idx : ∀ i : Fin 7, dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) =
    (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i := by
  decide +kernel

theorem num_e7two : dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 := by
  decide +kernel

theorem num_e8idx : ∀ i : Fin 8, dynkinIdxSU e8PosRoots e8Omegas 248 (fundWt i) =
    (![1500, 85500, 5292000, 8345660400, 141605100, 1778400, 14700, 60] : Fin 8 → ℚ) i := by
  decide +kernel

def rhoV {r m : ℕ} (O : Fin r → Fin m → ℚ) : Fin m → ℚ :=
  fun t => ((List.finRange r).map fun i => O i t).sum

def lamV {r m : ℕ} (O : Fin r → Fin m → ℚ) (n : Fin r → ℕ) : Fin m → ℚ :=
  fun t => ((List.finRange r).map fun i => (n i : ℚ) * O i t).sum

theorem weylDim_eq {r m : ℕ} (R : List (Fin m → ℚ)) (O : Fin r → Fin m → ℚ) (n : Fin r → ℕ) :
    weylDim R O n =
      (R.map fun α => dotVec (fun t => lamV O n t + rhoV O t) α / dotVec (rhoV O) α).prod :=
  rfl

theorem idx_eq {r m : ℕ} (R : List (Fin m → ℚ)) (O : Fin r → Fin m → ℚ) (D : ℚ)
    (n : Fin r → ℕ) : dynkinIdxSU R O D n =
      (weylDim R O n / D) * dotVec (lamV O n) (fun t => lamV O n t + 2 * rhoV O t) :=
  rfl

theorem dotVec_eq {m : ℕ} (u v : Fin m → ℚ) : dotVec u v = ∑ t, u t * v t := by
  rw [Fin.sum_univ_def]
  rfl

theorem lamV_eq {r m : ℕ} (O : Fin r → Fin m → ℚ) (n : Fin r → ℕ) (t : Fin m) :
    lamV O n t = ∑ i, (n i : ℚ) * O i t := by
  rw [Fin.sum_univ_def]
  rfl

theorem dot_comm {m : ℕ} (u v : Fin m → ℚ) : dotVec u v = dotVec v u := by
  rw [dotVec_eq, dotVec_eq]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

theorem dot_add_right {m : ℕ} (u v w : Fin m → ℚ) :
    dotVec u (fun t => v t + w t) = dotVec u v + dotVec u w := by
  rw [dotVec_eq, dotVec_eq, dotVec_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => mul_add _ _ _

theorem dot_add_left {m : ℕ} (u v w : Fin m → ℚ) :
    dotVec (fun t => u t + v t) w = dotVec u w + dotVec v w := by
  rw [dotVec_eq, dotVec_eq, dotVec_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => add_mul _ _ _

theorem dot_smul_right {m : ℕ} (u v : Fin m → ℚ) (c : ℚ) :
    dotVec u (fun t => c * v t) = c * dotVec u v := by
  rw [dotVec_eq, dotVec_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem dot_lam_left {r m : ℕ} (O : Fin r → Fin m → ℚ) (n : Fin r → ℕ) (w : Fin m → ℚ) :
    dotVec (lamV O n) w = ∑ i, (n i : ℚ) * dotVec (O i) w := by
  rw [dotVec_eq]
  simp only [lamV_eq, dotVec_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

theorem dot_lam_rho {r m : ℕ} (O : Fin r → Fin m → ℚ) (n : Fin r → ℕ) (α : Fin m → ℚ) :
    dotVec (fun t => lamV O n t + rhoV O t) α =
      dotVec (rhoV O) α + ∑ i, (n i : ℚ) * dotVec (O i) α := by
  rw [dot_add_left, dot_lam_left, add_comm]

theorem cas_eq {r m : ℕ} (O : Fin r → Fin m → ℚ) (n : Fin r → ℕ) :
    dotVec (lamV O n) (fun t => lamV O n t + 2 * rhoV O t) =
      ∑ i, (n i : ℚ) * (∑ j, (n j : ℚ) * dotVec (O j) (O i) + 2 * dotVec (O i) (rhoV O)) := by
  rw [dot_lam_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_add_right (O i) (lamV O n) (fun t => 2 * rhoV O t), dot_smul_right,
    dot_comm (O i) (lamV O n), dot_lam_left]

theorem list_prod_mono {β : Type} (l : List β) (f g : β → ℚ)
    (h : ∀ a ∈ l, 0 ≤ f a ∧ f a ≤ g a) :
    0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg ha.1 hl.1, mul_le_mul ha.2 hl.2 hl.1 (ha.1.trans ha.2)⟩

theorem weyl_mono {r m : ℕ} (R : List (Fin m → ℚ)) (O : Fin r → Fin m → ℚ)
    (h1 : ∀ α ∈ R, 0 < dotVec (rhoV O) α) (h2 : ∀ α ∈ R, ∀ i, 0 ≤ dotVec (O i) α)
    (n n' : Fin r → ℕ) (hn : ∀ i, n i ≤ n' i) :
    0 ≤ weylDim R O n ∧ weylDim R O n ≤ weylDim R O n' := by
  rw [weylDim_eq, weylDim_eq]
  apply list_prod_mono
  intro α hα
  rw [dot_lam_rho, dot_lam_rho]
  have hρ := h1 α hα
  have hs : 0 ≤ ∑ i, (n i : ℚ) * dotVec (O i) α :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h2 α hα i)
  have hs' : ∑ i, (n i : ℚ) * dotVec (O i) α ≤ ∑ i, (n' i : ℚ) * dotVec (O i) α :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn i)) (h2 α hα i)
  constructor
  · exact div_nonneg (by linarith) hρ.le
  · exact div_le_div_of_nonneg_right (by linarith) hρ.le

theorem cas_mono {r m : ℕ} (O : Fin r → Fin m → ℚ) (h3 : ∀ i j, 0 ≤ dotVec (O i) (O j))
    (h4 : ∀ i, 0 ≤ dotVec (O i) (rhoV O)) (n n' : Fin r → ℕ) (hn : ∀ i, n i ≤ n' i) :
    0 ≤ dotVec (lamV O n) (fun t => lamV O n t + 2 * rhoV O t) ∧
      dotVec (lamV O n) (fun t => lamV O n t + 2 * rhoV O t) ≤
        dotVec (lamV O n') (fun t => lamV O n' t + 2 * rhoV O t) := by
  rw [cas_eq, cas_eq]
  have hG : ∀ i, 0 ≤ ∑ j, (n j : ℚ) * dotVec (O j) (O i) + 2 * dotVec (O i) (rhoV O) ∧
      ∑ j, (n j : ℚ) * dotVec (O j) (O i) + 2 * dotVec (O i) (rhoV O) ≤
        ∑ j, (n' j : ℚ) * dotVec (O j) (O i) + 2 * dotVec (O i) (rhoV O) := by
    intro i
    have a0 : 0 ≤ ∑ j, (n j : ℚ) * dotVec (O j) (O i) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (h3 j i)
    have a1 : ∑ j, (n j : ℚ) * dotVec (O j) (O i) ≤ ∑ j, (n' j : ℚ) * dotVec (O j) (O i) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn j)) (h3 j i)
    have a2 := h4 i
    constructor
    · linarith
    · linarith
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hG i).1
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul (Nat.cast_le.2 (hn i)) (hG i).2 (hG i).1 (Nat.cast_nonneg _)

theorem idx_mono {r m : ℕ} (R : List (Fin m → ℚ)) (O : Fin r → Fin m → ℚ) (D : ℚ) (hD : 0 < D)
    (h1 : ∀ α ∈ R, 0 < dotVec (rhoV O) α) (h2 : ∀ α ∈ R, ∀ i, 0 ≤ dotVec (O i) α)
    (h3 : ∀ i j, 0 ≤ dotVec (O i) (O j)) (h4 : ∀ i, 0 ≤ dotVec (O i) (rhoV O))
    (n n' : Fin r → ℕ) (hn : ∀ i, n i ≤ n' i) :
    0 ≤ dynkinIdxSU R O D n ∧ dynkinIdxSU R O D n ≤ dynkinIdxSU R O D n' := by
  rw [idx_eq, idx_eq]
  obtain ⟨w0, w1⟩ := weyl_mono R O h1 h2 n n' hn
  obtain ⟨q0, q1⟩ := cas_mono O h3 h4 n n' hn
  have hw : weylDim R O n / D ≤ weylDim R O n' / D := div_le_div_of_nonneg_right w1 hD.le
  have hw0 : 0 ≤ weylDim R O n / D := div_nonneg w0 hD.le
  exact ⟨mul_nonneg hw0 q0, mul_le_mul hw q1 q0 (hw0.trans hw)⟩

theorem idx_zero {r m : ℕ} (R : List (Fin m → ℚ)) (O : Fin r → Fin m → ℚ) (D : ℚ) :
    dynkinIdxSU R O D (0 : Fin r → ℕ) = 0 := by
  rw [idx_eq, dot_lam_left]
  simp

theorem e7h1 : ∀ α ∈ e7PosRoots, 0 < dotVec (rhoV e7Omegas) α := by
  decide +kernel

theorem e7h2 : ∀ α ∈ e7PosRoots, ∀ i, 0 ≤ dotVec (e7Omegas i) α := by
  decide +kernel

theorem e7h3 : ∀ i j, 0 ≤ dotVec (e7Omegas i) (e7Omegas j) := by
  decide +kernel

theorem e7h4 : ∀ i, 0 ≤ dotVec (e7Omegas i) (rhoV e7Omegas) := by
  decide +kernel

theorem e7_mono (n n' : Fin 7 → ℕ) (hn : ∀ i, n i ≤ n' i) :
    0 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 n ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n' :=
  idx_mono e7PosRoots e7Omegas 133 (by norm_num) e7h1 e7h2 e7h3 e7h4 n n' hn

theorem fundWt_le {r : ℕ} (i : Fin r) (n : Fin r → ℕ) (hi : n i ≠ 0) :
    ∀ j, fundWt i j ≤ n j := by
  intro j
  unfold fundWt
  split_ifs with h
  · subst h
    omega
  · exact Nat.zero_le _

theorem e7_fund_le (i : Fin 7) (n : Fin 7 → ℕ) (hi : n i ≠ 0) :
    (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i ≤
      dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  rw [← num_e7idx i]
  exact (e7_mono _ n (fundWt_le i n hi)).2

theorem e7vals12 : ∀ i : Fin 7, (12 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i := by
  decide +kernel

theorem e7_ge12 (n : Fin 7 → ℕ) (hn : n ≠ 0) : 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (funext h)
  exact (e7vals12 i).trans (e7_fund_le i n hi)

theorem e7_ge36 (n : Fin 7 → ℕ) (hn : n ≠ 0) (hp : (n 1 + n 4 + n 6) % 2 = 0) :
    36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n := by
  have f : ∀ i : Fin 7, n i ≠ 0 →
      (36 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i →
        36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n :=
    fun i hi hv => hv.trans (e7_fund_le i n hi)
  by_cases h0 : n 0 = 0
  swap
  · exact f 0 h0 (by decide +kernel)
  by_cases h1 : n 1 = 0
  swap
  · exact f 1 h1 (by decide +kernel)
  by_cases h2 : n 2 = 0
  swap
  · exact f 2 h2 (by decide +kernel)
  by_cases h3 : n 3 = 0
  swap
  · exact f 3 h3 (by decide +kernel)
  by_cases h4 : n 4 = 0
  swap
  · exact f 4 h4 (by decide +kernel)
  by_cases h5 : n 5 = 0
  swap
  · exact f 5 h5 (by decide +kernel)
  have h6 : 2 ≤ n 6 := by
    have hne : n 6 ≠ 0 := by
      intro h6
      apply hn
      funext j
      fin_cases j <;> assumption
    omega
  have hle : ∀ j, (fun j : Fin 7 => if j = 6 then 2 else 0) j ≤ n j := by
    intro j
    dsimp only
    split_ifs with h
    · subst h
      exact h6
    · exact Nat.zero_le _
  have := (e7_mono _ n hle).2
  rw [num_e7two] at this
  linarith

theorem dsum_C {r : ℕ} (d : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ)
    (hadd : ∀ x y, I (x + y) = I x + I y)
    (hmul : ∀ x y, I (x * y) = MvPolynomial.eval d y * I x + MvPolynomial.eval d x * I y)
    (a : ℤ) : I (MvPolynomial.C a) = 0 := by
  have h1 : I 1 = 0 := by
    have := hmul 1 1
    simp only [mul_one, map_one, one_mul] at this
    linarith
  let F : MvPolynomial (Fin r) ℤ →+ ℤ := AddMonoidHom.mk' I hadd
  have hF : ∀ x, F x = I x := fun _ => rfl
  have e : (MvPolynomial.C a : MvPolynomial (Fin r) ℤ) = a • (1 : MvPolynomial (Fin r) ℤ) := by
    rw [zsmul_one, eq_intCast]
  rw [← hF, e, map_zsmul, hF, h1, smul_zero]

theorem deriv_dvd {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ) (g : ℤ)
    (hI : isDynkinDerivation d idx I) (hg : ∀ i, g ∣ idx i) (p : MvPolynomial (Fin r) ℤ) :
    g ∣ I p := by
  obtain ⟨hadd, hmul, hX⟩ := hI
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [dsum_C d I hadd hmul a]
    exact dvd_zero g
  | add p q hp hq =>
    rw [hadd]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [hmul, hX]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right (hg i) _)

theorem deriv_formula {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ)
    (hI : isDynkinDerivation d idx I) (p : MvPolynomial (Fin r) ℤ) :
    I p = ∑ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p) := by
  obtain ⟨hadd, hmul, hX⟩ := hI
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [dsum_C d I hadd hmul a]
    simp [MvPolynomial.pderiv_C]
  | add p q hp hq =>
    rw [hadd, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p j hp =>
    rw [hmul, hX, hp]
    have hD : ∀ i, MvPolynomial.eval d
        (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin r) ℤ)) =
          if i = j then 1 else 0 := by
      intro i
      by_cases h : i = j
      · subst h
        simp
      · rw [if_neg h, MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero]
    have e1 : ∀ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
        d j * (idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p)) +
          (if i = j then idx i * MvPolynomial.eval d p else 0) := by
      intro i
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hD, MvPolynomial.eval_X]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, MvPolynomial.eval_X]
    ring

theorem e6_selfdual (I : MvPolynomial (Fin 6) ℤ → ℤ)
    (hI : isDynkinDerivation ![27, 78, 351, 2925, 351, 27] ![6, 24, 150, 1800, 150, 6] I) :
    ∀ p : MvPolynomial (Fin 6) ℤ, dualE6 p = p → (12 : ℤ) ∣ I p := by
  intro p hp
  have hp' : MvPolynomial.rename (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) p = p := hp
  have hσ : Function.Injective (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) := by decide
  have hdσ : (![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ) ∘ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) =
      ![27, 78, 351, 2925, 351, 27] := by
    funext i
    fin_cases i <;> rfl
  have key : ∀ i : Fin 6, MvPolynomial.eval (![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ)
      (MvPolynomial.pderiv ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) i) p) =
        MvPolynomial.eval (![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ) (MvPolynomial.pderiv i p) := by
    intro i
    conv_lhs => rw [← hp']
    rw [MvPolynomial.pderiv_rename hσ, MvPolynomial.eval_rename, hdσ]
  obtain ⟨E, hE⟩ : ∃ E : Fin 6 → ℤ, ∀ i, MvPolynomial.eval
      (![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ) (MvPolynomial.pderiv i p) = E i :=
    ⟨_, fun i => rfl⟩
  have k0 : E 5 = E 0 := by
    rw [← hE, ← hE]
    exact key 0
  have k2 : E 4 = E 2 := by
    rw [← hE, ← hE]
    exact key 2
  rw [deriv_formula _ _ I hI p, Fin.sum_univ_six]
  simp only [hE]
  show (12 : ℤ) ∣ 6 * E 0 + 24 * E 1 + 150 * E 2 + 1800 * E 3 + 150 * E 4 + 6 * E 5
  rw [k0, k2]
  exact ⟨E 0 + 2 * E 1 + 25 * E 2 + 150 * E 3, by ring⟩

def P12 (x : ℚ) : Prop := x = 0 ∨ 12 ≤ x

theorem P12_add {x y : ℚ} (hx : P12 x) (hy : P12 y) : P12 (x + y) := by
  rcases hx with rfl | hx
  · simpa using hy
  · right
    rcases hy with rfl | hy
    · linarith
    · linarith

theorem P12_sum {β : Type} (l : List β) (f : β → ℚ) (h : ∀ a ∈ l, P12 (f a)) :
    P12 (l.map f).sum := by
  induction l with
  | nil =>
    left
    simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact P12_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem P12_I (v : Fin 7 → ℕ) : P12 (dynkinIdxSU e7PosRoots e7Omegas 133 v) := by
  by_cases hv : v = 0
  · left
    rw [hv]
    exact idx_zero _ _ _
  · right
    exact e7_ge12 v hv

theorem P12_half (v : Fin 7 → ℕ) (hp : (v 1 + v 4 + v 6) % 2 = 0) :
    P12 (dynkinIdxSU e7PosRoots e7Omegas 133 v / 2) := by
  by_cases hv : v = 0
  · left
    rw [hv, idx_zero]
    simp
  · right
    have := e7_ge36 v hv hp
    linarith

theorem not_six (S : ℚ) (k : ℤ) (hS : P12 S) (h : ((6 : ℤ) : ℚ) = (k : ℚ) * S) : False := by
  push_cast at h
  rcases hS with rfl | hS
  · simp at h
  · rcases le_or_gt k 0 with hk | hk
    · have hk' : (k : ℚ) ≤ 0 := by exact_mod_cast hk
      nlinarith
    · have hk1 : (1 : ℤ) ≤ k := by omega
      have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk1
      nlinarith

theorem not_classical6 : ¬ isClassicalE7 6 := by
  rintro (⟨k, L, h⟩ | ⟨k, Lo, Ls, hpar, h⟩)
  · exact not_six _ k (P12_sum L _ fun v _ => P12_I v) h
  · exact not_six _ k (P12_add (P12_sum Lo _ fun v hv => P12_half v (hpar v hv))
      (P12_sum Ls _ fun v _ => P12_I v)) h

theorem e7v0 : dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt 0) = 36 :=
  (num_e7idx 0).trans rfl

theorem e7v6 : dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt 6) = 12 :=
  (num_e7idx 6).trans rfl

theorem par0 : (fundWt (0 : Fin 7) 1 + fundWt (0 : Fin 7) 4 + fundWt (0 : Fin 7) 6) % 2 = 0 := by
  decide

theorem classical_nat (k : ℤ) (M : ℕ) (hM : 2 ≤ M) : isClassicalE7 (k * (6 * (M : ℤ))) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 3 * a + 2 * b = M :=
    ⟨M % 2, (M - 3 * (M % 2)) / 2, by omega⟩
  right
  refine ⟨k, List.replicate a (fundWt 0), List.replicate b (fundWt 6), ?_, ?_⟩
  · intro n hn
    rw [List.eq_of_mem_replicate hn]
    exact par0
  · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, e7v0, e7v6]
    have hab' : (M : ℚ) = 3 * a + 2 * b := by exact_mod_cast hab.symm
    push_cast
    rw [hab']
    ring

theorem classical_mult (m : ℤ) (hm : 2 ≤ |m|) : isClassicalE7 (6 * m) := by
  rw [Int.abs_eq_natAbs] at hm
  have hM : 2 ≤ m.natAbs := by exact_mod_cast hm
  rcases Int.natAbs_eq m with h | h
  · have e : (6 : ℤ) * m = 1 * (6 * (m.natAbs : ℤ)) := by
      rw [← h]
      ring
    rw [e]
    exact classical_nat 1 _ hM
  · have e : (6 : ℤ) * m = -1 * (6 * (m.natAbs : ℤ)) := by
      conv_lhs => rw [h]
      ring
    rw [e]
    exact classical_nat (-1) _ hM

theorem c18 : isClassicalE7 18 := by
  right
  refine ⟨1, [fundWt 0], [], ?_, ?_⟩
  · intro n hn
    rw [List.mem_singleton] at hn
    rw [hn]
    exact par0
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e7v0]
    norm_num

theorem c12 : isClassicalE7 12 := by
  left
  refine ⟨1, [fundWt 6], ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e7v6]
  norm_num

theorem vc6 : isVirtuallyClassicalE7 6 := by
  show (6 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x}
  have e : (6 : ℤ) = 18 - 12 := by norm_num
  rw [e]
  exact sub_mem (AddSubgroup.subset_closure c18) (AddSubgroup.subset_closure c12)

theorem vc_all (c : ℤ) (hc : (6 : ℤ) ∣ c) : isVirtuallyClassicalE7 c := by
  obtain ⟨m, rfl⟩ := hc
  show (6 : ℤ) * m ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x}
  have h := zsmul_mem (vc6 : (6 : ℤ) ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x}) m
  rw [smul_eq_mul, mul_comm] at h
  exact h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_370354.main :=
  ⟨⟨Sol.num_len, Sol.num_f4pair, Sol.num_e6pair, Sol.num_e7pair, Sol.num_e8pair, Sol.num_f4idx,
      Sol.num_e6idx, Sol.num_e7idx, Sol.num_e7two, Sol.num_e8idx⟩,
    ⟨fun d idx I g hI hg p => Sol.deriv_dvd d idx I g hI hg p, Sol.e6_selfdual⟩,
    ⟨Sol.e7_ge12, Sol.e7_ge36⟩,
    ⟨⟨Sol.vc6, Sol.not_classical6⟩, Sol.vc_all, Sol.classical_mult⟩⟩
