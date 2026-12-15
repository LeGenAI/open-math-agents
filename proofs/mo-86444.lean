import OMAStatements.S_mo_86444

namespace BrandtProof

open OMA.S_mo_86444
open Matrix

variable {h l : ℕ} {w : Fin h → ℝ} {A : Matrix (Fin h) (Fin h) ℝ}

noncomputable def P (w x y : Fin h → ℝ) : ℝ :=
  ∑ i, (w i)⁻¹ * x i * y i

lemma psym (w x y : Fin h → ℝ) : P w x y = P w y x := by
  unfold P
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma padd (w x y z : Fin h → ℝ) : P w (x + y) z = P w x z + P w y z := by
  simp only [P, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma psub (w x y z : Fin h → ℝ) : P w (x - y) z = P w x z - P w y z := by
  simp only [P, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma pscale (w : Fin h → ℝ) (c : ℝ) (x y : Fin h → ℝ) :
    P w (c • x) y = c * P w x y := by
  simp only [P, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma paddR (w x y z : Fin h → ℝ) : P w x (y + z) = P w x y + P w x z := by
  rw [psym, padd, psym w y x, psym w z x]

lemma psubR (w x y z : Fin h → ℝ) : P w x (y - z) = P w x y - P w x z := by
  rw [psym, psub, psym w y x, psym w z x]

lemma pscaleR (w x : Fin h → ℝ) (c : ℝ) (y : Fin h → ℝ) :
    P w x (c • y) = c * P w x y := by
  rw [psym, pscale, psym w y x]

lemma term_nonneg (hw : ∀ i, 0 < w i) (x : Fin h → ℝ) (i : Fin h) :
    0 ≤ (w i)⁻¹ * x i * x i := by
  rw [mul_assoc, ← sq]
  exact mul_nonneg (inv_pos.mpr (hw i)).le (sq_nonneg _)

lemma pnonneg (hw : ∀ i, 0 < w i) (x : Fin h → ℝ) : 0 ≤ P w x x := by
  unfold P
  exact Finset.sum_nonneg fun i _ => term_nonneg hw x i

lemma self_adjoint
    (hb : ∀ i j, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) (x y : Fin h → ℝ) :
    P w x (A *ᵥ y) = P w y (A *ᵥ x) := by
  simp only [P, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ((w i)⁻¹ * A i j) * (x i * y j) := by ring
    _ = _ := by rw [hb i j]; ring

lemma root_weight {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
  rw [← sq, inv_pow, Real.sq_sqrt ha.le]

lemma weighted_rayleigh (hw : ∀ i, 0 < w i)
    (hs : ∀ v : Fin h → ℝ, (∑ i, (Real.sqrt (w i))⁻¹ * v i = 0) →
      |∑ i, ∑ j, v i * symmBrandt w A i j * v j| ≤
        2 * Real.sqrt (l : ℝ) * ∑ i, (v i) ^ 2)
    (x : Fin h → ℝ) (hx : P w 1 x = 0) :
    |P w x (A *ᵥ x)| ≤ 2 * Real.sqrt (l : ℝ) * P w x x := by
  let v := fun i => (Real.sqrt (w i))⁻¹ * x i
  have hv : ∑ i, (Real.sqrt (w i))⁻¹ * v i = 0 := by
    rw [← hx]
    unfold P
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v, Pi.one_apply]
    rw [← mul_assoc, root_weight (hw i), mul_one]
  have hvq : ∑ i, (v i) ^ 2 = P w x x := by
    unfold P
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [mul_pow, sq ((Real.sqrt (w i))⁻¹), root_weight (hw i), sq, mul_assoc]
  have hva : (∑ i, ∑ j, v i * symmBrandt w A i j * v j) = P w x (A *ᵥ x) := by
    simp only [P, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [v, symmBrandt, Matrix.of_apply]
    calc
      _ = ((Real.sqrt (w i))⁻¹ * (Real.sqrt (w i))⁻¹) *
          (Real.sqrt (w j) * (Real.sqrt (w j))⁻¹) * x i * (A i j * x j) := by ring
      _ = _ := by
        rw [root_weight (hw i), mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw j)).ne', mul_one]
  rw [← hva, ← hvq]
  exact hs v hv

structure Setup (l : ℕ) (w : Fin h → ℝ) (A : Matrix (Fin h) (Fin h) ℝ) : Prop where
  large : 2 ≤ (l : ℝ)
  pos : ∀ i, 0 < w i
  regular : A *ᵥ (1 : Fin h → ℝ) = ((l : ℝ) + 1) • (1 : Fin h → ℝ)
  adj : ∀ x y, P w x (A *ᵥ y) = P w y (A *ᵥ x)
  ray : ∀ x, P w 1 x = 0 → |P w x (A *ᵥ x)| ≤ 2 * Real.sqrt (l : ℝ) * P w x x

lemma lpos (G : Setup l w A) : 0 < (l : ℝ) := by linarith only [G.large]

lemma preserves (G : Setup l w A) {x : Fin h → ℝ} (hx : P w 1 x = 0) :
    P w 1 (A *ᵥ x) = 0 := by
  rw [G.adj, G.regular, pscaleR, psym w x 1, hx, mul_zero]

lemma mixed (G : Setup l w A) {x y : Fin h → ℝ}
    (hx : P w 1 x = 0) (hy : P w 1 y = 0) :
    P w x (A *ᵥ y) ≤ Real.sqrt (l : ℝ) * (P w x x + P w y y) := by
  have hp := (abs_le.mp (G.ray (x + y) (by rw [paddR, hx, hy, add_zero]))).2
  have hm := (abs_le.mp (G.ray (x - y) (by rw [psubR, hx, hy, sub_zero]))).1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, padd, paddR, psub, psubR,
    G.adj y x] at hp hm
  linarith only [hp, hm]

lemma weighted_mixed (G : Setup l w A) {x y : Fin h → ℝ}
    (hx : P w 1 x = 0) (hy : P w 1 y = 0) (a b : ℝ) :
    a * b * P w x (A *ᵥ y) ≤ a ^ 2 * P w x x + b ^ 2 * (l : ℝ) * P w y y := by
  let r := Real.sqrt (l : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (lpos G)
  have hr2 : r ^ 2 = (l : ℝ) := Real.sq_sqrt (lpos G).le
  have H := mixed G (x := a • x) (y := (b * r) • y)
    (by rw [pscaleR, hx, mul_zero]) (by rw [pscaleR, hy, mul_zero])
  simp only [Matrix.mulVec_smul, pscale, pscaleR] at H
  refine le_of_mul_le_mul_left ?_ hr
  calc
    _ = b * r * (a * P w x (A *ᵥ y)) := by ring
    _ ≤ r * (a * (a * P w x x) + b * r * (b * r * P w y y)) := H
    _ = r * (a ^ 2 * P w x x + b ^ 2 * r ^ 2 * P w y y) := by ring
    _ = _ := by rw [hr2]

noncomputable def X (l : ℕ) (A : Matrix (Fin h) (Fin h) ℝ) (v : Fin h → ℝ)
    (n : ℕ) : Fin h → ℝ := cyclicIsogenyMat l A n *ᵥ v

lemma X_one (l : ℕ) (A : Matrix (Fin h) (Fin h) ℝ) (v : Fin h → ℝ) :
    X l A v 1 = A *ᵥ v := by
  rw [X, cyclicIsogenyMat]

lemma X_two (l : ℕ) (A : Matrix (Fin h) (Fin h) ℝ) (v : Fin h → ℝ) :
    X l A v 2 = A *ᵥ (A *ᵥ v) - ((l : ℝ) + 1) • v := by
  rw [X, cyclicIsogenyMat, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]

lemma recurrence (l : ℕ) (A : Matrix (Fin h) (Fin h) ℝ) (v : Fin h → ℝ) (n : ℕ) :
    X l A v (n + 3) = A *ᵥ X l A v (n + 2) - (l : ℝ) • X l A v (n + 1) := by
  unfold X
  rw [cyclicIsogenyMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

lemma rows_pair (G : Setup l w A) (n : ℕ) :
    X l A 1 (n + 1) = ((l : ℝ) ^ n * ((l : ℝ) + 1)) • (1 : Fin h → ℝ) ∧
    X l A 1 (n + 2) = ((l : ℝ) ^ (n + 1) * ((l : ℝ) + 1)) • (1 : Fin h → ℝ) := by
  induction n with
  | zero =>
    change X l A 1 1 = ((l : ℝ) ^ 0 * ((l : ℝ) + 1)) • (1 : Fin h → ℝ) ∧
      X l A 1 2 = ((l : ℝ) ^ 1 * ((l : ℝ) + 1)) • (1 : Fin h → ℝ)
    constructor
    · rw [X_one, G.regular, pow_zero, one_mul]
    · rw [X_two, G.regular, Matrix.mulVec_smul, G.regular]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change X l A 1 (n + 3) = ((l : ℝ) ^ (n + 2) * ((l : ℝ) + 1)) • (1 : Fin h → ℝ)
    rw [recurrence, ih.1, ih.2, Matrix.mulVec_smul, G.regular]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    rw [pow_succ _ (n + 1), pow_succ _ n]
    ring

lemma rows (G : Setup l w A) (k : ℕ) (hk : 1 ≤ k) (i : Fin h) :
    ∑ j, cyclicIsogenyMat l A k i j = (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by
  cases k with
  | zero => omega
  | succ n =>
    have H := congrFun (rows_pair G n).1 i
    change ∑ j, cyclicIsogenyMat l A (n + 1) i j = (l : ℝ) ^ n * ((l : ℝ) + 1)
    simpa only [X, Matrix.mulVec_apply_eq_sum, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one] using H

lemma centered_pair (G : Setup l w A) {v : Fin h → ℝ} (hv : P w 1 v = 0) (n : ℕ) :
    P w 1 (X l A v (n + 1)) = 0 ∧ P w 1 (X l A v (n + 2)) = 0 := by
  induction n with
  | zero =>
    change P w 1 (X l A v 1) = 0 ∧ P w 1 (X l A v 2) = 0
    constructor
    · rw [X_one]
      exact preserves G hv
    · rw [X_two, psubR, pscaleR, hv, preserves G (preserves G hv), mul_zero, sub_zero]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change P w 1 (X l A v (n + 3)) = 0
    rw [recurrence, psubR, pscaleR, preserves G ih.2, ih.1, mul_zero, sub_zero]

noncomputable def energy (l : ℕ) (w : Fin h → ℝ) (A : Matrix (Fin h) (Fin h) ℝ)
    (x y : Fin h → ℝ) : ℝ :=
  P w x x + (l : ℝ) * P w y y - P w x (A *ᵥ y)

lemma energy_step (G : Setup l w A) (x y : Fin h → ℝ) (c : ℝ) :
    energy l w A (A *ᵥ x - c • y) x =
      (l : ℝ) * P w x x - c * P w x (A *ᵥ y) + c ^ 2 * P w y y := by
  simp only [energy, psub, psubR, pscale, pscaleR]
  rw [psym w (A *ᵥ x) y, G.adj y x]
  ring

lemma energy_bound (G : Setup l w A) (v : Fin h → ℝ) (n : ℕ) :
    energy l w A (X l A v (n + 2)) (X l A v (n + 1)) ≤
      4 * (l : ℝ) ^ (n + 2) * P w v v := by
  induction n with
  | zero =>
    change energy l w A (X l A v 2) (X l A v 1) ≤ 4 * (l : ℝ) ^ 2 * P w v v
    rw [X_two, X_one, energy_step G]
    have H : ((l : ℝ) + 1) ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by
      linarith only [G.large, sq_nonneg ((l : ℝ) - 2)]
    linarith only [pnonneg G.pos (A *ᵥ v), mul_le_mul_of_nonneg_right H (pnonneg G.pos v)]
  | succ n ih =>
    change energy l w A (X l A v (n + 3)) (X l A v (n + 2)) ≤
      4 * (l : ℝ) ^ (n + 3) * P w v v
    rw [recurrence, energy_step G, pow_succ _ (n + 2)]
    unfold energy at ih
    linarith only [mul_le_mul_of_nonneg_left ih (lpos G).le]

lemma advance {t L B u z m : ℝ} (ht : 0 < t) (hL : 0 < L)
    (he : u + L * z - m ≤ 4 * (B * L))
    (hm : t * (t + 1) * m ≤ t ^ 2 * u + (t + 1) ^ 2 * L * z)
    (hz : z ≤ (2 * t) ^ 2 * B) :
    u ≤ (2 * (t + 1)) ^ 2 * (B * L) := by
  have ht1 : 0 < t + 1 := by linarith
  refine le_of_mul_le_mul_left ?_ ht
  linarith only [hm, mul_le_mul_of_nonneg_left he (mul_pos ht ht1).le,
    mul_le_mul_of_nonneg_left hz (mul_pos ht1 hL).le]

lemma norm_bound (G : Setup l w A) {v : Fin h → ℝ} (hv : P w 1 v = 0) (n : ℕ) :
    P w (X l A v (n + 1)) (X l A v (n + 1)) ≤
      (2 * ((n : ℝ) + 1)) ^ 2 * ((l : ℝ) ^ (n + 1) * P w v v) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    change P w (X l A v 1) (X l A v 1) ≤
      (2 * ((0 : ℝ) + 1)) ^ 2 * ((l : ℝ) ^ 1 * P w v v)
    rw [X_one, zero_add, pow_one]
    linarith only [weighted_mixed G (preserves G hv) hv 1 2]
  | succ n ih =>
    have hc := centered_pair G hv n
    have he := energy_bound G v n
    unfold energy at he
    rw [pow_succ _ (n + 1), mul_assoc (4 : ℝ), mul_right_comm ((l : ℝ) ^ (n + 1))] at he
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have H := advance hn (lpos G) he
      (weighted_mixed G hc.2 hc.1 ((n : ℝ) + 1) ((n : ℝ) + 1 + 1)) ih
    rw [Nat.cast_succ]
    change P w (X l A v (n + 2)) (X l A v (n + 2)) ≤
      (2 * ((n : ℝ) + 1 + 1)) ^ 2 * ((l : ℝ) ^ (n + 2) * P w v v)
    rw [pow_succ _ (n + 1), mul_right_comm ((l : ℝ) ^ (n + 1))]
    exact H

lemma mass_pos (hw : ∀ i, 0 < w i) (j : Fin h) : 0 < eichlerMass w := by
  unfold eichlerMass
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (hw i)) ⟨j, Finset.mem_univ j⟩

lemma stationary_pos (hw : ∀ i, 0 < w i) (j : Fin h) : 0 < eichlerStationary w j :=
  div_pos (inv_pos.mpr (hw j)) (mass_pos hw j)

lemma pdelta (w x : Fin h → ℝ) (j : Fin h) :
    P w x (Pi.single j 1) = (w j)⁻¹ * x j :=
  dotProduct_single_one (fun i => (w i)⁻¹ * x i) j

noncomputable def centered (w : Fin h → ℝ) (j : Fin h) : Fin h → ℝ :=
  Pi.single j 1 - eichlerStationary w j • (1 : Fin h → ℝ)

lemma centered_zero (hw : ∀ i, 0 < w i) (j : Fin h) : P w 1 (centered w j) = 0 := by
  have H : P w 1 1 = eichlerMass w := by
    simp only [P, eichlerMass, Pi.one_apply, mul_one]
  rw [centered, psubR, pdelta, Pi.one_apply, mul_one, pscaleR, H,
    eichlerStationary, div_mul_cancel₀ _ (mass_pos hw j).ne', sub_self]

lemma centered_bound (hw : ∀ i, 0 < w i) (j : Fin h) :
    P w (centered w j) (centered w j) ≤ (w j)⁻¹ := by
  calc
    _ = P w (centered w j) (Pi.single j 1) := by
      have H : P w (centered w j) 1 = 0 := by rw [psym, centered_zero hw]
      change P w (centered w j) (Pi.single j 1 - eichlerStationary w j • (1 : Fin h → ℝ)) = _
      rw [psubR, pscaleR, H, mul_zero, sub_zero]
    _ ≤ _ := by
      rw [pdelta, centered, Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul,
        Pi.one_apply, mul_one]
      linarith only [mul_pos (inv_pos.mpr (hw j)) (stationary_pos hw j)]

lemma coordinate (hw : ∀ i, 0 < w i) (x : Fin h → ℝ) (i : Fin h) :
    x i ^ 2 ≤ w i * P w x x := by
  apply (inv_mul_le_iff₀ (hw i)).mp
  rw [sq, ← mul_assoc]
  unfold P
  exact Finset.single_le_sum (fun a _ => term_nonneg hw x a) (Finset.mem_univ i)

lemma entry_bound (G : Setup l w A) (k : ℕ) (hk : 1 ≤ k) (i j : Fin h) :
    |X l A (centered w j) k i| ≤
      Real.sqrt (w i / w j) * (2 * (k : ℝ) * Real.sqrt (l : ℝ) ^ k) := by
  have H : P w (X l A (centered w j) k) (X l A (centered w j) k) ≤
      (2 * (k : ℝ)) ^ 2 * ((l : ℝ) ^ k * P w (centered w j) (centered w j)) := by
    cases k with
    | zero => omega
    | succ n =>
      rw [Nat.cast_succ]
      exact norm_bound G (centered_zero G.pos j) n
  have hL := lpos G
  have hratio := div_pos (G.pos i) (G.pos j)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ w i * P w (X l A (centered w j) k) (X l A (centered w j) k) :=
      coordinate G.pos _ i
    _ ≤ w i * ((2 * (k : ℝ)) ^ 2 * ((l : ℝ) ^ k * (w j)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (H.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (centered_bound G.pos j) (pow_pos hL k).le)
          (sq_nonneg _))) (G.pos i).le
    _ = _ := by
      rw [mul_pow (Real.sqrt (w i / w j)), Real.sq_sqrt hratio.le,
        mul_pow (2 * (k : ℝ)) (Real.sqrt (l : ℝ) ^ k),
        pow_right_comm (Real.sqrt (l : ℝ)) k 2, Real.sq_sqrt hL.le, div_eq_mul_inv]
      ring

lemma discrepancy (G : Setup l w A) (k : ℕ) (hk : 1 ≤ k) (i j : Fin h) :
    |cyclicIsogenyMat l A k i j - (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) *
        eichlerStationary w j| ≤
      Real.sqrt (w i / w j) * (2 * (k : ℝ) * Real.sqrt (l : ℝ) ^ k) := by
  have H := entry_bound G k hk i j
  have hr : (cyclicIsogenyMat l A k *ᵥ (1 : Fin h → ℝ)) i =
      (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by
    simp only [Matrix.mulVec_apply_eq_sum, Pi.one_apply, mul_one, rows G k hk i]
  rw [X, centered, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_smul,
    Pi.sub_apply, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hr,
    mul_comm (eichlerStationary w j)] at H
  exact H

lemma distribution (G : Setup l w A) (k : ℕ) (hk : 1 ≤ k) (i j : Fin h) :
    |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
        eichlerStationary w j| ≤
      Real.sqrt (w i / w j) *
        (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1))) := by
  have hl := lpos G
  have hd : 0 < (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1) := by positivity
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (discrepancy G k hk i j) hd.le

lemma quadratic_growth {r : ℝ} (hr : 5 / 4 ≤ r) (k : ℕ) :
    (k : ℝ) ^ 2 + 64 ≤ 64 * r ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : 0 < r := by linarith only [hr]
    rw [Nat.cast_succ, pow_succ r k]
    linarith only [mul_le_mul_of_nonneg_right ih hpos.le,
      mul_le_mul_of_nonneg_right hr (show 0 ≤ (k : ℝ) ^ 2 + 64 by positivity),
      sq_nonneg ((k : ℝ) - 4)]

lemma dominates {L c p : ℝ} (hL : 2 ≤ L) (hp : 0 < p) (k : ℕ) (hk : 1 ≤ k)
    (hbig : 128 * c / p < (k : ℝ)) :
    c * (2 * (k : ℝ) * Real.sqrt L ^ k) < L ^ (k - 1) * (L + 1) * p := by
  have hpos : 0 < L := by linarith only [hL]
  have hr : 5 / 4 ≤ Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le
    exact (show (5 / 4 : ℝ) ^ 2 ≤ 2 by norm_num).trans hL
  have hk' : 0 < (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have H : c * (2 * (k : ℝ)) < Real.sqrt L ^ k * p := by
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hbig) hk',
      mul_le_mul_of_nonneg_right (quadratic_growth hr k) hp.le, hp]
  calc
    _ = c * (2 * (k : ℝ)) * Real.sqrt L ^ k := by ring
    _ < Real.sqrt L ^ k * p * Real.sqrt L ^ k :=
      mul_lt_mul_of_pos_right H (pow_pos (Real.sqrt_pos.mpr hpos) k)
    _ = L ^ k * p := by
      rw [mul_right_comm, ← sq, pow_right_comm (Real.sqrt L) k 2, Real.sq_sqrt hpos.le]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      rw [mul_add, pow_sub_one_mul (by omega : k ≠ 0) L, mul_one]
      linarith only [pow_pos hpos (k - 1)]

open Filter

lemma eventually_positive (G : Setup l w A) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i j : Fin h, 0 < cyclicIsogenyMat l A k i j := by
  apply eventually_atTop.mp
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  obtain ⟨N, hN⟩ := exists_nat_gt (128 * Real.sqrt (w i / w j) / eichlerStationary w j)
  apply eventually_atTop.mpr
  refine ⟨N + 1, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr (by omega : N ≤ k)
  have H := dominates G.large (stationary_pos G.pos j) k hk1 (hN.trans_le hNk)
  have D := (abs_le.mp (discrepancy G k hk1 i j)).1
  linarith only [D, H]

theorem main_proof :
    ∀ (h l : ℕ), 2 ≤ l →
    ∀ (w : Fin h → ℝ), (∀ i : Fin h, 0 < w i) →
    ∀ (A : Matrix (Fin h) (Fin h) ℝ),
      (∀ i : Fin h, ∑ j : Fin h, A i j = (l : ℝ) + 1) →
      (∀ i j : Fin h, (w i)⁻¹ * A i j = (w j)⁻¹ * A j i) →
      (∀ v : Fin h → ℝ, (∑ i : Fin h, (Real.sqrt (w i))⁻¹ * v i = 0) →
        |∑ i : Fin h, ∑ j : Fin h, v i * symmBrandt w A i j * v j| ≤
          2 * Real.sqrt (l : ℝ) * ∑ i : Fin h, (v i) ^ 2) →
      (∀ k : ℕ, 1 ≤ k → ∀ i : Fin h,
        ∑ j : Fin h, cyclicIsogenyMat l A k i j = (l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ i j : Fin h,
        |cyclicIsogenyMat l A k i j / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)) -
            eichlerStationary w j| ≤
          Real.sqrt (w i / w j) *
            (2 * (k : ℝ) * (Real.sqrt (l : ℝ)) ^ k / ((l : ℝ) ^ (k - 1) * ((l : ℝ) + 1)))) ∧
      (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i j : Fin h, 0 < cyclicIsogenyMat l A k i j) := by
  intro h l hl w hw A ha hb hs
  have G : Setup l w A := by
    refine ⟨by exact_mod_cast hl, hw, ?_, self_adjoint hb, weighted_rayleigh hw hs⟩
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, ha i]
  exact ⟨rows G, distribution G, eventually_positive G⟩

end BrandtProof

theorem OMA.solution : type_of% @OMA.S_mo_86444.main := BrandtProof.main_proof
