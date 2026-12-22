import OMAStatements.S_mo_283498
import Mathlib

namespace Sol
open OMA.S_mo_283498
open Finset

/-! ## Bridge to Mathlib -/

theorem finSumAux_eq : ∀ (k n : Nat) (h : k ≤ n) (f : Fin n → Int),
    finSumAux k n h f = ∑ i : Fin k, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  | 0, n, h, f => by simp [finSumAux]
  | k + 1, n, h, f => by
      rw [finSumAux, finSumAux_eq k n _ f, Fin.sum_univ_castSucc]
      rfl

theorem finSum_eq {n : Nat} (f : Fin n → Int) : finSum f = ∑ i, f i :=
  finSumAux_eq n n (Nat.le_refl n) f

theorem skipIdx_eq {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i = p.succAbove i := by
  unfold skipIdx
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; exact h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.coe_castSucc]; omega)]; rfl

theorem sign_eq (k : Nat) : (if k % 2 = 0 then (1 : Int) else -1) = (-1) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]
  · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]

theorem matDet_eq : ∀ (n : Nat) (A : Fin n → Fin n → Int), matDet n A = (Matrix.of A).det
  | 0, A => by simp [matDet]
  | n + 1, A => by
      rw [matDet, finSum_eq, Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [matDet_eq n, sign_eq]
      have hm : Matrix.of (matMinor A 0 j) = (Matrix.of A).submatrix Fin.succ j.succAbove := by
        ext a b
        simp [matMinor, skipIdx_eq]
      rw [hm]
      rfl

theorem matVec_e {n : Nat} (M : Fin n → Fin n → Int) (j : Fin n) :
    matVec M (stdBasis j) = fun b => M b j := by
  funext b
  simp [matVec, finSum_eq, stdBasis]

/-! ## Part 1 -/

def Tv {n : Nat} (R : RankRing n) (a : Fin n) : Int := ∑ i, R.c a i i

theorem ringMul_apply {n : Nat} (R : RankRing n) (x y : Fin n → Int) (k : Fin n) :
    ringMul R x y k = ∑ i, ∑ j, x i * y j * R.c i j k := by
  simp only [ringMul, finSum_eq]

theorem ringMul_e {n : Nat} (R : RankRing n) (u : Fin n → Int) (m k : Fin n) :
    ringMul R u (stdBasis m) k = ∑ a, u a * R.c a m k := by
  simp [ringMul_apply, stdBasis]

theorem ringMul_basis {n : Nat} (R : RankRing n) (a b k : Fin n) :
    ringMul R (stdBasis a) (stdBasis b) k = R.c a b k := by
  simp [ringMul_apply, stdBasis]

theorem ringMul_lin2 {n : Nat} (R : RankRing n) (u v : Fin n → Int) (k : Fin n) :
    ringMul R u v k = ∑ m, ringMul R u (stdBasis m) k * v m := by
  simp only [ringMul_e]
  rw [ringMul_apply]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem ringTrace_eq {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    ringTrace R x = ∑ a, x a * Tv R a := by
  simp only [ringTrace, finSum_eq, ringMul_e, Tv, Finset.mul_sum]
  exact Finset.sum_comm

theorem gram_eq {n : Nat} (R : RankRing n) (a b : Fin n) :
    gramMatrix R a b = ∑ k, R.c a b k * Tv R k := by
  show ringTrace R (ringMul R (stdBasis a) (stdBasis b)) = _
  rw [ringTrace_eq]
  simp only [ringMul_basis]

theorem ringTrace_mul {n : Nat} (R : RankRing n) (u v : Fin n → Int) :
    ringTrace R (ringMul R u v) = ∑ a, ∑ b, u a * v b * gramMatrix R a b := by
  simp only [ringTrace_eq, ringMul_apply, gram_eq, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k _ => by ring))

def Lm {n : Nat} (R : RankRing n) (x : Fin n → Int) : Matrix (Fin n) (Fin n) Int :=
  Matrix.of fun k j => ringMul R x (stdBasis j) k

theorem trace_Lm {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    ringTrace R x = (Lm R x).trace := by
  simp [ringTrace, Lm, Matrix.trace, finSum_eq]

theorem trace_pres {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂) (x : Fin n → Int) :
    ringTrace R₁ x = ringTrace R₂ (matVec e.mat x) := by
  set M : Matrix (Fin n) (Fin n) Int := Matrix.of e.mat with hMdef
  have hcomm : M * Lm R₁ x = Lm R₂ (matVec e.mat x) * M := by
    ext k j
    calc (M * Lm R₁ x) k j = matVec e.mat (ringMul R₁ x (stdBasis j)) k := by
          simp [Matrix.mul_apply, Lm, M, matVec, finSum_eq]
      _ = ringMul R₂ (matVec e.mat x) (matVec e.mat (stdBasis j)) k := by rw [e.map_mul]
      _ = ∑ m, ringMul R₂ (matVec e.mat x) (stdBasis m) k * e.mat m j := by
          rw [ringMul_lin2, matVec_e]
      _ = (Lm R₂ (matVec e.mat x) * M) k j := by simp [Matrix.mul_apply, Lm, M]
  have hdet : M.det ≠ 0 := by rw [hMdef, ← matDet_eq]; exact e.det_ne_zero
  have h1 : (Lm R₁ x * (M.adjugate * M)).trace = M.det * (Lm R₁ x).trace := by
    rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have h2 : (Lm R₂ (matVec e.mat x) * (M * M.adjugate)).trace =
      M.det * (Lm R₂ (matVec e.mat x)).trace := by
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have h3 : (Lm R₁ x * (M.adjugate * M)).trace =
      (Lm R₂ (matVec e.mat x) * (M * M.adjugate)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  rw [trace_Lm, trace_Lm]
  apply mul_left_cancel₀ hdet
  rw [← h1, ← h2, h3]

theorem p1a :
    (∀ (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂),
      ringDisc R₁ = matDet n e.mat * matDet n e.mat * ringDisc R₂) := by
  intro n R₁ R₂ e
  have hG : Matrix.of (gramMatrix R₁) =
      Matrix.transpose (Matrix.of e.mat) * Matrix.of (gramMatrix R₂) * Matrix.of e.mat := by
    ext i j
    have hij : gramMatrix R₁ i j = ∑ a, ∑ b, e.mat a i * e.mat b j * gramMatrix R₂ a b := by
      show ringTrace R₁ (ringMul R₁ (stdBasis i) (stdBasis j)) = _
      rw [trace_pres e, e.map_mul, ringTrace_mul, matVec_e, matVec_e]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hij]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by ring))
  unfold ringDisc
  simp only [matDet_eq]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem p1b :
    (∀ (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂),
      (matDet n e.mat = 1 ∨ matDet n e.mat = -1) → ringDisc R₁ = ringDisc R₂) := by
  intro n R₁ R₂ e h
  rw [p1a n R₁ R₂ e]
  rcases h with h | h <;> rw [h] <;> ring

def wt {n : Nat} (k : Int) (i : Fin (n + 1)) : Int := if i.val = 0 then 1 else k

theorem c0_eq {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (j m : Fin (n + 1)) :
    R.c 0 j m = if m = j then 1 else 0 := by
  have h := R.one_mul j m
  rw [h1, finSum_eq] at h
  simpa [stdBasis] using h

theorem cZ_eq {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (i m : Fin (n + 1)) :
    R.c i 0 m = if m = i then 1 else 0 := by
  rw [R.c_comm, c0_eq R h1]

theorem cs_w {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int)
    (i j m : Fin (n + 1)) :
    contentStruct R k i j m * wt k m = wt k i * wt k j * R.c i j m := by
  by_cases hi : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi
    rw [c0_eq R h1]
    by_cases hmj : m = j
    · subst hmj; simp [contentStruct, wt]
    · simp [contentStruct, wt, hmj]
  · by_cases hj : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj
      rw [cZ_eq R h1]
      by_cases hmi : m = i
      · subst hmi; simp [contentStruct, wt, hi]
      · simp [contentStruct, wt, hi, hmi]
    · by_cases hm : m.val = 0
      · simp [contentStruct, wt, hi, hj, hm] <;> ring
      · simp [contentStruct, wt, hi, hj, hm] <;> ring

theorem cs_diag {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int)
    (m s : Fin (n + 1)) :
    contentStruct R k m s s = wt k m * R.c m s s := by
  by_cases hm : m.val = 0
  · obtain rfl : m = 0 := Fin.ext hm
    rw [c0_eq R h1]; simp [contentStruct, wt]
  · by_cases hs : s.val = 0
    · obtain rfl : s = 0 := Fin.ext hs
      rw [cZ_eq R h1]
      have h0 : (0 : Fin (n + 1)) ≠ m := fun h => hm (by rw [← h]; rfl)
      simp [contentStruct, wt, hm, h0]
    · simp [contentStruct, wt, hm, hs]

def Zt {n : Nat} (i j m : Fin (n + 1)) : Int :=
  if i = 0 then (if m = j then 1 else 0) else if j = 0 then (if m = i then 1 else 0) else 0

theorem cs_zero {n : Nat} (R : RankRing (n + 1)) (i j m : Fin (n + 1)) :
    contentStruct R 0 i j m = Zt i j m := by
  simp only [contentStruct, Zt, Fin.val_eq_zero_iff]
  split_ifs <;> simp

theorem Zt_zero_left {n : Nat} (j m : Fin (n + 1)) : Zt 0 j m = if m = j then 1 else 0 := by
  simp [Zt]

theorem Zt_zero_mid {n : Nat} {i : Fin (n + 1)} (hi : i ≠ 0) (m : Fin (n + 1)) :
    Zt i 0 m = if m = i then 1 else 0 := by
  simp [Zt, hi]

theorem Zt_left_ne {n : Nat} {i : Fin (n + 1)} (hi : i ≠ 0) (s m : Fin (n + 1)) :
    Zt i s m = if s = 0 then (if m = i then 1 else 0) else 0 := by
  unfold Zt; simp [hi]

theorem Zt_ne {n : Nat} {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (m : Fin (n + 1)) :
    Zt i j m = 0 := by
  simp [Zt, hi, hj]

theorem Zt_last {n : Nat} {j : Fin (n + 1)} (hj : j ≠ 0) (l : Fin (n + 1)) : Zt j l 0 = 0 := by
  simp [Zt, hj, Ne.symm hj]

theorem Zt_assoc {n : Nat} (i j l m : Fin (n + 1)) :
    ∑ s, Zt i j s * Zt s l m = ∑ s, Zt i s m * Zt j l s := by
  by_cases hi : i = 0
  · subst hi
    simp only [Zt_zero_left, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  · by_cases hj : j = 0
    · subst hj
      simp only [Zt_zero_mid hi, Zt_zero_left, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · simp only [Zt_ne hi hj, Zt_left_ne hi, zero_mul, Finset.sum_const_zero, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Zt_last hj, mul_zero, ite_self]

theorem cs_comm {n : Nat} (R : RankRing (n + 1)) (k : Int) (i j m : Fin (n + 1)) :
    contentStruct R k i j m = contentStruct R k j i m := by
  unfold contentStruct
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have : i = j := Fin.ext (by omega)
    subst this; rfl
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, if_false]; rw [R.c_comm]

def contentRing {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int) :
    RankRing (n + 1) where
  c := contentStruct R k
  one := stdBasis 0
  c_comm := cs_comm R k
  c_assoc := by
    intro i j l m
    rw [finSum_eq, finSum_eq]
    by_cases hk : k = 0
    · subst hk; simp only [cs_zero]; exact Zt_assoc i j l m
    · have hw : wt k m ≠ 0 := by unfold wt; split_ifs <;> simp [hk]
      apply mul_right_cancel₀ hw
      rw [Finset.sum_mul, Finset.sum_mul]
      have hA := R.c_assoc i j l m
      rw [finSum_eq, finSum_eq] at hA
      calc ∑ s, contentStruct R k i j s * contentStruct R k s l m * wt k m
          = ∑ s, wt k i * wt k j * wt k l * (R.c i j s * R.c s l m) := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            have e1 := cs_w R h1 k s l m
            have e2 := cs_w R h1 k i j s
            linear_combination contentStruct R k i j s * e1 + wt k l * R.c s l m * e2
        _ = wt k i * wt k j * wt k l * ∑ s, R.c i j s * R.c s l m := by rw [Finset.mul_sum]
        _ = wt k i * wt k j * wt k l * ∑ s, R.c i s m * R.c j l s := by rw [hA]
        _ = ∑ s, wt k i * wt k j * wt k l * (R.c i s m * R.c j l s) := by rw [Finset.mul_sum]
        _ = ∑ s, contentStruct R k i s m * contentStruct R k j l s * wt k m := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            have e1 := cs_w R h1 k i s m
            have e2 := cs_w R h1 k j l s
            linear_combination (-(contentStruct R k j l s)) * e1 - wt k i * R.c i s m * e2
  one_mul := by
    intro j m
    rw [finSum_eq, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [stdBasis, contentStruct]
    · intro b _ hb; simp [stdBasis, hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem contentRing_c {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int) :
    (contentRing R h1 k).c = contentStruct R k := rfl

theorem wt_prod {n : Nat} (k : Int) : ∏ i : Fin (n + 1), wt k i = k ^ n := by
  rw [Fin.prod_univ_succ]
  simp [wt]

theorem content_disc {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int) :
    ringDisc (contentRing R h1 k) = k ^ (2 * n) * ringDisc R := by
  have hT : ∀ m, Tv (contentRing R h1 k) m = wt k m * Tv R m := by
    intro m
    simp only [Tv, Finset.mul_sum, contentRing_c]
    exact Finset.sum_congr rfl (fun s _ => cs_diag R h1 k m s)
  have hG : Matrix.of (gramMatrix (contentRing R h1 k)) =
      Matrix.diagonal (wt k) * Matrix.of (gramMatrix R) * Matrix.diagonal (wt k) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply,
      gram_eq, gram_eq]
    simp only [hT, contentRing_c, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have e := cs_w R h1 k i j m
    linear_combination Tv R m * e
  unfold ringDisc
  simp only [matDet_eq]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, wt_prod,
    show k ^ (2 * n) = k ^ n * k ^ n by rw [two_mul, pow_add]]
  ring

theorem p1c :
    (∀ (n : Nat) (R : RankRing (n + 1)), R.one = stdBasis 0 →
      ∀ (k : Int), ∃ Rc : RankRing (n + 1),
        Rc.c = contentStruct R k ∧ Rc.one = stdBasis 0 ∧
        ringDisc Rc = k ^ (2 * n) * ringDisc R) := by
  intro n R h1 k
  exact ⟨contentRing R h1 k, rfl, rfl, content_disc R h1 k⟩

/-! ## Part 2 -/

theorem matMul_eq' {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i k
  simp [matMul, finSum_eq, Matrix.mul_apply]

theorem actSL5_eq (g : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple) (k : Fin 4) :
    Matrix.of (actSL5 g Q k) = Matrix.of g * Matrix.of (Q k) * Matrix.transpose (Matrix.of g) := by
  ext i j
  simp [actSL5, matMul, matTranspose, finSum_eq, Matrix.mul_apply]

theorem actGL4_eq (g : Fin 4 → Fin 4 → Int) (Q : BhargavaQuadruple) (k : Fin 4) :
    Matrix.of (actGL4 g Q k) = ∑ l, g k l • Matrix.of (Q l) := by
  ext i j
  simp [actGL4, finSum_eq, Matrix.sum_apply]

theorem matId_eq (n : Nat) : Matrix.of (matId n) = 1 := by
  ext i j
  simp [matId, Matrix.one_apply]

theorem p2act :
    (∀ (g4 h4 : Fin 4 → Fin 4 → Int) (g5 h5 : Fin 5 → Fin 5 → Int) (Q : BhargavaQuadruple),
      (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actGL4 g4 Q)) ∧
      (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actSL5 g5 Q)) ∧
      actGL4 (matId 4) Q = Q ∧
      actSL5 (matId 5) Q = Q ∧
      actGL4 g4 (actGL4 h4 Q) = actGL4 (matMul g4 h4) Q ∧
      actSL5 g5 (actSL5 h5 Q) = actSL5 (matMul g5 h5) Q ∧
      actGL4 g4 (actSL5 g5 Q) = actSL5 g5 (actGL4 g4 Q)) := by
  intro g4 h4 g5 h5 Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hQ k
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simp [actGL4, finSum_eq, (hQ _).1 i]
    · simp only [actGL4, finSum_eq]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun l _ => by rw [(hQ l).2 i j]; ring)
  · intro hQ k
    have hA : Matrix.transpose (Matrix.of (Q k)) = -Matrix.of (Q k) := by
      ext i j
      simp [Matrix.transpose_apply, (hQ k).2 j i]
    have hX : Matrix.transpose (Matrix.of (actSL5 g5 Q k)) = -Matrix.of (actSL5 g5 Q k) := by
      rw [actSL5_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have hent : ∀ i j, actSL5 g5 Q k i j = -actSL5 g5 Q k j i := by
      intro i j
      have := congrFun (congrFun hX j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply] at this
      exact this
    refine ⟨fun i => ?_, hent⟩
    have := hent i i
    omega
  · funext k i j
    simp [actGL4, matId, finSum_eq]
  · funext k
    apply Matrix.of.injective
    rw [actSL5_eq, matId_eq]
    simp
  · funext k i j
    simp only [actGL4, matMul, finSum_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  · funext k
    apply Matrix.of.injective
    rw [actSL5_eq, actSL5_eq, actSL5_eq, matMul_eq']
    simp [Matrix.mul_assoc, Matrix.transpose_mul]
  · funext k
    apply Matrix.of.injective
    rw [actGL4_eq, actSL5_eq, actGL4_eq]
    simp only [actSL5_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem p2pf4 :
    (∀ B : Fin 4 → Fin 4 → Int, IsSkew4 B → matDet 4 B = pfaffian4 B * pfaffian4 B) := by
  intro B hB
  have l10 := hB.2 1 0
  have l20 := hB.2 2 0
  have l30 := hB.2 3 0
  have l21 := hB.2 2 1
  have l31 := hB.2 3 1
  have l32 := hB.2 3 2
  have d0 := hB.1 0
  have d1 := hB.1 1
  have d2 := hB.1 2
  have d3 := hB.1 3
  have hM : (Matrix.of B) = !![0, B 0 1, B 0 2, B 0 3; -B 0 1, 0, B 1 2, B 1 3;
      -B 0 2, -B 1 2, 0, B 2 3; -B 0 3, -B 1 3, -B 2 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [l10, l20, l30, l21, l31, l32, d0, d1, d2, d3]
  have s10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have s11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide
  have s12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have s20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have s21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have s22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have s30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have s31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have s32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  rw [matDet_eq, hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pfaffian4, s10, s11, s12, s20, s21, s22,
    s30, s31, s32]
  ring

theorem p2pf5 :
    (∀ A : Fin 5 → Fin 5 → Int, IsSkew5 A → ∀ i : Fin 5, finSum (fun j => A i j * pfaffianVec5 A j) = 0) := by
  intro A hA
  have pv0 : pfaffianVec5 A 0 = 1 * (A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3) := rfl
  have pv1 : pfaffianVec5 A 1 = -1 * (A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3) := rfl
  have pv2 : pfaffianVec5 A 2 = 1 * (A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3) := rfl
  have pv3 : pfaffianVec5 A 3 = -1 * (A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2) := rfl
  have pv4 : pfaffianVec5 A 4 = 1 * (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) := rfl
  have l10 := hA.2 1 0
  have l20 := hA.2 2 0
  have l30 := hA.2 3 0
  have l40 := hA.2 4 0
  have l21 := hA.2 2 1
  have l31 := hA.2 3 1
  have l41 := hA.2 4 1
  have l32 := hA.2 3 2
  have l42 := hA.2 4 2
  have l43 := hA.2 4 3
  have d0 := hA.1 0
  have d1 := hA.1 1
  have d2 := hA.1 2
  have d3 := hA.1 3
  have d4 := hA.1 4
  have k0 : finSum (fun j => A 0 j * pfaffianVec5 A j) = 0 := by
    simp only [finSum_eq, Fin.sum_univ_five, pv0, pv1, pv2, pv3, pv4, l10, l20, l30, l40, l21,
      l31, l41, l32, l42, l43, d0, d1, d2, d3, d4]
    ring
  have k1 : finSum (fun j => A 1 j * pfaffianVec5 A j) = 0 := by
    simp only [finSum_eq, Fin.sum_univ_five, pv0, pv1, pv2, pv3, pv4, l10, l20, l30, l40, l21,
      l31, l41, l32, l42, l43, d0, d1, d2, d3, d4]
    ring
  have k2 : finSum (fun j => A 2 j * pfaffianVec5 A j) = 0 := by
    simp only [finSum_eq, Fin.sum_univ_five, pv0, pv1, pv2, pv3, pv4, l10, l20, l30, l40, l21,
      l31, l41, l32, l42, l43, d0, d1, d2, d3, d4]
    ring
  have k3 : finSum (fun j => A 3 j * pfaffianVec5 A j) = 0 := by
    simp only [finSum_eq, Fin.sum_univ_five, pv0, pv1, pv2, pv3, pv4, l10, l20, l30, l40, l21,
      l31, l41, l32, l42, l43, d0, d1, d2, d3, d4]
    ring
  have k4 : finSum (fun j => A 4 j * pfaffianVec5 A j) = 0 := by
    simp only [finSum_eq, Fin.sum_univ_five, pv0, pv1, pv2, pv3, pv4, l10, l20, l30, l40, l21,
      l31, l41, l32, l42, l43, d0, d1, d2, d3, d4]
    ring
  intro i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4

/-! ## Part 2: Hodge duality -/

theorem ps_anti (a b : Fin 5) : pairSign a b = -pairSign b a := by
  unfold pairSign; split_ifs <;> omega

theorem ps_self (a : Fin 5) : pairSign a a = 0 := by
  unfold pairSign; simp

theorem lc_12 (p q i j k : Fin 5) : leviCivita5 q p i j k = -leviCivita5 p q i j k := by
  unfold leviCivita5; rw [ps_anti q p]; ring

theorem lc_34 (p q i j k : Fin 5) : leviCivita5 p q j i k = -leviCivita5 p q i j k := by
  unfold leviCivita5; rw [ps_anti j i]; ring

theorem lc_45 (p q i j k : Fin 5) : leviCivita5 p q i k j = -leviCivita5 p q i j k := by
  unfold leviCivita5; rw [ps_anti k j]; ring

theorem lc_11 (p i j k : Fin 5) : leviCivita5 p p i j k = 0 := by simp [leviCivita5, ps_self]
theorem lc_33 (p q i k : Fin 5) : leviCivita5 p q i i k = 0 := by simp [leviCivita5, ps_self]
theorem lc_44 (p q i j : Fin 5) : leviCivita5 p q i j j = 0 := by simp [leviCivita5, ps_self]
theorem lc_35 (p q i j : Fin 5) : leviCivita5 p q i j i = 0 := by simp [leviCivita5, ps_self]

theorem ite_neg_zero (c : Prop) [Decidable c] (a : Int) :
    (if c then -a else 0) = -(if c then a else 0) := by
  split_ifs <;> simp

theorem T_alt (Q : BhargavaQuadruple) : IsAltTrilinear5to4 (quadrupleToResolvent Q) := by
  refine ⟨fun i k r => ?_, fun i j r => ?_, fun i j r => ?_, fun i j k r => ?_, fun i j k r => ?_⟩
  · simp [quadrupleToResolvent, finSum_eq, lc_33]
  · simp [quadrupleToResolvent, finSum_eq, lc_44]
  · simp [quadrupleToResolvent, finSum_eq, lc_35]
  · have h : ∀ p q : Fin 5, leviCivita5 p q j i k = -leviCivita5 p q i j k :=
      fun p q => lc_34 p q i j k
    simp only [quadrupleToResolvent, finSum_eq, h, neg_mul, ite_neg_zero, Finset.sum_neg_distrib]
  · have h : ∀ p q : Fin 5, leviCivita5 p q i k j = -leviCivita5 p q i j k :=
      fun p q => lc_45 p q i j k
    simp only [quadrupleToResolvent, finSum_eq, h, neg_mul, ite_neg_zero, Finset.sum_neg_distrib]

theorem R_skew (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) :
    IsBhargavaQuadruple (resolventToQuadruple f) := by
  intro r
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · simp [resolventToQuadruple, finSum_eq, lc_11]
  · have h : ∀ i j k : Fin 5, leviCivita5 q p i j k = -leviCivita5 p q i j k :=
      fun i j k => lc_12 p q i j k
    simp only [resolventToQuadruple, finSum_eq, h, neg_mul, ite_neg_zero, Finset.sum_neg_distrib,
      neg_neg]

def L2 (h : Fin 5 → Fin 5 → Int) : Int :=
  h 0 1 + h 0 2 + h 0 3 + h 0 4 + h 1 2 + h 1 3 + h 1 4 + h 2 3 + h 2 4 + h 3 4

def L3 (g : Fin 5 → Fin 5 → Fin 5 → Int) : Int :=
  g 0 1 2 + g 0 1 3 + g 0 1 4 + g 0 2 3 + g 0 2 4 + g 0 3 4 + g 1 2 3 + g 1 2 4 + g 1 3 4 + g 2 3 4

theorem pair_sum (h : Fin 5 → Fin 5 → Int) :
    (∑ p : Fin 5, ∑ q : Fin 5, if p.val < q.val then h p q else 0) = L2 h := by
  simp +decide [Fin.sum_univ_five, L2] <;> ring

theorem tri_sum (g : Fin 5 → Fin 5 → Fin 5 → Int) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      if i.val < j.val ∧ j.val < k.val then g i j k else 0) = L3 g := by
  simp +decide [Fin.sum_univ_five, L3] <;> ring

def E2 (p q p' q' : Fin 5) : Int :=
  (if p' = p ∧ q' = q then 1 else 0) - (if p' = q ∧ q' = p then 1 else 0)

theorem K_table : ∀ p q p' q' : Fin 5, p'.val < q'.val →
    L3 (fun i j k => leviCivita5 p q i j k * leviCivita5 p' q' i j k) = E2 p q p' q' := by
  decide +kernel

def E3 (i j k i' j' k' : Fin 5) : Int :=
  (if i' = i ∧ j' = j ∧ k' = k then 1 else 0) - (if i' = j ∧ j' = i ∧ k' = k then 1 else 0)
  - (if i' = i ∧ j' = k ∧ k' = j then 1 else 0) - (if i' = k ∧ j' = j ∧ k' = i then 1 else 0)
  + (if i' = j ∧ j' = k ∧ k' = i then 1 else 0) + (if i' = k ∧ j' = i ∧ k' = j then 1 else 0)

theorem K2_table : ∀ i j k i' j' k' : Fin 5, i'.val < j'.val → j'.val < k'.val →
    L2 (fun p q => leviCivita5 p q i j k * leviCivita5 p q i' j' k') = E3 i j k i' j' k' := by
  decide +kernel

theorem sum2_delta (a b : Fin 5) (H : Fin 5 → Fin 5 → Int) :
    ∑ p', ∑ q', (if p' = a ∧ q' = b then (1 : Int) else 0) * H p' q' = H a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  all_goals (intros; simp_all)

theorem sum3_delta (a b c : Fin 5) (H : Fin 5 → Fin 5 → Fin 5 → Int) :
    ∑ i', ∑ j', ∑ k', (if i' = a ∧ j' = b ∧ k' = c then (1 : Int) else 0) * H i' j' k' =
      H a b c := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single c]
  · simp
  all_goals (intros; simp_all)

theorem RT_eq (Q : BhargavaQuadruple) (r : Fin 4) (p q : Fin 5) :
    resolventToQuadruple (quadrupleToResolvent Q) r p q =
      L3 (fun i j k => leviCivita5 p q i j k *
        L2 (fun p' q' => leviCivita5 p' q' i j k * Q r p' q')) := by
  simp only [resolventToQuadruple, quadrupleToResolvent, finSum_eq, pair_sum, tri_sum]

theorem TR_eq (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int) (i j k : Fin 5) (r : Fin 4) :
    quadrupleToResolvent (resolventToQuadruple f) i j k r =
      L2 (fun p q => leviCivita5 p q i j k *
        L3 (fun i' j' k' => leviCivita5 p q i' j' k' * f i' j' k' r)) := by
  simp only [resolventToQuadruple, quadrupleToResolvent, finSum_eq, pair_sum, tri_sum]

theorem RT_final (X : Fin 5 → Fin 5 → Int) (hX : ∀ p q, X p q = -X q p) (p q : Fin 5) :
    L2 (fun p' q' => E2 p q p' q' * X p' q') = X p q := by
  rw [← pair_sum]
  have h : ∀ p' q' : Fin 5, (if p'.val < q'.val then E2 p q p' q' * X p' q' else 0) =
      (if p' = p ∧ q' = q then (1 : Int) else 0) * (if p'.val < q'.val then X p' q' else 0) -
      (if p' = q ∧ q' = p then (1 : Int) else 0) * (if p'.val < q'.val then X p' q' else 0) := by
    intro p' q'; unfold E2; split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, sum2_delta]
  rcases lt_trichotomy p.val q.val with hpq | hpq | hpq
  · simp [hpq, Nat.lt_asymm hpq]
  · have e : p = q := Fin.ext hpq
    subst e
    have := hX p p
    simp
    omega
  · simp [hpq, Nat.lt_asymm hpq, hX q p]

def ind3 (a b c : Fin 5) : Int := if a.val < b.val ∧ b.val < c.val then 1 else 0

theorem ind_fact : ∀ i j k : Fin 5, i = j ∨ j = k ∨ i = k ∨
    ind3 i j k + ind3 j i k + ind3 i k j + ind3 k j i + ind3 j k i + ind3 k i j = 1 := by
  decide

theorem TR_final (F : Fin 5 → Fin 5 → Fin 5 → Int)
    (z1 : ∀ i k, F i i k = 0) (z2 : ∀ i j, F i j j = 0) (z3 : ∀ i j, F i j i = 0)
    (s12 : ∀ i j k, F j i k = -F i j k) (s23 : ∀ i j k, F i k j = -F i j k) (i j k : Fin 5) :
    L3 (fun i' j' k' => E3 i j k i' j' k' * F i' j' k') = F i j k := by
  rw [← tri_sum]
  have hG : ∀ i' j' k' : Fin 5,
      (if i'.val < j'.val ∧ j'.val < k'.val then E3 i j k i' j' k' * F i' j' k' else 0) =
      E3 i j k i' j' k' * (ind3 i' j' k' * F i' j' k') := by
    intro i' j' k'; unfold ind3; split_ifs <;> ring
  simp only [hG]
  unfold E3
  simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum3_delta]
  have h13 : F k j i = -F i j k := by rw [s12 j k i, s23 j i k, s12 i j k]; ring
  have h231 : F j k i = F i j k := by rw [s23 j i k, s12 i j k]; ring
  have h312 : F k i j = F i j k := by rw [s23 k j i, h13]; ring
  rw [s12 i j k, s23 i j k, h13, h231, h312]
  rcases ind_fact i j k with h | h | h | h
  · subst h; simp [z1]
  · subst h; simp [z2]
  · subst h; simp [z3]
  · linear_combination F i j k * h

theorem p2h1 :
    (∀ Q : BhargavaQuadruple, IsBhargavaQuadruple Q →
      IsAltTrilinear5to4 (quadrupleToResolvent Q) ∧
      resolventToQuadruple (quadrupleToResolvent Q) = Q) := by
  intro Q hQ
  refine ⟨T_alt Q, ?_⟩
  funext r p q
  rw [RT_eq]
  have step2 : L3 (fun i j k => leviCivita5 p q i j k *
        L2 (fun p' q' => leviCivita5 p' q' i j k * Q r p' q')) =
      L2 (fun p' q' => L3 (fun i j k => leviCivita5 p q i j k * leviCivita5 p' q' i j k) *
        Q r p' q') := by
    simp only [L2, L3]; ring
  rw [step2]
  have step3 : L2 (fun p' q' => L3 (fun i j k => leviCivita5 p q i j k * leviCivita5 p' q' i j k) *
        Q r p' q') = L2 (fun p' q' => E2 p q p' q' * Q r p' q') := by
    simp only [L2]
    rw [K_table p q 0 1 (by decide), K_table p q 0 2 (by decide), K_table p q 0 3 (by decide),
      K_table p q 0 4 (by decide), K_table p q 1 2 (by decide), K_table p q 1 3 (by decide),
      K_table p q 1 4 (by decide), K_table p q 2 3 (by decide), K_table p q 2 4 (by decide),
      K_table p q 3 4 (by decide)]
  rw [step3]
  exact RT_final (Q r) (fun a b => (hQ r).2 a b) p q

theorem p2h2 :
    (∀ f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int, IsAltTrilinear5to4 f →
      IsBhargavaQuadruple (resolventToQuadruple f) ∧
      quadrupleToResolvent (resolventToQuadruple f) = f) := by
  intro f hf
  refine ⟨R_skew f, ?_⟩
  funext i j k r
  rw [TR_eq]
  have step2 : L2 (fun p q => leviCivita5 p q i j k *
        L3 (fun i' j' k' => leviCivita5 p q i' j' k' * f i' j' k' r)) =
      L3 (fun i' j' k' => L2 (fun p q => leviCivita5 p q i j k * leviCivita5 p q i' j' k') *
        f i' j' k' r) := by
    simp only [L2, L3]; ring
  rw [step2]
  have step3 : L3 (fun i' j' k' => L2 (fun p q => leviCivita5 p q i j k * leviCivita5 p q i' j' k') *
        f i' j' k' r) = L3 (fun i' j' k' => E3 i j k i' j' k' * f i' j' k' r) := by
    simp only [L3]
    rw [K2_table i j k 0 1 2 (by decide) (by decide), K2_table i j k 0 1 3 (by decide) (by decide),
      K2_table i j k 0 1 4 (by decide) (by decide), K2_table i j k 0 2 3 (by decide) (by decide),
      K2_table i j k 0 2 4 (by decide) (by decide), K2_table i j k 0 3 4 (by decide) (by decide),
      K2_table i j k 1 2 3 (by decide) (by decide), K2_table i j k 1 2 4 (by decide) (by decide),
      K2_table i j k 1 3 4 (by decide) (by decide), K2_table i j k 2 3 4 (by decide) (by decide)]
  rw [step3]
  exact TR_final (fun a b c => f a b c r) (fun a c => hf.1 a c r) (fun a b => hf.2.1 a b r)
    (fun a b => hf.2.2.1 a b r) (fun a b c => hf.2.2.2.1 a b c r) (fun a b c => hf.2.2.2.2 a b c r) i j k

/-! ## Part 3 -/

theorem emb_mul {n : Nat} (R1 R2 : RankRing n) (M : Fin n → Fin n → Int)
    (H : ∀ i j k : Fin n, finSum (fun a => M k a * R1.c i j a) =
      finSum (fun a => finSum fun b => M a i * M b j * R2.c a b k))
    (x y : Fin n → Int) :
    matVec M (ringMul R1 x y) = ringMul R2 (matVec M x) (matVec M y) := by
  funext k
  simp only [matVec, ringMul_apply, finSum_eq] at H ⊢
  have lhs : ∑ a, M k a * ∑ i, ∑ j, x i * y j * R1.c i j a =
      ∑ i, ∑ j, x i * y j * ∑ a, M k a * R1.c i j a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => by ring))
  have rhs : ∑ a, ∑ b, (∑ i, M a i * x i) * (∑ j, M b j * y j) * R2.c a b k =
      ∑ i, ∑ j, x i * y j * ∑ a, ∑ b, M a i * M b j * R2.c a b k := by
    calc ∑ a, ∑ b, (∑ i, M a i * x i) * (∑ j, M b j * y j) * R2.c a b k
        = ∑ a, ∑ b, ∑ i, ∑ j, x i * y j * (M a i * M b j * R2.c a b k) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ a, ∑ i, ∑ b, ∑ j, x i * y j * (M a i * M b j * R2.c a b k) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a, ∑ i, ∑ j, ∑ b, x i * y j * (M a i * M b j * R2.c a b k) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
      _ = ∑ i, ∑ a, ∑ j, ∑ b, x i * y j * (M a i * M b j * R2.c a b k) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, x i * y j * (M a i * M b j * R2.c a b k) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ j, x i * y j * ∑ a, ∑ b, M a i * M b j * R2.c a b k := by
          simp only [Finset.mul_sum]
  rw [lhs, rhs]
  simp only [H]

theorem sw_H : ∀ i j k : Fin 6, finSum (fun a => embedSWMat k a * splitSexticResolvent.c i j a) =
    finSum (fun a => finSum fun b => embedSWMat a i * embedSWMat b j * splitSextic.c a b k) := by
  decide +kernel

theorem sw_one : matVec embedSWMat splitSexticResolvent.one = splitSextic.one := by
  funext i; revert i; decide +kernel

theorem sw_det : matDet 6 embedSWMat = 64 := by decide +kernel

def swEmb : RingEmbedding splitSexticResolvent splitSextic where
  mat := embedSWMat
  det_ne_zero := by rw [sw_det]; decide
  map_one := sw_one
  map_mul := emb_mul _ _ _ sw_H

theorem gram5 : ∀ i j : Fin 5, gramMatrix splitQuintic i j = matId 5 i j := by decide +kernel
theorem gram6 : ∀ i j : Fin 6, gramMatrix splitSextic i j = matId 6 i j := by decide +kernel

theorem disc5 : ringDisc splitQuintic = 1 := by
  have h : gramMatrix splitQuintic = matId 5 := funext fun i => funext fun j => gram5 i j
  rw [ringDisc, h]; decide +kernel

theorem disc6 : ringDisc splitSextic = 1 := by
  have h : gramMatrix splitSextic = matId 6 := funext fun i => funext fun j => gram6 i j
  rw [ringDisc, h]; decide +kernel

theorem discSW : ringDisc splitSexticResolvent = 4096 := by
  have h := p1a 6 _ _ swEmb
  have hm : swEmb.mat = embedSWMat := rfl
  rw [h, hm, sw_det, disc6]; norm_num

theorem p3disc :
    (ringDisc splitQuintic = 1 ∧
      ringDisc splitSextic = 1 ∧
      ringDisc splitSexticResolvent = 4096 ∧
      ringDisc splitSexticResolvent = (16 * ringDisc splitQuintic) ^ 3 ∧
      (∃ e : RingEmbedding splitSexticResolvent splitSextic,
        e.mat = embedSWMat ∧ matDet 6 e.mat = 64)) := by
  refine ⟨disc5, disc6, discSW, ?_, ⟨swEmb, rfl, sw_det⟩⟩
  rw [discSW, disc5]; norm_num

def P3 (s : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) (k : Fin 3) : Fin 6 × Fin 6 :=
  ![s.1, s.2.1, s.2.2] k

theorem edge_iff (r : Fin 5) (u v : Fin 6) : edgeInSyntheme r u v ↔
    ∃ k : Fin 3, (u = (P3 (syntheme r) k).1 ∧ v = (P3 (syntheme r) k).2) ∨
      (u = (P3 (syntheme r) k).2 ∧ v = (P3 (syntheme r) k).1) := by
  unfold edgeInSyntheme
  generalize syntheme r = s
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := s
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)

theorem p3edge :
    (∀ u v : Fin 6, u ≠ v → ∃ r : Fin 5, edgeInSyntheme r u v ∧
      ∀ r' : Fin 5, edgeInSyntheme r' u v → r' = r) := by
  simp only [edge_iff]
  decide +kernel

def sd (s : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) (x y z : Fin 6 → Int) : Int :=
  det3 (x s.1.1 - x s.1.2) (x s.2.1.1 - x s.2.1.2) (x s.2.2.1 - x s.2.2.2)
    (y s.1.1 - y s.1.2) (y s.2.1.1 - y s.2.1.2) (y s.2.2.1 - y s.2.2.2)
    (z s.1.1 - z s.1.2) (z s.2.1.1 - z s.2.1.2) (z s.2.2.1 - z s.2.2.2)

theorem sd_eq (r : Fin 5) (x y z : Fin 6 → Int) : synthemeDet r x y z = sd (syntheme r) x y z := by
  unfold synthemeDet
  generalize syntheme r = s
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := s
  rfl

theorem sd_P3 (s : (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)) (x y z : Fin 6 → Int) :
    sd s x y z =
      det3 (x (P3 s 0).1 - x (P3 s 0).2) (x (P3 s 1).1 - x (P3 s 1).2) (x (P3 s 2).1 - x (P3 s 2).2)
        (y (P3 s 0).1 - y (P3 s 0).2) (y (P3 s 1).1 - y (P3 s 1).2) (y (P3 s 2).1 - y (P3 s 2).2)
        (z (P3 s 0).1 - z (P3 s 0).2) (z (P3 s 1).1 - z (P3 s 1).2) (z (P3 s 2).1 - z (P3 s 2).2) :=
  rfl

theorem fin5_cases : ∀ r : Fin 5, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by decide
theorem fin3_cases : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide

theorem syn_0 : syntheme 0 = ((5, 0), (1, 4), (2, 3)) := by decide
theorem syn_1 : syntheme 1 = ((5, 1), (2, 0), (3, 4)) := by decide
theorem syn_2 : syntheme 2 = ((5, 2), (3, 1), (4, 0)) := by decide
theorem syn_3 : syntheme 3 = ((5, 3), (4, 2), (0, 1)) := by decide
theorem syn_4 : syntheme 4 = ((5, 4), (0, 3), (1, 2)) := by decide

theorem syn_cover (r : Fin 5) (f : Fin 6 → Int) :
    f (syntheme r).1.1 + f (syntheme r).1.2 + f (syntheme r).2.1.1 + f (syntheme r).2.1.2 +
      f (syntheme r).2.2.1 + f (syntheme r).2.2.2 = ∑ i, f i := by
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    simp only [syn_0, syn_1, syn_2, syn_3, syn_4, Fin.sum_univ_six] <;> ring

theorem det3_16 (p1 p2 p3 q1 q2 q3 s1 s2 s3 P Q S : Int) (hp : p1 + p2 + p3 = 2 * P)
    (hq : q1 + q2 + q3 = 2 * Q) (hs : s1 + s2 + s3 = 2 * S) :
    16 ∣ det3 (2 * p1) (2 * p2) (2 * p3) (2 * q1) (2 * q2) (2 * q3) (2 * s1) (2 * s2) (2 * s3) := by
  refine ⟨det3 p1 p2 P q1 q2 Q s1 s2 S, ?_⟩
  have e1 : p3 = 2 * P - p1 - p2 := by linarith
  have e2 : q3 = 2 * Q - q1 - q2 := by linarith
  have e3 : s3 = 2 * S - s1 - s2 := by linarith
  subst e1 e2 e3
  unfold det3; ring

def Uv (x : Fin 6 → Int) : Fin 6 → Int := ![0, x 1 + x 2 + x 3 + x 4 + 2 * x 5, x 1, x 2, x 3, x 4]

theorem Bx_eq (x : Fin 6 → Int) : matVec embedSWMat x = fun i => x 0 + 2 * Uv x i := by
  funext i
  fin_cases i <;> simp [matVec, finSum_eq, Fin.sum_univ_six, embedSWMat, Uv] <;> ring

theorem Uv_sum (x : Fin 6 → Int) : ∑ i, Uv x i = 2 * (x 1 + x 2 + x 3 + x 4 + x 5) := by
  simp [Fin.sum_univ_six, Uv]; ring

theorem div16_gen (r : Fin 5) (x0 y0 z0 : Int) (U V W : Fin 6 → Int) (tU tV tW : Int)
    (hU : ∑ i, U i = 2 * tU) (hV : ∑ i, V i = 2 * tV) (hW : ∑ i, W i = 2 * tW) :
    16 ∣ sd (syntheme r) (fun i => x0 + 2 * U i) (fun i => y0 + 2 * V i) (fun i => z0 + 2 * W i) := by
  have e : ∀ (c : Int) (F : Fin 6 → Int) (a b : Fin 6),
      (fun i => c + 2 * F i) a - (fun i => c + 2 * F i) b = 2 * (F a - F b) := by
    intros; ring
  unfold sd
  rw [e, e, e, e, e, e, e, e, e]
  have cU := syn_cover r U
  have cV := syn_cover r V
  have cW := syn_cover r W
  apply det3_16 _ _ _ _ _ _ _ _ _
    (tU - U (syntheme r).1.2 - U (syntheme r).2.1.2 - U (syntheme r).2.2.2)
    (tV - V (syntheme r).1.2 - V (syntheme r).2.1.2 - V (syntheme r).2.2.2)
    (tW - W (syntheme r).1.2 - W (syntheme r).2.1.2 - W (syntheme r).2.2.2)
  · linarith
  · linarith
  · linarith

theorem div16_B (r : Fin 5) (x y z : Fin 6 → Int) :
    16 ∣ synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
  rw [sd_eq, Bx_eq, Bx_eq, Bx_eq]
  exact div16_gen r _ _ _ _ _ _ _ _ _ (Uv_sum x) (Uv_sum y) (Uv_sum z)

theorem sum5 (X Y Z : Fin 6 → Int) : ∑ r : Fin 5, sd (syntheme r) X Y Z = 0 := by
  simp only [Fin.sum_univ_five, syn_0, syn_1, syn_2, syn_3, syn_4, sd, det3]
  ring

theorem Phi_def (x y z : Fin 6 → Int) (r : Fin 5) : splitFundamentalResolvent x y z r =
    synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) / 16 := rfl

theorem p3phi :
    ((∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
        16 ∣ synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z)) ∧
      (∀ x y z : Fin 6 → Int, ∀ r : Fin 5,
        splitFundamentalResolvent y x z r = -splitFundamentalResolvent x y z r ∧
        splitFundamentalResolvent x z y r = -splitFundamentalResolvent x y z r ∧
        splitFundamentalResolvent (stdBasis 0) y z r = 0) ∧
      (∀ x y z : Fin 6 → Int, finSum (splitFundamentalResolvent x y z) = 0) ∧
      (∀ v : Fin 5 → Int, finSum v = 0 →
        ∃ (a b c d : Int),
          ∀ r : Fin 5,
            v r = a * splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r +
                  b * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r +
                  c * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r +
                  d * splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r)) := by
  refine ⟨div16_B, ?_, ?_, ?_⟩
  · intro x y z r
    have h1 : synthemeDet r (matVec embedSWMat y) (matVec embedSWMat x) (matVec embedSWMat z) =
        -synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      rw [sd_eq, sd_eq]; unfold sd det3; ring
    have h2 : synthemeDet r (matVec embedSWMat x) (matVec embedSWMat z) (matVec embedSWMat y) =
        -synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      rw [sd_eq, sd_eq]; unfold sd det3; ring
    have h3 : synthemeDet r (matVec embedSWMat (stdBasis 0)) (matVec embedSWMat y)
        (matVec embedSWMat z) = 0 := by
      rw [sd_eq, matVec_e]; unfold sd det3; simp [embedSWMat]
    have hd := div16_B r x y z
    refine ⟨?_, ?_, ?_⟩
    · rw [Phi_def, Phi_def, h1]; omega
    · rw [Phi_def, Phi_def, h2]; omega
    · rw [Phi_def, h3]; rfl
  · intro x y z
    have h1 : (∑ r, splitFundamentalResolvent x y z r) * 16 =
        ∑ r, synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun r _ => Int.ediv_mul_cancel (div16_B r x y z))
    have h2 : ∑ r, synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y)
        (matVec embedSWMat z) = 0 := by
      simp only [sd_eq]; exact sum5 _ _ _
    rw [finSum_eq]; omega
  · intro v hv
    have b1 : ∀ r, splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r =
        ![1, 0, 0, -1, 0] r := by decide +kernel
    have b2 : ∀ r, splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r =
        ![0, 1, -1, 0, 0] r := by decide +kernel
    have b3 : ∀ r, splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r =
        ![0, 0, -1, 1, 0] r := by decide +kernel
    have b4 : ∀ r, splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r =
        ![0, 0, 0, 1, -1] r := by decide +kernel
    rw [finSum_eq, Fin.sum_univ_five] at hv
    refine ⟨v 0, v 1, -v 1 - v 2, v 0 + v 1 + v 2 + v 3, fun r => ?_⟩
    rw [b1, b2, b3, b4]
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith

def Lp : Fin 6 → Fin 6 := ![0, 1, 2, 4, 5, 3]
def posp : Fin 6 → Fin 6 := ![0, 1, 2, 5, 3, 4]

theorem tau_li : ∀ k i : Fin 6, Lp (posp (Lp (posp i + k)) - k) = i := by decide
theorem tau_ri : ∀ k i : Fin 6, Lp (posp (Lp (posp i - k)) + k) = i := by decide

def tau (k : Fin 6) : Perm6 where
  toFun x := Lp (posp x + k)
  invFun x := Lp (posp x - k)
  left_inv i := tau_li k i
  right_inv i := tau_ri k i

theorem tau_pres : ∀ k : Fin 6, PreservesSynthemes (tau k) := by
  unfold PreservesSynthemes
  simp only [edge_iff]
  decide +kernel

theorem tau_hit : ∀ i j : Fin 6, (tau (posp j - posp i)).toFun i = j := by decide

theorem sw_perm (σ : Perm6) (x : Fin 6 → Int) (hx : inHyperplaneSubring (fun _ => true) x) :
    inHyperplaneSubring (fun _ => true) (fun i => x (σ.toFun i)) := by
  unfold inHyperplaneSubring at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  let e : Fin 6 ≃ Fin 6 := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩
  have hsum : ∑ i, (x (σ.toFun i) - x 0) / 2 = ∑ i, (x i - x 0) / 2 :=
    Equiv.sum_comp e (fun i => (x i - x 0) / 2)
  have s0 : (0 : Fin 5).succ = 1 := rfl
  have s1 : (1 : Fin 5).succ = 2 := rfl
  have s2 : (2 : Fin 5).succ = 3 := rfl
  have s3 : (3 : Fin 5).succ = 4 := rfl
  have s4 : (4 : Fin 5).succ = 5 := rfl
  simp only [Fin.sum_univ_six] at hsum
  simp only [finSum_eq, Fin.sum_univ_five, s0, s1, s2, s3, s4, eq_self_iff_true, if_true,
    ite_true] at h2 ⊢
  refine ⟨fun i => ?_, ?_⟩
  · have := h1 (σ.toFun i)
    have := h1 (σ.toFun 0)
    omega
  · have q : ∀ i, (x (σ.toFun i) - x (σ.toFun 0)) / 2 =
        (x (σ.toFun i) - x 0) / 2 - (x (σ.toFun 0) - x 0) / 2 := by
      intro i; have := h1 (σ.toFun i); have := h1 (σ.toFun 0); omega
    have q2 : (x 0 - x 0) / 2 = 0 := by simp
    rw [q 1, q 2, q 3, q 4, q 5]
    rw [q2] at hsum
    generalize (x (σ.toFun 0) - x 0) / 2 = A0 at hsum ⊢
    generalize (x (σ.toFun 1) - x 0) / 2 = A1 at hsum ⊢
    generalize (x (σ.toFun 2) - x 0) / 2 = A2 at hsum ⊢
    generalize (x (σ.toFun 3) - x 0) / 2 = A3 at hsum ⊢
    generalize (x (σ.toFun 4) - x 0) / 2 = A4 at hsum ⊢
    generalize (x (σ.toFun 5) - x 0) / 2 = A5 at hsum ⊢
    generalize (x 1 - x 0) / 2 = B1 at hsum h2
    generalize (x 2 - x 0) / 2 = B2 at hsum h2
    generalize (x 3 - x 0) / 2 = B3 at hsum h2
    generalize (x 4 - x 0) / 2 = B4 at hsum h2
    generalize (x 5 - x 0) / 2 = B5 at hsum h2
    omega

theorem det3_perm (f : Fin 3 → Fin 3) (hf : Function.Injective f) (e : Fin 3 → Int)
    (he : ∀ k, e k = 1 ∨ e k = -1) : ∃ s : Int, (s = 1 ∨ s = -1) ∧
    ∀ C D E : Fin 3 → Int,
      det3 (e 0 * C (f 0)) (e 1 * C (f 1)) (e 2 * C (f 2))
           (e 0 * D (f 0)) (e 1 * D (f 1)) (e 2 * D (f 2))
           (e 0 * E (f 0)) (e 1 * E (f 1)) (e 2 * E (f 2)) =
      s * det3 (C 0) (C 1) (C 2) (D 0) (D 1) (D 2) (E 0) (E 1) (E 2) := by
  have hs : ∀ t : Int, (t = 1 ∨ t = -1) →
      (e 0 * e 1 * e 2 * t = 1 ∨ e 0 * e 1 * e 2 * t = -1) := by
    intro t ht
    rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2 <;>
      rcases ht with ht | ht <;> simp [h0, h1, h2, ht]
  rcases fin3_cases (f 0) with h0 | h0 | h0 <;> rcases fin3_cases (f 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (f 2) with h2 | h2 | h2
  all_goals first
    | exact absurd (hf (h0.trans h1.symm)) (by decide)
    | exact absurd (hf (h0.trans h2.symm)) (by decide)
    | exact absurd (hf (h1.trans h2.symm)) (by decide)
    | (refine ⟨e 0 * e 1 * e 2 * 1, hs 1 (Or.inl rfl), fun C D E => ?_⟩
       rw [h0, h1, h2]; unfold det3; ring1)
    | (refine ⟨e 0 * e 1 * e 2 * (-1), hs (-1) (Or.inr rfl), fun C D E => ?_⟩
       rw [h0, h1, h2]; unfold det3; ring1)

theorem syn_disj : ∀ r : Fin 5, ∀ k1 k2 : Fin 3,
    ((P3 (syntheme r) k1).1 = (P3 (syntheme r) k2).1 ∨
      (P3 (syntheme r) k1).1 = (P3 (syntheme r) k2).2) → k1 = k2 := by
  decide +kernel

theorem s5_det (σ : Perm6) (hσ : PreservesSynthemes σ) (r : Fin 5) :
    ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧
      ∀ x y z : Fin 6 → Int,
        synthemeDet r' (fun i => x (σ.invFun i)) (fun i => y (σ.invFun i))
          (fun i => z (σ.invFun i)) = s * synthemeDet r x y z := by
  obtain ⟨r', hr'⟩ := hσ r
  have hinj : ∀ a b : Fin 6, σ.invFun a = σ.invFun b → a = b := fun a b h => by
    rw [← σ.right_inv a, ← σ.right_inv b, h]
  have hQ : ∀ k : Fin 3, ∃ j : Fin 3, ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧
      ((σ.invFun (P3 (syntheme r') k).1 = (P3 (syntheme r) j).1 ∧
          σ.invFun (P3 (syntheme r') k).2 = (P3 (syntheme r) j).2) ∨
        (σ.invFun (P3 (syntheme r') k).1 = (P3 (syntheme r) j).2 ∧
          σ.invFun (P3 (syntheme r') k).2 = (P3 (syntheme r) j).1)) ∧
      ∀ x : Fin 6 → Int, x (σ.invFun (P3 (syntheme r') k).1) - x (σ.invFun (P3 (syntheme r') k).2) =
        ε * (x (P3 (syntheme r) j).1 - x (P3 (syntheme r) j).2) := by
    intro k
    have h := (hr' (σ.invFun (P3 (syntheme r') k).1) (σ.invFun (P3 (syntheme r') k).2)).2
    simp only [σ.right_inv] at h
    obtain ⟨j, hj⟩ := (edge_iff r _ _).1 (h ((edge_iff r' _ _).2 ⟨k, Or.inl ⟨rfl, rfl⟩⟩))
    refine ⟨j, ?_⟩
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨1, Or.inl rfl, Or.inl ⟨ha, hb⟩, fun x => by rw [ha, hb]; ring⟩
    · exact ⟨-1, Or.inr rfl, Or.inr ⟨ha, hb⟩, fun x => by rw [ha, hb]; ring⟩
  choose f e he hfa hfx using hQ
  have hf : Function.Injective f := by
    intro k1 k2 h12
    apply syn_disj r' k1 k2
    have A := hfa k1
    have B := hfa k2
    rw [h12] at A
    rcases A with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases B with ⟨b1, b2⟩ | ⟨b1, b2⟩
    all_goals first
      | exact Or.inl (hinj _ _ (a1.trans b1.symm))
      | exact Or.inr (hinj _ _ (a1.trans b2.symm))
  obtain ⟨s, hs, hdet⟩ := det3_perm f hf e he
  refine ⟨r', s, hs, fun x y z => ?_⟩
  rw [sd_eq, sd_eq, sd_P3, sd_P3]
  try dsimp only
  rw [hfx 0 x, hfx 1 x, hfx 2 x, hfx 0 y, hfx 1 y, hfx 2 y, hfx 0 z, hfx 1 z, hfx 2 z]
  exact hdet (fun j => x (P3 (syntheme r) j).1 - x (P3 (syntheme r) j).2)
    (fun j => y (P3 (syntheme r) j).1 - y (P3 (syntheme r) j).2)
    (fun j => z (P3 (syntheme r) j).1 - z (P3 (syntheme r) j).2)

theorem p3s5 :
    ((∀ i j : Fin 6, ∃ σ : Perm6, PreservesSynthemes σ ∧ σ.toFun i = j) ∧
      (∀ σ : Perm6, PreservesSynthemes σ →
        (∀ x : Fin 6 → Int,
          inHyperplaneSubring (fun _ => true) x →
          inHyperplaneSubring (fun _ => true) (fun i => x (σ.toFun i))) ∧
        (∀ r : Fin 5, ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧
          ∀ x y z : Fin 6 → Int,
            synthemeDet r' (fun i => x (σ.invFun i)) (fun i => y (σ.invFun i)) (fun i => z (σ.invFun i)) =
              s * synthemeDet r x y z))) := by
  refine ⟨fun i j => ⟨tau (posp j - posp i), tau_pres _, tau_hit i j⟩, fun σ hσ => ⟨?_, ?_⟩⟩
  · exact sw_perm σ
  · exact s5_det σ hσ

/-! ## Part 4 -/

theorem p4a :
    (∀ dR dS : Int, dS = (16 * dR) ^ 3 →
      (∃ k : Int, dS = k ^ 3) ∧ (4096 : Int) ∣ dS) := by
  intro dR dS h
  refine ⟨⟨16 * dR, h⟩, ⟨dR ^ 3, ?_⟩⟩
  rw [h]; ring

theorem disc_emb6 (S : RankRing 6) (e : RingEmbedding S splitSextic) :
    ringDisc S = matDet 6 e.mat * matDet 6 e.mat := by
  rw [p1a 6 S splitSextic e, disc6, mul_one]

theorem nat_cube_of_sq (n d : Nat) (h : n ^ 2 = d ^ 3) : ∃ k : Nat, n = k ^ 3 ∧ d = k ^ 2 := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0
    have hn : n = 0 := by simpa using h
    exact ⟨0, by simp [hn], by simp⟩
  · have hd : d ∣ n := by
      have : d ^ 2 ∣ n ^ 2 := by rw [h]; exact pow_dvd_pow d (by norm_num)
      exact (Nat.pow_dvd_pow_iff (by norm_num)).1 this
    obtain ⟨k, hk⟩ := hd
    have h2 : d ^ 2 * k ^ 2 = d ^ 2 * d := by rw [← mul_pow, ← hk, h]; ring
    have h3 : k ^ 2 = d := Nat.eq_of_mul_eq_mul_left (pow_pos h0 2) h2
    exact ⟨k, by rw [hk, ← h3]; ring, h3.symm⟩

theorem four_dvd (k c : Nat) (h : 16 * c = k ^ 2) : 4 ∣ k := by
  have h2 : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ k ^ 2 from ⟨8 * c, by omega⟩)
  obtain ⟨a, rfl⟩ := h2
  have ha : a ^ 2 = 4 * c := by
    have : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    omega
  have h3 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a ^ 2 from ⟨2 * c, by omega⟩)
  obtain ⟨b, rfl⟩ := h3
  exact ⟨b, by ring⟩

theorem natAbs_sq (D : Int) : (D.natAbs : Int) * (D.natAbs : Int) = D * D := by
  rw [Int.natCast_natAbs]; exact abs_mul_abs_self D

theorem p4b :
    (∀ (S : RankRing 6) (e : RingEmbedding S splitSextic),
      (∃ dR : Int, ringDisc S = (16 * dR) ^ 3) ↔
      (∃ t : Nat, t > 0 ∧ Int.natAbs (matDet 6 e.mat) = 64 * t ^ 3)) := by
  intro S e
  have hD := disc_emb6 S e
  have hne := e.det_ne_zero
  have hm := natAbs_sq (matDet 6 e.mat)
  generalize matDet 6 e.mat = D at hD hne hm ⊢
  constructor
  · rintro ⟨dR, hdR⟩
    have hpos : 0 < D.natAbs := Int.natAbs_pos.2 hne
    have hposI : (0 : Int) < D.natAbs := by exact_mod_cast hpos
    have hdRpos : 0 < dR := by
      by_contra hneg
      push_neg at hneg
      have h1 : (16 * dR) ^ 3 ≤ 0 := Odd.pow_nonpos ⟨1, by norm_num⟩ (by linarith)
      have h2 : (0 : Int) < D.natAbs * D.natAbs := mul_pos hposI hposI
      linarith
    have hnat : D.natAbs ^ 2 = (16 * dR.natAbs) ^ 3 := by
      have : ((D.natAbs ^ 2 : Nat) : Int) = (((16 * dR.natAbs) ^ 3 : Nat) : Int) := by
        push_cast
        rw [abs_of_pos hdRpos, sq_abs, sq, ← hD, hdR]
      exact_mod_cast this
    obtain ⟨k, hk1, hk2⟩ := nat_cube_of_sq _ _ hnat
    obtain ⟨t, rfl⟩ := four_dvd k dR.natAbs hk2
    refine ⟨t, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos t with h0 | h0
      · exfalso
        rw [h0] at hk1
        simp at hk1
        omega
      · exact h0
    · rw [hk1]; ring
  · rintro ⟨t, _, hmt⟩
    refine ⟨(t : Int) ^ 2, ?_⟩
    rw [hD, ← hm, hmt]
    push_cast
    ring

def kc (k : Int) (i j m : Fin 6) : Int :=
  if i.val = 0 then (if m = j then 1 else 0)
  else if j.val = 0 then (if m = i then 1 else 0)
  else if i = j ∧ j = m then k else 0

def kMat (k : Int) : Fin 6 → Fin 6 → Int := fun i j => if j.val = 0 then 1 else if i = j then k else 0

def Sk2 : RankRing 6 where
  c := kc 2
  one := stdBasis 0
  c_comm := by decide +kernel
  c_assoc := by decide +kernel
  one_mul := by decide +kernel

def Sk4 : RankRing 6 where
  c := kc 4
  one := stdBasis 0
  c_comm := by decide +kernel
  c_assoc := by decide +kernel
  one_mul := by decide +kernel

theorem k2_H : ∀ i j k : Fin 6, finSum (fun a => kMat 2 k a * Sk2.c i j a) =
    finSum (fun a => finSum fun b => kMat 2 a i * kMat 2 b j * splitSextic.c a b k) := by
  decide +kernel

theorem k4_H : ∀ i j k : Fin 6, finSum (fun a => kMat 4 k a * Sk4.c i j a) =
    finSum (fun a => finSum fun b => kMat 4 a i * kMat 4 b j * splitSextic.c a b k) := by
  decide +kernel

theorem k2_one : matVec (kMat 2) Sk2.one = splitSextic.one := by
  funext i; revert i; decide +kernel

theorem k4_one : matVec (kMat 4) Sk4.one = splitSextic.one := by
  funext i; revert i; decide +kernel

theorem k2_det : matDet 6 (kMat 2) = 32 := by decide +kernel
theorem k4_det : matDet 6 (kMat 4) = 1024 := by decide +kernel

def k2Emb : RingEmbedding Sk2 splitSextic where
  mat := kMat 2
  det_ne_zero := by rw [k2_det]; decide
  map_one := k2_one
  map_mul := emb_mul _ _ _ k2_H

def k4Emb : RingEmbedding Sk4 splitSextic where
  mat := kMat 4
  det_ne_zero := by rw [k4_det]; decide
  map_one := k4_one
  map_mul := emb_mul _ _ _ k4_H

theorem no_cube_256 (dR : Int) (h : dR ^ 3 = 256) : False := by
  have hmono : StrictMono (fun a : Int => a ^ 3) := Odd.strictMono_pow ⟨1, by norm_num⟩
  by_cases h6 : dR ≤ 6
  · have h1 : dR ^ 3 ≤ 6 ^ 3 := hmono.monotone h6
    norm_num at h1
    omega
  · have h1 : (7 : Int) ^ 3 ≤ dR ^ 3 := hmono.monotone (show (7 : Int) ≤ dR by omega)
    norm_num at h1
    omega

theorem p4c :
    ((¬ ∃ dR : Int, ringDisc splitSextic = (16 * dR) ^ 3) ∧
      (∃ S2 : RankRing 6, (∃ e : RingEmbedding S2 splitSextic, matDet 6 e.mat = 32) ∧
        ringDisc S2 = 1024 ∧ ¬ ∃ dR : Int, ringDisc S2 = (16 * dR) ^ 3) ∧
      (∃ S4 : RankRing 6, (∃ e : RingEmbedding S4 splitSextic, matDet 6 e.mat = 1024) ∧
        ringDisc S4 = 1048576 ∧ (4096 : Int) ∣ ringDisc S4 ∧
        ¬ ∃ dR : Int, ringDisc S4 = (16 * dR) ^ 3)) := by
  have d2 : ringDisc Sk2 = 1024 := by
    rw [disc_emb6 Sk2 k2Emb, show k2Emb.mat = kMat 2 from rfl, k2_det]; norm_num
  have d4 : ringDisc Sk4 = 1048576 := by
    rw [disc_emb6 Sk4 k4Emb, show k4Emb.mat = kMat 4 from rfl, k4_det]; norm_num
  refine ⟨?_, ⟨Sk2, ⟨k2Emb, k2_det⟩, d2, ?_⟩, ⟨Sk4, ⟨k4Emb, k4_det⟩, d4, ?_, ?_⟩⟩
  · rintro ⟨dR, h⟩
    rw [disc6] at h
    have h' : (1 : Int) = 4096 * dR ^ 3 := by rw [h]; ring
    omega
  · rintro ⟨dR, h⟩
    rw [d2] at h
    have h' : (1024 : Int) = 4096 * dR ^ 3 := by rw [h]; ring
    omega
  · rw [d4]; norm_num
  · rintro ⟨dR, h⟩
    rw [d4] at h
    have h' : (1048576 : Int) = 4096 * dR ^ 3 := by rw [h]; ring
    exact no_cube_256 dR (by omega)

/-! ## Part 5 -/

theorem fs0 : (0 : Fin 5).succ = 1 := rfl
theorem fs1 : (1 : Fin 5).succ = 2 := rfl
theorem fs2 : (2 : Fin 5).succ = 3 := rfl
theorem fs3 : (3 : Fin 5).succ = 4 := rfl
theorem fs4 : (4 : Fin 5).succ = 5 := rfl

theorem const_mem (c : Fin 5 → Bool) (t : Int) : inHyperplaneSubring c (fun _ => t) := by
  refine ⟨fun i => by simp, ?_⟩
  simp [finSum_eq]

theorem close_add (c : Fin 5 → Bool) (x y : Fin 6 → Int) (hx : inHyperplaneSubring c x)
    (hy : inHyperplaneSubring c y) : inHyperplaneSubring c (fun i => x i + y i) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨fun i => ?_, ?_⟩
  · show (x i + y i - (x 0 + y 0)) % 2 = 0
    have := hx1 i
    have := hy1 i
    omega
  · have key : ∀ i : Fin 5, (if c i then ((x i.succ + y i.succ) - (x 0 + y 0)) / 2 else 0) =
        (if c i then (x i.succ - x 0) / 2 else 0) + (if c i then (y i.succ - y 0) / 2 else 0) := by
      intro i
      split_ifs
      · have := hx1 i.succ
        have := hy1 i.succ
        omega
      · simp
    show (finSum fun i : Fin 5 => if c i then ((x i.succ + y i.succ) - (x 0 + y 0)) / 2 else 0) % 2 = 0
    rw [finSum_eq] at hx2 hy2 ⊢
    simp only [key, Finset.sum_add_distrib]
    omega

theorem close_mul (c : Fin 5 → Bool) (x y : Fin 6 → Int) (hx : inHyperplaneSubring c x)
    (hy : inHyperplaneSubring c y) : inHyperplaneSubring c (fun i => x i * y i) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hxa : ∀ i, x i = x 0 + 2 * ((x i - x 0) / 2) := fun i => by have := hx1 i; omega
  have hya : ∀ i, y i = y 0 + 2 * ((y i - y 0) / 2) := fun i => by have := hy1 i; omega
  have prod : ∀ s : Fin 6, (x s * y s - x 0 * y 0) =
      2 * (x 0 * ((y s - y 0) / 2) + y 0 * ((x s - x 0) / 2) + 2 * (((x s - x 0) / 2) * ((y s - y 0) / 2))) := by
    intro s
    have e1 := hxa s
    have e2 := hya s
    generalize (x s - x 0) / 2 = a at e1 ⊢
    generalize (y s - y 0) / 2 = b at e2 ⊢
    rw [e1, e2]
    ring
  refine ⟨fun i => ?_, ?_⟩
  · show (x i * y i - x 0 * y 0) % 2 = 0
    rw [prod i]
    exact Int.mul_emod_right _ _
  · have key : ∀ i : Fin 5, (if c i then (x i.succ * y i.succ - x 0 * y 0) / 2 else 0) =
        x 0 * (if c i then (y i.succ - y 0) / 2 else 0) + y 0 * (if c i then (x i.succ - x 0) / 2 else 0)
        + 2 * (if c i then ((x i.succ - x 0) / 2) * ((y i.succ - y 0) / 2) else 0) := by
      intro i
      split_ifs
      · rw [prod i.succ, Int.mul_ediv_cancel_left _ (by norm_num : (2 : Int) ≠ 0)]
      · simp
    show (finSum fun i : Fin 5 => if c i then (x i.succ * y i.succ - x 0 * y 0) / 2 else 0) % 2 = 0
    rw [finSum_eq] at hx2 hy2 ⊢
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨A, hA⟩ : ∃ A, (∑ i : Fin 5, if c i then (x i.succ - x 0) / 2 else 0) = 2 * A :=
      ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx2)).symm⟩
    obtain ⟨B, hB⟩ : ∃ B, (∑ i : Fin 5, if c i then (y i.succ - y 0) / 2 else 0) = 2 * B :=
      ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hy2)).symm⟩
    rw [hA, hB, show ∀ a b s : Int, x 0 * (2 * b) + y 0 * (2 * a) + 2 * s =
      2 * (x 0 * b + y 0 * a + s) from fun a b s => by ring]
    exact Int.mul_emod_right _ _

theorem matVec_sum (M : Fin 6 → Fin 6 → Int) (v : Fin 6 → Int) :
    matVec M v = ∑ j, (fun i => M i j * v j) := by
  funext i
  simp only [matVec, finSum_eq, Finset.sum_apply]

theorem col_dec : ∀ b0 b1 b2 b3 b4 : Bool, ∀ p : Fin 5, ![b0, b1, b2, b3, b4] p = true →
    Int.natAbs (matDet 6 (hyperplaneBasisMat ![b0, b1, b2, b3, b4] p)) = 64 ∧
    ∀ j : Fin 6, inHyperplaneSubring ![b0, b1, b2, b3, b4]
      (fun i => hyperplaneBasisMat ![b0, b1, b2, b3, b4] p i j) := by
  unfold inHyperplaneSubring
  decide +kernel

def wit (c : Fin 5 → Bool) : Fin 5 × (Fin 6 → Int) × (Fin 6 → Int) × (Fin 6 → Int) :=
  match c 0, c 1, c 2, c 3, c 4 with
  | false, false, false, false, true => (1, ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 2, 0, 0])
  | false, false, false, true, false => (0, ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 2])
  | false, false, false, true, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0])
  | false, false, true, false, false => (0, ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 2])
  | false, false, true, false, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0])
  | false, false, true, true, false => (0, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0])
  | false, false, true, true, true => (0, ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![2, 0, 0, 2, 0, 0])
  | false, true, false, false, false => (0, ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2])
  | false, true, false, false, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0])
  | false, true, false, true, false => (0, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0])
  | false, true, false, true, true => (0, ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![2, 0, 2, 0, 0, 0])
  | false, true, true, false, false => (1, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0])
  | false, true, true, false, true => (1, ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0], ![2, 0, 0, 2, 0, 0])
  | false, true, true, true, false => (0, ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2], ![2, 0, 2, 0, 0, 0])
  | false, true, true, true, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 2, 0, 2, 0])
  | true, false, false, false, false => (0, ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 2])
  | true, false, false, false, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0])
  | true, false, false, true, false => (1, ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2])
  | true, false, false, true, true => (1, ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![2, 2, 0, 0, 0, 0])
  | true, false, true, false, false => (0, ![2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0])
  | true, false, true, false, true => (0, ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0], ![2, 2, 0, 0, 0, 0])
  | true, false, true, true, false => (0, ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 2], ![2, 2, 0, 0, 0, 0])
  | true, false, true, true, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 2, 0, 2, 0, 0])
  | true, true, false, false, false => (0, ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 2, 0])
  | true, true, false, false, true => (0, ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 2, 0], ![2, 2, 0, 0, 0, 0])
  | true, true, false, true, false => (0, ![0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2], ![2, 2, 0, 0, 0, 0])
  | true, true, false, true, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0], ![0, 2, 2, 0, 0, 0])
  | true, true, true, false, false => (0, ![0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 2], ![2, 0, 2, 0, 0, 0])
  | true, true, true, false, true => (0, ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0], ![0, 2, 2, 0, 0, 0])
  | true, true, true, true, false => (1, ![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2], ![0, 2, 0, 2, 0, 0])
  | _, _, _, _, _ => (0, ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0])

theorem wit_ok : ∀ b0 b1 b2 b3 b4 : Bool,
    (b0 = false ∨ b1 = false ∨ b2 = false ∨ b3 = false ∨ b4 = false) →
    (b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true) →
    inHyperplaneSubring ![b0, b1, b2, b3, b4] (wit ![b0, b1, b2, b3, b4]).2.1 ∧
    inHyperplaneSubring ![b0, b1, b2, b3, b4] (wit ![b0, b1, b2, b3, b4]).2.2.1 ∧
    inHyperplaneSubring ![b0, b1, b2, b3, b4] (wit ![b0, b1, b2, b3, b4]).2.2.2 ∧
    synthemeDet (wit ![b0, b1, b2, b3, b4]).1 (wit ![b0, b1, b2, b3, b4]).2.1
      (wit ![b0, b1, b2, b3, b4]).2.2.1 (wit ![b0, b1, b2, b3, b4]).2.2.2 % 16 ≠ 0 := by
  unfold inHyperplaneSubring
  decide +kernel

theorem or5_false (c : Fin 5 → Bool) (h : ∃ i, c i ≠ true) :
    c 0 = false ∨ c 1 = false ∨ c 2 = false ∨ c 3 = false ∨ c 4 = false := by
  obtain ⟨i, hi⟩ := h
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem or5_true (c : Fin 5 → Bool) (p : Fin 5) (h : c p = true) :
    c 0 = true ∨ c 1 = true ∨ c 2 = true ∨ c 3 = true ∨ c 4 = true := by
  rcases fin5_cases p with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem div16_all (c : Fin 5 → Bool) (hall : ∀ i, c i = true) (r : Fin 5) (x y z : Fin 6 → Int)
    (hx : inHyperplaneSubring c x) (hy : inHyperplaneSubring c y) (hz : inHyperplaneSubring c z) :
    16 ∣ synthemeDet r x y z := by
  have key : ∀ w : Fin 6 → Int, inHyperplaneSubring c w →
      (w = fun i => w 0 + 2 * ((w i - w 0) / 2)) ∧ ∃ t, ∑ i, (w i - w 0) / 2 = 2 * t := by
    intro w hw
    obtain ⟨h1, h2⟩ := hw
    refine ⟨funext fun i => ?_, ?_⟩
    · show w i = w 0 + 2 * ((w i - w 0) / 2)
      have := h1 i
      omega
    · simp only [finSum_eq, Fin.sum_univ_five, hall, fs0, fs1, fs2, fs3, fs4, eq_self_iff_true,
        if_true, ite_true] at h2
      refine ⟨((w 1 - w 0) / 2 + (w 2 - w 0) / 2 + (w 3 - w 0) / 2 + (w 4 - w 0) / 2 +
        (w 5 - w 0) / 2) / 2, ?_⟩
      rw [Fin.sum_univ_six]
      have : (w 0 - w 0) / 2 = 0 := by simp
      omega
  obtain ⟨ex, tx, hx'⟩ := key x hx
  obtain ⟨ey, ty, hy'⟩ := key y hy
  obtain ⟨ez, tz, hz'⟩ := key z hz
  rw [sd_eq, ex, ey, ez]
  exact div16_gen r (x 0) (y 0) (z 0) (fun i => (x i - x 0) / 2) (fun i => (y i - y 0) / 2)
    (fun i => (z i - z 0) / 2) tx ty tz hx' hy' hz'

theorem p5 :
    (∀ (c : Fin 5 → Bool) (p : Fin 5), c p = true →
      (inHyperplaneSubring c (fun _ => 1) ∧
        (∀ x y : Fin 6 → Int, inHyperplaneSubring c x → inHyperplaneSubring c y →
          inHyperplaneSubring c (fun i => x i + y i) ∧
          inHyperplaneSubring c (fun i => x i * y i)) ∧
        Int.natAbs (matDet 6 (hyperplaneBasisMat c p)) = 64 ∧
        (∀ v : Fin 6 → Int, inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v))) ∧
      ((∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
          inHyperplaneSubring c x → inHyperplaneSubring c y → inHyperplaneSubring c z →
          16 ∣ synthemeDet r x y z) ↔ (∀ i : Fin 5, c i = true))) := by
  intro c p hp
  have ht := or5_true c p hp
  have hc : c = ![c 0, c 1, c 2, c 3, c 4] := by
    funext i
    fin_cases i <;> rfl
  have hcd := col_dec (c 0) (c 1) (c 2) (c 3) (c 4) p (by rw [← hc]; exact hp)
  rw [← hc] at hcd
  obtain ⟨hdet, hcol⟩ := hcd
  refine ⟨⟨const_mem c 1, fun x y hx hy => ⟨close_add c x y hx hy, close_mul c x y hx hy⟩, hdet,
    fun v => ?_⟩, ⟨fun H => ?_, fun hall r x y z hx hy hz => div16_all c hall r x y z hx hy hz⟩⟩
  · rw [matVec_sum]
    exact Finset.sum_induction _ (inHyperplaneSubring c)
      (fun a b ha hb => close_add c a b ha hb) (const_mem c 0)
      (fun j _ => close_mul c _ _ (hcol j) (const_mem c (v j)))
  · by_contra hall
    push_neg at hall
    have hw := wit_ok (c 0) (c 1) (c 2) (c 3) (c 4) (or5_false c hall) ht
    rw [← hc] at hw
    obtain ⟨m1, m2, m3, hnd⟩ := hw
    have := H (wit c).1 _ _ _ m1 m2 m3
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_283498.main :=
  ⟨Sol.p1a, Sol.p1b, Sol.p1c, Sol.p2act, Sol.p2pf4, Sol.p2pf5, Sol.p2h1, Sol.p2h2, Sol.p3disc, Sol.p3edge, Sol.p3phi, Sol.p3s5, Sol.p4a, Sol.p4b, Sol.p4c, Sol.p5⟩
