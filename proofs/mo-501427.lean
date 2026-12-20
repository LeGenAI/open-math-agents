import OMAStatements.S_mo_501427
import Mathlib

open OMA.S_mo_501427

namespace Sol

/-! Part 1: the boundary walk of a single transverse crossing. -/

theorem p1a : ∀ x y : Fin 4, iterPerm boundaryPerm ((x.val + 4 - y.val) % 4) x = y := by
  decide

theorem p1b : ∀ x : Fin 4, iterPerm boundaryPerm 4 x = x := by
  decide

theorem p1c (k : Nat) (hk1 : 0 < k) (hk2 : k < 4) : ∀ x : Fin 4, iterPerm boundaryPerm k x ≠ x := by
  interval_cases k <;> decide

theorem p1d (g : Nat) (hg : g ≥ 1) :
    closedSurfaceEuler g - (1 - 2) + 1 = closedSurfaceEuler (g - 1) := by
  have h : ((g - 1 : Nat) : Int) = (g : Int) - 1 := by
    first
    | omega
    | (rw [Nat.cast_sub hg]; simp)
  unfold closedSurfaceEuler
  rw [h]
  ring

/-! Part 2: handleslides on intersection matrices. -/

theorem row_zero' {g : Nat} (hg : g ≥ 1) (M : Fin g → Fin g → Int) (cs : Fin g → Int)
    (j : Fin g) : applyRowSlides M cs ⟨0, hg⟩ j = M ⟨0, hg⟩ j := by
  first
  | exact if_pos rfl
  | simp [applyRowSlides]

theorem row_ne {g : Nat} (hg : g ≥ 1) (M : Fin g → Fin g → Int) (cs : Fin g → Int)
    (i j : Fin g) (hi : i.val ≠ 0) :
    applyRowSlides M cs i j = M i j + cs i * M ⟨0, hg⟩ j := by
  first
  | exact if_neg hi
  | simp [applyRowSlides, hi]

theorem col_zero' {g : Nat} (hg : g ≥ 1) (M : Fin g → Fin g → Int) (ds : Fin g → Int)
    (i : Fin g) : applyColSlides M ds i ⟨0, hg⟩ = M i ⟨0, hg⟩ := by
  first
  | exact if_pos rfl
  | simp [applyColSlides]

theorem col_ne {g : Nat} (hg : g ≥ 1) (M : Fin g → Fin g → Int) (ds : Fin g → Int)
    (i j : Fin g) (hj : j.val ≠ 0) :
    applyColSlides M ds i j = M i j + ds j * M i ⟨0, hg⟩ := by
  first
  | exact if_neg hj
  | simp [applyColSlides, hj]

/-! Part 3: the symplectic lattice. -/

theorem zVecSum_apply {d : Nat} (k : Nat) (f : Fin k → Fin d → Int) (t : Fin d) :
    zVecSum k f t = ∑ i : Fin k, f i t := by
  induction k with
  | zero => simp [zVecSum, zVecZero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [zVecSum, zVecAdd]
    rw [ih]
    rfl

theorem decomp_eval {d : Nat} (L : SympLattice d) (a0 b0 y : Fin d → Int) (a b : Int)
    (w : Fin d → Int) :
    L.ω (zVecAdd (zVecAdd (zVecSmul a a0) (zVecSmul b b0)) y) w
      = a * L.ω a0 w + b * L.ω b0 w + L.ω y w := by
  have e1 := L.ω_add_left (zVecAdd (zVecSmul a a0) (zVecSmul b b0)) y w
  have e2 := L.ω_add_left (zVecSmul a a0) (zVecSmul b b0) w
  have e3 := L.ω_smul_left a a0 w
  have e4 := L.ω_smul_left b b0 w
  linear_combination e1 + e2 + e3 + e4

theorem part3a {d : Nat} (L : SympLattice d) (a0 b0 : Fin d → Int)
    (hε : L.ω a0 b0 * L.ω a0 b0 = 1) (x : Fin d → Int) :
    ∃ (a b : Int) (y : Fin d → Int),
      x = zVecAdd (zVecAdd (zVecSmul a a0) (zVecSmul b b0)) y ∧
      L.ω y a0 = 0 ∧ L.ω y b0 = 0 ∧
      (∀ (a' b' : Int) (y' : Fin d → Int),
        x = zVecAdd (zVecAdd (zVecSmul a' a0) (zVecSmul b' b0)) y' →
        L.ω y' a0 = 0 → L.ω y' b0 = 0 →
        a' = a ∧ b' = b ∧ y' = y) := by
  have haa := L.ω_alt a0
  have hbb := L.ω_alt b0
  have hba := L.ω_skew b0 a0
  obtain ⟨a, b, y, hx, ha, hb⟩ : ∃ (a b : Int) (y : Fin d → Int),
      x = zVecAdd (zVecAdd (zVecSmul a a0) (zVecSmul b b0)) y ∧
      a = L.ω a0 b0 * L.ω x b0 ∧ b = -(L.ω a0 b0 * L.ω x a0) := by
    refine ⟨L.ω a0 b0 * L.ω x b0, -(L.ω a0 b0 * L.ω x a0),
      zVecAdd x (zVecAdd (zVecSmul (-(L.ω a0 b0 * L.ω x b0)) a0)
        (zVecSmul (L.ω a0 b0 * L.ω x a0) b0)), ?_, rfl, rfl⟩
    funext t
    simp only [zVecAdd, zVecSmul]
    ring
  have ex := decomp_eval L a0 b0 y a b a0
  have ex' := decomp_eval L a0 b0 y a b b0
  rw [← hx] at ex ex'
  have hya : L.ω y a0 = 0 := by
    linear_combination -ex - a * haa - b * hba + (L.ω a0 b0) * hb - (L.ω x a0) * hε
  have hyb : L.ω y b0 = 0 := by
    linear_combination -ex' - (L.ω a0 b0) * ha - b * hbb - (L.ω x b0) * hε
  refine ⟨a, b, y, hx, hya, hyb, ?_⟩
  intro a' b' y' hx' hy'a hy'b
  have ey := decomp_eval L a0 b0 y' a' b' a0
  have ey' := decomp_eval L a0 b0 y' a' b' b0
  rw [← hx'] at ey ey'
  have hA : a' = a := by
    linear_combination -ha - (L.ω a0 b0) * ey' - a' * hε - (L.ω a0 b0) * b' * hbb
      - (L.ω a0 b0) * hy'b
  have hB : b' = b := by
    linear_combination -hb + (L.ω a0 b0) * ey + (L.ω a0 b0) * a' * haa
      + (L.ω a0 b0) * b' * hba + (L.ω a0 b0) * hy'a - b' * hε
  refine ⟨hA, hB, ?_⟩
  funext t
  have h1 := congrFun hx t
  have h2 := congrFun hx' t
  simp only [zVecAdd, zVecSmul] at h1 h2
  linear_combination h1 - h2 - (a0 t) * hA - (b0 t) * hB

theorem orth_self {d : Nat} (L : SympLattice d) (u a : Fin d → Int) (c : Int)
    (hua : L.ω u a = 0) : L.ω (zVecAdd u (zVecSmul c a)) a = 0 := by
  have e1 := L.ω_add_left u (zVecSmul c a) a
  have e2 := L.ω_smul_left c a a
  have e3 := L.ω_alt a
  linear_combination e1 + e2 + hua + c * e3

theorem orth_other {d : Nat} (L : SympLattice d) (u a b : Fin d → Int)
    (hε : L.ω a b * L.ω a b = 1) :
    L.ω (zVecAdd u (zVecSmul (-(L.ω a b * L.ω u b)) a)) b = 0 := by
  have e1 := L.ω_add_left u (zVecSmul (-(L.ω a b * L.ω u b)) a) b
  have e2 := L.ω_smul_left (-(L.ω a b * L.ω u b)) a b
  linear_combination e1 + e2 + (-(L.ω u b)) * hε

theorem iso_aux {d : Nat} (L : SympLattice d) (u v a : Fin d → Int) (c e : Int)
    (huv : L.ω u v = 0) (hua : L.ω u a = 0) (hva : L.ω v a = 0) :
    L.ω (zVecAdd u (zVecSmul c a)) (zVecAdd v (zVecSmul e a)) = 0 := by
  have e1 := L.ω_add_left u (zVecSmul c a) (zVecAdd v (zVecSmul e a))
  have e2 := L.ω_smul_left c a (zVecAdd v (zVecSmul e a))
  have s1 := L.ω_skew u (zVecAdd v (zVecSmul e a))
  have s2 := L.ω_skew a (zVecAdd v (zVecSmul e a))
  have f1 := L.ω_add_left v (zVecSmul e a) u
  have f2 := L.ω_smul_left e a u
  have s3 := L.ω_skew v u
  have s4 := L.ω_skew a u
  have g1 := L.ω_add_left v (zVecSmul e a) a
  have g2 := L.ω_smul_left e a a
  have alt := L.ω_alt a
  linear_combination e1 + e2 + s1 + c * s2 - f1 - f2 - s3 - e * s4 - c * g1 - c * g2
    - c * e * alt + huv + e * hua - c * hva

theorem linIndep_drop {d n : Nat} (α : Fin (n + 1) → Fin d → Int) (a : Fin n → Int)
    (h : ZLinIndep (n + 1) α) :
    ZLinIndep n (fun i => zVecAdd (α i.succ) (zVecSmul (a i) (α 0))) := by
  intro c hc i
  have hc' : ∀ t : Fin d, ∑ j : Fin n, c j * (α j.succ t + a j * α 0 t) = 0 := by
    intro t
    have := congrFun hc t
    rw [zVecSum_apply] at this
    simpa only [zVecSmul, zVecAdd, zVecZero] using this
  have hsum : zVecSum (n + 1)
      (fun j => zVecSmul ((Fin.cons (∑ j : Fin n, c j * a j) c : Fin (n + 1) → Int) j) (α j))
      = zVecZero d := by
    funext t
    rw [zVecSum_apply, Fin.sum_univ_succ]
    simp only [zVecSmul, zVecZero, Fin.cons_zero, Fin.cons_succ]
    have e : ∑ j : Fin n, c j * (α j.succ t + a j * α 0 t)
        = (∑ j : Fin n, c j * a j) * α 0 t + ∑ j : Fin n, c j * α j.succ t := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linear_combination hc' t - e
  have key := h _ hsum i.succ
  simpa only [Fin.cons_succ] using key

/-- The handleslid family: `α (i+1)` slid over `α 0` so that it becomes orthogonal to `b0`. -/
def shift {d n : Nat} (ω : (Fin d → Int) → (Fin d → Int) → Int)
    (α : Fin (n + 1) → Fin d → Int) (b0 : Fin d → Int) (i : Fin n) : Fin d → Int :=
  zVecAdd (α i.succ) (zVecSmul (-(ω (α 0) b0 * ω (α i.succ) b0)) (α 0))

theorem family {d n : Nat} (L : SympLattice d) (α : Fin (n + 1) → Fin d → Int)
    (b0 : Fin d → Int) (hε : L.ω (α 0) b0 * L.ω (α 0) b0 = 1)
    (hα : ∀ i j, L.ω (α i) (α j) = 0) :
    (∀ i, L.ω (shift L.ω α b0 i) (α 0) = 0 ∧ L.ω (shift L.ω α b0 i) b0 = 0) ∧
    (∀ i j, L.ω (shift L.ω α b0 i) (shift L.ω α b0 j) = 0) ∧
    (ZLinIndep (n + 1) α → ZLinIndep n (shift L.ω α b0)) := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j => ?_, fun h => ?_⟩
  · exact orth_self L (α i.succ) (α 0) _ (hα i.succ 0)
  · exact orth_other L (α i.succ) (α 0) b0 hε
  · exact iso_aux L (α i.succ) (α j.succ) (α 0) _ _ (hα _ _) (hα _ _) (hα _ _)
  · exact linIndep_drop α (fun i => -(L.ω (α 0) b0 * L.ω (α i.succ) b0)) h

theorem part3b {d n : Nat} (L : SympLattice d) (α β : Fin (n + 1) → Fin d → Int)
    (hε : L.ω (α 0) (β 0) * L.ω (α 0) (β 0) = 1)
    (hα : ∀ i j, L.ω (α i) (α j) = 0) (hβ : ∀ i j, L.ω (β i) (β j) = 0) :
    ∃ (α' β' : Fin n → (Fin d → Int)),
      (∀ i : Fin n,
        L.ω (α' i) (α 0) = 0 ∧ L.ω (α' i) (β 0) = 0 ∧
        L.ω (β' i) (α 0) = 0 ∧ L.ω (β' i) (β 0) = 0) ∧
      (∀ i j : Fin n, L.ω (α' i) (α' j) = 0 ∧ L.ω (β' i) (β' j) = 0) ∧
      (ZLinIndep (n + 1) α → ZLinIndep n α') ∧
      (ZLinIndep (n + 1) β → ZLinIndep n β') := by
  have hε' : L.ω (β 0) (α 0) * L.ω (β 0) (α 0) = 1 := by
    have s := L.ω_skew (β 0) (α 0)
    rw [s]
    linear_combination hε
  obtain ⟨hA1, hA2, hA3⟩ := family L α (β 0) hε hα
  obtain ⟨hB1, hB2, hB3⟩ := family L β (α 0) hε' hβ
  exact ⟨shift L.ω α (β 0), shift L.ω β (α 0),
    fun i => ⟨(hA1 i).1, (hA1 i).2, (hB1 i).2, (hB1 i).1⟩,
    fun i j => ⟨hA2 i j, hB2 i j⟩, hA3, hB3⟩

/-! Part 4: connectedness after capping. -/

theorem part4_aux {V : Nat} (G : RegionGraph V) (inRest onBdry : Fin V → Bool)
    (hb : ∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true)
    {x v : Fin V} (h : Reachable G.adj x v) :
    inRest v = true →
      (inRest x = true → Reachable (cappedAdj G inRest onBdry) (some x) (some v)) ∧
      (inRest x = false → Reachable (cappedAdj G inRest onBdry) none (some v)) := by
  induction h with
  | refl x =>
    intro hv
    refine ⟨fun _ => Reachable.refl _, fun hx => ?_⟩
    rw [hv] at hx
    cases hx
  | @step x y z hxy _ ih =>
    intro hz
    have ih' := ih hz
    constructor
    · intro hx
      cases hy : inRest y
      · exact Reachable.step
          (show cappedAdj G inRest onBdry (some x) none from ⟨hx, hb x y hx hy hxy⟩) (ih'.2 hy)
      · exact Reachable.step
          (show cappedAdj G inRest onBdry (some x) (some y) from ⟨hx, hy, hxy⟩) (ih'.1 hy)
    · intro hx
      cases hy : inRest y
      · exact ih'.2 hy
      · exact Reachable.step
          (show cappedAdj G inRest onBdry none (some y) from
            ⟨hy, hb y x hy hx (G.symm x y hxy)⟩) (ih'.1 hy)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_501427.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨(x.val + 4 - y.val) % 4, Nat.mod_lt _ (by norm_num), Sol.p1a x y⟩
  · exact Sol.p1b
  · intro k hk1 hk2
    exact Sol.p1c k hk1 hk2
  · intro g hg
    exact Sol.p1d g hg
  · intro g hg M hM
    have h2 : M ⟨0, hg⟩ ⟨0, hg⟩ * M ⟨0, hg⟩ ⟨0, hg⟩ = 1 := by
      rcases hM with h | h <;> rw [h] <;> norm_num
    refine ⟨fun i => -(M i ⟨0, hg⟩ * M ⟨0, hg⟩ ⟨0, hg⟩),
      fun j => -(M ⟨0, hg⟩ j * M ⟨0, hg⟩ ⟨0, hg⟩), ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Sol.col_zero' hg, Sol.row_zero' hg]
    · intro j hj
      rw [Sol.col_ne hg _ _ _ _ hj, Sol.row_zero' hg, Sol.row_zero' hg]
      linear_combination (-(M ⟨0, hg⟩ j)) * h2
    · intro i hi
      rw [Sol.col_zero' hg, Sol.row_ne hg _ _ _ _ hi]
      linear_combination (-(M i ⟨0, hg⟩)) * h2
  · intro d g hg L α β hε hα hβ
    have hεε : L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) * L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = 1 := by
      rcases hε with h | h <;> rw [h] <;> norm_num
    refine ⟨fun x => Sol.part3a L _ _ hεε x, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    have h0 : (⟨0, hg⟩ : Fin (n + 1)) = 0 := by first | rfl | simp
    rw [h0] at hεε
    rw [h0, Nat.add_sub_cancel]
    exact Sol.part3b L α β hεε hα hβ
  · intro V G inRest onBdry hb hconn u v hu hv
    exact (Sol.part4_aux G inRest onBdry hb (hconn u v) hv).1 hu
