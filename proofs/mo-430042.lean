import OMAStatements.S_mo_430042
import Mathlib

namespace Sol
open OMA.S_mo_430042

theorem finSum_eq : ∀ {r : Nat} (f : Fin r → Int), finSum f = ∑ i, f i
  | 0, f => by
    rw [Fin.sum_univ_zero]
    rfl
  | r + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq (fun i : Fin r => f i.castSucc)]
    rfl

theorem pos_neg (x : Int) :
    x = max x 0 - max (-x) 0 ∧ 0 ≤ max x 0 ∧ 0 ≤ max (-x) 0 ∧ max (-x) 0 * max x 0 = 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    refine ⟨by ring, le_refl _, neg_nonneg.mpr h, by ring⟩
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    refine ⟨by ring, h, le_refl _, by ring⟩

theorem neg_core {r : Nat} (M : Fin r → Fin r → Int) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (a b v : Fin r → Int) (hab : ∀ j, v j = a j - b j) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (hba : ∀ j, b j * a j = 0) (hv : ∀ i, matVec M v i ≤ 0) :
    0 ≤ bilinForm M b b := by
  have hvsum : ∀ i, ∑ j, M i j * v j = ∑ j, M i j * a j - ∑ j, M i j * b j := by
    intro i
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hab j]; ring
  have h1 : 0 ≤ ∑ i, b i * ∑ j, M i j * a j := by
    apply Finset.sum_nonneg
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij
      rw [show b i * (M i i * a i) = M i i * (b i * a i) by ring, hba i, mul_zero]
    · exact mul_nonneg (hb i) (mul_nonneg (hoff i j hij) (ha j))
  have h2 : ∑ i, b i * ∑ j, M i j * v j ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have h := hv i
    simp only [matVec, finSum_eq] at h
    nlinarith [hb i, h]
  have h3 : ∑ i, b i * ∑ j, M i j * b j =
      ∑ i, b i * ∑ j, M i j * a j - ∑ i, b i * ∑ j, M i j * v j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hvsum i]
    ring
  simp only [bilinForm, matVec, finSum_eq]
  linarith

theorem negativity {r : Nat} (E : ExceptionalIntersection r) (v : Fin r → Int)
    (hv : ∀ i, matVec E.M v i ≤ 0) : ∀ i, 0 ≤ v i := by
  have hc := neg_core E.M E.off_diag_nonneg (fun j => max (v j) 0) (fun j => max (-v j) 0) v
    (fun j => (pos_neg (v j)).1) (fun j => (pos_neg (v j)).2.1)
    (fun j => (pos_neg (v j)).2.2.1) (fun j => (pos_neg (v j)).2.2.2) hv
  have h0 := E.neg_def _ (le_antisymm (E.neg_semidef _) hc)
  intro i
  have h1 : max (-v i) 0 = 0 := h0 i
  have h2 : -v i ≤ max (-v i) 0 := le_max_left _ _
  linarith

theorem zero_of_trivial {r : Nat} (E : ExceptionalIntersection r) (v : Fin r → Int)
    (hv : ∀ i, matVec E.M v i = 0) : ∀ i, v i = 0 := by
  apply E.neg_def v
  simp only [bilinForm, finSum_eq, hv, mul_zero, Finset.sum_const_zero]

theorem ab_eq {G : AbGroupData} {a b : G.El} (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 : G.add (G.add a (G.neg b)) b = b := by rw [h, G.zero_add]
  rw [G.add_assoc, G.add_left_neg, G.add_comm, G.zero_add] at h1
  exact h1

theorem Kcoeff (B : BirationalSystem) {W Z : B.Model} (p : B.Mor W Z) (F : B.Val)
    (hZ : B.IsDivisorOn F Z) : B.coeff F (B.K W) = B.coeff F (B.K Z) := by
  have h := B.ramif_zero_on_strict p F hZ
  rw [B.coeff_pb_on_strict p F (B.K Z) hZ] at h
  exact ab_eq h

theorem part2 (B : BirationalSystem) (Y W1 W2 : B.Model)
    (q1 : B.Mor W1 Y) (q2 : B.Mor W2 Y) (ΔY : B.Divs Y) (F : B.Val)
    (h1 : B.IsDivisorOn F W1) (h2 : B.IsDivisorOn F W2) :
    discrepVia B q1 ΔY F = discrepVia B q2 ΔY F := by
  obtain ⟨W3, p1, p2, hc⟩ := B.commonDom q1 q2
  have e1 : B.coeff F (B.K W1) = B.coeff F (B.K W2) :=
    (Kcoeff B p1 F h1).symm.trans (Kcoeff B p2 F h2)
  have e2 : B.coeff F (B.pb q1 (B.divAdd (B.K Y) ΔY)) =
      B.coeff F (B.pb q2 (B.divAdd (B.K Y) ΔY)) := by
    calc B.coeff F (B.pb q1 (B.divAdd (B.K Y) ΔY))
        = B.coeff F (B.pb p1 (B.pb q1 (B.divAdd (B.K Y) ΔY))) :=
          (B.coeff_pb_on_strict p1 F _ h1).symm
      _ = B.coeff F (B.pb (B.compMor q1 p1) (B.divAdd (B.K Y) ΔY)) := by rw [B.pb_comp]
      _ = B.coeff F (B.pb (B.compMor q2 p2) (B.divAdd (B.K Y) ΔY)) := by rw [hc]
      _ = B.coeff F (B.pb p2 (B.pb q2 (B.divAdd (B.K Y) ΔY))) := by rw [B.pb_comp]
      _ = B.coeff F (B.pb q2 (B.divAdd (B.K Y) ΔY)) := B.coeff_pb_on_strict p2 F _ h2
  unfold discrepVia
  rw [e1, e2]

theorem part3 (B : BirationalSystem) (X Y Z : B.Model)
    (f : B.Mor Y X) (g : B.Mor Z X) (ΔY : B.Divs Y) (ΔX : B.Divs X) (F : B.Val)
    (H : B.divAdd (B.K Y) ΔY = B.pb f (B.divAdd (B.K X) ΔX))
    (hZ : B.IsDivisorOn F Z) :
    ∃ (W : B.Model) (p : B.Mor W Z) (q : B.Mor W Y),
      B.compMor g p = B.compMor f q ∧
      B.IsDivisorOn F W ∧
      discrepVia B q ΔY F = discrepVia B (B.compMor g p) ΔX F ∧
      discrepVia B (B.compMor g p) ΔX F = discrepVia B g ΔX F := by
  obtain ⟨W, p, q, hc⟩ := B.commonDom g f
  refine ⟨W, p, q, hc, B.lift_divisor p F hZ, ?_, ?_⟩
  · unfold discrepVia
    rw [H, ← B.pb_comp, hc]
  · unfold discrepVia
    rw [B.pb_comp, B.coeff_pb_on_strict p F _ hZ, Kcoeff B p F hZ]

theorem matW_form (v : Fin 2 → Int) :
    bilinForm matW v v = -(v 0 ^ 2 + (v 0 - v 1) ^ 2) := by
  have e00 : matW 0 0 = -2 := by decide
  have e01 : matW 0 1 = 1 := by decide
  have e10 : matW 1 0 = 1 := by decide
  have e11 : matW 1 1 = -1 := by decide
  simp only [bilinForm, matVec, finSum_eq, Fin.sum_univ_two]
  rw [e00, e01, e10, e11]
  ring

def matWE : ExceptionalIntersection 2 where
  M := matW
  symm := by decide
  off_diag_nonneg := by decide
  neg_semidef := by
    intro v
    rw [matW_form]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
  neg_def := by
    intro v hv
    rw [matW_form] at hv
    have h0 : v 0 * v 0 = 0 := by
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 0 - v 1)]
    have h0' : v 0 = 0 := mul_self_eq_zero.mp h0
    have h1 : (v 0 - v 1) * (v 0 - v 1) = 0 := by
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 0 - v 1)]
    have h1' : v 0 - v 1 = 0 := mul_self_eq_zero.mp h1
    have h1v : v 1 = 0 := by linarith
    exact Fin.forall_fin_two.mpr ⟨h0', h1v⟩

theorem part4 :
    ¬ FanRefines fanZ fanY ∧
     ¬ FanRefines fanY fanZ ∧
     FanRefines fanW fanY ∧
     FanRefines fanW fanZ ∧
     (∃ E : ExceptionalIntersection 2, E.M = matW) ∧
     matVec matW pullbackE ⟨1, Nat.lt_succ_self 1⟩ = 0 ∧
     matVec matW pullbackE ⟨0, Nat.zero_lt_succ 1⟩ = -1 ∧
     relDiscrepWY ⟨1, Nat.lt_succ_self 1⟩ = toricDiscrepA2 (1, 2) ∧
     relCanWY ⟨1, Nat.lt_succ_self 1⟩ ≠ toricDiscrepA2 (1, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨matWE, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h (1, 1) (by simp [fanY])
    simp [fanZ] at h1
  · intro h
    have h1 := h (1, 2) (by simp [fanZ])
    simp [fanY] at h1
  · intro r hr
    simp [fanY] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]
  · intro r hr
    simp [fanZ] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]
  · decide
  · decide
  · decide
  · decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_430042.main :=
  ⟨fun r E v => ⟨Sol.negativity E v, Sol.zero_of_trivial E v⟩,
   Sol.part2, Sol.part3, Sol.part4⟩
