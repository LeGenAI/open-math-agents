import OMAStatements.S_mo_308750
import Mathlib

namespace Sol

open OMA.S_mo_308750

/-! Raw consequences of the ordered-field laws -/

theorem add_zero_aux (F : OrdField) (a : F.carrier) : F.add a F.zero = a :=
  (F.add_comm a F.zero).trans (F.zero_add a)

theorem neg_add_aux (F : OrdField) (a : F.carrier) : F.add (F.neg a) a = F.zero :=
  (F.add_comm (F.neg a) a).trans (F.add_neg a)

theorem add_left_cancel_aux (F : OrdField) {c x y : F.carrier}
    (h : F.add c x = F.add c y) : x = y := by
  have hx : x = F.add (F.neg c) (F.add c x) := by
    rw [← F.add_assoc, neg_add_aux, F.zero_add]
  have hy : y = F.add (F.neg c) (F.add c y) := by
    rw [← F.add_assoc, neg_add_aux, F.zero_add]
  rw [hx, hy, h]

theorem mul_zero_aux (F : OrdField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  apply add_left_cancel_aux F (c := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero_aux]

/-! The field and order structures carried by an `OrdField` -/

def ringOf (F : OrdField) : CommRing F.carrier where
  add := F.add
  add_assoc := F.add_assoc
  zero := F.zero
  zero_add := F.zero_add
  add_zero := add_zero_aux F
  nsmul := @nsmulRec F.carrier ⟨F.zero⟩ ⟨F.add⟩
  neg := F.neg
  zsmul := @zsmulRec F.carrier ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec F.carrier ⟨F.zero⟩ ⟨F.add⟩)
  neg_add_cancel := neg_add_aux F
  add_comm := F.add_comm
  mul := F.mul
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => (F.mul_comm F.zero a).trans (mul_zero_aux F a)
  mul_zero := mul_zero_aux F
  mul_assoc := F.mul_assoc
  one := F.one
  one_mul := F.one_mul
  mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
  mul_comm := F.mul_comm

theorem isFieldOf (F : OrdField) : @IsField F.carrier (ringOf F).toRing.toSemiring := by
  letI := ringOf F
  exact ⟨⟨F.zero, F.one, F.zero_ne_one⟩, F.mul_comm,
    fun {a} ha => ⟨F.inv a, F.mul_inv_cancel a ha⟩⟩

noncomputable instance fieldInst (F : OrdField) : Field F.carrier :=
  @IsField.toField F.carrier (ringOf F).toRing (isFieldOf F)

noncomputable instance loInst (F : OrdField) : LinearOrder F.carrier where
  le := F.le
  le_refl := F.le_refl
  le_trans := F.le_trans
  le_antisymm := F.le_antisymm
  le_total := F.le_total
  toDecidableLE := Classical.decRel _

theorem tr_add (F : OrdField) (a b : F.carrier) : F.add a b = a + b := rfl
theorem tr_mul (F : OrdField) (a b : F.carrier) : F.mul a b = a * b := rfl
theorem tr_neg (F : OrdField) (a : F.carrier) : F.neg a = -a := rfl
theorem tr_zero (F : OrdField) : F.zero = (0 : F.carrier) := rfl
theorem tr_one (F : OrdField) : F.one = (1 : F.carrier) := rfl
theorem tr_sub (F : OrdField) (a b : F.carrier) : F.sub a b = a - b := rfl
theorem tr_le (F : OrdField) (a b : F.carrier) : F.le a b ↔ a ≤ b := Iff.rfl

theorem tr_lt (F : OrdField) (a b : F.carrier) : F.lt a b ↔ a < b := by
  show F.le a b ∧ a ≠ b ↔ a < b
  rw [lt_iff_le_and_ne]
  exact Iff.rfl

theorem zero_le_one_aux (F : OrdField) : F.le F.zero F.one := by
  rcases F.le_total F.zero F.one with h | h
  · exact h
  · have h2 : F.le F.zero (F.neg F.one) := by
      have h3 := F.add_le_add_left F.one F.zero (F.neg F.one) h
      rwa [neg_add_aux, add_zero_aux] at h3
    have h3 := F.mul_nonneg _ _ h2 h2
    have e : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
      have e' : ((-1 : F.carrier) * (-1)) = 1 := by ring
      exact e'
    rw [e] at h3
    exact h3

instance isoInst (F : OrdField) : IsStrictOrderedRing F.carrier := by
  haveI : IsOrderedAddMonoid F.carrier :=
    { add_le_add_left := fun a b h c => by
        show F.le (F.add a c) (F.add b c)
        rw [F.add_comm a c, F.add_comm b c]
        exact F.add_le_add_left a b c h }
  haveI : ZeroLEOneClass F.carrier := ⟨zero_le_one_aux F⟩
  exact IsStrictOrderedRing.of_mul_pos (fun a b ha hb =>
    lt_of_le_of_ne (F.mul_nonneg a b ha.le hb.le : (0 : F.carrier) ≤ a * b)
      (mul_ne_zero ha.ne' hb.ne').symm)

theorem tr_ofNat (F : OrdField) (n : ℕ) : F.ofNat n = (n : F.carrier) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    rfl
  | succ k ih =>
    rw [Nat.cast_succ, ← ih]
    rfl

theorem ofNat4 (F : OrdField) : F.ofNat 4 = (4 : F.carrier) := by
  rw [tr_ofNat]
  norm_num

theorem ofNat3 (F : OrdField) : F.ofNat 3 = (3 : F.carrier) := by
  rw [tr_ofNat]
  norm_num

theorem ofNat2 (F : OrdField) : F.ofNat 2 = (2 : F.carrier) := by
  rw [tr_ofNat]
  norm_num

/-! Convex combinations -/

theorem cc_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t u v b : K}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : u ≤ b) (hv : v ≤ b) : (1 - t) * u + t * v ≤ b := by
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hv h0]

theorem le_cc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t u v a : K}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : a ≤ u) (hv : a ≤ v) : a ≤ (1 - t) * u + t * v := by
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hv h0]

theorem lerp_eq {F : OrdField} (p q : Pt F) (t : F.carrier) :
    lerp F p q t = ⟨(1 - t) * p.x + t * q.x, (1 - t) * p.y + t * q.y⟩ := rfl

theorem lerp_swap {F : OrdField} (p q : Pt F) (t : F.carrier) :
    lerp F q p t = lerp F p q (1 - t) := by
  rw [lerp_eq, lerp_eq]
  congr 1 <;> ring

theorem lerp_zero {F : OrdField} (p q : Pt F) : lerp F p q 0 = p := by
  rw [lerp_eq]
  cases p
  simp

theorem lerp_one {F : OrdField} (p q : Pt F) : lerp F p q 1 = q := by
  rw [lerp_eq]
  cases q
  simp

/-! Part 1 -/

theorem sees_symm {F : OrdField} (P : Pt F → Prop) (p q : Pt F) :
    Sees F P p q ↔ Sees F P q p := by
  have key : ∀ a b : Pt F, Sees F P a b → Sees F P b a := by
    intro a b h t ht0 ht1
    rw [lerp_swap]
    have h0 : (0 : F.carrier) ≤ t := ht0
    have h1 : t ≤ (1 : F.carrier) := ht1
    exact h (1 - t) (show (0 : F.carrier) ≤ 1 - t by linarith)
      (show 1 - t ≤ (1 : F.carrier) by linarith)
  exact ⟨key p q, key q p⟩

theorem star {F : OrdField} (P : Pt F → Prop) (g q : Pt F) (hv : VisRegion F P g q)
    (t : F.carrier) (ht0 : F.le F.zero t) (ht1 : F.le t F.one) :
    VisRegion F P g (lerp F g q t) := by
  intro s hs0 hs1
  have e : lerp F g (lerp F g q t) s = lerp F g q (s * t) := by
    simp only [lerp_eq]
    congr 1 <;> ring
  rw [e]
  have h0 : (0 : F.carrier) ≤ t := ht0
  have h1 : t ≤ (1 : F.carrier) := ht1
  have h2 : (0 : F.carrier) ≤ s := hs0
  have h3 : s ≤ (1 : F.carrier) := hs1
  exact hv (s * t) (show (0 : F.carrier) ≤ s * t from mul_nonneg h2 h0)
    (show s * t ≤ (1 : F.carrier) by nlinarith)

theorem convex_poly {F : OrdField} (H : List (HalfPlane F)) : IsConvex F (ConvexPoly F H) := by
  intro p q hp hq t ht0 ht1 h hh
  have h0 : (0 : F.carrier) ≤ t := ht0
  have h1 : t ≤ (1 : F.carrier) := ht1
  have hp' : h.a * p.x + h.b * p.y ≤ h.c := hp h hh
  have hq' : h.a * q.x + h.b * q.y ≤ h.c := hq h hh
  show h.a * ((1 - t) * p.x + t * q.x) + h.b * ((1 - t) * p.y + t * q.y) ≤ h.c
  nlinarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hq' h0]

theorem convex_guard {F : OrdField} (H : List (HalfPlane F)) (g : Pt F)
    (hg : ConvexPoly F H g) : IsGuardedBy F (ConvexPoly F H) [g] := by
  intro q hq
  exact ⟨g, by simp, convex_poly H g q hg hq⟩

theorem holes_vis {F : OrdField} (outer : Pt F → Prop) (holes : List (Pt F → Prop))
    (hc : IsConvex F outer) (p q : Pt F) :
    Sees F (PolyWithHoles F outer holes) p q ↔
      outer p ∧ outer q ∧
        ∀ H, H ∈ holes → ∀ t : F.carrier, F.le F.zero t → F.le t F.one →
          ¬ H (lerp F p q t) := by
  constructor
  · intro h
    refine ⟨?_, ?_, fun H hH t ht0 ht1 => (h t ht0 ht1).2 H hH⟩
    · have h0 := (h 0 (F.le_refl _) (zero_le_one_aux F)).1
      rwa [lerp_zero] at h0
    · have h1 := (h 1 (zero_le_one_aux F) (F.le_refl _)).1
      rwa [lerp_one] at h1
  · rintro ⟨hp, hq, hh⟩ t ht0 ht1
    exact ⟨hc p q hp hq t ht0 ht1, fun H hH => hh H hH t ht0 ht1⟩

/-! Part 2 -/

theorem checker {F : OrdField} (P : Pt F → Prop) (G : List (Pt F)) (cells : List (Cell F))
    (visOracle : Pt F → Pt F → Bool) (hcov : CoversRegion F P cells)
    (hu : IsVisUniform F P G cells)
    (ho : ∀ g, g ∈ G → ∀ c, c ∈ cells →
      (visOracle g c.witness = true ↔ Sees F P g c.witness)) :
    checkGuarding F G cells visOracle = true ↔ IsGuardedBy F P G := by
  unfold checkGuarding IsGuardedBy
  simp only [List.all_eq_true, List.any_eq_true]
  constructor
  · intro h q hq
    obtain ⟨c, hc, hqc⟩ := hcov.2 q hq
    obtain ⟨g, hg, hv⟩ := h c hc
    exact ⟨g, hg, hu c hc g hg ((ho g hg c hc).mp hv) q hqc⟩
  · intro h c hc
    obtain ⟨g, hg, hs⟩ := h c.witness (hcov.1 c hc)
    exact ⟨g, hg, (ho g hg c hc).mpr hs⟩

theorem arr_succ (L : ℕ) : arrMaxFaces (L + 1) = arrMaxFaces L + (L + 1) := by
  unfold arrMaxFaces
  have e : (L + 1) * (L + 1 + 1) = L * (L + 1) + 2 * (L + 1) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  generalize L * (L + 1) / 2 = A
  omega

theorem arr_two (m : ℕ) : 2 * arrMaxFaces m = m * m + m + 2 := by
  unfold arrMaxFaces
  have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  have h3 : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
  rw [mul_add, h3]
  ring

theorem arr_le (k n : ℕ) : arrMaxFaces ((k + 1) * n) ≤ (k + 1) * (k + 1) * n * n + 1 := by
  unfold arrMaxFaces
  have e : (k + 1) * (k + 1) * n * n = ((k + 1) * n) * ((k + 1) * n) := by ring
  rw [e]
  generalize (k + 1) * n = m
  have hm := Nat.le_mul_self m
  have hd : m * (m + 1) / 2 ≤ m * m := by
    apply Nat.div_le_of_le_mul
    nlinarith
  omega

/-! Part 3 -/

theorem hs_mem {F : OrdField} (q : Pt F) :
    HoleSquare F q ↔
      (((0 : F.carrier) ≤ q.x ∧ q.x ≤ 4 ∧ 0 ≤ q.y ∧ q.y ≤ 4) ∧
        ¬ (1 < q.x ∧ q.x < 3 ∧ 1 < q.y ∧ q.y < 3)) := by
  show (HoleSquareOuter F q ∧ ∀ H, H ∈ [HoleSquareHole F] → ¬ H q) ↔ _
  simp only [List.mem_singleton, forall_eq, HoleSquareOuter, HoleSquareHole, tr_le, tr_lt,
    tr_zero, tr_one, ofNat4, ofNat3]

theorem sees_hs_of {F : OrdField} (g q : Pt F)
    (hg : (0 : F.carrier) ≤ g.x ∧ g.x ≤ 4 ∧ 0 ≤ g.y ∧ g.y ≤ 4)
    (hq : (0 : F.carrier) ≤ q.x ∧ q.x ≤ 4 ∧ 0 ≤ q.y ∧ q.y ≤ 4)
    (hside : (g.x ≤ 1 ∧ q.x ≤ 1) ∨ (3 ≤ g.x ∧ 3 ≤ q.x) ∨ (g.y ≤ 1 ∧ q.y ≤ 1) ∨
      (3 ≤ g.y ∧ 3 ≤ q.y)) :
    Sees F (HoleSquare F) g q := by
  intro t ht0 ht1
  have h0 : (0 : F.carrier) ≤ t := ht0
  have h1 : t ≤ (1 : F.carrier) := ht1
  rw [hs_mem, lerp_eq]
  dsimp only
  obtain ⟨a1, a2, a3, a4⟩ := hg
  obtain ⟨b1, b2, b3, b4⟩ := hq
  refine ⟨⟨le_cc h0 h1 a1 b1, cc_le h0 h1 a2 b2, le_cc h0 h1 a3 b3, cc_le h0 h1 a4 b4⟩, ?_⟩
  rintro ⟨c1, c2, c3, c4⟩
  rcases hside with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
  · exact absurd c1 (not_lt.mpr (cc_le h0 h1 d1 d2))
  · exact absurd c2 (not_lt.mpr (le_cc h0 h1 d1 d2))
  · exact absurd c3 (not_lt.mpr (cc_le h0 h1 d1 d2))
  · exact absurd c4 (not_lt.mpr (le_cc h0 h1 d1 d2))

theorem good (F : OrdField) : IsGuardedBy F (HoleSquare F) (goodGuards F) := by
  intro q hq
  rw [hs_mem] at hq
  obtain ⟨hout, hnot⟩ := hq
  by_cases hA : q.x ≤ 1 ∨ q.y ≤ 1
  · refine ⟨⟨F.zero, F.zero⟩, by simp [goodGuards], ?_⟩
    apply sees_hs_of _ _ ?_ hout ?_
    · norm_num [tr_zero]
    · rcases hA with h | h
      · exact Or.inl ⟨by norm_num [tr_zero], h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [tr_zero], h⟩))
  · push_neg at hA
    have hB : 3 ≤ q.x ∨ 3 ≤ q.y := by
      by_contra hB
      push_neg at hB
      exact hnot ⟨hA.1, hB.1, hA.2, hB.2⟩
    refine ⟨⟨F.ofNat 4, F.ofNat 4⟩, by simp [goodGuards], ?_⟩
    apply sees_hs_of _ _ ?_ hout ?_
    · norm_num [ofNat4]
    · rcases hB with h | h
      · exact Or.inr (Or.inl ⟨by norm_num [ofNat4], h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by norm_num [ofNat4], h⟩))

theorem bad_vertices (F : OrdField) :
    ∀ v, v ∈ HoleSquareVertices F → ∃ g, g ∈ badGuards F ∧ Sees F (HoleSquare F) g v := by
  intro v hv
  simp only [HoleSquareVertices, List.mem_cons, List.mem_nil_iff, or_false] at hv
  have gL : (⟨F.zero, F.ofNat 2⟩ : Pt F) ∈ badGuards F := by simp [badGuards]
  have gR : (⟨F.ofNat 4, F.ofNat 2⟩ : Pt F) ∈ badGuards F := by simp [badGuards]
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, gL, sees_hs_of _ _ (by norm_num [tr_zero, ofNat2]) (by norm_num [tr_zero])
      (by norm_num [tr_zero, ofNat2])⟩
  · exact ⟨_, gL, sees_hs_of _ _ (by norm_num [tr_zero, ofNat2])
      (by norm_num [tr_zero, ofNat4]) (by norm_num [tr_zero, ofNat2, ofNat4])⟩
  · exact ⟨_, gR, sees_hs_of _ _ (by norm_num [ofNat4, ofNat2])
      (by norm_num [tr_zero, ofNat4]) (by norm_num [tr_zero, ofNat2, ofNat4])⟩
  · exact ⟨_, gR, sees_hs_of _ _ (by norm_num [ofNat4, ofNat2])
      (by norm_num [ofNat4]) (by norm_num [ofNat2, ofNat4])⟩
  · exact ⟨_, gL, sees_hs_of _ _ (by norm_num [tr_zero, ofNat2])
      (by norm_num [tr_one]) (by norm_num [tr_zero, tr_one, ofNat2])⟩
  · exact ⟨_, gL, sees_hs_of _ _ (by norm_num [tr_zero, ofNat2])
      (by norm_num [tr_one, ofNat3]) (by norm_num [tr_zero, tr_one, ofNat2, ofNat3])⟩
  · exact ⟨_, gR, sees_hs_of _ _ (by norm_num [ofNat4, ofNat2])
      (by norm_num [tr_one, ofNat3]) (by norm_num [tr_one, ofNat2, ofNat3, ofNat4])⟩
  · exact ⟨_, gR, sees_hs_of _ _ (by norm_num [ofNat4, ofNat2])
      (by norm_num [ofNat3]) (by norm_num [ofNat2, ofNat3, ofNat4])⟩

theorem bad_not_guard (F : OrdField) : ¬ IsGuardedBy F (HoleSquare F) (badGuards F) := by
  intro h
  have hq : HoleSquare F ⟨F.ofNat 2, F.one⟩ := by
    rw [hs_mem]
    norm_num [ofNat2, tr_one]
  obtain ⟨g, hg, hs⟩ := h _ hq
  simp only [badGuards, List.mem_cons, List.mem_nil_iff, or_false] at hg
  have ht0 : F.le F.zero (3 / 4 : F.carrier) := show (0 : F.carrier) ≤ 3 / 4 by norm_num
  have ht1 : F.le (3 / 4 : F.carrier) F.one := show (3 / 4 : F.carrier) ≤ 1 by norm_num
  have hm := hs (3 / 4) ht0 ht1
  rw [hs_mem, lerp_eq] at hm
  apply hm.2
  rcases hg with rfl | rfl <;> norm_num [ofNat4, ofNat2, tr_zero, tr_one]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_308750.main := by
  intro F
  exact ⟨fun P p q => Sol.sees_symm P p q,
    fun P g q hv t ht0 ht1 => Sol.star P g q hv t ht0 ht1,
    fun H => ⟨Sol.convex_poly H, fun g hg => Sol.convex_guard H g hg⟩,
    fun outer holes hc p q => Sol.holes_vis outer holes hc p q,
    fun P G cells vis hcov hu ho => Sol.checker P G cells vis hcov hu ho,
    ⟨Sol.arr_succ, fun k n => ⟨Sol.arr_two ((k + 1) * n), Sol.arr_le k n⟩⟩,
    ⟨Sol.good F, Sol.bad_vertices F, Sol.bad_not_guard F⟩⟩
