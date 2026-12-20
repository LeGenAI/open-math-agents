import OMAStatements.S_mo_175779
import Mathlib

namespace Sol

open OMA.S_mo_175779

/-- Two nonzero solutions of `u₁ a + u₂ b = 0` with `(a, b) ≠ 0` are proportional. -/
theorem prop_of_two {K : Type} [Field K] (a b : K) (hab : a ≠ 0 ∨ b ≠ 0)
    (u1 u2 v1 v2 : K) (hu0 : (u1, u2) ≠ (0, 0)) (hv0 : (v1, v2) ≠ (0, 0))
    (hu : u1 * a + u2 * b = 0) (hv : v1 * a + v2 * b = 0) :
    ∃ c : K, c ≠ 0 ∧ c * u1 = v1 ∧ c * u2 = v2 := by
  rcases hab with ha | hb
  · have hu2 : u2 ≠ 0 := by
      intro h
      apply hu0
      have h1 : u1 * a = 0 := by rw [h, zero_mul, add_zero] at hu; exact hu
      have h2 : u1 = 0 := (mul_eq_zero.mp h1).resolve_right ha
      rw [h, h2]
    have hv2 : v2 ≠ 0 := by
      intro h
      apply hv0
      have h1 : v1 * a = 0 := by rw [h, zero_mul, add_zero] at hv; exact hv
      have h2 : v1 = 0 := (mul_eq_zero.mp h1).resolve_right ha
      rw [h, h2]
    refine ⟨v2 / u2, div_ne_zero hv2 hu2, ?_, div_mul_cancel₀ v2 hu2⟩
    rw [div_mul_eq_mul_div, div_eq_iff hu2]
    apply mul_left_cancel₀ ha
    linear_combination v2 * hu - u2 * hv
  · have hu1 : u1 ≠ 0 := by
      intro h
      apply hu0
      have h1 : u2 * b = 0 := by rw [h, zero_mul, zero_add] at hu; exact hu
      have h2 : u2 = 0 := (mul_eq_zero.mp h1).resolve_right hb
      rw [h, h2]
    have hv1 : v1 ≠ 0 := by
      intro h
      apply hv0
      have h1 : v2 * b = 0 := by rw [h, zero_mul, zero_add] at hv; exact hv
      have h2 : v2 = 0 := (mul_eq_zero.mp h1).resolve_right hb
      rw [h, h2]
    refine ⟨v1 / u1, div_ne_zero hv1 hu1, div_mul_cancel₀ v1 hu1, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hu1]
    apply mul_left_cancel₀ hb
    linear_combination v1 * hu - u1 * hv

/-- Outside the base locus the fibre of the projection to `X` is a single point. -/
theorem unique_point {K X : Type} [Field K] (s0 s1 : X → K) (x : X)
    (hx : s0 x ≠ 0 ∨ s1 x ≠ 0) : ∃! p : P1 K, inPencilGraph s0 s1 x p := by
  have hne : (-s1 x, s0 x) ≠ ((0 : K), (0 : K)) := by
    intro h
    rw [Prod.mk.injEq, neg_eq_zero] at h
    rcases hx with h0 | h1
    · exact h0 h.2
    · exact h1 h.1
  refine ⟨Quotient.mk (p1Setoid K) ⟨(-s1 x, s0 x), hne⟩, ?_, ?_⟩
  · show -s1 x * s0 x + s0 x * s1 x = 0
    ring
  · intro q hq
    obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    exact prop_of_two (s0 x) (s1 x) hx a b (-s1 x) (s0 x) hab hne hq (by ring)

/-- Over the base locus every point of `ℙ¹` lies in the pencil graph. -/
theorem base_all {K X : Type} [Field K] (s0 s1 : X → K) (x : X)
    (hx : s0 x = 0 ∧ s1 x = 0) (p : P1 K) : inPencilGraph s0 s1 x p := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := Quotient.exists_rep p
  show a * s0 x + b * s1 x = 0
  rw [hx.1, hx.2, mul_zero, mul_zero, add_zero]

/-- A point lying in two distinct fibres of the pencil is a base point. -/
theorem two_fibers {K X : Type} [Field K] (s0 s1 : X → K) (x : X) (p1 p2 : P1 K)
    (hne : p1 ≠ p2) (h1 : inPencilGraph s0 s1 x p1) (h2 : inPencilGraph s0 s1 x p2) :
    s0 x = 0 ∧ s1 x = 0 := by
  by_contra h
  exact hne ((unique_point s0 s1 x (not_and_or.mp h)).unique h1 h2)

/-- Away from the base locus the Jacobian differential never vanishes. -/
theorem jac_off {K V : Type} [Field K] [Nonempty V] (s0x s1x : K) (ds0 ds1 : V → K)
    (h : s0x ≠ 0 ∨ s1x ≠ 0) (t0 t1 : K) : pencilJacobianNonzero s0x s1x ds0 ds1 t0 t1 := by
  unfold pencilJacobianNonzero
  intro hall
  obtain ⟨v⟩ := ‹Nonempty V›
  have e00 := hall v 0 0
  have e10 := hall v 1 0
  have e01 := hall v 0 1
  rcases h with h0 | h1
  · exact h0 (by linear_combination e10 - e00)
  · exact h1 (by linear_combination e01 - e00)

/-- Over a base point the Jacobian is nonzero along the whole fibre iff `ds₀, ds₁` are
linearly independent. -/
theorem jac_base {K V : Type} [Field K] (ds0 ds1 : V → K) :
    (∀ t0 t1 : K, (t0, t1) ≠ (0, 0) → pencilJacobianNonzero 0 0 ds0 ds1 t0 t1) ↔
      (∀ a b : K, (∀ v : V, a * ds0 v + b * ds1 v = 0) → a = 0 ∧ b = 0) := by
  constructor
  · intro H a b hv
    by_contra hab
    have hne : (a, b) ≠ ((0 : K), (0 : K)) := fun h => hab (by rw [Prod.mk.injEq] at h; exact h)
    have key := H a b hne
    unfold pencilJacobianNonzero at key
    exact key (fun v u0 u1 => by rw [mul_zero, mul_zero, add_zero, add_zero]; exact hv v)
  · intro H t0 t1 hne hall
    apply hne
    have key := H t0 t1 (fun v => by
      have e := hall v 0 0
      rw [mul_zero, add_zero, add_zero] at e
      exact e)
    rw [key.1, key.2]

/-- The affine chart of a representative: `[a : b] ↦ a / b`, or `none` when `b = 0`. -/
def chart (K : Type) [Field K] [DecidableEq K] (t : {t : K × K // t ≠ (0, 0)}) : Option K :=
  if t.1.2 = 0 then none else some (t.1.1 / t.1.2)

theorem chart_resp (K : Type) [Field K] [DecidableEq K] (u v : {t : K × K // t ≠ (0, 0)})
    (h : p1Rel K u v) : chart K u = chart K v := by
  obtain ⟨c, hc, h1, h2⟩ := h
  unfold chart
  rw [← h1, ← h2]
  by_cases hu : u.1.2 = 0
  · rw [if_pos hu, if_pos (show c * u.1.2 = 0 by rw [hu, mul_zero])]
  · rw [if_neg hu, if_neg (mul_ne_zero hc hu), mul_div_mul_left _ _ hc]

/-- The chart map on `ℙ¹(K)`. -/
def toOpt (K : Type) [Field K] [DecidableEq K] : P1 K → Option K :=
  Quotient.lift (chart K) (fun u v h => chart_resp K u v h)

theorem toOpt_mk (K : Type) [Field K] [DecidableEq K] (a b : K) (h : (a, b) ≠ (0, 0)) :
    toOpt K (Quotient.mk (p1Setoid K) ⟨(a, b), h⟩) = if b = 0 then none else some (a / b) :=
  rfl

/-- The inverse of the chart map. -/
def ofOpt (K : Type) [Field K] : Option K → P1 K
  | none => Quotient.mk (p1Setoid K) ⟨(1, 0), by simp⟩
  | some k => Quotient.mk (p1Setoid K) ⟨(k, 1), by simp⟩

theorem ofOpt_toOpt (K : Type) [Field K] [DecidableEq K] (q : P1 K) :
    ofOpt K (toOpt K q) = q := by
  obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := Quotient.exists_rep q
  rw [toOpt_mk]
  by_cases hb : b = 0
  · rw [if_pos hb]
    have ha : a ≠ 0 := by
      intro ha
      apply hab
      rw [ha, hb]
    apply Quotient.sound
    refine ⟨a, ha, mul_one a, ?_⟩
    show a * 0 = b
    rw [hb, mul_zero]
  · rw [if_neg hb]
    apply Quotient.sound
    exact ⟨b, hb, mul_div_cancel₀ a hb, mul_one b⟩

theorem toOpt_ofOpt (K : Type) [Field K] [DecidableEq K] (o : Option K) :
    toOpt K (ofOpt K o) = o := by
  cases o with
  | none => rw [ofOpt, toOpt_mk, if_pos rfl]
  | some k => rw [ofOpt, toOpt_mk, if_neg (show (1 : K) ≠ 0 from one_ne_zero), div_one]

/-- `ℙ¹(K) ≃ K ∪ {∞}`. -/
def p1Equiv (K : Type) [Field K] [DecidableEq K] : P1 K ≃ Option K where
  toFun := toOpt K
  invFun := ofOpt K
  left_inv := ofOpt_toOpt K
  right_inv := toOpt_ofOpt K

theorem natcard_P1 (K : Type) [Field K] [Finite K] [DecidableEq K] :
    Nat.card (P1 K) = Nat.card K + 1 := by
  rw [Nat.card_congr (p1Equiv K), Finite.card_option]

theorem natcard_D (K X : Type) [Field K] [Finite K] [DecidableEq K] [Fintype X]
    (s0 s1 : X → K) :
    Nat.card (PencilGraph s0 s1) = Nat.card X + Nat.card K * Nat.card (BaseLocus s0 s1) := by
  have hfib : ∀ x : X, Nat.card {p : P1 K // inPencilGraph s0 s1 x p} =
      1 + (if s0 x = 0 ∧ s1 x = 0 then Nat.card K else 0) := by
    intro x
    by_cases hx : s0 x = 0 ∧ s1 x = 0
    · rw [if_pos hx, Nat.card_congr (Equiv.subtypeUnivEquiv (base_all s0 s1 x hx)),
        natcard_P1, add_comm]
    · rw [if_neg hx, add_zero]
      obtain ⟨p, hp, huniq⟩ := unique_point s0 s1 x (not_and_or.mp hx)
      haveI : Nonempty {p : P1 K // inPencilGraph s0 s1 x p} := ⟨⟨p, hp⟩⟩
      haveI : Subsingleton {p : P1 K // inPencilGraph s0 s1 x p} :=
        ⟨fun q r => Subtype.ext ((huniq q.1 q.2).trans (huniq r.1 r.2).symm)⟩
      exact Nat.card_unique
  have hB : Nat.card (BaseLocus s0 s1) = ∑ x : X, if s0 x = 0 ∧ s1 x = 0 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun (x : X) (p : P1 K) => inPencilGraph s0 s1 x p)), Nat.card_sigma]
  simp only [hfib]
  rw [hB, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Nat.card_eq_fintype_card (α := X)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem part4 (K X : Type) [Field K] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (s0 s1 : X → K) :
    ∃ (instP1 : Fintype (P1 K)) (instD : Fintype (PencilGraph s0 s1))
      (instB : Fintype (BaseLocus s0 s1)),
      @Fintype.card (P1 K) instP1 = Fintype.card K + 1 ∧
      @Fintype.card (PencilGraph s0 s1) instD =
        Fintype.card X + Fintype.card K * @Fintype.card (BaseLocus s0 s1) instB := by
  refine ⟨Fintype.ofFinite _, Fintype.ofFinite _, Fintype.ofFinite _, ?_, ?_⟩
  · simp only [Fintype.card_eq_nat_card]
    exact natcard_P1 K
  · simp only [Fintype.card_eq_nat_card]
    exact natcard_D K X s0 s1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_175779.main := by
  refine ⟨fun K X _ s0 s1 => ⟨fun x hx => Sol.unique_point s0 s1 x hx,
      fun x hx p => Sol.base_all s0 s1 x hx p⟩,
    fun K X _ s0 s1 => ⟨fun x hx p => Sol.base_all s0 s1 x hx p,
      fun x p1 p2 hne h1 h2 => Sol.two_fibers s0 s1 x p1 p2 hne h1 h2⟩,
    fun K V _ _ _ s0x s1x ds0 ds1 =>
      ⟨fun h t0 t1 _ => Sol.jac_off s0x s1x ds0 ds1 h t0 t1, fun hs => ?_⟩,
    fun K X _ _ _ _ _ s0 s1 => Sol.part4 K X s0 s1⟩
  obtain ⟨rfl, rfl⟩ := hs
  exact Sol.jac_base ds0 ds1
