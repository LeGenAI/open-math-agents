import OMAStatements.S_mo_245414
import Mathlib

namespace Sol

open OMA.S_mo_245414

theorem lAct_mul {G : Type*} [Group G] {P : SubgroupData G} (g h : G) (x : CosetSpace P) :
    lAct (g * h) x = lAct g (lAct h x) := by
  obtain ⟨k, rfl⟩ := Quot.exists_rep x
  show qCoset P (g * h * k) = qCoset P (g * (h * k))
  rw [mul_assoc]

theorem lAct_one {G : Type*} [Group G] {P : SubgroupData G} (x : CosetSpace P) :
    lAct 1 x = x := by
  obtain ⟨k, rfl⟩ := Quot.exists_rep x
  show qCoset P (1 * k) = qCoset P k
  rw [one_mul]

theorem bst_iff {G : Type*} [Group G] {B P : SubgroupData G} {X : CosetSpace P → Prop}
    (hX : BStable B P X) {b : G} (hb : B.mem b) (y : CosetSpace P) :
    X (lAct b y) ↔ X y := by
  constructor
  · intro h
    have := hX b⁻¹ (B.inv_mem hb) _ h
    rwa [← lAct_mul, inv_mul_cancel, lAct_one] at this
  · intro h
    exact hX b hb y h

theorem trans_eq {G : Type*} [Group G] {P : SubgroupData G} (g h b : G) (x : CosetSpace P) :
    lAct (h * g * b)⁻¹ (lAct h x) = lAct b⁻¹ (lAct g⁻¹ x) := by
  rw [← lAct_mul, ← lAct_mul]
  have e : (h * g * b)⁻¹ * h = b⁻¹ * g⁻¹ := by group
  rw [e]

theorem tri_iff {G : Type} [Group G] (B P : SubgroupData G)
    (X1 X2 X3 : CosetSpace P → Prop)
    (h1 : BStable B P X1) (h2 : BStable B P X2) (h3 : BStable B P X3)
    (g1 g2 g3 h b1 b2 b3 : G) (hb1 : B.mem b1) (hb2 : B.mem b2) (hb3 : B.mem b3)
    (x : CosetSpace P) :
    TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
      TripleInter X1 X2 X3 g1 g2 g3 x := by
  unfold TripleInter
  rw [trans_eq, trans_eq, trans_eq, bst_iff h1 (B.inv_mem hb1), bst_iff h2 (B.inv_mem hb2),
    bst_iff h3 (B.inv_mem hb3)]

theorem part1 : ∀ {G : Type} [Group G] (B P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop),
      BStable B P X1 → BStable B P X2 → BStable B P X3 →
      ∀ g1 g2 g3 h b1 b2 b3 : G,
        B.mem b1 → B.mem b2 → B.mem b3 →
        (∀ x : CosetSpace P,
          TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
            TripleInter X1 X2 X3 g1 g2 g3 x) ∧
        (NonEmptyLocus X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) ↔
          NonEmptyLocus X1 X2 X3 g1 g2 g3) ∧
        (NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔
          NonEmptyLocus X1 X2 X3 1 (g1⁻¹ * g2) (g1⁻¹ * g3)) := by
  intro G _ B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3
  have nel : ∀ g1 g2 g3 h b1 b2 b3 : G, B.mem b1 → B.mem b2 → B.mem b3 →
      (NonEmptyLocus X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) ↔
        NonEmptyLocus X1 X2 X3 g1 g2 g3) := by
    intro g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨lAct h⁻¹ x, ?_⟩
      rw [← tri_iff B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3, ← lAct_mul,
        mul_inv_cancel, lAct_one]
      exact hx
    · rintro ⟨x, hx⟩
      exact ⟨lAct h x, (tri_iff B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3 x).mpr hx⟩
  refine ⟨tri_iff B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3,
    nel g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3, ?_⟩
  have := nel g1 g2 g3 g1⁻¹ 1 1 1 B.one_mem B.one_mem B.one_mem
  simp only [inv_mul_cancel, mul_one] at this
  exact this.symm

theorem part2 : ∀ {G : Type} [Group G] (P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop),
      (∀ g1 g2 g3 : G,
        NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔ IncidenceImage X1 X2 X3 g1 g2 g3) ∧
      ((∃ x1, X1 x1) → (∃ x2, X2 x2) → (∃ x3, X3 x3) →
        ∃ g1 g2 g3 : G, NonEmptyLocus X1 X2 X3 g1 g2 g3) := by
  intro G _ P X1 X2 X3
  have hiff : ∀ g1 g2 g3 : G,
      NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔ IncidenceImage X1 X2 X3 g1 g2 g3 := by
    intro g1 g2 g3
    constructor
    · rintro ⟨x, hx1, hx2, hx3⟩
      obtain ⟨z, rfl⟩ := Quot.exists_rep x
      refine ⟨z, g1⁻¹ * z, g2⁻¹ * z, g3⁻¹ * z, hx1, hx2, hx3, ?_, ?_, ?_⟩ <;> group
    · rintro ⟨x, y1, y2, y3, hy1, hy2, hy3, rfl, rfl, rfl⟩
      refine ⟨qCoset P x, ?_, ?_, ?_⟩
      · show X1 (qCoset P ((x * y1⁻¹)⁻¹ * x))
        rwa [show (x * y1⁻¹)⁻¹ * x = y1 by group]
      · show X2 (qCoset P ((x * y2⁻¹)⁻¹ * x))
        rwa [show (x * y2⁻¹)⁻¹ * x = y2 by group]
      · show X3 (qCoset P ((x * y3⁻¹)⁻¹ * x))
        rwa [show (x * y3⁻¹)⁻¹ * x = y3 by group]
  refine ⟨hiff, ?_⟩
  rintro ⟨x1, hx1⟩ ⟨x2, hx2⟩ ⟨x3, hx3⟩
  obtain ⟨y1, rfl⟩ := Quot.exists_rep x1
  obtain ⟨y2, rfl⟩ := Quot.exists_rep x2
  obtain ⟨y3, rfl⟩ := Quot.exists_rep x3
  exact ⟨1 * y1⁻¹, 1 * y2⁻¹, 1 * y3⁻¹,
    (hiff _ _ _).mpr ⟨1, y1, y2, y3, hx1, hx2, hx3, rfl, rfl, rfl⟩⟩

theorem part3 : ∀ {G W : Type} [Group G] (P : SubgroupData G) (D : BruhatDecomp P W)
      (w1 w2 w3 : W) (g1 g2 g3 : G) (x : CosetSpace P),
      TripleInter (schubertVar D w1) (schubertVar D w2) (schubertVar D w3) g1 g2 g3 x →
      ∃ v1 v2 v3 : W,
        D.le v1 w1 ∧ D.le v2 w2 ∧ D.le v3 w3 ∧
        TripleInter (D.cell v1) (D.cell v2) (D.cell v3) g1 g2 g3 x ∧
        ∀ u1 u2 u3 : W,
          TripleInter (D.cell u1) (D.cell u2) (D.cell u3) g1 g2 g3 x →
          u1 = v1 ∧ u2 = v2 ∧ u3 = v3 := by
  rintro G W _ P D w1 w2 w3 g1 g2 g3 x ⟨⟨v1, hl1, hc1⟩, ⟨v2, hl2, hc2⟩, ⟨v3, hl3, hc3⟩⟩
  refine ⟨v1, v2, v3, hl1, hl2, hl3, ⟨hc1, hc2, hc3⟩, ?_⟩
  rintro u1 u2 u3 ⟨hu1, hu2, hu3⟩
  exact ⟨D.cell_disjoint hu1 hc1, D.cell_disjoint hu2 hc2, D.cell_disjoint hu3 hc3⟩

/-- The identity of `K³`. -/
def idG (K : Type) [Field K] : GL3 K where
  toFun := fun v => v
  invFun := fun v => v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_zero := rfl
  map_smul := fun _ _ => rfl
  map_add := fun _ _ => rfl

/-- The cyclic coordinate permutation whose inverse moves `x` to the last slot. -/
def cyc1 (K : Type) [Field K] : GL3 K where
  toFun := fun v => (v.2.2, v.1, v.2.1)
  invFun := fun v => (v.2.1, v.2.2, v.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_zero := rfl
  map_smul := fun _ _ => rfl
  map_add := fun _ _ => rfl

/-- The cyclic coordinate permutation whose inverse moves `y` to the last slot. -/
def cyc2 (K : Type) [Field K] : GL3 K where
  toFun := fun v => (v.2.1, v.2.2, v.1)
  invFun := fun v => (v.2.2, v.1, v.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_zero := rfl
  map_smul := fun _ _ => rfl
  map_add := fun _ _ => rfl

theorem part4 : ∀ (K : Type) [Field K],
      (∃ g1 g2 g3 : GL3 K, ∀ p : ProjPlane K, ¬ lineTripleInter g1 g2 g3 p) ∧
      (∃ g1 g2 g3 : GL3 K, ∃ p0 : ProjPlane K,
        lineTripleInter g1 g2 g3 p0 ∧ ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p → p = p0) ∧
      (∃ g1 g2 g3 : GL3 K, ∃ p1 p2 : ProjPlane K,
        p1 ≠ p2 ∧ lineTripleInter g1 g2 g3 p1 ∧ lineTripleInter g1 g2 g3 p2 ∧
        ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p ↔ schubertLine K p) := by
  intro K _
  have hA : ∀ p : ProjPlane K, ¬ lineTripleInter (idG K) (cyc1 K) (cyc2 K) p := by
    intro p
    obtain ⟨v, rfl⟩ := Quot.exists_rep p
    rintro ⟨h1, h2, h3⟩
    change v.1.2.2 = 0 at h1
    change v.1.1 = 0 at h2
    change v.1.2.1 = 0 at h3
    exact v.2 (Prod.ext h2 (Prod.ext h3 h1))
  have hne3 : ((0 : K), (0 : K), (1 : K)) ≠ (0, 0, 0) := fun h =>
    one_ne_zero (congrArg (fun t => t.2.2) h)
  have hne1 : ((1 : K), (0 : K), (0 : K)) ≠ (0, 0, 0) := fun h =>
    one_ne_zero (congrArg (fun t => t.1) h)
  have hne2 : ((0 : K), (1 : K), (0 : K)) ≠ (0, 0, 0) := fun h =>
    one_ne_zero (congrArg (fun t => t.2.1) h)
  have hB : ∀ p : ProjPlane K, lineTripleInter (cyc1 K) (cyc2 K) (cyc2 K) p →
      p = mkP2 ⟨(0, 0, 1), hne3⟩ := by
    intro p hp
    obtain ⟨v, rfl⟩ := Quot.exists_rep p
    obtain ⟨h1, h2, _⟩ := hp
    change v.1.1 = 0 at h1
    change v.1.2.1 = 0 at h2
    have hz : v.1.2.2 ≠ 0 := fun hz => v.2 (Prod.ext h1 (Prod.ext h2 hz))
    apply Quot.sound
    refine ⟨(v.1.2.2)⁻¹, inv_ne_zero hz, ?_, ?_, ?_⟩
    · show (0 : K) = (v.1.2.2)⁻¹ * v.1.1
      rw [h1, mul_zero]
    · show (0 : K) = (v.1.2.2)⁻¹ * v.1.2.1
      rw [h2, mul_zero]
    · show (1 : K) = (v.1.2.2)⁻¹ * v.1.2.2
      rw [inv_mul_cancel₀ hz]
  have hC : ∀ p : ProjPlane K, lineTripleInter (idG K) (idG K) (idG K) p ↔ schubertLine K p := by
    intro p
    obtain ⟨v, rfl⟩ := Quot.exists_rep p
    show v.1.2.2 = 0 ∧ v.1.2.2 = 0 ∧ v.1.2.2 = 0 ↔ v.1.2.2 = 0
    exact ⟨fun h => h.1, fun h => ⟨h, h, h⟩⟩
  have hD : mkP2 ⟨((1 : K), (0 : K), (0 : K)), hne1⟩ ≠ mkP2 ⟨((0 : K), (1 : K), (0 : K)), hne2⟩ := by
    intro h
    have h0 : schubertLine K (actP2Inv (cyc1 K) (mkP2 ⟨((0 : K), (1 : K), (0 : K)), hne2⟩)) :=
      (rfl : (0 : K) = 0)
    rw [← h] at h0
    exact one_ne_zero h0
  refine ⟨⟨idG K, cyc1 K, cyc2 K, hA⟩,
    ⟨cyc1 K, cyc2 K, cyc2 K, mkP2 ⟨(0, 0, 1), hne3⟩,
      ⟨(rfl : (0 : K) = 0), (rfl : (0 : K) = 0), (rfl : (0 : K) = 0)⟩, hB⟩,
    ⟨idG K, idG K, idG K, mkP2 ⟨(1, 0, 0), hne1⟩, mkP2 ⟨(0, 1, 0), hne2⟩, hD,
      ⟨(rfl : (0 : K) = 0), (rfl : (0 : K) = 0), (rfl : (0 : K) = 0)⟩,
      ⟨(rfl : (0 : K) = 0), (rfl : (0 : K) = 0), (rfl : (0 : K) = 0)⟩, hC⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_245414.main :=
  ⟨@Sol.part1, @Sol.part2, @Sol.part3, @Sol.part4⟩
