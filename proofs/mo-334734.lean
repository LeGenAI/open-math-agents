import OMAStatements.S_mo_334734
import Mathlib

namespace Sol

open OMA.S_mo_334734

/-! Homogeneous coordinates on `P1`. -/

/-- The point `[u : v]` of the projective line. -/
def ofHom (u v : ℚ) : P1 := if v = 0 then P1.infty else P1.fin (u / v)

/-- First homogeneous coordinate: `fin z ↦ z`, `infty ↦ 1`. -/
def vx : P1 → ℚ
  | P1.fin z => z
  | P1.infty => 1

/-- Second homogeneous coordinate: `fin z ↦ 1`, `infty ↦ 0`. -/
def vy : P1 → ℚ
  | P1.fin _ => 1
  | P1.infty => 0

theorem nz {e f : ℚ} (h : e = f) (hf : f ≠ 0) : e ≠ 0 := by
  rw [h]; exact hf

theorem vec_ne (p : P1) : ¬ (vx p = 0 ∧ vy p = 0) := by
  cases p <;> simp [vx, vy]

theorem ofHom_vec (p : P1) : ofHom (vx p) (vy p) = p := by
  cases p <;> simp [ofHom, vx, vy]

theorem act_eq (M : GL2) (p : P1) :
    pgl2Act M p = ofHom (M.a * vx p + M.b * vy p) (M.c * vx p + M.d * vy p) := by
  cases p with
  | fin z =>
    by_cases h : M.c * z + M.d = 0
    · simp [pgl2Act, ofHom, vx, vy, h]
    · simp [pgl2Act, ofHom, vx, vy, h]
  | infty =>
    by_cases h : M.c = 0
    · simp [pgl2Act, ofHom, vx, vy, h]
    · simp [pgl2Act, ofHom, vx, vy, h]

theorem mat_ne (M : GL2) {u v : ℚ} (h : ¬ (u = 0 ∧ v = 0)) :
    ¬ (M.a * u + M.b * v = 0 ∧ M.c * u + M.d * v = 0) := by
  rintro ⟨h1, h2⟩
  have hd := M.det_ne
  apply h
  constructor
  · have e : (M.a * M.d - M.b * M.c) * u = 0 := by linear_combination M.d * h1 - M.b * h2
    exact (mul_eq_zero.1 e).resolve_left hd
  · have e : (M.a * M.d - M.b * M.c) * v = 0 := by linear_combination M.a * h2 - M.c * h1
    exact (mul_eq_zero.1 e).resolve_left hd

theorem ofHom_smul {t : ℚ} (ht : t ≠ 0) (u v : ℚ) : ofHom (t * u) (t * v) = ofHom u v := by
  unfold ofHom
  by_cases hv : v = 0
  · have htv : t * v = 0 := by rw [hv, mul_zero]
    rw [if_pos htv, if_pos hv]
  · rw [if_neg (mul_ne_zero ht hv), if_neg hv, mul_div_mul_left u v ht]

theorem ofHom_eq_iff {u1 v1 u2 v2 : ℚ} (h1 : ¬ (u1 = 0 ∧ v1 = 0))
    (h2 : ¬ (u2 = 0 ∧ v2 = 0)) :
    ofHom u1 v1 = ofHom u2 v2 ↔ u1 * v2 = v1 * u2 := by
  unfold ofHom
  by_cases hv1 : v1 = 0 <;> by_cases hv2 : v2 = 0
  · simp [hv1, hv2]
  · have hu1 : u1 ≠ 0 := fun h => h1 ⟨h, hv1⟩
    simp [hv1, hv2, hu1]
  · have hu2 : u2 ≠ 0 := fun h => h2 ⟨h, hv2⟩
    simp [hv1, hv2, hu2]
  · rw [if_neg hv1, if_neg hv2]
    constructor
    · intro h
      have e := (div_eq_div_iff hv1 hv2).1 (P1.fin.inj h)
      linear_combination e
    · intro h
      have e : u1 / v1 = u2 / v2 := (div_eq_div_iff hv1 hv2).2 (by linear_combination h)
      rw [e]

theorem vec_ofHom {u v : ℚ} (h : ¬ (u = 0 ∧ v = 0)) :
    ∃ t : ℚ, t ≠ 0 ∧ u = t * vx (ofHom u v) ∧ v = t * vy (ofHom u v) := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := fun hu => h ⟨hu, hv⟩
    have e : ofHom u v = P1.infty := by unfold ofHom; rw [if_pos hv]
    rw [e]
    exact ⟨u, hu, (mul_one u).symm, by rw [hv]; exact (mul_zero u).symm⟩
  · have e : ofHom u v = P1.fin (u / v) := by unfold ofHom; rw [if_neg hv]
    rw [e]
    exact ⟨v, hv, (mul_div_cancel₀ u hv).symm, (mul_one v).symm⟩

theorem act_vec (M : GL2) (p : P1) {u v t : ℚ} (ht : t ≠ 0) (hu : u = t * vx p)
    (hv : v = t * vy p) :
    pgl2Act M p = ofHom (M.a * u + M.b * v) (M.c * u + M.d * v) := by
  rw [act_eq, ← ofHom_smul ht (M.a * vx p + M.b * vy p) (M.c * vx p + M.d * vy p)]
  congr 1
  · linear_combination (-M.a) * hu - M.b * hv
  · linear_combination (-M.c) * hu - M.d * hv

theorem act_ofHom (M : GL2) {u v : ℚ} (h : ¬ (u = 0 ∧ v = 0)) :
    pgl2Act M (ofHom u v) = ofHom (M.a * u + M.b * v) (M.c * u + M.d * v) := by
  obtain ⟨t, ht, hu, hv⟩ := vec_ofHom h
  exact act_vec M (ofHom u v) ht hu hv

theorem act_mul (M N : GL2) (p : P1) :
    pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p) := by
  rw [act_eq N p, act_ofHom M (mat_ne N (vec_ne p)), act_eq (gl2Mul M N) p]
  simp only [gl2Mul]
  congr 1 <;> ring

theorem act_one (p : P1) : pgl2Act gl2One p = p := by
  rw [act_eq]
  show ofHom (1 * vx p + 0 * vy p) (0 * vx p + 1 * vy p) = p
  simp only [one_mul, zero_mul, add_zero, zero_add]
  exact ofHom_vec p

theorem act_of_eq {M N : GL2} (h : pgl2Eq M N) (p : P1) : pgl2Act M p = pgl2Act N p := by
  unfold pgl2Eq at h
  obtain ⟨l, hl, ha, hb, hc, hd⟩ := h
  rw [act_eq M p, act_eq N p,
    ← ofHom_smul hl (N.a * vx p + N.b * vy p) (N.c * vx p + N.d * vy p), ha, hb, hc, hd]
  congr 1 <;> ring

/-! Uniqueness: agreement at three distinct points forces proportional matrices. -/

theorem agree (M N : GL2) (p : P1) (h : pgl2Act M p = pgl2Act N p) :
    (M.a * vx p + M.b * vy p) * (N.c * vx p + N.d * vy p) =
      (M.c * vx p + M.d * vy p) * (N.a * vx p + N.b * vy p) := by
  rw [act_eq M p, act_eq N p] at h
  exact (ofHom_eq_iff (mat_ne M (vec_ne p)) (mat_ne N (vec_ne p))).1 h

theorem eq_of_coef (M N : GL2) (h1 : M.a * N.c = M.c * N.a) (h2 : M.b * N.d = M.d * N.b)
    (h3 : M.a * N.d + M.b * N.c = M.c * N.b + M.d * N.a) : pgl2Eq M N := by
  have hN := N.det_ne
  have hM := M.det_ne
  have e1 : (N.a * N.d - N.b * N.c) * M.a = N.a * (N.d * M.a - N.b * M.c) := by
    linear_combination (-N.b) * h1
  have e2 : (N.a * N.d - N.b * N.c) * M.b = N.b * (N.d * M.a - N.b * M.c) := by
    linear_combination N.a * h2 - N.b * h3
  have e3 : (N.a * N.d - N.b * N.c) * M.c = N.c * (N.d * M.a - N.b * M.c) := by
    linear_combination (-N.d) * h1
  have e4 : (N.a * N.d - N.b * N.c) * M.d = N.d * (N.d * M.a - N.b * M.c) := by
    linear_combination N.c * h2 - N.d * h3
  have hmu : N.d * M.a - N.b * M.c ≠ 0 := by
    intro hmu
    have ha : M.a = 0 := by
      have k : (N.a * N.d - N.b * N.c) * M.a = 0 := by rw [e1, hmu, mul_zero]
      exact (mul_eq_zero.1 k).resolve_left hN
    have hb : M.b = 0 := by
      have k : (N.a * N.d - N.b * N.c) * M.b = 0 := by rw [e2, hmu, mul_zero]
      exact (mul_eq_zero.1 k).resolve_left hN
    have hc : M.c = 0 := by
      have k : (N.a * N.d - N.b * N.c) * M.c = 0 := by rw [e3, hmu, mul_zero]
      exact (mul_eq_zero.1 k).resolve_left hN
    have hd : M.d = 0 := by
      have k : (N.a * N.d - N.b * N.c) * M.d = 0 := by rw [e4, hmu, mul_zero]
      exact (mul_eq_zero.1 k).resolve_left hN
    apply hM
    simp [ha, hb, hc, hd]
  unfold pgl2Eq
  refine ⟨(N.d * M.a - N.b * M.c) / (N.a * N.d - N.b * N.c), div_ne_zero hmu hN,
    ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hN]; linear_combination e1
  · rw [div_mul_eq_mul_div, eq_div_iff hN]; linear_combination e2
  · rw [div_mul_eq_mul_div, eq_div_iff hN]; linear_combination e3
  · rw [div_mul_eq_mul_div, eq_div_iff hN]; linear_combination e4

theorem quad3 {A B C x y w : ℚ} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hx : A * x * x + B * x + C = 0) (hy : A * y * y + B * y + C = 0)
    (hw : A * w * w + B * w + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have e1 : (x - y) * (A * (x + y) + B) = 0 := by linear_combination hx - hy
  have e2 : (x - w) * (A * (x + w) + B) = 0 := by linear_combination hx - hw
  have f1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hxy)
  have f2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hxw)
  have e3 : (y - w) * A = 0 := by linear_combination f1 - f2
  have hA := (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hyw)
  have hB : B = 0 := by linear_combination f1 - (x + y) * hA
  exact ⟨hA, hB, by linear_combination hx - x * x * hA - x * hB⟩

theorem lin2 {B C x y : ℚ} (hxy : x ≠ y) (hx : B * x + C = 0) (hy : B * y + C = 0) :
    B = 0 ∧ C = 0 := by
  have e : (x - y) * B = 0 := by linear_combination hx - hy
  have hB := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hxy)
  exact ⟨hB, by linear_combination hx - x * hB⟩

theorem form_zero {A B C : ℚ} (p1 p2 p3 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h23 : p2 ≠ p3)
    (q1 : A * vx p1 * vx p1 + B * vx p1 * vy p1 + C * vy p1 * vy p1 = 0)
    (q2 : A * vx p2 * vx p2 + B * vx p2 * vy p2 + C * vy p2 * vy p2 = 0)
    (q3 : A * vx p3 * vx p3 + B * vx p3 * vy p3 + C * vy p3 * vy p3 = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  rcases p1 with x | _ <;> rcases p2 with y | _ <;> rcases p3 with w | _ <;>
    simp only [vx, vy] at q1 q2 q3
  · exact quad3 (x := x) (y := y) (w := w) (fun e => h12 (congrArg P1.fin e))
      (fun e => h13 (congrArg P1.fin e)) (fun e => h23 (congrArg P1.fin e))
      (by linear_combination q1) (by linear_combination q2) (by linear_combination q3)
  · have hA : A = 0 := by linear_combination q3
    obtain ⟨hB, hC⟩ := lin2 (B := B) (C := C) (x := x) (y := y)
      (fun e => h12 (congrArg P1.fin e))
      (by linear_combination q1 - x * x * hA) (by linear_combination q2 - y * y * hA)
    exact ⟨hA, hB, hC⟩
  · have hA : A = 0 := by linear_combination q2
    obtain ⟨hB, hC⟩ := lin2 (B := B) (C := C) (x := x) (y := w)
      (fun e => h13 (congrArg P1.fin e))
      (by linear_combination q1 - x * x * hA) (by linear_combination q3 - w * w * hA)
    exact ⟨hA, hB, hC⟩
  · exact absurd rfl h23
  · have hA : A = 0 := by linear_combination q1
    obtain ⟨hB, hC⟩ := lin2 (B := B) (C := C) (x := y) (y := w)
      (fun e => h23 (congrArg P1.fin e))
      (by linear_combination q2 - y * y * hA) (by linear_combination q3 - w * w * hA)
    exact ⟨hA, hB, hC⟩
  · exact absurd rfl h13
  · exact absurd rfl h12
  · exact absurd rfl h12

theorem uniq (M N : GL2) (p1 p2 p3 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (e1 : pgl2Act M p1 = pgl2Act N p1) (e2 : pgl2Act M p2 = pgl2Act N p2)
    (e3 : pgl2Act M p3 = pgl2Act N p3) : pgl2Eq M N := by
  have q1 := agree M N p1 e1
  have q2 := agree M N p2 e2
  have q3 := agree M N p3 e3
  obtain ⟨hA, hB, hC⟩ := form_zero (A := M.a * N.c - M.c * N.a)
    (B := M.a * N.d + M.b * N.c - M.c * N.b - M.d * N.a) (C := M.b * N.d - M.d * N.b)
    p1 p2 p3 h12 h13 h23 (by linear_combination q1) (by linear_combination q2)
    (by linear_combination q3)
  exact eq_of_coef M N (by linear_combination hA) (by linear_combination hC)
    (by linear_combination hB)

/-! Existence: explicit normalising matrices. -/

theorem mk_fin (a b c d z r : ℚ) (h : a * d - b * c ≠ 0) (h1 : c * z + d ≠ 0)
    (h2 : a * z + b = r * (c * z + d)) : pgl2Act ⟨a, b, c, d, h⟩ (P1.fin z) = P1.fin r := by
  show (if c * z + d = 0 then P1.infty else P1.fin ((a * z + b) / (c * z + d))) = P1.fin r
  rw [if_neg h1, h2, mul_div_cancel_right₀ r h1]

theorem mk_fin_inf (a b c d z : ℚ) (h : a * d - b * c ≠ 0) (h1 : c * z + d = 0) :
    pgl2Act ⟨a, b, c, d, h⟩ (P1.fin z) = P1.infty := by
  show (if c * z + d = 0 then P1.infty else P1.fin ((a * z + b) / (c * z + d))) = P1.infty
  rw [if_pos h1]

theorem mk_inf (a b c d r : ℚ) (h : a * d - b * c ≠ 0) (h1 : c ≠ 0) (h2 : a = r * c) :
    pgl2Act ⟨a, b, c, d, h⟩ P1.infty = P1.fin r := by
  show (if c = 0 then P1.infty else P1.fin (a / c)) = P1.fin r
  rw [if_neg h1, h2, mul_div_cancel_right₀ r h1]

theorem mk_inf_inf (a b c d : ℚ) (h : a * d - b * c ≠ 0) (h1 : c = 0) :
    pgl2Act ⟨a, b, c, d, h⟩ P1.infty = P1.infty := by
  show (if c = 0 then P1.infty else P1.fin (a / c)) = P1.infty
  rw [if_pos h1]

theorem exists3 (p1 p2 p3 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    ∃ M : GL2, pgl2Act M p1 = P1.fin 0 ∧ pgl2Act M p2 = P1.fin 1 ∧
      pgl2Act M p3 = P1.infty := by
  rcases p1 with x | _ <;> rcases p2 with y | _ <;> rcases p3 with w | _
  · have hxw : x - w ≠ 0 := sub_ne_zero.2 (fun e => h13 (congrArg P1.fin e))
    have hyw : y - w ≠ 0 := sub_ne_zero.2 (fun e => h23 (congrArg P1.fin e))
    have hyx : y - x ≠ 0 := sub_ne_zero.2 (fun e => h12 (congrArg P1.fin e.symm))
    refine ⟨⟨y - w, -x * (y - w), y - x, -w * (y - x),
      nz (by ring) (mul_ne_zero (mul_ne_zero hyw hyx) hxw)⟩, ?_, ?_, ?_⟩
    · exact mk_fin _ _ _ _ _ _ _ (nz (by ring) (mul_ne_zero hyx hxw)) (by ring)
    · exact mk_fin _ _ _ _ _ _ _ (nz (by ring) (mul_ne_zero hyx hyw)) (by ring)
    · exact mk_fin_inf _ _ _ _ _ _ (by ring)
  · have hyx : y - x ≠ 0 := sub_ne_zero.2 (fun e => h12 (congrArg P1.fin e.symm))
    refine ⟨⟨1, -x, 0, y - x, nz (by ring) hyx⟩, ?_, ?_, ?_⟩
    · exact mk_fin _ _ _ _ _ _ _ (nz (by ring) hyx) (by ring)
    · exact mk_fin _ _ _ _ _ _ _ (nz (by ring) hyx) (by ring)
    · exact mk_inf_inf _ _ _ _ _ rfl
  · have hxw : x - w ≠ 0 := sub_ne_zero.2 (fun e => h13 (congrArg P1.fin e))
    refine ⟨⟨1, -x, 1, -w, nz (by ring) hxw⟩, ?_, ?_, ?_⟩
    · exact mk_fin _ _ _ _ _ _ _ (nz (by ring) hxw) (by ring)
    · exact mk_inf _ _ _ _ _ _ one_ne_zero (by ring)
    · exact mk_fin_inf _ _ _ _ _ _ (by ring)
  · exact absurd rfl h23
  · have hyw : y - w ≠ 0 := sub_ne_zero.2 (fun e => h23 (congrArg P1.fin e))
    refine ⟨⟨0, y - w, 1, -w, nz (by ring) (neg_ne_zero.2 hyw)⟩, ?_, ?_, ?_⟩
    · exact mk_inf _ _ _ _ _ _ one_ne_zero (by ring)
    · exact mk_fin _ _ _ _ _ _ _ (nz (by ring) hyw) (by ring)
    · exact mk_fin_inf _ _ _ _ _ _ (by ring)
  · exact absurd rfl h13
  · exact absurd rfl h12
  · exact absurd rfl h12

/-! Inverse action and injectivity. -/

/-- The adjugate matrix. -/
def adj (M : GL2) : GL2 :=
  ⟨M.d, -M.b, -M.c, M.a, by
    intro h
    apply M.det_ne
    linear_combination h⟩

theorem adj_mul (M : GL2) : pgl2Eq (gl2Mul (adj M) M) gl2One := by
  unfold pgl2Eq
  refine ⟨M.a * M.d - M.b * M.c, M.det_ne, ?_, ?_, ?_, ?_⟩ <;>
    simp only [gl2Mul, adj, gl2One] <;> ring

theorem act_inj (M : GL2) {p q : P1} (h : pgl2Act M p = pgl2Act M q) : p = q := by
  have key : ∀ r : P1, pgl2Act (adj M) (pgl2Act M r) = r := fun r => by
    rw [← act_mul, act_of_eq (adj_mul M) r, act_one]
  rw [← key p, ← key q, h]

/-! Cross-ratio in homogeneous coordinates. -/

/-- The bracket `u1 v2 - v1 u2`. -/
def br (u1 v1 u2 v2 : ℚ) : ℚ := u1 * v2 - v1 * u2

/-- Homogeneous cross-ratio. -/
def crH (u1 v1 u2 v2 u3 v3 u4 v4 : ℚ) : ℚ :=
  br u4 v4 u1 v1 * br u2 v2 u3 v3 / (br u4 v4 u3 v3 * br u2 v2 u1 v1)

theorem div_eq_div_of {a b c d k : ℚ} (hk : k ≠ 0) (hc : c = k * a) (hd : d = k * b) :
    a / b = c / d := by
  rw [hc, hd, mul_div_mul_left a b hk]

theorem cr_eq (p1 p2 p3 p4 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    crossRatio p1 p2 p3 p4 =
      crH (vx p1) (vy p1) (vx p2) (vy p2) (vx p3) (vy p3) (vx p4) (vy p4) := by
  rcases p1 with x1 | _ <;> rcases p2 with x2 | _ <;> rcases p3 with x3 | _ <;>
    rcases p4 with x4 | _
  all_goals first
    | exact absurd rfl h12
    | exact absurd rfl h13
    | exact absurd rfl h14
    | exact absurd rfl h23
    | exact absurd rfl h24
    | exact absurd rfl h34
    | skip
  all_goals simp only [crossRatio, crH, br, vx, vy]
  · exact div_eq_div_of (k := 1) one_ne_zero (by ring) (by ring)
  · exact div_eq_div_of (k := 1) one_ne_zero (by ring) (by ring)
  · exact div_eq_div_of (k := -1) (by norm_num) (by ring) (by ring)
  · exact div_eq_div_of (k := 1) one_ne_zero (by ring) (by ring)
  · exact div_eq_div_of (k := -1) (by norm_num) (by ring) (by ring)

theorem vec_act (M : GL2) (p : P1) : ∃ t : ℚ, t ≠ 0 ∧
    M.a * vx p + M.b * vy p = t * vx (pgl2Act M p) ∧
    M.c * vx p + M.d * vy p = t * vy (pgl2Act M p) := by
  rw [act_eq]
  exact vec_ofHom (mat_ne M (vec_ne p))

theorem crH_smul {t1 t2 t3 t4 : ℚ} (h1 : t1 ≠ 0) (h2 : t2 ≠ 0) (h3 : t3 ≠ 0) (h4 : t4 ≠ 0)
    (u1 v1 u2 v2 u3 v3 u4 v4 : ℚ) :
    crH (t1 * u1) (t1 * v1) (t2 * u2) (t2 * v2) (t3 * u3) (t3 * v3) (t4 * u4) (t4 * v4) =
      crH u1 v1 u2 v2 u3 v3 u4 v4 := by
  unfold crH br
  exact (div_eq_div_of (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)
    (by ring) (by ring)).symm

theorem crH_mat (M : GL2) (u1 v1 u2 v2 u3 v3 u4 v4 : ℚ) :
    crH (M.a * u1 + M.b * v1) (M.c * u1 + M.d * v1) (M.a * u2 + M.b * v2)
      (M.c * u2 + M.d * v2) (M.a * u3 + M.b * v3) (M.c * u3 + M.d * v3)
      (M.a * u4 + M.b * v4) (M.c * u4 + M.d * v4) =
      crH u1 v1 u2 v2 u3 v3 u4 v4 := by
  unfold crH br
  exact (div_eq_div_of (mul_ne_zero M.det_ne M.det_ne) (by ring) (by ring)).symm

theorem cr_inv (M : GL2) (p1 p2 p3 p4 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    crossRatio (pgl2Act M p1) (pgl2Act M p2) (pgl2Act M p3) (pgl2Act M p4) =
      crossRatio p1 p2 p3 p4 := by
  rw [cr_eq (pgl2Act M p1) (pgl2Act M p2) (pgl2Act M p3) (pgl2Act M p4)
      (fun e => h12 (act_inj M e)) (fun e => h13 (act_inj M e))
      (fun e => h14 (act_inj M e)) (fun e => h23 (act_inj M e))
      (fun e => h24 (act_inj M e)) (fun e => h34 (act_inj M e)),
    cr_eq p1 p2 p3 p4 h12 h13 h14 h23 h24 h34,
    ← crH_mat M (vx p1) (vy p1) (vx p2) (vy p2) (vx p3) (vy p3) (vx p4) (vy p4)]
  obtain ⟨t1, ht1, a1, b1⟩ := vec_act M p1
  obtain ⟨t2, ht2, a2, b2⟩ := vec_act M p2
  obtain ⟨t3, ht3, a3, b3⟩ := vec_act M p3
  obtain ⟨t4, ht4, a4, b4⟩ := vec_act M p4
  rw [a1, b1, a2, b2, a3, b3, a4, b4, crH_smul ht1 ht2 ht3 ht4]

/-! The main statement. -/

theorem main' : type_of% @OMA.S_mo_334734.main := by
  have h01 : P1.fin 0 ≠ P1.fin 1 := by simp
  have h0i : P1.fin 0 ≠ P1.infty := by simp
  have h1i : P1.fin 1 ≠ P1.infty := by simp
  have hfix : ∀ M : GL2, (pgl2Act M (P1.fin 0) = P1.fin 0 ∧
      pgl2Act M (P1.fin 1) = P1.fin 1 ∧ pgl2Act M P1.infty = P1.infty) ↔
      pgl2Eq M gl2One := by
    intro M
    constructor
    · rintro ⟨e0, e1, e2⟩
      exact uniq M gl2One _ _ _ h01 h0i h1i (by rw [e0, act_one]) (by rw [e1, act_one])
        (by rw [e2, act_one])
    · intro h
      exact ⟨by rw [act_of_eq h, act_one], by rw [act_of_eq h, act_one],
        by rw [act_of_eq h, act_one]⟩
  refine ⟨⟨fun M N => ⟨fun h p => act_of_eq h p, fun h => uniq M N _ _ _ h01 h0i h1i
      (h _) (h _) (h _)⟩, act_mul, act_one, hfix⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p1 p2 p3 h12 h13 h23
    exact ⟨exists3 p1 p2 p3 h12 h13 h23,
      fun M1 M2 e1 e2 e3 => uniq M1 M2 p1 p2 p3 h12 h13 h23 e1 e2 e3⟩
  · intro I n hn g s hs hg
    have d01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have d02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    have d12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
    choose h hh using fun α : I => exists3 (s ⟨0, by omega⟩ α) (s ⟨1, by omega⟩ α)
      (s ⟨2, by omega⟩ α) (hs _ _ α d01) (hs _ _ α d02) (hs _ _ α d12)
    refine ⟨h, fun α β => ?_, hh⟩
    obtain ⟨a0, a1, a2⟩ := hh α
    obtain ⟨b0, b1, b2⟩ := hh β
    apply uniq _ _ _ _ _ (hs _ _ β d01) (hs _ _ β d02) (hs _ _ β d12)
    · rw [act_mul, hg, a0, b0]
    · rw [act_mul, hg, a1, b1]
    · rw [act_mul, hg, a2, b2]
  · exact cr_inv
  · show ((2 : ℚ) - 0) / (1 - 0) = 2
    norm_num
  · show ((3 : ℚ) - 0) / (1 - 0) = 3
    norm_num
  · rintro ⟨M, e0, e1, e2, e3⟩
    have k := act_of_eq ((hfix M).1 ⟨e0, e1, e2⟩) (P1.fin 2)
    rw [e3, act_one] at k
    exact absurd (P1.fin.inj k) (by norm_num)
  · refine ⟨⟨2, 0, 0, 1, by norm_num⟩, ?_, ?_, ?_⟩
    · unfold pgl2Eq
      rintro ⟨l, -, ha, -, -, hd⟩
      have ha' : (2 : ℚ) = l * 1 := ha
      have hd' : (1 : ℚ) = l * 1 := hd
      linarith
    · exact mk_fin _ _ _ _ _ _ _ (by norm_num) (by norm_num)
    · exact mk_inf_inf _ _ _ _ _ rfl
  · intro x y z h
    have hx := mul_self_nonneg x
    have hy := mul_self_nonneg y
    have hz := mul_self_nonneg z
    exact ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith),
      mul_self_eq_zero.1 (by linarith)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_334734.main := Sol.main'
