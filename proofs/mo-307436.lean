import OMAStatements.S_mo_307436
import Mathlib

namespace Sol
open OMA.S_mo_307436

-- Mathlib structures from the explicit axioms

theorem raw_idem {α : Type} {z : α} {add : α → α → α} {neg : α → α}
    (h1 : ∀ x y w, add (add x y) w = add x (add y w)) (h3 : ∀ x, add z x = x)
    (h4 : ∀ x, add (neg x) x = z) {t : α} (ht : add t t = t) : t = z := by
  have e := congrArg (add (neg t)) ht
  rw [← h1, h4, h3] at e
  exact e

def ringOf {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (h : IsCommRing R z o add neg mul) : CommRing R where
  add := add
  add_assoc := h.1
  zero := z
  zero_add := h.2.2.1
  add_zero := fun x => (h.2.1 x z).trans (h.2.2.1 x)
  nsmul := @nsmulRec R ⟨z⟩ ⟨add⟩
  zsmul := @zsmulRec R ⟨z⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec R ⟨z⟩ ⟨add⟩)
  neg := neg
  neg_add_cancel := h.2.2.2.1
  add_comm := h.2.1
  mul := mul
  left_distrib := h.2.2.2.2.2.2.2
  right_distrib := fun a b c => by
    show mul (add a b) c = add (mul a c) (mul b c)
    rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1 c a, h.2.2.2.2.2.1 c b]
  zero_mul := fun x => (h.2.2.2.2.2.1 z x).trans
    (raw_idem h.1 h.2.2.1 h.2.2.2.1 (t := mul x z) (by rw [← h.2.2.2.2.2.2.2, h.2.2.1]))
  mul_zero := fun x =>
    raw_idem h.1 h.2.2.1 h.2.2.2.1 (t := mul x z) (by rw [← h.2.2.2.2.2.2.2, h.2.2.1])
  mul_assoc := h.2.2.2.2.1
  one := o
  one_mul := h.2.2.2.2.2.2.1
  mul_one := fun x => (h.2.2.2.2.2.1 x o).trans (h.2.2.2.2.2.2.1 x)
  npow := fun n x => rpow o mul x n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  mul_comm := h.2.2.2.2.2.1

def acgOf {R V : Type} {o : R} {addR mulR : R → R → R} {zV : V} {addV : V → V → V}
    {negV : V → V} {smul : R → V → V}
    (h : IsRModule R o addR mulR V zV addV negV smul) : AddCommGroup V where
  add := addV
  add_assoc := h.1
  zero := zV
  zero_add := h.2.2.1
  add_zero := fun x => (h.2.1 x zV).trans (h.2.2.1 x)
  nsmul := @nsmulRec V ⟨zV⟩ ⟨addV⟩
  zsmul := @zsmulRec V ⟨zV⟩ ⟨addV⟩ ⟨negV⟩ (@nsmulRec V ⟨zV⟩ ⟨addV⟩)
  neg := negV
  neg_add_cancel := h.2.2.2.1
  add_comm := h.2.1

def modOf {R V : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    {zV : V} {addV : V → V → V} {negV : V → V} {smul : R → V → V}
    (hR : IsCommRing R z o addR negR mulR) (h : IsRModule R o addR mulR V zV addV negV smul) :
    @Module R V (ringOf hR).toSemiring (acgOf h).toAddCommMonoid :=
  letI := ringOf hR
  letI := acgOf h
  { smul := smul
    one_smul := h.2.2.2.2.2.2.2
    mul_smul := h.2.2.2.2.2.2.1
    smul_zero := fun a =>
      raw_idem h.1 h.2.2.1 h.2.2.2.1 (t := smul a zV) (by rw [← h.2.2.2.2.1, h.2.2.1])
    smul_add := h.2.2.2.2.1
    add_smul := h.2.2.2.2.2.1
    zero_smul := fun x =>
      raw_idem h.1 h.2.2.1 h.2.2.2.1 (t := smul z x) (by rw [← h.2.2.2.2.2.1, hR.2.2.1]) }

-- Basic conversions

theorem rpow_eq {R : Type} [CommRing R] (x : R) (n : ℕ) : rpow (1:R) (· * ·) x n = x ^ n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih => simp only [rpow, ih, pow_succ]

theorem geomSum_eq {R : Type} [CommRing R] (r : R) (n : ℕ) :
    geomSum (0:R) 1 (· + ·) (· * ·) r n = ∑ i ∈ Finset.range n, r ^ i := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih => simp only [geomSum, rpow_eq, ih, Finset.sum_range_succ]

theorem iterOp_succ {V : Type} (f : V → V) (n : ℕ) (v : V) :
    iterOp f (n + 1) v = f (iterOp f n v) := rfl

theorem iterOp_zero {V : Type} (f : V → V) (v : V) : iterOp f 0 v = v := rfl

theorem iter_self {V : Type} (f : V → V) : ∀ n v, iterOp f n (f v) = f (iterOp f n v)
  | 0, _ => rfl
  | n + 1, v => by
    show f (iterOp f n (f v)) = f (f (iterOp f n v))
    rw [iter_self f n v]

section Lin
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem iter_add (f : V →ₗ[R] V) : ∀ n (a b : V), iterOp f n (a + b) = iterOp f n a + iterOp f n b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show f (iterOp f n (a + b)) = f (iterOp f n a) + f (iterOp f n b)
    rw [iter_add f n a b, map_add]

theorem iter_smul (f : V →ₗ[R] V) : ∀ n (c : R) (a : V), iterOp f n (c • a) = c • iterOp f n a
  | 0, _, _ => rfl
  | n + 1, c, a => by
    show f (iterOp f n (c • a)) = c • f (iterOp f n a)
    rw [iter_smul f n c a, map_smul]

theorem iter_neg (f : V →ₗ[R] V) : ∀ n (a : V), iterOp f n (-a) = -iterOp f n a
  | 0, _ => rfl
  | n + 1, a => by
    show f (iterOp f n (-a)) = -f (iterOp f n a)
    rw [iter_neg f n a, map_neg]

theorem iter_zero (f : V →ₗ[R] V) : ∀ n, iterOp f n (0 : V) = 0
  | 0 => rfl
  | n + 1 => by
    show f (iterOp f n 0) = 0
    rw [iter_zero f n, map_zero]

theorem iter_scal (f g : V →ₗ[R] V) (c : R) (h : ∀ v, f (g v) = c • g (f v)) :
    ∀ n v, iterOp f n (g v) = c ^ n • g (iterOp f n v)
  | 0, v => by
    show g v = c ^ 0 • g v
    rw [pow_zero, one_smul]
  | n + 1, v => by
    show f (iterOp f n (g v)) = c ^ (n + 1) • g (f (iterOp f n v))
    rw [iter_scal f g c h n v, map_smul, h, smul_smul, pow_succ]

theorem iter_scal2 (f g : V →ₗ[R] V) (c : R) (h : ∀ v, f (g v) = c • g (f v)) :
    ∀ n v, f (iterOp g n v) = c ^ n • iterOp g n (f v)
  | 0, v => by
    show f v = c ^ 0 • f v
    rw [pow_zero, one_smul]
  | n + 1, v => by
    show f (g (iterOp g n v)) = c ^ (n + 1) • g (iterOp g n (f v))
    rw [h, iter_scal2 f g c h n v, map_smul, smul_smul, pow_succ']

theorem commE (q qInv : R) (E F K I : V →ₗ[R] V)
    (hKE : ∀ v, K (E v) = (q * q) • E (K v)) (hIE : ∀ v, I (E v) = (qInv * qInv) • E (I v))
    (hEF : ∀ v, (q + -qInv) • (E (F v) + -F (E v)) = K v + -I v) :
    ∀ n v, (q + -qInv) • (iterOp E (n + 1) (F v) + -F (iterOp E (n + 1) v)) =
      iterOp E n ((∑ i ∈ Finset.range (n + 1), (q * q) ^ i) • K v +
        -((∑ i ∈ Finset.range (n + 1), (qInv * qInv) ^ i) • I v))
  | 0, v => by
    show (q + -qInv) • (E (F v) + -F (E v)) = (∑ i ∈ Finset.range 1, (q * q) ^ i) • K v +
        -((∑ i ∈ Finset.range 1, (qInv * qInv) ^ i) • I v)
    rw [hEF v]
    simp
  | n + 1, v => by
    have IH := congrArg E (commE q qInv E F K I hKE hIE hEF n v)
    have h1 := hEF (iterOp E (n + 1) v)
    have h2 := iter_scal2 K E (q * q) hKE (n + 1) v
    have h3 := iter_scal2 I E (qInv * qInv) hIE (n + 1) v
    rw [Finset.sum_range_succ (fun i => (q * q) ^ i) (n + 1),
      Finset.sum_range_succ (fun i => (qInv * qInv) ^ i) (n + 1)]
    simp only [iterOp_succ, map_add, map_smul, map_neg, iter_add, iter_smul, iter_neg]
      at IH h1 h2 h3 ⊢
    linear_combination (norm := module) IH + h1 + h2 - h3

theorem commF (q qInv : R) (E F K I : V →ₗ[R] V)
    (hKF : ∀ v, K (F v) = (qInv * qInv) • F (K v)) (hIF : ∀ v, I (F v) = (q * q) • F (I v))
    (hEF : ∀ v, (q + -qInv) • (E (F v) + -F (E v)) = K v + -I v) :
    ∀ n v, (q + -qInv) • (E (iterOp F (n + 1) v) + -iterOp F (n + 1) (E v)) =
      iterOp F n ((∑ i ∈ Finset.range (n + 1), (qInv * qInv) ^ i) • K v +
        -((∑ i ∈ Finset.range (n + 1), (q * q) ^ i) • I v))
  | 0, v => by
    show (q + -qInv) • (E (F v) + -F (E v)) = (∑ i ∈ Finset.range 1, (qInv * qInv) ^ i) • K v +
        -((∑ i ∈ Finset.range 1, (q * q) ^ i) • I v)
    rw [hEF v]
    simp
  | n + 1, v => by
    have IH := congrArg F (commF q qInv E F K I hKF hIF hEF n v)
    have h1 := hEF (iterOp F (n + 1) v)
    have h2 := iter_scal2 K F (qInv * qInv) hKF (n + 1) v
    have h3 := iter_scal2 I F (q * q) hIF (n + 1) v
    rw [Finset.sum_range_succ (fun i => (qInv * qInv) ^ i) (n + 1),
      Finset.sum_range_succ (fun i => (q * q) ^ i) (n + 1)]
    simp only [iterOp_succ, map_add, map_smul, map_neg, iter_add, iter_smul, iter_neg]
      at IH h1 h2 h3 ⊢
    linear_combination (norm := module) IH + h1 + h2 - h3

end Lin

theorem geom_inv_zero {R : Type} [CommRing R] (x y : R) (hxy : x * y = 1) (k : ℕ)
    (hx : x ^ (k + 1) = 1) (hS : ∑ i ∈ Finset.range (k + 1), x ^ i = 0) :
    ∑ i ∈ Finset.range (k + 1), y ^ i = 0 := by
  have e1 : x ^ k * ∑ i ∈ Finset.range (k + 1), y ^ i =
      ∑ i ∈ Finset.range (k + 1), x ^ (k + 1 - 1 - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e2 : x ^ k = x ^ (k - i) * x ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [show k + 1 - 1 - i = k - i by omega, e2, mul_assoc, ← mul_pow, hxy, one_pow, mul_one]
  rw [Finset.sum_range_reflect (fun i => x ^ i) (k + 1), hS] at e1
  calc ∑ i ∈ Finset.range (k + 1), y ^ i
      = x * x ^ k * ∑ i ∈ Finset.range (k + 1), y ^ i := by rw [← pow_succ', hx, one_mul]
    _ = 0 := by rw [mul_assoc, e1, mul_zero]

-- Part 1

theorem part1N {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (q qInv : R) (E F K KInv : V → V) (hq : q * qInv = 1)
    (hE1 : ∀ u v, E (u + v) = E u + E v) (hE2 : ∀ (a : R) u, E (a • u) = a • E u)
    (hF1 : ∀ u v, F (u + v) = F u + F v) (hF2 : ∀ (a : R) u, F (a • u) = a • F u)
    (hK1 : ∀ u v, K (u + v) = K u + K v) (hK2 : ∀ (a : R) u, K (a • u) = a • K u)
    (hI1 : ∀ u v, KInv (u + v) = KInv u + KInv v) (hI2 : ∀ (a : R) u, KInv (a • u) = a • KInv u)
    (hKI : ∀ v, K (KInv v) = v) (hIK : ∀ v, KInv (K v) = v)
    (hKE : ∀ v, K (E v) = (q * q) • E (K v)) (hKF : ∀ v, K (F v) = (qInv * qInv) • F (K v))
    (hEF : ∀ v, (q + -qInv) • (E (F v) + -F (E v)) = K v + -KInv v) :
    (∀ v, ((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v) =
          ((q + -qInv) * (q + -qInv)) • E (F v) + (qInv • K v + q • KInv v)) ∧
    (∀ v, ((q + -qInv) * (q + -qInv)) • F (E (E v)) + (q • K (E v) + qInv • KInv (E v)) =
          E (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))) ∧
    (∀ v, ((q + -qInv) * (q + -qInv)) • F (E (F v)) + (q • K (F v) + qInv • KInv (F v)) =
          F (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))) ∧
    (∀ v, ((q + -qInv) * (q + -qInv)) • F (E (K v)) + (q • K (K v) + qInv • KInv (K v)) =
          K (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))) ∧
    (∀ v, ((q + -qInv) * (q + -qInv)) • F (E (KInv v)) +
          (q • K (KInv v) + qInv • KInv (KInv v)) =
          KInv (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))) ∧
    (∀ (l : ℕ), 0 < l → (q * q) ^ l = 1 → geomSum (0:R) 1 (· + ·) (· * ·) (q * q) l = 0 →
      (∀ v, iterOp K l (E v) = E (iterOp K l v)) ∧
      (∀ v, iterOp K l (F v) = F (iterOp K l v)) ∧
      (∀ v, iterOp K l (K v) = K (iterOp K l v)) ∧
      (∀ v, iterOp K l (KInv v) = KInv (iterOp K l v)) ∧
      (∀ v, K (iterOp E l v) = iterOp E l (K v)) ∧
      (∀ v, K (iterOp F l v) = iterOp F l (K v)) ∧
      (∀ v, (q + -qInv) • (iterOp E l (F v) + -F (iterOp E l v)) = 0) ∧
      (∀ v, (q + -qInv) • (E (iterOp F l v) + -iterOp F l (E v)) = 0)) := by
  obtain ⟨E', rfl⟩ : ∃ E' : V →ₗ[R] V, ⇑E' = E := ⟨⟨⟨E, hE1⟩, hE2⟩, rfl⟩
  obtain ⟨F', rfl⟩ : ∃ F' : V →ₗ[R] V, ⇑F' = F := ⟨⟨⟨F, hF1⟩, hF2⟩, rfl⟩
  obtain ⟨K', rfl⟩ : ∃ K' : V →ₗ[R] V, ⇑K' = K := ⟨⟨⟨K, hK1⟩, hK2⟩, rfl⟩
  obtain ⟨I', rfl⟩ : ∃ I' : V →ₗ[R] V, ⇑I' = KInv := ⟨⟨⟨KInv, hI1⟩, hI2⟩, rfl⟩
  have hqq : q * q * (qInv * qInv) = 1 := by linear_combination (q * qInv + 1) * hq
  have hqq' : qInv * qInv * (q * q) = 1 := by linear_combination (q * qInv + 1) * hq
  have hIE : ∀ w, I' (E' w) = (qInv * qInv) • E' (I' w) := by
    intro w
    have h := congrArg I' (hKE (I' w))
    rw [hIK, hKI, map_smul] at h
    rw [h, smul_smul, hqq', one_smul]
  have hIF : ∀ w, I' (F' w) = (q * q) • F' (I' w) := by
    intro w
    have h := congrArg I' (hKF (I' w))
    rw [hIK, hKI, map_smul] at h
    rw [h, smul_smul, hqq, one_smul]
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_,
    fun l hl hl1 hl2 => ?_⟩
  · linear_combination (norm := module) (-(q + -qInv)) • hEF v
  · simp only [map_add, map_smul]
    linear_combination (norm := module) (-(q + -qInv)) • hEF (E' v) + qInv • hKE v + q • hIE v
      + hq • (q • E' (K' v)) + hq • (qInv • E' (I' v))
  · have h1 : (q + -qInv) • (F' (E' (F' v)) + -F' (F' (E' v))) = F' (K' v) + -F' (I' v) := by
      have := congrArg F' (hEF v)
      simpa only [map_add, map_smul, map_neg] using this
    simp only [map_add, map_smul]
    linear_combination (norm := module) (q + -qInv) • h1 + q • hKF v + qInv • hIF v
      + hq • (qInv • F' (K' v)) + hq • (q • F' (I' v))
  · have hFKE : F' (K' (E' v)) = (q * q) • F' (E' (K' v)) := by rw [hKE v, map_smul]
    simp only [map_add, map_smul]
    linear_combination (norm := module) (-((q + -qInv) * (q + -qInv))) • hKF (E' v)
      + (-((q + -qInv) * (q + -qInv) * (qInv * qInv))) • hFKE + qInv • hIK v - qInv • hKI v
      + hq • ((-((q + -qInv) * (q + -qInv) * (1 + q * qInv))) • F' (E' (K' v)))
  · have hFIE : F' (I' (E' v)) = (qInv * qInv) • F' (E' (I' v)) := by rw [hIE v, map_smul]
    simp only [map_add, map_smul]
    linear_combination (norm := module) (-((q + -qInv) * (q + -qInv))) • hIF (E' v)
      + (-((q + -qInv) * (q + -qInv) * (q * q))) • hFIE + q • hKI v - q • hIK v
      + hq • ((-((q + -qInv) * (q + -qInv) * (1 + q * qInv))) • F' (E' (I' v)))
  · have hql' : (qInv * qInv) ^ l = 1 := by
      calc (qInv * qInv) ^ l = (q * q) ^ l * (qInv * qInv) ^ l := by rw [hl1, one_mul]
        _ = (q * q * (qInv * qInv)) ^ l := (mul_pow _ _ _).symm
        _ = 1 := by rw [hqq, one_pow]
    rw [geomSum_eq] at hl2
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hT := geom_inv_zero (q * q) (qInv * qInv) hqq k hl1 hl2
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_,
      fun v => ?_, fun v => ?_⟩
    · rw [iter_scal K' E' (q * q) hKE, hl1, one_smul]
    · rw [iter_scal K' F' (qInv * qInv) hKF, hql', one_smul]
    · exact iter_self K' (k + 1) v
    · rw [iter_scal K' I' 1 (fun v => by rw [hKI, hIK, one_smul]), one_pow, one_smul]
    · rw [iter_scal2 K' E' (q * q) hKE, hl1, one_smul]
    · rw [iter_scal2 K' F' (qInv * qInv) hKF, hql', one_smul]
    · rw [commE q qInv E' F' K' I' hKE hIE hEF k v, hl2, hT, zero_smul, zero_smul, neg_zero,
        add_zero, iter_zero]
    · rw [commF q qInv E' F' K' I' hKF hIF hEF k v, hl2, hT, zero_smul, zero_smul, neg_zero,
        add_zero, iter_zero]

-- Part 2

theorem part2N {R V1 V2 : Type} [CommRing R] [AddCommGroup V2] [Module R V2]
    (smul1 : R → V1 → V1) (Z1 : V1 → V1) (Z2 : V2 → V2) (phi : V1 → V2) (alpha1 alpha2 : R)
    (hlin : ∀ a u, phi (smul1 a u) = a • phi u) (hZ : ∀ v, phi (Z1 v) = Z2 (phi v))
    (h1 : ∀ v, Z1 v = smul1 alpha1 v) (h2 : ∀ v, Z2 v = alpha2 • v) (hne : alpha1 ≠ alpha2)
    (htf : ∀ (c : R) (w : V2), c • w = 0 → c = 0 ∨ w = 0) : ∀ v, phi v = 0 := by
  intro v
  have e := hZ v
  rw [h1, h2, hlin] at e
  have h3 : (alpha1 - alpha2) • phi v = 0 := by rw [sub_smul, e, sub_self]
  rcases htf _ _ h3 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

-- Part 3

section P3
variable {R : Type} [CommRing R]

theorem vext {m l : ℕ} {u v : Vml R m l} (h : ∀ r j, u r j = v r j) : u = v :=
  funext fun r => funext fun j => h r j

def cc (q qInv d lam lamInv : R) (k : ℕ) : R :=
  d * ∑ i ∈ Finset.range k, (lam * (qInv * qInv) ^ i - lamInv * (q * q) ^ i)

theorem coeffSum_eq (q qInv lam lamInv : R) (k : ℕ) :
    vmlCoeffSum (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv lam lamInv k =
      ∑ i ∈ Finset.range k, (lam * (qInv * qInv) ^ i - lamInv * (q * q) ^ i) := by
  induction k with
  | zero => simp [vmlCoeffSum]
  | succ k ih => simp only [vmlCoeffSum, ih, rpow_eq, Finset.sum_range_succ, sub_eq_add_neg]

theorem K_ap (qInv lam : R) {m l : ℕ} (v : Vml R m l) (r : Fin m) (j : Fin l) :
    vmlK (1:R) (· * ·) qInv lam v r j = lam * (qInv * qInv) ^ j.val * v r j := by
  simp only [vmlK, rpow_eq]

theorem KI_ap (q lamInv : R) {m l : ℕ} (v : Vml R m l) (r : Fin m) (j : Fin l) :
    vmlKInv (1:R) (· * ·) q lamInv v r j = lamInv * (q * q) ^ j.val * v r j := by
  simp only [vmlKInv, rpow_eq]

theorem E_lt (q qInv d lam lamInv : R) {m l : ℕ} (v : Vml R m l) (r : Fin m) (k : ℕ)
    (hk : k + 1 < l) :
    vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam lamInv v r ⟨k, by omega⟩ =
      cc q qInv d lam lamInv (k + 1) * v r ⟨k + 1, hk⟩ := by
  simp only [vmlE, vmlCoeff, coeffSum_eq, dif_pos hk, cc]

theorem E_none (q qInv d lam lamInv : R) {m l : ℕ} (v : Vml R m l) (r : Fin m) (k : ℕ)
    (hk : k < l) (hk' : ¬ k + 1 < l) :
    vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam lamInv v r ⟨k, hk⟩ = 0 := by
  simp only [vmlE, dif_neg hk']

theorem F_succ (a : R) {m l : ℕ} (hl : 0 < l) (v : Vml R m l) (r : Fin m) (k : ℕ)
    (hk : k + 1 < l) :
    vmlF (0:R) (· + ·) (· * ·) a hl v r ⟨k + 1, hk⟩ = v r ⟨k, by omega⟩ := by
  simp [vmlF]

theorem F_zero (a : R) {m l : ℕ} (hl : 0 < l) (v : Vml R m l) (r : Fin m) :
    vmlF (0:R) (· + ·) (· * ·) a hl v r ⟨0, hl⟩ =
      a * v r ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ +
        (if r.val = 0 then 0 else
          v ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
            ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩) := by
  simp [vmlF]

theorem part3a (q qInv d : R) {l : ℕ} (hl : 0 < l) (hl2 : 2 ≤ l)
    (hq : q * qInv = 1) (hd : (q + -qInv) * d = 1) (hql : (q * q) ^ l = 1)
    (hgs : geomSum (0:R) 1 (· + ·) (· * ·) (q * q) l = 0)
    {m : ℕ} (lam lamInv a : R) (hlam : lam * lamInv = 1) :
    IsUqSl2Module (1:R) (· + ·) Neg.neg (· * ·) q qInv (vmlZero (0:R) m l) (vmlAdd (· + ·))
      (vmlNeg Neg.neg) (vmlSmul (· * ·))
      (vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam lamInv) (vmlF (0:R) (· + ·) (· * ·) a hl)
      (vmlK (1:R) (· * ·) qInv lam) (vmlKInv (1:R) (· * ·) q lamInv) := by
  have hqq : q * q * (qInv * qInv) = 1 := by linear_combination (q * qInv + 1) * hq
  have hqq' : qInv * qInv * (q * q) = 1 := by linear_combination (q * qInv + 1) * hq
  have hl1 : l - 1 + 1 = l := by omega
  have hA : (qInv * qInv) ^ (l - 1) * (qInv * qInv) = 1 := by
    rw [← pow_succ, hl1]
    calc (qInv * qInv) ^ l = (q * q) ^ l * (qInv * qInv) ^ l := by rw [hql, one_mul]
      _ = (q * q * (qInv * qInv)) ^ l := (mul_pow _ _ _).symm
      _ = 1 := by rw [hqq, one_pow]
  have hAB : ∀ n : ℕ, (qInv * qInv) ^ n * (q * q) ^ n = 1 := fun n => by
    rw [← mul_pow, hqq', one_pow]
  have hcc : ∀ k, cc q qInv d lam lamInv (k + 1) = cc q qInv d lam lamInv k +
      d * (lam * (qInv * qInv) ^ k - lamInv * (q * q) ^ k) := by
    intro k
    simp only [cc, Finset.sum_range_succ]
    ring
  have hcc0 : cc q qInv d lam lamInv 0 = 0 := by simp [cc]
  have hccl : cc q qInv d lam lamInv l = 0 := by
    rw [geomSum_eq] at hgs
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hT := geom_inv_zero (q * q) (qInv * qInv) hqq k hql hgs
    simp only [cc, Finset.sum_sub_distrib, ← Finset.mul_sum, hT, hgs]
    ring
  unfold IsUqSl2Module IsRModule IsRLinear
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v w; apply vext; intro r j; simp only [vmlAdd] <;> ring
  · intro u v; apply vext; intro r j; simp only [vmlAdd] <;> ring
  · intro u; apply vext; intro r j; simp only [vmlAdd, vmlZero] <;> ring
  · intro u; apply vext; intro r j; simp only [vmlAdd, vmlNeg, vmlZero] <;> ring
  · intro c u v; apply vext; intro r j; simp only [vmlAdd, vmlSmul] <;> ring
  · intro c c' u; apply vext; intro r j; simp only [vmlAdd, vmlSmul] <;> ring
  · intro c c' u; apply vext; intro r j; simp only [vmlSmul] <;> ring
  · intro u; apply vext; intro r j; simp only [vmlSmul] <;> ring
  · intro u v; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    by_cases h : k + 1 < l
    · simp only [vmlAdd, E_lt q qInv d lam lamInv _ r k h] <;> ring
    · simp only [vmlAdd, E_none q qInv d lam lamInv _ r k hk h] <;> ring
  · intro c u; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    by_cases h : k + 1 < l
    · simp only [vmlSmul, E_lt q qInv d lam lamInv _ r k h] <;> ring
    · simp only [vmlSmul, E_none q qInv d lam lamInv _ r k hk h] <;> ring
  · intro u v; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    cases k with
    | zero => simp only [vmlAdd, F_zero a hl _ r]; split_ifs <;> ring
    | succ k => simp only [vmlAdd, F_succ a hl _ r k hk] <;> ring
  · intro c u; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    cases k with
    | zero => simp only [vmlSmul, F_zero a hl _ r]; split_ifs <;> ring
    | succ k => simp only [vmlSmul, F_succ a hl _ r k hk] <;> ring
  · intro u v; apply vext; intro r j; simp only [vmlAdd, K_ap] <;> ring
  · intro c u; apply vext; intro r j; simp only [vmlSmul, K_ap] <;> ring
  · intro u v; apply vext; intro r j; simp only [vmlAdd, KI_ap] <;> ring
  · intro c u; apply vext; intro r j; simp only [vmlSmul, KI_ap] <;> ring
  · intro v; apply vext; intro r j; simp only [K_ap, KI_ap]
    linear_combination ((qInv * qInv) ^ j.val * (q * q) ^ j.val * v r j) * hlam + v r j * hAB j.val
  · intro v; apply vext; intro r j; simp only [K_ap, KI_ap]
    linear_combination ((qInv * qInv) ^ j.val * (q * q) ^ j.val * v r j) * hlam + v r j * hAB j.val
  · intro v; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    by_cases h : k + 1 < l
    · simp only [vmlSmul, K_ap, E_lt q qInv d lam lamInv _ r k h, pow_succ]
      linear_combination (-(lam * (qInv * qInv) ^ k * cc q qInv d lam lamInv (k + 1) *
        v r ⟨k + 1, h⟩)) * hqq'
    · simp only [vmlSmul, K_ap, E_none q qInv d lam lamInv _ r k hk h] <;> ring
  · intro v; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    cases k with
    | zero =>
      simp only [vmlSmul, K_ap, F_zero a hl _ r]
      split_ifs with hr
      · linear_combination (-(lam * a * v r ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩)) * hA
      · linear_combination (-(lam * (a * v r ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ +
          v ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
            ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩))) * hA
    | succ k =>
      simp only [vmlSmul, K_ap, F_succ a hl _ r k hk, pow_succ]
      ring
  · intro v; apply vext; intro r j; obtain ⟨k, hk⟩ := j
    simp only [vmlSmul, vmlAdd, vmlNeg, K_ap, KI_ap]
    cases k with
    | zero =>
      have h1 : 0 + 1 < l := by omega
      have hl' : l - 1 < l := by omega
      have hl'' : ¬ (l - 1 + 1 < l) := by omega
      rw [E_lt q qInv d lam lamInv _ r 0 h1, F_succ a hl _ r 0 h1, F_zero a hl _ r,
        E_none q qInv d lam lamInv v r (l - 1) hl' hl'']
      split_ifs with hr
      · linear_combination (q + -qInv) * v r ⟨0, hk⟩ * hcc 0 +
          (q + -qInv) * v r ⟨0, hk⟩ * hcc0 +
          (lam * (qInv * qInv) ^ 0 - lamInv * (q * q) ^ 0) * v r ⟨0, hk⟩ * hd
      · rw [E_none q qInv d lam lamInv v _ (l - 1) hl' hl'']
        linear_combination (q + -qInv) * v r ⟨0, hk⟩ * hcc 0 +
          (q + -qInv) * v r ⟨0, hk⟩ * hcc0 +
          (lam * (qInv * qInv) ^ 0 - lamInv * (q * q) ^ 0) * v r ⟨0, hk⟩ * hd
    | succ k =>
      rw [F_succ a hl _ r k hk, E_lt q qInv d lam lamInv v r k hk]
      by_cases h2 : k + 1 + 1 < l
      · rw [E_lt q qInv d lam lamInv _ r (k + 1) h2, F_succ a hl _ r (k + 1) h2]
        linear_combination (q + -qInv) * v r ⟨k + 1, hk⟩ * hcc (k + 1) +
          (lam * (qInv * qInv) ^ (k + 1) - lamInv * (q * q) ^ (k + 1)) * v r ⟨k + 1, hk⟩ * hd
      · rw [E_none q qInv d lam lamInv _ r (k + 1) hk h2]
        have hk2 : k + 1 + 1 = l := by omega
        have hcl : cc q qInv d lam lamInv (k + 1 + 1) = 0 := by rw [hk2]; exact hccl
        linear_combination (q + -qInv) * v r ⟨k + 1, hk⟩ * hcc (k + 1) -
          (q + -qInv) * v r ⟨k + 1, hk⟩ * hcl +
          (lam * (qInv * qInv) ^ (k + 1) - lamInv * (q * q) ^ (k + 1)) * v r ⟨k + 1, hk⟩ * hd

-- Powers of F and K

def gv {m l : ℕ} (v : Vml R m l) (r j : ℕ) : R :=
  if h : r < m ∧ j < l then v ⟨r, h.1⟩ ⟨j, h.2⟩ else 0

theorem gv_fin {m l : ℕ} (v : Vml R m l) (r : Fin m) (j : Fin l) : gv v r.val j.val = v r j := by
  unfold gv
  rw [dif_pos ⟨r.2, j.2⟩]

theorem Fpow (a : R) {m l : ℕ} (hl : 0 < l) (v : Vml R m l) :
    ∀ k, k ≤ l → ∀ (r : Fin m) (j : Fin l),
      iterOp (vmlF (0:R) (· + ·) (· * ·) a hl) k v r j =
        if k ≤ j.val then gv v r.val (j.val - k)
        else a * gv v r.val (j.val + l - k) +
          (if r.val = 0 then 0 else gv v (r.val - 1) (j.val + l - k))
  | 0, _, r, j => by
    show v r j = _
    rw [if_pos (Nat.zero_le _), Nat.sub_zero, gv_fin]
  | k + 1, hk, r, j => by
    obtain ⟨j, hj⟩ := j
    show vmlF (0:R) (· + ·) (· * ·) a hl (iterOp (vmlF (0:R) (· + ·) (· * ·) a hl) k v) r
      ⟨j, hj⟩ = _
    cases j with
    | zero =>
      rw [F_zero a hl _ r]
      have hk1 : k ≤ l - 1 := by omega
      have hk2 : ¬ (k + 1 ≤ 0) := by omega
      have he : l - (k + 1) = l - 1 - k := by omega
      simp only [Fpow a hl v k (by omega), if_pos hk1, if_neg hk2, Nat.zero_add, he]
    | succ j =>
      rw [F_succ a hl _ r j hj, Fpow a hl v k (by omega)]
      dsimp only
      by_cases hkj : k ≤ j
      · rw [if_pos hkj, if_pos (by omega : k + 1 ≤ j + 1),
          show j + 1 - (k + 1) = j - k by omega]
      · rw [if_neg hkj, if_neg (by omega : ¬ (k + 1 ≤ j + 1)),
          show j + 1 + l - (k + 1) = j + l - k by omega]

theorem Fpow_l (a : R) {m l : ℕ} (hl : 0 < l) (v : Vml R m l) (r : Fin m) (j : Fin l) :
    iterOp (vmlF (0:R) (· + ·) (· * ·) a hl) l v r j =
      a * v r j + (if r.val = 0 then 0 else gv v (r.val - 1) j.val) := by
  rw [Fpow a hl v l le_rfl r j, if_neg (by have := j.2; omega),
    show j.val + l - l = j.val by omega, gv_fin]

theorem Fpow_one (a : R) {l : ℕ} (hl : 0 < l) (v : Vml R 1 l) :
    iterOp (vmlF (0:R) (· + ·) (· * ·) a hl) l v = vmlSmul (· * ·) a v := by
  apply vext; intro r j
  rw [Fpow_l, if_pos (Nat.lt_one_iff.mp r.2), add_zero]
  rfl

theorem Kpow (qInv lam : R) {m l : ℕ} (v : Vml R m l) : ∀ n (r : Fin m) (j : Fin l),
    iterOp (vmlK (1:R) (· * ·) qInv lam) n v r j = (lam * (qInv * qInv) ^ j.val) ^ n * v r j
  | 0, r, j => by
    show v r j = _
    rw [pow_zero, one_mul]
  | n + 1, r, j => by
    show vmlK (1:R) (· * ·) qInv lam (iterOp (vmlK (1:R) (· * ·) qInv lam) n v) r j = _
    rw [K_ap, Kpow qInv lam v n r j]
    ring

theorem Kpow_l (qInv lam : R) {m l : ℕ} (hAl : (qInv * qInv) ^ l = 1) (v : Vml R m l) :
    iterOp (vmlK (1:R) (· * ·) qInv lam) l v = vmlSmul (· * ·) (lam ^ l) v := by
  apply vext; intro r j
  rw [Kpow qInv lam v l r j, mul_pow, ← pow_mul, mul_comm j.val l, pow_mul, hAl, one_pow,
    mul_one]
  rfl

theorem iter_hom {V W : Type} (f : V → V) (g : W → W) (phi : V → W)
    (h : ∀ v, phi (f v) = g (phi v)) : ∀ n v, phi (iterOp f n v) = iterOp g n (phi v)
  | 0, _ => rfl
  | n + 1, v => by
    show phi (f (iterOp f n v)) = g (iterOp g n (phi v))
    rw [h, iter_hom f g phi h n v]

theorem part3c (h10 : (1:R) ≠ 0) {l : ℕ} (hl : 0 < l) {m : ℕ}
    (hm : 0 < m) (a : R) :
    (a ≠ 0 ∨ 2 ≤ m) →
      ∃ v : Vml R m l, iterOp (vmlF (0:R) (· + ·) (· * ·) a hl) l v ≠ vmlZero (0:R) m l := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v : Vml R m l, ∀ r j, v r j = if r.val = 0 ∧ j.val = 0 then (1:R) else 0 :=
    ⟨fun r j => if r.val = 0 ∧ j.val = 0 then (1:R) else 0, fun _ _ => rfl⟩
  refine ⟨v, fun hv0 => ?_⟩
  rcases h with ha | hm2
  · have e := congrFun (congrFun hv0 ⟨0, hm⟩) ⟨0, hl⟩
    rw [Fpow_l a hl v] at e
    exact ha (by simpa [vmlZero, hv] using e)
  · have e := congrFun (congrFun hv0 ⟨1, by omega⟩) ⟨0, hl⟩
    rw [Fpow_l a hl v] at e
    exact h10 (by simpa [vmlZero, gv, hv, hm, hl] using e)

theorem part3d [NoZeroDivisors R] (q qInv d : R) {l : ℕ} (hl : 0 < l)
    (hq : q * qInv = 1) (hql : (q * q) ^ l = 1)
    (lam1 lamInv1 a1 lam2 lamInv2 a2 : R) (hne : a1 ≠ a2 ∨ lam1 ^ l ≠ lam2 ^ l)
    (phi : Vml R 1 l → Vml R 1 l)
    (hphi : IsUqSl2Hom (vmlAdd (· + ·)) (vmlSmul (· * ·))
      (vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam1 lamInv1)
      (vmlF (0:R) (· + ·) (· * ·) a1 hl)
      (vmlK (1:R) (· * ·) qInv lam1) (vmlKInv (1:R) (· * ·) q lamInv1)
      (vmlAdd (· + ·)) (vmlSmul (· * ·))
      (vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam2 lamInv2)
      (vmlF (0:R) (· + ·) (· * ·) a2 hl)
      (vmlK (1:R) (· * ·) qInv lam2) (vmlKInv (1:R) (· * ·) q lamInv2) phi) :
    ∀ v, phi v = vmlZero (0:R) 1 l := by
  obtain ⟨⟨-, hps⟩, -, hpF, hpK, -⟩ := hphi
  have hqq : q * q * (qInv * qInv) = 1 := by linear_combination (q * qInv + 1) * hq
  have hAl : (qInv * qInv) ^ l = 1 := by
    calc (qInv * qInv) ^ l = (q * q) ^ l * (qInv * qInv) ^ l := by rw [hql, one_mul]
      _ = (q * q * (qInv * qInv)) ^ l := (mul_pow _ _ _).symm
      _ = 1 := by rw [hqq, one_pow]
  intro v
  apply vext; intro r j
  have hcancel : ∀ (c1 c2 : R), c1 ≠ c2 →
      (∀ w : Vml R 1 l, phi (vmlSmul (· * ·) c1 w) = vmlSmul (· * ·) c2 (phi w)) →
      phi v r j = vmlZero (0:R) 1 l r j := by
    intro c1 c2 hc hw
    have e := congrFun (congrFun (hw v) r) j
    rw [hps] at e
    simp only [vmlSmul] at e
    have h3 : (c1 - c2) * phi v r j = 0 := by rw [sub_mul, e, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) hc
    · exact h
  rcases hne with ha | hlam
  · apply hcancel a1 a2 ha
    intro w
    rw [← Fpow_one a1 hl w, iter_hom _ _ phi hpF l w, Fpow_one a2 hl]
  · apply hcancel (lam1 ^ l) (lam2 ^ l) hlam
    intro w
    rw [← Kpow_l qInv lam1 hAl w, iter_hom _ _ phi hpK l w, Kpow_l qInv lam2 hAl]

-- Indecomposability

def gx {m : ℕ} (x : Fin m → R) (n : ℕ) : R := if h : n < m then x ⟨n, h⟩ else 0

def Sop {m : ℕ} (x : Fin m → R) : Fin m → R := fun r => if r.val = 0 then 0 else gx x (r.val - 1)

theorem Sop_iter {m : ℕ} (x : Fin m → R) : ∀ k (r : Fin m),
    (Sop^[k] x) r = if k ≤ r.val then gx x (r.val - k) else 0
  | 0, r => by
    show x r = _
    rw [if_pos (Nat.zero_le _), Nat.sub_zero]
    unfold gx
    rw [dif_pos r.2]
  | k + 1, r => by
    rw [Function.iterate_succ_apply']
    show (if r.val = 0 then 0 else gx (Sop^[k] x) (r.val - 1)) = _
    by_cases hr : r.val = 0
    · rw [if_pos hr, if_neg (by omega)]
    · rw [if_neg hr]
      have h1 : r.val - 1 < m := by have := r.2; omega
      rw [show gx (Sop^[k] x) (r.val - 1) = (Sop^[k] x) ⟨r.val - 1, h1⟩ from dif_pos h1,
        Sop_iter x k ⟨r.val - 1, h1⟩]
      dsimp only
      by_cases hk : k ≤ r.val - 1
      · rw [if_pos hk, if_pos (by omega : k + 1 ≤ r.val),
          show r.val - 1 - k = r.val - (k + 1) by omega]
      · rw [if_neg hk, if_neg (by omega : ¬ (k + 1 ≤ r.val))]

theorem Sop_m {m : ℕ} (x : Fin m → R) : Sop^[m] x = 0 := by
  funext r
  rw [Sop_iter]
  exact if_neg (by have := r.2; omega)

theorem comm_iter {m : ℕ} (Q : (Fin m → R) → (Fin m → R)) (hS : ∀ x, Q (Sop x) = Sop (Q x)) :
    ∀ k x, Q (Sop^[k] x) = Sop^[k] (Q x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hS, comm_iter Q hS k x]

theorem qlemma {m : ℕ} (Q : (Fin m → R) → (Fin m → R)) (hS : ∀ x, Q (Sop x) = Sop (Q x))
    (hQQ : ∀ x, Q (Q x) = Q x) (h0 : ∀ x (r : Fin m), r.val = 0 → Q x r = 0) :
    ∀ x, Q x = 0 := by
  have lift : ∀ z : Fin m → R, (∀ r : Fin m, r.val = 0 → z r = 0) →
      z = Sop (fun r => gx z (r.val + 1)) := by
    intro z hz
    funext r
    show z r = if r.val = 0 then 0 else gx (fun r => gx z (r.val + 1)) (r.val - 1)
    by_cases hr : r.val = 0
    · rw [if_pos hr, hz r hr]
    · rw [if_neg hr]
      have h1 : r.val - 1 < m := by have := r.2; omega
      have h2 : r.val - 1 + 1 < m := by have := r.2; omega
      rw [show gx (fun r => gx z (r.val + 1)) (r.val - 1) = gx z (r.val - 1 + 1) from dif_pos h1,
        show gx z (r.val - 1 + 1) = z ⟨r.val - 1 + 1, h2⟩ from dif_pos h2]
      exact congrArg z (Fin.ext (by show r.val = r.val - 1 + 1; omega))
  have main : ∀ k x, ∃ y, Q x = Sop^[k] y := by
    intro k
    induction k with
    | zero => intro x; exact ⟨Q x, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      refine ⟨fun r => gx (Q y) (r.val + 1), ?_⟩
      rw [← hQQ x, hy, comm_iter Q hS, Function.iterate_succ_apply, ← lift (Q y) (h0 y)]
  intro x
  obtain ⟨y, hy⟩ := main m x
  rw [hy, Sop_m]

theorem core [NoZeroDivisors R] {m : ℕ} (hm : 0 < m) (p : (Fin m → R) → (Fin m → R))
    (hadd : ∀ x y, p (x + y) = p x + p y) (hsmul : ∀ (c : R) x, p (c • x) = c • p x)
    (hS : ∀ x, p (Sop x) = Sop (p x)) (hpp : ∀ x, p (p x) = p x) :
    (∀ x, p x = 0) ∨ (∀ x, p x = x) := by
  have hm1 : m - 1 < m := by omega
  obtain ⟨e, he⟩ : ∃ e : Fin m → R, ∀ r, e r = if r.val = m - 1 then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hbot : ∀ x : Fin m → R, Sop^[m - 1] x = x ⟨0, hm⟩ • e := by
    intro x
    funext r
    rw [Sop_iter, Pi.smul_apply, smul_eq_mul, he]
    by_cases hr : r.val = m - 1
    · rw [if_pos (by omega : m - 1 ≤ r.val), if_pos hr, mul_one,
        show r.val - (m - 1) = 0 by omega]
      exact dif_pos hm
    · rw [if_neg (by have := r.2; omega : ¬ (m - 1 ≤ r.val)), if_neg hr, mul_zero]
  have hp0 : ∀ x, p x ⟨0, hm⟩ = p e ⟨m - 1, hm1⟩ * x ⟨0, hm⟩ := by
    intro x
    have h1 := congrFun (comm_iter p hS (m - 1) x) ⟨m - 1, hm1⟩
    rw [hbot, hbot, hsmul] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [he, if_pos rfl, mul_one] at h1
    rw [← h1, mul_comm]
  generalize p e ⟨m - 1, hm1⟩ = c at hp0
  have hc : c * c = c := by
    have h1 := hp0 (p (fun _ => (1:R)))
    rw [hpp, hp0] at h1
    linear_combination -h1
  have hc2 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc2 with h | h
  · left
    exact qlemma p hS hpp (fun x r hr => by
      have hr' : r = ⟨0, hm⟩ := Fin.ext hr
      rw [hr', hp0, h, zero_mul])
  · right
    have hsub : ∀ x y, p (x - y) = p x - p y := fun x y => (AddMonoidHom.mk' p hadd).map_sub x y
    have hSsub : ∀ x y : Fin m → R, Sop (x - y) = Sop x - Sop y := by
      intro x y
      funext r
      simp only [Sop, gx, Pi.sub_apply]
      split_ifs <;> ring
    have hq := qlemma (fun x => x - p x)
      (fun x => by
        show Sop x - p (Sop x) = Sop (x - p x)
        rw [hS, hSsub])
      (fun x => by
        show (x - p x) - p (x - p x) = x - p x
        rw [hsub, hpp, sub_self, sub_zero])
      (fun x r hr => by
        have hr' : r = ⟨0, hm⟩ := Fin.ext hr
        show (x - p x) r = 0
        rw [Pi.sub_apply, hr', hp0, h, one_mul, sub_self])
    intro x
    exact (sub_eq_zero.mp (hq x)).symm

def col {m l : ℕ} (k : ℕ) (x : Fin m → R) : Fin m → Fin l → R :=
  fun r j => if j.val = k then x r else 0

theorem col_self {m l : ℕ} (k : ℕ) (hk : k < l) (x : Fin m → R) (r : Fin m) :
    col (l := l) k x r ⟨k, hk⟩ = x r := if_pos rfl

theorem col_add {m l : ℕ} (k : ℕ) (x y : Fin m → R) :
    col (l := l) k (x + y) = col k x + col k y := by
  funext r j
  simp only [col, Pi.add_apply]
  split_ifs <;> simp

theorem col_smul {m l : ℕ} (k : ℕ) (c : R) (x : Fin m → R) :
    col (l := l) k (c • x) = c • col k x := by
  funext r j
  simp only [col, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem colF_succ (a : R) {m l : ℕ} (hl : 0 < l) (k : ℕ) (hk : k + 1 < l) (x : Fin m → R) :
    @Eq (Fin m → Fin l → R) (vmlF (0:R) (· + ·) (· * ·) a hl (col k x)) (col (k + 1) x) := by
  funext r j
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [F_zero a hl (col k x) r]
    simp [col, show l - 1 ≠ k by omega]
  | succ j =>
    rw [F_succ a hl (col k x) r j hj]
    simp [col]

theorem colF_last (a : R) {m l : ℕ} (hl : 0 < l) (x : Fin m → R) :
    @Eq (Fin m → Fin l → R) (vmlF (0:R) (· + ·) (· * ·) a hl (col (l - 1) x))
      (col 0 (a • x + Sop x)) := by
  funext r j
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [F_zero a hl (col (l - 1) x) r]
    have hr1 : r.val - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2
    simp [col, Sop, gx, hr1]
  | succ j =>
    rw [F_succ a hl (col (l - 1) x) r j hj]
    simp [col, show j ≠ l - 1 by omega]

theorem Kcol (qInv lam : R) {m l : ℕ} (k : ℕ) (x : Fin m → R) :
    @Eq (Fin m → Fin l → R) (vmlK (1:R) (· * ·) qInv lam (col k x))
      ((lam * (qInv * qInv) ^ k) • col k x) := by
  funext r j
  rw [K_ap qInv lam (col k x) r j]
  simp only [col, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem indec [NoZeroDivisors R] {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (a qInv lam : R)
    (hμ : ∀ i j, i < l → j < l → lam * (qInv * qInv) ^ i = lam * (qInv * qInv) ^ j → i = j)
    (P : (Fin m → Fin l → R) → (Fin m → Fin l → R))
    (hadd : ∀ u v, P (u + v) = P u + P v) (hsmul : ∀ (c : R) u, P (c • u) = c • P u)
    (hK : ∀ u, P (vmlK (1:R) (· * ·) qInv lam u) = vmlK (1:R) (· * ·) qInv lam (P u))
    (hF : ∀ u, P (vmlF (0:R) (· + ·) (· * ·) a hl u) = vmlF (0:R) (· + ·) (· * ·) a hl (P u))
    (hPP : ∀ v, P (P v) = P v) : (∀ v, P v = 0) ∨ (∀ v, P v = v) := by
  have hzero : ∀ k (hk : k < l) (x : Fin m → R) (r : Fin m) (j : Fin l), j.val ≠ k →
      P (col k x) r j = 0 := by
    intro k hk x r j hj
    have h1 := congrFun (congrFun (hK (col k x)) r) j
    rw [Kcol qInv lam k x, hsmul, K_ap qInv lam (P (col k x)) r j] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (lam * (qInv * qInv) ^ k - lam * (qInv * qInv) ^ j.val) * P (col k x) r j = 0 := by
      rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (hμ k j.val hk j.2 (sub_eq_zero.mp h)).symm hj
    · exact h
  have hcolP : ∀ k (hk : k < l) (x : Fin m → R),
      P (col k x) = col k (fun r => P (col k x) r ⟨k, hk⟩) := by
    intro k hk x
    funext r j
    show P (col k x) r j = if j.val = k then P (col k x) r ⟨k, hk⟩ else 0
    split_ifs with h
    · exact congrArg (P (col k x) r) (Fin.ext h)
    · exact hzero k hk x r j h
  obtain ⟨p, hp⟩ : ∃ p : (Fin m → R) → (Fin m → R), ∀ x r, p x r = P (col 0 x) r ⟨0, hl⟩ :=
    ⟨fun x r => P (col 0 x) r ⟨0, hl⟩, fun _ _ => rfl⟩
  have hcolp : ∀ k (hk : k < l) (x : Fin m → R), P (col k x) = col k (p x) := by
    intro k
    induction k with
    | zero =>
      intro hk x
      rw [hcolP 0 hk x]
      congr 1
      funext r
      exact (hp x r).symm
    | succ k ih =>
      intro hk x
      rw [← colF_succ a hl k hk x, hF (col k x), ih (by omega) x, colF_succ a hl k hk (p x)]
  have hpcol : ∀ x, P (col 0 x) = col 0 (p x) := hcolp 0 hl
  have hpadd : ∀ x y, p (x + y) = p x + p y := by
    intro x y
    funext r
    simp only [hp, Pi.add_apply, col_add, hadd]
  have hpsmul : ∀ (c : R) x, p (c • x) = c • p x := by
    intro c x
    funext r
    simp only [hp, Pi.smul_apply, smul_eq_mul, col_smul, hsmul]
  have hlast : ∀ x, P (col 0 (a • x + Sop x)) = col 0 (a • p x + Sop (p x)) := by
    intro x
    rw [← colF_last a hl x, hF (col (l - 1) x), hcolp (l - 1) (by omega) x, colF_last a hl (p x)]
  have hpS : ∀ x, p (Sop x) = Sop (p x) := by
    intro x
    have h1 := hlast x
    rw [hpcol] at h1
    have h2 : p (a • x + Sop x) = a • p x + Sop (p x) := by
      funext r
      have := congrFun (congrFun h1 r) ⟨0, hl⟩
      rw [col_self 0 hl, col_self 0 hl] at this
      exact this
    rw [hpadd, hpsmul] at h2
    exact add_left_cancel h2
  have hpp : ∀ x, p (p x) = p x := by
    intro x
    funext r
    rw [hp (p x) r, ← hpcol x, hPP, ← hp x r]
  have hdec : ∀ v : Fin m → Fin l → R, v = ∑ k : Fin l, col k.val (fun r => v r k) := by
    intro v
    funext r j
    simp [Finset.sum_apply, col, Fin.val_inj]
  have hPsum : ∀ v, P v = ∑ k : Fin l, P (col k.val (fun r => v r k)) := by
    intro v
    conv_lhs => rw [hdec v]
    exact map_sum (AddMonoidHom.mk' P hadd) _ _
  rcases core hm p hpadd hpsmul hpS hpp with h | h
  · left
    intro v
    rw [hPsum v]
    apply Finset.sum_eq_zero
    intro k _
    rw [hcolp k.val k.2, h]
    funext r j
    simp [col]
  · right
    intro v
    rw [hPsum v]
    conv_rhs => rw [hdec v]
    apply Finset.sum_congr rfl
    intro k _
    rw [hcolp k.val k.2, h]

theorem part3b [NoZeroDivisors R] (h10 : (1:R) ≠ 0) (q qInv d : R)
    {l : ℕ} (hl : 0 < l) (hq : q * qInv = 1)
    (hdist : ∀ i j : Fin l, i ≠ j → (q * q) ^ i.val ≠ (q * q) ^ j.val)
    {m : ℕ} (hm : 0 < m) (lam lamInv a : R) (hlam : lam * lamInv = 1) :
    ∀ (P : Vml R m l → Vml R m l),
      IsUqSl2Hom (vmlAdd (· + ·)) (vmlSmul (· * ·))
        (vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam lamInv)
        (vmlF (0:R) (· + ·) (· * ·) a hl)
        (vmlK (1:R) (· * ·) qInv lam) (vmlKInv (1:R) (· * ·) q lamInv)
        (vmlAdd (· + ·)) (vmlSmul (· * ·))
        (vmlE (0:R) 1 (· + ·) Neg.neg (· * ·) q qInv d lam lamInv)
        (vmlF (0:R) (· + ·) (· * ·) a hl)
        (vmlK (1:R) (· * ·) qInv lam) (vmlKInv (1:R) (· * ·) q lamInv) P →
      (∀ v, P (P v) = P v) → (∀ v, P v = vmlZero (0:R) m l) ∨ (∀ v, P v = v) := by
  intro P hP hPP
  obtain ⟨⟨hPa, hPs⟩, -, hPF, hPK, -⟩ := hP
  have hlam0 : lam ≠ 0 := fun h => h10 (by rw [← hlam, h, zero_mul])
  have hqq' : qInv * qInv * (q * q) = 1 := by linear_combination (q * qInv + 1) * hq
  have hAB : ∀ n : ℕ, (qInv * qInv) ^ n * (q * q) ^ n = 1 := fun n => by
    rw [← mul_pow, hqq', one_pow]
  have hμ : ∀ i j, i < l → j < l → lam * (qInv * qInv) ^ i = lam * (qInv * qInv) ^ j →
      i = j := by
    intro i j hi hj h
    have h0 : lam * ((qInv * qInv) ^ i - (qInv * qInv) ^ j) = 0 := by
      rw [mul_sub, h, sub_self]
    have h1 : (qInv * qInv) ^ i = (qInv * qInv) ^ j := by
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' hlam0
      · exact sub_eq_zero.mp h'
    by_contra hne
    have h2 : (q * q) ^ i = (q * q) ^ j := by
      linear_combination (-(q * q) ^ i) * hAB j + (q * q) ^ j * hAB i -
        (q * q) ^ i * (q * q) ^ j * h1
    exact hdist ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hne (congrArg Fin.val e)) h2
  exact indec hm hl a qInv lam hμ P hPa hPs hPK hPF hPP

end P3

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_307436.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R V z o addR negR mulR q qInv zV addV negV smul E F K KInv hR hq hU
    letI := Sol.ringOf hR
    letI := Sol.acgOf hU.1
    letI := Sol.modOf hR hU.1
    exact Sol.part1N q qInv E F K KInv hq hU.2.1.1 hU.2.1.2 hU.2.2.1.1 hU.2.2.1.2
      hU.2.2.2.1.1 hU.2.2.2.1.2 hU.2.2.2.2.1.1 hU.2.2.2.2.1.2 hU.2.2.2.2.2.1
      hU.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.2.1 hU.2.2.2.2.2.2.2.2.2
  · intro R V1 V2 z o addR negR mulR zV1 addV1 negV1 smul1 zV2 addV2 negV2 smul2 Z1 Z2 phi
      alpha1 alpha2 hR hV1 hV2 hphi hZ h1 h2 hne htf
    letI := Sol.ringOf hR.1
    letI := Sol.acgOf hV2
    letI := Sol.modOf hR.1 hV2
    exact Sol.part2N smul1 Z1 Z2 phi alpha1 alpha2 hphi.2 hZ h1 h2 hne htf
  · intro R z o addR negR mulR q qInv d l hR hq hd hl2 hql hgs hdist
    letI := Sol.ringOf hR.1
    haveI : NoZeroDivisors R := ⟨fun {a b} h => hR.2.2 a b h⟩
    have h10 : (1:R) ≠ 0 := hR.2.1
    refine ⟨fun m hm lam lamInv a hlam => ?_,
      fun lam1 lamInv1 a1 lam2 lamInv2 a2 hl1 hl2' hne => ?_⟩
    · intro hl E F K KInv
      exact ⟨Sol.part3a q qInv d hl hl2 hq hd hql hgs lam lamInv a hlam,
        Sol.part3b h10 q qInv d hl hq hdist hm lam lamInv a hlam,
        Sol.part3c h10 hl hm a⟩
    · intro hl phi hphi
      exact Sol.part3d q qInv d hl hq hql lam1 lamInv1 a1 lam2 lamInv2 a2 hne phi hphi
