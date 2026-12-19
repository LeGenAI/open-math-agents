import OMAStatements.S_mo_206438
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity

namespace Sol

open OMA.S_mo_206438


theorem gm_act_zero {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (g : G) : M.act g M.vzero = M.vzero := by
  have h1 := M.act_smul g KF.zero M.vzero
  rw [M.smul_zero_scalar, M.smul_zero_scalar] at h1
  exact h1

theorem gm_cancel_left {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) {x y : V} (h : M.vadd x y = x) : y = M.vzero := by
  rw [← M.vzero_add y, ← M.vadd_left_neg x, M.vadd_assoc, h]

theorem gm_smul_cancel {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) {c : K} (hc : c ≠ KF.zero) {w : V}
    (h : M.smul c w = M.vzero) : w = M.vzero := by
  have h1 : KF.mul (KF.inv c) c = KF.one := by
    rw [KF.mul_comm]
    exact KF.mul_inv_cancel c hc
  rw [← M.smul_one w, ← h1, M.smul_assoc, h, M.smul_zero_vec]

theorem gm_smul_eq {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) {c d : K} (hcd : c ≠ d) {w : V}
    (h : M.smul c w = M.smul d w) : w = M.vzero := by
  have he : KF.add c (KF.neg d) ≠ KF.zero := by
    intro he
    apply hcd
    rw [← KF.add_zero c, ← KF.add_left_neg d, ← KF.add_assoc, he, KF.zero_add]
  apply gm_smul_cancel M he
  rw [M.add_smul, h, ← M.add_smul, KF.add_comm d (KF.neg d), KF.add_left_neg,
    M.smul_zero_scalar]


theorem p1a {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    (M₁ : GModule GG KF V₁) (M₂ : GModule GG KF V₂) (Z : G → Prop) (χ₁ χ₂ : G → K)
    (h₁ : HasCentralCharOn M₁ Z χ₁) (h₂ : HasCentralCharOn M₂ Z χ₂)
    (hz : ∃ z, Z z ∧ χ₁ z ≠ χ₂ z) (f : GHom M₁ M₂) (v : V₁) : f.toFun v = M₂.vzero := by
  obtain ⟨z, hZ, hne⟩ := hz
  apply gm_smul_eq M₂ hne
  rw [← f.map_smul (χ₁ z) v, ← h₁ z hZ v, f.map_act, h₂ z hZ]

theorem p1b {G K V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    (P : ResolutionData GG KF) (M₂ : GModule GG KF V₂) (Z : G → Prop) (χ₁ χ₂ : G → K)
    (hP : ∀ i, HasCentralCharOn (P.mod i) Z χ₁) (h₂ : HasCentralCharOn M₂ Z χ₂)
    (hz : ∃ z, Z z ∧ χ₁ z ≠ χ₂ z) (i : ℕ) : ExtCochainZero P M₂ i := by
  intro f x
  exact p1a (P.mod i) M₂ Z χ₁ χ₂ (hP i) h₂ hz f x


theorem p2a {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (η : GroupChar GG KF) (Z : G → Prop) (χ : G → K)
    (h : HasCentralCharOn M Z χ) :
    HasCentralCharOn (twistMod M η) Z (fun z => KF.mul (η.toFun z) (χ z)) := by
  intro z hz v
  show M.smul (η.toFun z) (M.act z v) = M.smul (KF.mul (η.toFun z) (χ z)) v
  rw [h z hz v, M.smul_assoc]


theorem p3a {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (φ : AdditiveChar GG KF) :
    (∀ v, (jordanProj M φ).toFun ((jordanIn M φ).toFun v) = M.vzero) ∧
    (∀ u v, (jordanIn M φ).toFun u = (jordanIn M φ).toFun v → u = v) ∧
    (∀ v, ∃ a, (jordanProj M φ).toFun a = v) := by
  refine ⟨fun v => rfl, fun u v h => ?_, fun v => ⟨(M.vzero, v), rfl⟩⟩
  exact congrArg Prod.fst h

theorem p3b {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (φ : AdditiveChar GG KF) (Z : G → Prop) (χ : G → K)
    (h : HasCentralCharOn M Z χ) (hχ : ∀ z, Z z → χ z ≠ KF.zero)
    (hv : ∃ v : V, v ≠ M.vzero) :
    HasCentralCharOn (jordanExt M φ) Z χ ↔ ∀ z, Z z → φ.toFun z = KF.zero := by
  constructor
  · intro hE z hz
    obtain ⟨v, hv⟩ := hv
    by_contra hφ
    apply hv
    have h1 := congrArg Prod.fst (hE z hz (M.vzero, v))
    change M.vadd (M.act z M.vzero) (M.smul (φ.toFun z) (M.act z v)) =
      M.smul (χ z) M.vzero at h1
    rw [gm_act_zero M, M.smul_zero_vec, M.vzero_add, h z hz v] at h1
    exact gm_smul_cancel M (hχ z hz) (gm_smul_cancel M hφ h1)
  · intro hφ z hz a
    show (M.vadd (M.act z a.1) (M.smul (φ.toFun z) (M.act z a.2)), M.act z a.2) =
      (M.smul (χ z) a.1, M.smul (χ z) a.2)
    rw [hφ z hz, M.smul_zero_scalar, M.vadd_zero, h z hz, h z hz]

theorem p3c {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (φ : AdditiveChar GG KF) (Z : G → Prop) (χ : G → K)
    (h : HasCentralCharOn M Z χ) (hv : ∃ v : V, v ≠ M.vzero)
    (hz : ∃ z, Z z ∧ χ z ≠ KF.zero ∧ φ.toFun z ≠ KF.zero) :
    ¬ ∃ s : GHom M (jordanExt M φ), ∀ v, (jordanProj M φ).toFun (s.toFun v) = v := by
  rintro ⟨s, hs⟩
  obtain ⟨v, hv⟩ := hv
  obtain ⟨z, hZ, hχ, hφ⟩ := hz
  apply hv
  have e1 := s.map_act z v
  rw [h z hZ v, s.map_smul] at e1
  have e2 := congrArg Prod.fst e1
  have hs2 : (s.toFun v).2 = v := hs v
  change M.smul (χ z) (s.toFun v).1 =
    M.vadd (M.act z (s.toFun v).1) (M.smul (φ.toFun z) (M.act z (s.toFun v).2)) at e2
  rw [hs2, h z hZ, h z hZ] at e2
  have e3 := gm_cancel_left M e2.symm
  exact gm_smul_cancel M hχ (gm_smul_cancel M hφ e3)

/-- The commutative ring structure carried by a `FieldData`. -/
abbrev fdRing {K : Type} (KF : FieldData K) : CommRing K :=
  letI : Zero K := ⟨KF.zero⟩
  letI : Add K := ⟨KF.add⟩
  letI : Neg K := ⟨KF.neg⟩
  { add := KF.add
    add_assoc := KF.add_assoc
    zero := KF.zero
    zero_add := KF.zero_add
    add_zero := KF.add_zero
    nsmul := nsmulRec
    add_comm := KF.add_comm
    mul := KF.mul
    left_distrib := KF.left_distrib
    right_distrib := KF.right_distrib
    zero_mul := KF.zero_mul
    mul_zero := KF.mul_zero
    mul_assoc := KF.mul_assoc
    one := KF.one
    one_mul := KF.one_mul
    mul_one := KF.mul_one
    natCast := natCastK KF
    neg := KF.neg
    zsmul := zsmulRec
    neg_add_cancel := KF.add_left_neg
    intCast := intCastK KF
    mul_comm := KF.mul_comm }

theorem intCastK_add {K : Type} (KF : FieldData K) (x y : ℤ) :
    intCastK KF (x + y) = KF.add (intCastK KF x) (intCastK KF y) := by
  letI : CommRing K := fdRing KF
  exact Int.cast_add (R := K) x y

theorem coord_basis {K : Type} (KF : FieldData K) {n : ℕ} (j k : Fin n) :
    znCoordChar KF j (znBasis k) = if j.val = k.val then KF.one else KF.zero := by
  show intCastK KF (if j.val = k.val then 1 else 0) = _
  by_cases h : j.val = k.val
  · rw [if_pos h, if_pos h]
    exact KF.zero_add KF.one
  · rw [if_neg h, if_neg h]
    rfl

theorem kFinSum_zero {K : Type} (KF : FieldData K) :
    ∀ {n : ℕ} (f : Fin n → K), (∀ i, f i = KF.zero) → kFinSum KF f = KF.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    show KF.add (kFinSum KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩) = KF.zero
    rw [kFinSum_zero KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hf _), hf, KF.add_zero]

theorem kFinSum_single {K : Type} (KF : FieldData K) :
    ∀ {n : ℕ} (f : Fin n → K) (j : Fin n),
      (∀ i : Fin n, i.val ≠ j.val → f i = KF.zero) → kFinSum KF f = f j
  | 0, _, j, _ => j.elim0
  | n + 1, f, j, hf => by
    show KF.add (kFinSum KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩) = f j
    by_cases hj : j.val = n
    · rw [kFinSum_zero KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          (by have := i.isLt; show i.val ≠ j.val; omega)), KF.zero_add]
      exact congrArg f (Fin.ext hj.symm)
    · have hjn : j.val < n := by have := j.isLt; omega
      have e1 := kFinSum_single KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨j.val, hjn⟩ (fun i hi => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
      have e2 : f ⟨n, Nat.lt_succ_self n⟩ = KF.zero :=
        hf ⟨n, Nat.lt_succ_self n⟩ (fun h => hj h.symm)
      rw [e1, e2]
      exact KF.add_zero (f j)

theorem p3d {K : Type} (KF : FieldData K) (n : ℕ) :
    (∀ j : Fin n,
      znCoordChar KF j (znGroup n).one = KF.zero ∧
      (∀ a b, znCoordChar KF j ((znGroup n).mul a b) =
        KF.add (znCoordChar KF j a) (znCoordChar KF j b)) ∧
      (∀ k : Fin n, znCoordChar KF j (znBasis k) = if j.val = k.val then KF.one else KF.zero)) ∧
    (∀ c : Fin n → K,
      (∀ a : Fin n → Int,
        kFinSum KF (fun j : Fin n => KF.mul (c j) (znCoordChar KF j a)) = KF.zero) →
      ∀ j : Fin n, c j = KF.zero) := by
  refine ⟨fun j => ⟨rfl, fun a b => intCastK_add KF (a j) (b j), fun k => coord_basis KF j k⟩, ?_⟩
  intro c h j
  have e1 := kFinSum_single KF (fun i : Fin n => KF.mul (c i) (znCoordChar KF i (znBasis j))) j
    (fun i hi => by
      show KF.mul (c i) (znCoordChar KF i (znBasis j)) = KF.zero
      rw [coord_basis KF i j, if_neg hi, KF.mul_zero])
  have e2 : KF.mul (c j) (znCoordChar KF j (znBasis j)) = KF.zero := e1.symm.trans (h (znBasis j))
  rw [coord_basis KF j j, if_pos rfl, KF.mul_one] at e2
  exact e2


theorem binom_choose : ∀ n q : ℕ, binom n q = n.choose q
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, q + 1 => by
    show binom n q + binom n (q + 1) = Nat.choose n q + Nat.choose n (q + 1)
    rw [binom_choose n q, binom_choose n (q + 1)]

theorem natSumIncl_eq (f : ℕ → ℕ) (k : ℕ) :
    natSumIncl f k = ∑ m ∈ Finset.range (k + 1), f m := by
  induction k with
  | zero => simp [natSumIncl]
  | succ k ih =>
    show natSumIncl f k + f (k + 1) = _
    rw [ih, Finset.sum_range_succ _ (k + 1)]

theorem altSign_eq (m : ℕ) : altSign m = (-1 : ℤ) ^ m := by
  unfold altSign
  by_cases h : m % 2 = 0
  · rw [if_pos h]
    exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · rw [if_neg h]
    exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

theorem intAltSum_eq (f : ℕ → ℕ) (k : ℕ) :
    intAltSum f k = ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ m * (f m : ℤ) := by
  induction k with
  | zero => simp [intAltSum]
  | succ k ih =>
    show intAltSum f k + altSign (k + 1) * (f (k + 1) : ℤ) = _
    rw [ih, altSign_eq, Finset.sum_range_succ _ (k + 1)]

theorem kunneth_eq (dH : ℕ → ℕ) (n m : ℕ) :
    kunnethDim dH n m = ∑ q ∈ Finset.range (m + 1), n.choose q * dH (m - q) := by
  show natSumIncl (fun q => binom n q * dH (m - q)) m = _
  rw [natSumIncl_eq]
  simp only [binom_choose]

theorem kun_cauchy {R : Type*} [CommSemiring R] (a b : ℕ → R) (n D : ℕ)
    (ha : ∀ q, n < q → a q = 0) (hb : ∀ p, D < p → b p = 0) :
    ∑ m ∈ Finset.range (D + n + 1), ∑ q ∈ Finset.range (m + 1), a q * b (m - q) =
      (∑ q ∈ Finset.range (n + 1), a q) * ∑ p ∈ Finset.range (D + 1), b p := by
  have hB : ∀ q ∈ Finset.range (D + n + 1),
      ∑ k ∈ Finset.range (D + n + 1 - q), a q * b k =
        a q * ∑ p ∈ Finset.range (D + 1), b p := by
    intro q _
    by_cases hqn : q ≤ n
    · have hs : ∑ p ∈ Finset.range (D + 1), b p =
          ∑ k ∈ Finset.range (D + n + 1 - q), b k := by
        apply Finset.sum_subset
        · intro p hp
          simp only [Finset.mem_range] at hp ⊢
          omega
        · intro p _ hp'
          simp only [Finset.mem_range] at hp'
          exact hb p (by omega)
      rw [hs]
      exact (Finset.mul_sum _ _ _).symm
    · have h0 : a q = 0 := ha q (by omega)
      simp only [h0, zero_mul, Finset.sum_const_zero]
  have hA : ∑ q ∈ Finset.range (n + 1), a q = ∑ q ∈ Finset.range (D + n + 1), a q := by
    apply Finset.sum_subset
    · intro q hq
      simp only [Finset.mem_range] at hq ⊢
      omega
    · intro q _ hq'
      simp only [Finset.mem_range] at hq'
      exact ha q (by omega)
  rw [Finset.sum_range_diag_flip (D + n + 1) (fun q p => a q * b p), Finset.sum_congr rfl hB, hA]
  exact (Finset.sum_mul _ _ _).symm

theorem p4a (dH : ℕ → ℕ) (n : ℕ) : kunnethDim dH n 0 = dH 0 := by
  rw [kunneth_eq]
  simp

theorem p4b (dH : ℕ → ℕ) (n : ℕ) : kunnethDim dH n 1 = dH 1 + n * dH 0 := by
  rw [kunneth_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem p4c (dH : ℕ → ℕ) (n D : ℕ) (hD : ∀ p, D < p → dH p = 0) :
    natSumIncl (fun m => kunnethDim dH n m) (D + n) = 2 ^ n * natSumIncl dH D := by
  rw [natSumIncl_eq, natSumIncl_eq, ← Nat.sum_range_choose n]
  simp only [kunneth_eq]
  exact kun_cauchy (Nat.choose n) dH n D (fun q hq => Nat.choose_eq_zero_of_lt hq) hD

theorem p4d (dH : ℕ → ℕ) (n D : ℕ) (hn : 0 < n) (hD : ∀ p, D < p → dH p = 0) :
    intAltSum (fun m => kunnethDim dH n m) (D + n) = 0 := by
  have key : ∀ m ∈ Finset.range (D + n + 1),
      (-1 : ℤ) ^ m * ((kunnethDim dH n m : ℕ) : ℤ) =
        ∑ q ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ q * (n.choose q : ℤ)) * ((-1 : ℤ) ^ (m - q) * (dH (m - q) : ℤ)) := by
    intro m _
    rw [kunneth_eq]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqm : q + (m - q) = m := by
      simp only [Finset.mem_range] at hq
      omega
    have hpow : (-1 : ℤ) ^ m = (-1) ^ q * (-1) ^ (m - q) := by
      rw [← pow_add, hqm]
    rw [hpow]
    ring
  have hc := kun_cauchy (fun q => (-1 : ℤ) ^ q * (n.choose q : ℤ))
    (fun p => (-1 : ℤ) ^ p * (dH p : ℤ)) n D
    (fun q hq => by simp [Nat.choose_eq_zero_of_lt hq])
    (fun p hp => by simp [hD p hp])
  rw [Int.alternating_sum_range_choose_of_ne (n := n) (by omega), zero_mul] at hc
  rw [intAltSum_eq, Finset.sum_congr rfl key]
  exact hc

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro G K V₁ V₂ GG KF M₁ M₂ Z χ₁ χ₂ h₁ h₂ hz f v
    exact Sol.p1a M₁ M₂ Z χ₁ χ₂ h₁ h₂ hz f v
  · intro G K V₂ GG KF P M₂ Z χ₁ χ₂ hP h₂ hz i
    exact Sol.p1b P M₂ Z χ₁ χ₂ hP h₂ hz i
  · intro G K V GG KF M η Z χ h
    exact Sol.p2a M η Z χ h
  · intro G K V₁ V₂ GG KF M₁ M₂ η
    exact ⟨fun f => rfl, fun g => rfl⟩
  · intro G K V GG KF M φ
    exact Sol.p3a M φ
  · intro G K V GG KF M φ Z χ h hχ hv
    exact Sol.p3b M φ Z χ h hχ hv
  · intro G K V GG KF M φ Z χ h hv hz
    exact Sol.p3c M φ Z χ h hv hz
  · intro K KF n
    exact Sol.p3d KF n
  · exact Sol.p4a
  · exact Sol.p4b
  · exact Sol.p4c
  · exact Sol.p4d
