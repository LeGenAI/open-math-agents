import OMAStatements.S_mo_491404
import Mathlib

open OMA.S_mo_491404

namespace Sol

noncomputable section

/-! ## q-analogues -/

theorem qInt_add (q a b : ℕ) : qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction a with
  | zero => simp [qInt]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [qInt, ih]
    ring

theorem qBinom_eq_zero (q n : ℕ) : ∀ k, n < k → qBinom q n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp [qBinom]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp

theorem qBinom_fact (q : ℕ) : ∀ n k, k ≤ n →
    qBinom q n k * qFact q k * qFact q (n - k) = qFact q n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [qBinom, qFact]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [qBinom, qFact]
    | succ j =>
      have h2 : qBinom q n j * qFact q j * qFact q (n - j) = qFact q n := ih j (by omega)
      have hA : qBinom q n j * qFact q (j + 1) * qFact q (n - j) = qInt q (j + 1) * qFact q n := by
        rw [← h2]; simp only [qFact]; ring
      have hB : qBinom q n (j + 1) * qFact q (j + 1) * qFact q (n - j)
          = qInt q (n - j) * qFact q n := by
        rcases Nat.lt_or_ge j n with hjn | hjn
        · have h3 := ih (j + 1) (by omega)
          obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
          rw [show n - (j + 1) = m by omega] at h3
          rw [hm, ← h3]; simp only [qFact]; ring
        · have hjn' : j = n := by omega
          rw [qBinom_eq_zero q n (j + 1) (by omega)]
          simp [hjn', qInt]
      have hD : qInt q (n + 1) = qInt q (j + 1) + q ^ (j + 1) * qInt q (n - j) := by
        rw [← qInt_add]; congr 1; omega
      have e1 : qBinom q (n + 1) (j + 1) = q ^ (j + 1) * qBinom q n (j + 1) + qBinom q n j := by
        simp only [qBinom]
      have e2 : qFact q (n + 1) = qInt q (n + 1) * qFact q n := by
        simp only [qFact]
      rw [e1, e2, hD, show n + 1 - (j + 1) = n - j by omega]
      calc (q ^ (j + 1) * qBinom q n (j + 1) + qBinom q n j) * qFact q (j + 1) * qFact q (n - j)
          = q ^ (j + 1) * (qBinom q n (j + 1) * qFact q (j + 1) * qFact q (n - j))
            + qBinom q n j * qFact q (j + 1) * qFact q (n - j) := by ring
        _ = (qInt q (j + 1) + q ^ (j + 1) * qInt q (n - j)) * qFact q n := by
          rw [hA, hB]; ring

theorem glAux_succ (q m : ℕ) : ∀ i,
    glOrderAux q (m + 1) (i + 1) = (q ^ (m + 1) - 1) * q ^ i * glOrderAux q m i := by
  intro i
  induction i with
  | zero => simp [glOrderAux]
  | succ i ih =>
    have e1 : glOrderAux q (m + 1) (i + 1 + 1)
        = (q ^ (m + 1) - q ^ (i + 1)) * glOrderAux q (m + 1) (i + 1) := rfl
    have e2 : glOrderAux q m (i + 1) = (q ^ m - q ^ i) * glOrderAux q m i := rfl
    have e3 : q ^ (m + 1) - q ^ (i + 1) = q * (q ^ m - q ^ i) := by
      rw [Nat.mul_sub, pow_succ', pow_succ']
    rw [e1, e2, ih, e3]
    ring

theorem qInt_mul (q n : ℕ) (hq : 1 ≤ q) : (q - 1) * qInt q n + 1 = q ^ n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    simp only [qInt]
    rw [pow_succ, ← ih]
    ring

theorem glOrder_formula (q n : ℕ) (hq : 1 ≤ q) :
    glOrder q n = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * qFact q n := by
  induction n with
  | zero => simp [glOrder, glOrderAux, qFact]
  | succ n ih =>
    have e1 : glOrder q (n + 1) = (q ^ (n + 1) - 1) * q ^ n * glOrder q n := glAux_succ q n n
    have e2 : q ^ (n + 1) - 1 = (q - 1) * qInt q (n + 1) := by
      rw [← qInt_mul q (n + 1) hq, Nat.add_sub_cancel]
    have e3 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      have h : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
        cases n with
        | zero => rfl
        | succ k =>
          rw [show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 - 1 = k from rfl]
          ring
      rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    have e4 : qFact q (n + 1) = qInt q (n + 1) * qFact q n := by simp only [qFact]
    rw [e1, ih, e2, e3, e4]
    ring

/-! ## The finite field as a Mathlib field -/

def F (K : FinField) : Type := Fin K.q

instance instDecEqF (K : FinField) : DecidableEq (F K) := inferInstanceAs (DecidableEq (Fin K.q))
instance instFintypeF (K : FinField) : Fintype (F K) := inferInstanceAs (Fintype (Fin K.q))

def invF (K : FinField) (a : Fin K.q) : Fin K.q := if a = K.zero then K.zero else K.inv a

theorem invF_ne (K : FinField) (a : Fin K.q) (h : a ≠ K.zero) : invF K a = K.inv a := if_neg h

theorem invF_zero (K : FinField) : invF K K.zero = K.zero := if_pos rfl

noncomputable instance instFieldF (K : FinField) : Field (F K) :=
  letI : Add (F K) := ⟨K.add⟩
  letI : Mul (F K) := ⟨K.mul⟩
  letI : Neg (F K) := ⟨K.neg⟩
  letI : Inv (F K) := ⟨invF K⟩
  letI : Zero (F K) := ⟨K.zero⟩
  letI : One (F K) := ⟨K.one⟩
  Field.ofMinimalAxioms (F K) K.add_assoc K.zero_add
    (fun a => (K.add_comm (K.neg a) a).trans (K.add_neg a)) K.mul_assoc K.mul_comm K.one_mul
    (fun a ha => (congrArg (K.mul a) (invF_ne K a ha)).trans (K.mul_inv a ha))
    (invF_zero K) K.left_distrib ⟨K.one, K.zero, K.one_ne_zero⟩

theorem F_fcard (K : FinField) : Fintype.card (F K) = K.q := Fintype.card_fin K.q

theorem F_card (K : FinField) : Nat.card (F K) = K.q := by
  rw [Nat.card_eq_fintype_card, F_fcard]

theorem card_unit' : Nat.card Unit = 1 := Nat.card_unique

abbrev V (K : FinField) : Type := F K × F K × F K

abbrev N3 (K : FinField) : Type := (F K × F K) ⊕ (F K ⊕ Unit)

def vF (K : FinField) : N3 K → V K
  | .inl p => (1, p.1, p.2)
  | .inr (.inl b) => (0, 1, b)
  | .inr (.inr _) => (0, 0, 1)

def dotF (K : FinField) (w v : V K) : F K := w.1 * v.1 + w.2.1 * v.2.1 + w.2.2 * v.2.2

def smulF (K : FinField) (c : F K) (v : V K) : V K := (c * v.1, c * v.2.1, c * v.2.2)

def nilpF (K : FinField) : Partition3 → V K → V K
  | .p3, v => (v.2.1, v.2.2, 0)
  | .p21, v => (v.2.1, 0, 0)
  | .p111, _ => (0, 0, 0)

theorem N3_card (K : FinField) : Nat.card (N3 K) = K.q * K.q + (K.q + 1) := by
  show Nat.card ((F K × F K) ⊕ (F K ⊕ Unit)) = _
  rw [Nat.card_sum, Nat.card_prod, Nat.card_sum, F_card, card_unit']

/-! ## Bridges from the statement to field language -/

theorem isNorm_iff3 (K : FinField) (a b c : F K) :
    IsNormVec3 K ((a, b, c) : V K) ↔ (a = 1 ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 1)) :=
  Iff.rfl

theorem lineInv_iff (K : FinField) (μ : Partition3) (v : V K) :
    LineInv K μ v ↔ ∃ c : F K, nilpF K μ v = smulF K c v := by
  cases μ <;> exact Iff.rfl

theorem planeInv_iff (K : FinField) (μ : Partition3) (w : V K) :
    PlaneInv K μ w ↔ ∀ x : V K, dotF K w x = 0 → dotF K w (nilpF K μ x) = 0 := by
  cases μ <;> exact Iff.rfl

theorem quotZero_iff (K : FinField) (μ : Partition3) (v : V K) :
    QuotZero K μ v ↔ ∀ x : V K, ∃ c : F K, nilpF K μ x = smulF K c v := by
  cases μ <;> exact Iff.rfl

/-! ## Normalised vectors -/

def lineTo (K : FinField) (v : V K) : N3 K :=
  if v.1 = 1 then .inl (v.2.1, v.2.2) else if v.2.1 = 1 then .inr (.inl v.2.2) else .inr (.inr ())

theorem lineTo_vF (K : FinField) (x : N3 K) : lineTo K (vF K x) = x := by
  rcases x with ⟨a, b⟩ | b | ⟨⟩
  · simp [lineTo, vF]
  · simp [lineTo, vF]
  · simp [lineTo, vF]

theorem isNorm_vF (K : FinField) (x : N3 K) : IsNormVec3 K (vF K x) := by
  rcases x with ⟨a, b⟩ | b | ⟨⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem vF_lineTo (K : FinField) (v : V K) (h : IsNormVec3 K v) : vF K (lineTo K v) = v := by
  obtain ⟨a, b, c⟩ := v
  rcases (isNorm_iff3 K a b c).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [lineTo, vF]
  · simp [lineTo, vF]
  · simp [lineTo, vF]

def lineEquiv (K : FinField) : Line3 K ≃ N3 K where
  toFun v := lineTo K v.1
  invFun x := ⟨vF K x, isNorm_vF K x⟩
  left_inv v := Subtype.ext (vF_lineTo K v.1 v.2)
  right_inv x := lineTo_vF K x

theorem card_lines (K : FinField) (P : Vec3 K → Prop) :
    Nat.card {v : Line3 K // P v.1} = Nat.card {x : N3 K // P (vF K x)} :=
  Nat.card_congr (Equiv.subtypeEquiv (lineEquiv K) (fun v => by
    show P v.1 ↔ P (vF K (lineTo K v.1))
    rw [vF_lineTo K v.1 v.2]))

theorem card_pairs (K : FinField) (R : Vec3 K → Vec3 K → Prop) :
    Nat.card {p : Line3 K × Plane3 K // R p.1.1 p.2.1} =
      Nat.card {p : N3 K × N3 K // R (vF K p.1) (vF K p.2)} :=
  Nat.card_congr (Equiv.subtypeEquiv ((lineEquiv K).prodCongr (lineEquiv K)) (fun p => by
    show R p.1.1 p.2.1 ↔ R (vF K (lineTo K p.1.1)) (vF K (lineTo K p.2.1))
    rw [vF_lineTo K p.1.1 p.1.2, vF_lineTo K p.2.1 p.2.2]))

theorem card_springer (K : FinField) (μ : Partition3) :
    Nat.card (SpringerFiber3 K μ) = Nat.card {p : N3 K × N3 K //
      dot3 K (vF K p.2) (vF K p.1) = K.zero ∧
        (LineInv K μ (vF K p.1) ∧ PlaneInv K μ (vF K p.2))} :=
  (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun p : Line3 K × Plane3 K => dot3 K p.2.1 p.1.1 = K.zero)
    (fun p : Line3 K × Plane3 K => LineInv K μ p.1.1 ∧ PlaneInv K μ p.2.1))).trans
  (card_pairs K (fun L W => dot3 K W L = K.zero ∧ (LineInv K μ L ∧ PlaneInv K μ W)))

theorem card_hall11 (K : FinField) : Nat.card (HallSub21To11 K) =
    Nat.card {x : N3 K // LineInv K .p21 (vF K x) ∧ QuotZero K .p21 (vF K x)} :=
  (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun l : Line3 K => LineInv K .p21 l.1) (fun l : Line3 K => QuotZero K .p21 l.1))).trans
  (card_lines K (fun v => LineInv K .p21 v ∧ QuotZero K .p21 v))

theorem card_hall2 (K : FinField) : Nat.card (HallSub21To2 K) =
    Nat.card {x : N3 K // LineInv K .p21 (vF K x) ∧ ¬ QuotZero K .p21 (vF K x)} :=
  (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun l : Line3 K => LineInv K .p21 l.1) (fun l : Line3 K => ¬ QuotZero K .p21 l.1))).trans
  (card_lines K (fun v => LineInv K .p21 v ∧ ¬ QuotZero K .p21 v))

/-! ## Counting tools -/

theorem card_of_range {α β : Type} (f : α → β) (hf : Function.Injective f) (P : β → Prop)
    (hP : ∀ b, P b ↔ ∃ a, f a = b) : Nat.card {b // P b} = Nat.card α := by
  rw [← Nat.card_range_of_injective hf]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => (hP b).trans Set.mem_range.symm))

theorem fiber_count (K : FinField) (P : N3 K → Prop) (n : N3 K) (s : F K → N3 K)
    (hs : Function.Injective s) (hns : ∀ y, s y ≠ n)
    (h1n : P n) (h1s : ∀ y, P (s y)) (h2 : ∀ W, P W → W = n ∨ ∃ y, s y = W) :
    Nat.card {W // P W} = K.q + 1 := by
  have hinj : Function.Injective (fun o : Option (F K) => Option.elim o n s) := by
    rintro (_ | y) (_ | y') h
    · rfl
    · exact absurd h.symm (hns y')
    · exact absurd h (hns y)
    · exact congrArg some (hs h)
  have hP : ∀ W, P W ↔ ∃ o, (fun o : Option (F K) => Option.elim o n s) o = W := by
    intro W
    constructor
    · intro hW
      rcases h2 W hW with rfl | ⟨y, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some y, rfl⟩
    · rintro ⟨_ | y, rfl⟩
      · exact h1n
      · exact h1s y
  rw [card_of_range _ hinj P hP, Finite.card_option, F_card]

/-! ## Characterisations of the invariant lines and planes -/

theorem lineInv111 (K : FinField) (v : V K) : LineInv K .p111 v :=
  (lineInv_iff K .p111 v).mpr ⟨0, by simp [nilpF, smulF]⟩

theorem planeInv111 (K : FinField) (w : V K) : PlaneInv K .p111 w :=
  (planeInv_iff K .p111 w).mpr (fun x _ => by simp [dotF, nilpF])

theorem lineInv3 (K : FinField) (x : N3 K) : LineInv K .p3 (vF K x) ↔ x = .inl (0, 0) := by
  rw [lineInv_iff]
  rcases x with ⟨a, b⟩ | b | ⟨⟩
  · constructor
    · rintro ⟨c, hc⟩
      have h1 : a = c * 1 := congrArg Prod.fst hc
      have h2 : b = c * a := congrArg (fun v => v.2.1) hc
      have h3 : (0 : F K) = c * b := congrArg (fun v => v.2.2) hc
      have h4 : c * (c * c) = 0 := by linear_combination -h3 - c * h2 - c * c * h1
      have hc0 : c = 0 := by simpa using h4
      have ha : a = 0 := by rw [h1, hc0, zero_mul]
      have hb : b = 0 := by rw [h2, hc0, zero_mul]
      rw [ha, hb]
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact ⟨0, by simp [nilpF, smulF, vF]⟩
  · constructor
    · rintro ⟨c, hc⟩
      have h1 : (1 : F K) = c * 0 := congrArg Prod.fst hc
      exact absurd (h1.trans (mul_zero c)) one_ne_zero
    · intro h; exact absurd h (by simp)
  · constructor
    · rintro ⟨c, hc⟩
      have h1 : (1 : F K) = c * 0 := congrArg (fun v => v.2.1) hc
      exact absurd (h1.trans (mul_zero c)) one_ne_zero
    · intro h; exact absurd h (by simp)

theorem lineInv21 (K : FinField) (x : N3 K) :
    LineInv K .p21 (vF K x) ↔ (∃ b, x = .inl (0, b)) ∨ x = .inr (.inr ()) := by
  rw [lineInv_iff]
  rcases x with ⟨a, b⟩ | b | ⟨⟩
  · constructor
    · rintro ⟨c, hc⟩
      have h1 : a = c * 1 := congrArg Prod.fst hc
      have h2 : (0 : F K) = c * a := congrArg (fun v => v.2.1) hc
      have h4 : a * a = 0 := by linear_combination -h2 + a * h1
      have ha : a = 0 := by simpa using h4
      exact Or.inl ⟨b, by rw [ha]⟩
    · rintro (⟨b', h⟩ | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        exact ⟨0, by simp [nilpF, smulF, vF]⟩
      · exact absurd h (by simp)
  · constructor
    · rintro ⟨c, hc⟩
      have h1 : (1 : F K) = c * 0 := congrArg Prod.fst hc
      exact absurd (h1.trans (mul_zero c)) one_ne_zero
    · rintro (⟨b', h⟩ | h) <;> exact absurd h (by simp)
  · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨0, by simp [nilpF, smulF, vF]⟩⟩

theorem planeInv3 (K : FinField) (y : N3 K) : PlaneInv K .p3 (vF K y) ↔ y = .inr (.inr ()) := by
  rw [planeInv_iff]
  rcases y with ⟨a, b⟩ | b | ⟨⟩
  · constructor
    · intro h
      have h' := h (-a, 1, 0) (by show (1 : F K) * -a + a * 1 + b * 0 = 0; ring)
      change (1 : F K) * 1 + a * 0 + b * 0 = 0 at h'
      exact absurd (by linear_combination h' : (1 : F K) = 0) one_ne_zero
    · intro h; exact absurd h (by simp)
  · constructor
    · intro h
      have h' := h (0, -b, 1) (by show (0 : F K) * 0 + 1 * -b + b * 1 = 0; ring)
      change (0 : F K) * -b + 1 * 1 + b * 0 = 0 at h'
      exact absurd (by linear_combination h' : (1 : F K) = 0) one_ne_zero
    · intro h; exact absurd h (by simp)
  · exact ⟨fun _ => rfl, fun _ x _ => by show (0 : F K) * x.2.1 + 0 * x.2.2 + 1 * 0 = 0; ring⟩

theorem planeInv21 (K : FinField) (y : N3 K) :
    PlaneInv K .p21 (vF K y) ↔ (∃ c, y = .inr (.inl c)) ∨ y = .inr (.inr ()) := by
  rw [planeInv_iff]
  rcases y with ⟨a, b⟩ | c | ⟨⟩
  · constructor
    · intro h
      have h' := h (-a, 1, 0) (by show (1 : F K) * -a + a * 1 + b * 0 = 0; ring)
      change (1 : F K) * 1 + a * 0 + b * 0 = 0 at h'
      exact absurd (by linear_combination h' : (1 : F K) = 0) one_ne_zero
    · rintro (⟨c, h⟩ | h) <;> exact absurd h (by simp)
  · exact ⟨fun _ => Or.inl ⟨c, rfl⟩,
      fun _ x _ => by show (0 : F K) * x.2.1 + 1 * 0 + c * 0 = 0; ring⟩
  · exact ⟨fun _ => Or.inr rfl,
      fun _ x _ => by show (0 : F K) * x.2.1 + 0 * 0 + 1 * 0 = 0; ring⟩

theorem quotZero21 (K : FinField) (x : N3 K) : QuotZero K .p21 (vF K x) ↔ x = .inl (0, 0) := by
  rw [quotZero_iff]
  rcases x with ⟨a, b⟩ | b | ⟨⟩
  · constructor
    · intro h
      obtain ⟨c, hc⟩ := h (0, 1, 0)
      have h1 : (1 : F K) = c * 1 := congrArg Prod.fst hc
      have h2 : (0 : F K) = c * a := congrArg (fun v => v.2.1) hc
      have h3 : (0 : F K) = c * b := congrArg (fun v => v.2.2) hc
      have ha : a = 0 := by linear_combination -h2 + a * h1
      have hb : b = 0 := by linear_combination -h3 + b * h1
      rw [ha, hb]
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      intro x
      exact ⟨x.2.1, by simp [nilpF, smulF, vF]⟩
  · constructor
    · intro h
      obtain ⟨c, hc⟩ := h (0, 1, 0)
      have h1 : (1 : F K) = c * 0 := congrArg Prod.fst hc
      exact absurd (h1.trans (mul_zero c)) one_ne_zero
    · intro h; exact absurd h (by simp)
  · constructor
    · intro h
      obtain ⟨c, hc⟩ := h (0, 1, 0)
      have h1 : (1 : F K) = c * 0 := congrArg Prod.fst hc
      exact absurd (h1.trans (mul_zero c)) one_ne_zero
    · intro h; exact absurd h (by simp)

/-! ## Lines in a plane: every fibre of the flag variety has q + 1 points -/

theorem fiber1 (K : FinField) (a b : F K) (hb : b ≠ 0) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K (.inl (a, b))) = 0} = K.q + 1 := by
  refine fiber_count K _ (.inr (.inl (-a / b))) (fun y => .inl (y, -(1 + y * a) / b))
    (fun y y' h => (Prod.mk.inj (Sum.inl.inj h)).1) (fun y h => by simp at h) ?_ ?_ ?_
  · show (0 : F K) * 1 + 1 * a + -a / b * b = 0
    rw [div_mul_cancel₀ _ hb]; ring
  · intro y
    show (1 : F K) * 1 + y * a + -(1 + y * a) / b * b = 0
    rw [div_mul_cancel₀ _ hb]; ring
  · rintro (⟨y, z⟩ | z | ⟨⟩) h
    · change (1 : F K) * 1 + y * a + z * b = 0 at h
      have hz : -(1 + y * a) / b = z := by rw [div_eq_iff hb]; linear_combination -h
      subst hz
      exact Or.inr ⟨y, rfl⟩
    · change (0 : F K) * 1 + 1 * a + z * b = 0 at h
      have hz : -a / b = z := by rw [div_eq_iff hb]; linear_combination -h
      subst hz
      exact Or.inl rfl
    · change (0 : F K) * 1 + 0 * a + 1 * b = 0 at h
      exact absurd (by linear_combination h) hb

theorem fiber2 (K : FinField) (a : F K) (ha : a ≠ 0) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K (.inl (a, 0))) = 0} = K.q + 1 := by
  refine fiber_count K _ (.inr (.inr ())) (fun z => .inl (-1 / a, z))
    (fun z z' h => (Prod.mk.inj (Sum.inl.inj h)).2) (fun z h => by simp at h) ?_ ?_ ?_
  · show (0 : F K) * 1 + 0 * a + 1 * 0 = 0; ring
  · intro z
    show (1 : F K) * 1 + -1 / a * a + z * 0 = 0
    rw [div_mul_cancel₀ _ ha]; ring
  · rintro (⟨y, z⟩ | z | ⟨⟩) h
    · change (1 : F K) * 1 + y * a + z * 0 = 0 at h
      have hy : -1 / a = y := by rw [div_eq_iff ha]; linear_combination -h
      subst hy
      exact Or.inr ⟨z, rfl⟩
    · change (0 : F K) * 1 + 1 * a + z * 0 = 0 at h
      exact absurd (by linear_combination h) ha
    · exact Or.inl rfl

theorem fiber3 (K : FinField) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K (.inl (0, 0))) = 0} = K.q + 1 := by
  refine fiber_count K _ (.inr (.inr ())) (fun z => .inr (.inl z))
    (fun z z' h => Sum.inl.inj (Sum.inr.inj h)) (fun z h => by simp at h) ?_ ?_ ?_
  · show (0 : F K) * 1 + 0 * 0 + 1 * 0 = 0; ring
  · intro z
    show (0 : F K) * 1 + 1 * 0 + z * 0 = 0; ring
  · rintro (⟨y, z⟩ | z | ⟨⟩) h
    · change (1 : F K) * 1 + y * 0 + z * 0 = 0 at h
      exact absurd (by linear_combination h : (1 : F K) = 0) one_ne_zero
    · exact Or.inr ⟨z, rfl⟩
    · exact Or.inl rfl

theorem fiber4 (K : FinField) (b : F K) (hb : b ≠ 0) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K (.inr (.inl b))) = 0} = K.q + 1 := by
  refine fiber_count K _ (.inr (.inl (-1 / b))) (fun z => .inl (-(z * b), z))
    (fun z z' h => (Prod.mk.inj (Sum.inl.inj h)).2) (fun z h => by simp at h) ?_ ?_ ?_
  · show (0 : F K) * 0 + 1 * 1 + -1 / b * b = 0
    rw [div_mul_cancel₀ _ hb]; ring
  · intro z
    show (1 : F K) * 0 + -(z * b) * 1 + z * b = 0; ring
  · rintro (⟨y, z⟩ | z | ⟨⟩) h
    · change (1 : F K) * 0 + y * 1 + z * b = 0 at h
      have hy : -(z * b) = y := by linear_combination -h
      subst hy
      exact Or.inr ⟨z, rfl⟩
    · change (0 : F K) * 0 + 1 * 1 + z * b = 0 at h
      have hz : -1 / b = z := by rw [div_eq_iff hb]; linear_combination -h
      subst hz
      exact Or.inl rfl
    · change (0 : F K) * 0 + 0 * 1 + 1 * b = 0 at h
      exact absurd (by linear_combination h) hb

theorem fiber5 (K : FinField) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K (.inr (.inl 0))) = 0} = K.q + 1 := by
  refine fiber_count K _ (.inr (.inr ())) (fun z => .inl (0, z))
    (fun z z' h => (Prod.mk.inj (Sum.inl.inj h)).2) (fun z h => by simp at h) ?_ ?_ ?_
  · show (0 : F K) * 0 + 0 * 1 + 1 * 0 = 0; ring
  · intro z
    show (1 : F K) * 0 + 0 * 1 + z * 0 = 0; ring
  · rintro (⟨y, z⟩ | z | ⟨⟩) h
    · change (1 : F K) * 0 + y * 1 + z * 0 = 0 at h
      have hy : (0 : F K) = y := by linear_combination -h
      subst hy
      exact Or.inr ⟨z, rfl⟩
    · change (0 : F K) * 0 + 1 * 1 + z * 0 = 0 at h
      exact absurd (by linear_combination h : (1 : F K) = 0) one_ne_zero
    · exact Or.inl rfl

theorem fiber6 (K : FinField) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K (.inr (.inr ()))) = 0} = K.q + 1 := by
  refine fiber_count K _ (.inr (.inl 0)) (fun y => .inl (y, 0))
    (fun y y' h => (Prod.mk.inj (Sum.inl.inj h)).1) (fun y h => by simp at h) ?_ ?_ ?_
  · show (0 : F K) * 0 + 1 * 0 + 0 * 1 = 0; ring
  · intro y
    show (1 : F K) * 0 + y * 0 + 0 * 1 = 0; ring
  · rintro (⟨y, z⟩ | z | ⟨⟩) h
    · change (1 : F K) * 0 + y * 0 + z * 1 = 0 at h
      have hz : (0 : F K) = z := by linear_combination -h
      subst hz
      exact Or.inr ⟨y, rfl⟩
    · change (0 : F K) * 0 + 1 * 0 + z * 1 = 0 at h
      have hz : (0 : F K) = z := by linear_combination -h
      subst hz
      exact Or.inl rfl
    · change (0 : F K) * 0 + 0 * 0 + 1 * 1 = 0 at h
      exact absurd (by linear_combination h : (1 : F K) = 0) one_ne_zero

theorem fiberCard (K : FinField) (L : N3 K) :
    Nat.card {W : N3 K // dotF K (vF K W) (vF K L) = 0} = K.q + 1 := by
  rcases L with ⟨a, b⟩ | b | ⟨⟩
  · by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha; exact fiber3 K
      · exact fiber2 K a ha
    · exact fiber1 K a b hb
  · by_cases hb : b = 0
    · subst hb; exact fiber5 K
    · exact fiber4 K b hb
  · exact fiber6 K

theorem card_flagN (K : FinField) :
    Nat.card {p : N3 K × N3 K // dotF K (vF K p.2) (vF K p.1) = 0} =
      (K.q * K.q + (K.q + 1)) * (K.q + 1) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun L W : N3 K => dotF K (vF K W) (vF K L) = 0)), Nat.card_sigma]
  simp only [fiberCard K, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, N3_card]

/-! ## The Springer fibre of type (2,1) -/

def sp21 (K : FinField) : F K ⊕ (F K ⊕ Unit) → N3 K × N3 K
  | .inl b => (.inl (0, b), .inr (.inl 0))
  | .inr (.inl c) => (.inl (0, 0), if c = 0 then .inr (.inr ()) else .inr (.inl c))
  | .inr (.inr _) => (.inr (.inr ()), .inr (.inl 0))

def sp21inv (K : FinField) (p : N3 K × N3 K) : F K ⊕ (F K ⊕ Unit) :=
  match p.2 with
  | .inr (.inl c) =>
    if c = 0 then
      (match p.1 with
        | .inl r => .inl r.2
        | .inr _ => .inr (.inr ()))
    else .inr (.inl c)
  | .inr (.inr _) => .inr (.inl 0)
  | .inl _ => .inr (.inl 0)

theorem sp21_inj (K : FinField) : Function.Injective (sp21 K) := by
  apply Function.LeftInverse.injective (g := sp21inv K)
  rintro (b | c | ⟨⟩)
  · simp [sp21, sp21inv]
  · by_cases hc : c = 0
    · subst hc; simp [sp21, sp21inv]
    · simp [sp21, sp21inv, hc]
  · simp [sp21, sp21inv]

theorem char_sp21 (K : FinField) (L W : N3 K) :
    (dot3 K (vF K W) (vF K L) = K.zero ∧ (LineInv K .p21 (vF K L) ∧ PlaneInv K .p21 (vF K W))) ↔
      ∃ s, sp21 K s = (L, W) := by
  rw [lineInv21, planeInv21]
  constructor
  · rintro ⟨hd, ⟨b, rfl⟩ | rfl, ⟨c, rfl⟩ | rfl⟩
    · change (0 : F K) * 1 + 1 * 0 + c * b = 0 at hd
      by_cases hc : c = 0
      · subst hc; exact ⟨.inl b, rfl⟩
      · have hb : b = 0 := by
          have hcb : c * b = 0 := by linear_combination hd
          rcases mul_eq_zero.mp hcb with h | h
          · exact absurd h hc
          · exact h
        subst hb
        exact ⟨.inr (.inl c), by simp [sp21, hc]⟩
    · change (0 : F K) * 1 + 0 * 0 + 1 * b = 0 at hd
      have hb : b = 0 := by linear_combination hd
      subst hb
      exact ⟨.inr (.inl 0), by simp [sp21]⟩
    · change (0 : F K) * 0 + 1 * 0 + c * 1 = 0 at hd
      have hc : c = 0 := by linear_combination hd
      subst hc
      exact ⟨.inr (.inr ()), rfl⟩
    · change (0 : F K) * 0 + 0 * 0 + 1 * 1 = 0 at hd
      exact absurd (by linear_combination hd : (1 : F K) = 0) one_ne_zero
  · rintro ⟨s, hs⟩
    rcases s with b | c | ⟨⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact ⟨by show (0 : F K) * 1 + 1 * 0 + 0 * b = 0; ring, Or.inl ⟨b, rfl⟩, Or.inl ⟨0, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      by_cases hc : c = 0
      · rw [if_pos hc]
        exact ⟨by show (0 : F K) * 1 + 0 * 0 + 1 * 0 = 0; ring, Or.inl ⟨0, rfl⟩, Or.inr rfl⟩
      · rw [if_neg hc]
        exact ⟨by show (0 : F K) * 1 + 1 * 0 + c * 0 = 0; ring, Or.inl ⟨0, rfl⟩, Or.inl ⟨c, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact ⟨by show (0 : F K) * 0 + 1 * 0 + 0 * 1 = 0; ring, Or.inr rfl, Or.inl ⟨0, rfl⟩⟩

theorem char_sp3 (K : FinField) (L W : N3 K) :
    (dot3 K (vF K W) (vF K L) = K.zero ∧ (LineInv K .p3 (vF K L) ∧ PlaneInv K .p3 (vF K W))) ↔
      ∃ _u : Unit, ((Sum.inl (0, 0), Sum.inr (Sum.inr ())) : N3 K × N3 K) = (L, W) := by
  rw [lineInv3, planeInv3]
  constructor
  · rintro ⟨_, rfl, rfl⟩
    exact ⟨(), rfl⟩
  · rintro ⟨_, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by show (0 : F K) * 1 + 0 * 0 + 1 * 0 = 0; ring, rfl, rfl⟩

theorem card_flag111 (K : FinField) : Nat.card {p : N3 K × N3 K //
      dot3 K (vF K p.2) (vF K p.1) = K.zero ∧
        (LineInv K .p111 (vF K p.1) ∧ PlaneInv K .p111 (vF K p.2))} =
    (K.q * K.q + (K.q + 1)) * (K.q + 1) := by
  rw [← card_flagN K]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun p =>
    ⟨fun h => h.1, fun h => ⟨h, lineInv111 K _, planeInv111 K _⟩⟩))

theorem springer_card (K : FinField) (μ : Partition3) :
    Nat.card (SpringerFiber3 K μ) = springerCount μ K.q := by
  rw [card_springer K μ]
  cases μ
  · refine (card_of_range (fun _ : Unit => ((Sum.inl (0, 0), Sum.inr (Sum.inr ())) : N3 K × N3 K))
      (fun _ _ _ => rfl) _ ?_).trans ?_
    · rintro ⟨L, W⟩
      exact char_sp3 K L W
    · rw [card_unit']; rfl
  · refine (card_of_range (sp21 K) (sp21_inj K) _ ?_).trans ?_
    · rintro ⟨L, W⟩
      exact char_sp21 K L W
    · rw [Nat.card_sum, Nat.card_sum, F_card, card_unit']
      show K.q + (K.q + 1) = 1 * 1 + 2 * K.q + 1 * 0
      ring
  · rw [card_flag111 K]
    show (K.q * K.q + (K.q + 1)) * (K.q + 1)
      = 1 * 1 + 2 * (K.q * K.q + K.q) + 1 * (K.q * K.q * K.q)
    ring

theorem invLine_card (K : FinField) (μ : Partition3) :
    Nat.card (InvLine3 K μ) = spalt12Count μ K.q := by
  refine (card_lines K (LineInv K μ)).trans ?_
  cases μ
  · refine (card_of_range (fun _ : Unit => (Sum.inl (0, 0) : N3 K)) (fun _ _ _ => rfl) _ ?_).trans ?_
    · intro x
      show LineInv K .p3 (vF K x) ↔ ∃ _u : Unit, (Sum.inl (0, 0) : N3 K) = x
      rw [lineInv3]
      exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    · rw [card_unit']; rfl
  · refine (fiber_count K _ (.inr (.inr ())) (fun b => .inl (0, b))
      (fun b b' h => (Prod.mk.inj (Sum.inl.inj h)).2) (fun b h => by simp at h) ?_ ?_ ?_).trans ?_
    · exact (lineInv21 K _).mpr (Or.inr rfl)
    · intro b; exact (lineInv21 K _).mpr (Or.inl ⟨b, rfl⟩)
    · intro W hW
      rcases (lineInv21 K W).mp hW with ⟨b, rfl⟩ | rfl
      · exact Or.inr ⟨b, rfl⟩
      · exact Or.inl rfl
    · show K.q + 1 = 1 + K.q
      omega
  · refine (Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => lineInv111 K (vF K x)))).trans ?_
    rw [N3_card]
    show K.q * K.q + (K.q + 1) = 1 + (K.q * K.q + K.q)
    ring

/-! ## Hall submodule counts -/

def h2f (K : FinField) (b : F K) : N3 K := if b = 0 then .inr (.inr ()) else .inl (0, b)

def h2g (K : FinField) : N3 K → F K
  | .inl r => r.2
  | .inr _ => 0

theorem h2f_inj (K : FinField) : Function.Injective (h2f K) := by
  apply Function.LeftInverse.injective (g := h2g K)
  intro b
  by_cases hb : b = 0
  · subst hb; simp [h2f, h2g]
  · simp [h2f, h2g, hb]

theorem hall11_card (K : FinField) : Nat.card (HallSub21To11 K) = 1 := by
  rw [card_hall11 K]
  refine (card_of_range (fun _ : Unit => (Sum.inl (0, 0) : N3 K)) (fun _ _ _ => rfl) _ ?_).trans
    card_unit'
  intro x
  show LineInv K .p21 (vF K x) ∧ QuotZero K .p21 (vF K x) ↔ ∃ _u : Unit, (Sum.inl (0, 0) : N3 K) = x
  rw [quotZero21]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨(), rfl⟩
  · rintro ⟨_, rfl⟩
    exact ⟨(lineInv21 K _).mpr (Or.inl ⟨0, rfl⟩), rfl⟩

theorem hall2_card (K : FinField) : Nat.card (HallSub21To2 K) = K.q := by
  rw [card_hall2 K]
  refine (card_of_range (h2f K) (h2f_inj K) _ ?_).trans (F_card K)
  intro x
  show LineInv K .p21 (vF K x) ∧ ¬ QuotZero K .p21 (vF K x) ↔ ∃ b, h2f K b = x
  rw [lineInv21, quotZero21]
  constructor
  · rintro ⟨⟨b, rfl⟩ | rfl, hne⟩
    · have hb : b ≠ 0 := fun h => hne (by rw [h])
      exact ⟨b, by simp [h2f, hb]⟩
    · exact ⟨0, by simp [h2f]⟩
  · rintro ⟨b, rfl⟩
    by_cases hb : b = 0
    · subst hb
      simp [h2f]
    · simp [h2f, hb]

/-! ## From cardinalities to explicit bijections -/

theorem equivFin_of_card (α : Type) (N : ℕ) (hN : N ≠ 0) (h : Nat.card α = N) :
    EquivFin α N := by
  haveI : Finite α := Nat.finite_of_card_ne_zero (by rw [h]; exact hN)
  let e := Finite.equivFinOfCardEq h
  exact ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

theorem springerCount_ne (μ : Partition3) (q : ℕ) : springerCount μ q ≠ 0 := by
  cases μ
  · show 1 * 1 + 2 * 0 + 1 * 0 ≠ 0; omega
  · show 1 * 1 + 2 * q + 1 * 0 ≠ 0; omega
  · show 1 * 1 + 2 * (q * q + q) + 1 * (q * q * q) ≠ 0; omega

theorem spalt12Count_ne (μ : Partition3) (q : ℕ) : spalt12Count μ q ≠ 0 := by
  cases μ
  · show 1 + 0 ≠ 0; omega
  · show 1 + q ≠ 0; omega
  · show 1 + (q * q + q) ≠ 0; omega

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_491404.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam t x0 x1 x2
    cases lam <;> simp only [part3Tuple] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [hlAlternant, hlTerm, vLam3, vdm3, hlP3, monSym3, schur3, kfHomog] <;> ring
  · intro lam μ q
    refine ⟨?_, fun s => ?_⟩ <;> cases lam <;> cases μ <;>
      simp only [kfHomog, kfTilde, nPart3] <;> (try push_cast) <;> ring
  · intro t x0 x1 x2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hlAlternant, hlTerm, vdm3, hlP2, hlP11, hlP1, hlP3, monSym3] <;> ring
  · intro K μ
    exact ⟨Sol.equivFin_of_card _ _ (Sol.springerCount_ne μ K.q) (Sol.springer_card K μ),
      Sol.equivFin_of_card _ _ (Sol.spalt12Count_ne μ K.q) (Sol.invLine_card K μ)⟩
  · intro K
    exact ⟨Sol.equivFin_of_card _ 1 one_ne_zero (Sol.hall11_card K),
      Sol.equivFin_of_card _ K.q (by have := K.hq; omega) (Sol.hall2_card K)⟩
  · intro q n k
    exact ⟨Sol.qBinom_fact q n k, Sol.glOrder_formula q n⟩
  · exact ⟨rfl, rfl⟩
