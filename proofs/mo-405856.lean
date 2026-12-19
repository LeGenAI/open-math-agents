import OMAStatements.S_mo_405856
import Mathlib.Algebra.BigOperators.Field

namespace Sol

open OMA.S_mo_405856

section Curves

variable (F : Type) [Field F]

/-! Short Weierstrass curves and the scaling action -/

def swMk (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ShortWeierstrass F := ⟨(a, b), h⟩

theorem nonsing (E : ShortWeierstrass F) : 4 * E.1.1 ^ 3 + 27 * E.1.2 ^ 2 ≠ 0 := E.2

theorem swExt {E E' : ShortWeierstrass F} (h1 : E.1.1 = E'.1.1) (h2 : E.1.2 = E'.1.2) :
    E = E' :=
  Subtype.ext (Prod.ext h1 h2)

instance instFiniteSW [Finite F] : Finite (ShortWeierstrass F) := Subtype.finite

def act (u : Fˣ) (E : ShortWeierstrass F) : ShortWeierstrass F :=
  swMk F ((u : F) ^ 4 * E.1.1) ((u : F) ^ 6 * E.1.2) (by
    intro h0
    apply nonsing F E
    have hu : (u : F) ^ 12 ≠ 0 := pow_ne_zero _ u.ne_zero
    have h1 : (u : F) ^ 12 * (4 * E.1.1 ^ 3 + 27 * E.1.2 ^ 2) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left hu)

instance instMulAction : MulAction Fˣ (ShortWeierstrass F) where
  smul u E := act F u E
  one_smul E := swExt F
    (by show ((1 : Fˣ) : F) ^ 4 * E.1.1 = E.1.1; simp)
    (by show ((1 : Fˣ) : F) ^ 6 * E.1.2 = E.1.2; simp)
  mul_smul u v E := swExt F
    (by
      show ((u * v : Fˣ) : F) ^ 4 * E.1.1 = (u : F) ^ 4 * ((v : F) ^ 4 * E.1.1)
      rw [Units.val_mul]; ring)
    (by
      show ((u * v : Fˣ) : F) ^ 6 * E.1.2 = (u : F) ^ 6 * ((v : F) ^ 6 * E.1.2)
      rw [Units.val_mul]; ring)

theorem smulFst (u : Fˣ) (E : ShortWeierstrass F) : (u • E).1.1 = (u : F) ^ 4 * E.1.1 := rfl

theorem smulSnd (u : Fˣ) (E : ShortWeierstrass F) : (u • E).1.2 = (u : F) ^ 6 * E.1.2 := rfl

theorem smulFixIff (u : Fˣ) (E : ShortWeierstrass F) :
    u • E = E ↔ ((u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2) := by
  constructor
  · intro h
    exact ⟨by rw [← smulFst F u E, h], by rw [← smulSnd F u E, h]⟩
  · rintro ⟨h1, h2⟩
    exact swExt F (by rw [smulFst, h1]) (by rw [smulSnd, h2])

theorem isoIff (E₁ E₂ : ShortWeierstrass F) :
    ellipticIso F E₁ E₂ ↔ ∃ u : Fˣ, u • E₁ = E₂ := by
  constructor
  · rintro ⟨u, hA, hB⟩
    exact ⟨u, swExt F (by rw [smulFst, hA]) (by rw [smulSnd, hB])⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, smulFst F u E₁, smulSnd F u E₁⟩

theorem relIff (a b : ShortWeierstrass F) :
    ellipticIso F a b ↔ a ∈ MulAction.orbit Fˣ b := by
  rw [isoIff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_smul_smul u a⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_smul_smul u b⟩

def qe : EllipticModuli F ≃ Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)) :=
  Quotient.congrRight (r := ellipticIsoSetoid F)
    (r' := MulAction.orbitRel Fˣ (ShortWeierstrass F)) (fun a b => relIff F a b)

abbrev cls (E : ShortWeierstrass F) : EllipticModuli F := Quotient.mk (ellipticIsoSetoid F) E

theorem fiberIff (E E' : ShortWeierstrass F) :
    cls F E' = cls F E ↔ E' ∈ MulAction.orbit Fˣ E :=
  ⟨fun h => (relIff F E' E).mp (Quotient.exact h),
   fun h => Quotient.sound ((relIff F E' E).mpr h)⟩

theorem orbitStab (E : ShortWeierstrass F) :
    Nat.card (MulAction.orbit Fˣ E) * Nat.card (MulAction.stabilizer Fˣ E) = Nat.card Fˣ := by
  rw [Nat.card_coe_set_eq (MulAction.orbit Fˣ E), ← MulAction.index_stabilizer Fˣ E, mul_comm,
    Subgroup.card_mul_index]

theorem autEqStab (E : ShortWeierstrass F) :
    ellipticAutCard F E = Nat.card (MulAction.stabilizer Fˣ E) := by
  have h : ∀ u : Fˣ, ((u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2) ↔
      u ∈ MulAction.stabilizer Fˣ E :=
    fun u => (smulFixIff F u E).symm.trans MulAction.mem_stabilizer_iff.symm
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

theorem classMass (E : ShortWeierstrass F) :
    Nat.card {E' : ShortWeierstrass F // cls F E' = cls F E} * ellipticAutCard F E =
      Nat.card Fˣ := by
  rw [autEqStab F E, ← orbitStab F E]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun E' => fiberIff F E E'))

/-! Counting curves -/

theorem fourNe (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have e : (4 : F) = 2 ^ 2 := by norm_num
  rw [e]; exact pow_ne_zero 2 h2

theorem eightNe (h2 : (2 : F) ≠ 0) : (8 : F) ≠ 0 := by
  have e : (8 : F) = 2 ^ 3 := by norm_num
  rw [e]; exact pow_ne_zero 3 h2

theorem tw7Ne (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have e : (27 : F) = 3 ^ 3 := by norm_num
  rw [e]; exact pow_ne_zero 3 h3

def par (t : F) : {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} :=
  ⟨(-3 * t ^ 2, 2 * t ^ 3), by
    show 4 * (-3 * t ^ 2) ^ 3 + 27 * (2 * t ^ 3) ^ 2 = 0
    ring⟩

theorem cardZ [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} = Nat.card F := by
  symm
  refine Nat.card_eq_of_bijective (par F) ⟨?_, ?_⟩
  · intro s t hst
    have e1 : -3 * s ^ 2 = -3 * t ^ 2 :=
      congrArg (fun z : {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} => z.1.1) hst
    have e2 : 2 * s ^ 3 = 2 * t ^ 3 :=
      congrArg (fun z : {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} => z.1.2) hst
    have f1 : s ^ 2 = t ^ 2 := by
      have k : (3 : F) * (s ^ 2 - t ^ 2) = 0 := by linear_combination -e1
      have k' := (mul_eq_zero.mp k).resolve_left h3
      linear_combination k'
    have f2 : s ^ 3 = t ^ 3 := by
      have k : (2 : F) * (s ^ 3 - t ^ 3) = 0 := by linear_combination e2
      have k' := (mul_eq_zero.mp k).resolve_left h2
      linear_combination k'
    have f3 : (s - t) * t ^ 2 = 0 := by linear_combination (-s) * f1 + f2
    rcases mul_eq_zero.mp f3 with h | h
    · linear_combination h
    · have ht : t = 0 := (pow_eq_zero_iff two_ne_zero).mp h
      have hs2 : s ^ 2 = 0 := by rw [f1, h]
      have hs : s = 0 := (pow_eq_zero_iff two_ne_zero).mp hs2
      rw [hs, ht]
  · rintro ⟨⟨A, B⟩, hz⟩
    change 4 * A ^ 3 + 27 * B ^ 2 = 0 at hz
    by_cases hA : A = 0
    · subst hA
      have hB : B = 0 := by
        have k : (27 : F) * B ^ 2 = 0 := by linear_combination hz
        exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp k).resolve_left (tw7Ne F h3))
      subst hB
      refine ⟨0, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · show -3 * (0 : F) ^ 2 = 0
        ring
      · show 2 * (0 : F) ^ 3 = 0
        ring
    · obtain ⟨t, ht⟩ : ∃ t : F, t * (2 * A) = -3 * B :=
        ⟨-3 * B / (2 * A), div_mul_cancel₀ _ (mul_ne_zero h2 hA)⟩
      refine ⟨t, ?_⟩
      have hA2 : (4 : F) * A ^ 2 ≠ 0 := mul_ne_zero (fourNe F h2) (pow_ne_zero 2 hA)
      have hA3 : (8 : F) * A ^ 3 ≠ 0 := mul_ne_zero (eightNe F h2) (pow_ne_zero 3 hA)
      have k1 : (4 * A ^ 2) * (-3 * t ^ 2 - A) = 0 := by
        linear_combination (-3 * (2 * A * t - 3 * B)) * ht - hz
      have k2 : (8 * A ^ 3) * (2 * t ^ 3 - B) = 0 := by
        linear_combination (2 * (4 * A ^ 2 * t ^ 2 - 6 * A * B * t + 9 * B ^ 2)) * ht - 2 * B * hz
      have k1' := (mul_eq_zero.mp k1).resolve_left hA2
      have k2' := (mul_eq_zero.mp k2).resolve_left hA3
      apply Subtype.ext
      apply Prod.ext
      · show -3 * t ^ 2 = A
        linear_combination k1'
      · show 2 * t ^ 3 = B
        linear_combination k2'

theorem cardX [Finite F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (ShortWeierstrass F) = Nat.card F * (Nat.card F - 1) := by
  classical
  have h : Nat.card {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} +
      Nat.card {p : F × F // ¬ (4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0)} = Nat.card F * Nat.card F := by
    rw [← Nat.card_sum, ← Nat.card_prod]
    exact Nat.card_congr (Equiv.sumCompl _)
  have hZ := cardZ F h2 h3
  have hX : Nat.card (ShortWeierstrass F) =
      Nat.card {p : F × F // ¬ (4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0)} := rfl
  rw [hX, Nat.mul_sub_one]
  omega

theorem nsB (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) : 4 * a ^ 3 + 27 * (0 : F) ^ 2 ≠ 0 := by
  intro h
  have k : (4 : F) * a ^ 3 = 0 := by linear_combination h
  exact ha ((pow_eq_zero_iff three_ne_zero).mp ((mul_eq_zero.mp k).resolve_left (fourNe F h2)))

theorem nsA (h3 : (3 : F) ≠ 0) (b : F) (hb : b ≠ 0) : 4 * (0 : F) ^ 3 + 27 * b ^ 2 ≠ 0 := by
  intro h
  have k : (27 : F) * b ^ 2 = 0 := by linear_combination h
  exact hb ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp k).resolve_left (tw7Ne F h3)))

theorem cardB0 [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // E.1.2 = 0} = Nat.card F - 1 := by
  rw [← Nat.card_units F]
  symm
  refine Nat.card_eq_of_bijective
    (fun u : Fˣ => (⟨swMk F (u : F) 0 (nsB F h2 _ u.ne_zero), rfl⟩ :
      {E : ShortWeierstrass F // E.1.2 = 0}))
    ⟨fun u v huv => Units.ext
      (congrArg (fun z : {E : ShortWeierstrass F // E.1.2 = 0} => z.1.1.1) huv), ?_⟩
  rintro ⟨E, hE⟩
  have hA : E.1.1 ≠ 0 := by
    intro hA
    apply nonsing F E
    linear_combination (4 * E.1.1 ^ 2) * hA + (27 * E.1.2) * hE
  refine ⟨Units.mk0 E.1.1 hA, ?_⟩
  apply Subtype.ext
  exact swExt F rfl hE.symm

theorem cardA0 [Finite F] (h3 : (3 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // E.1.1 = 0} = Nat.card F - 1 := by
  rw [← Nat.card_units F]
  symm
  refine Nat.card_eq_of_bijective
    (fun u : Fˣ => (⟨swMk F 0 (u : F) (nsA F h3 _ u.ne_zero), rfl⟩ :
      {E : ShortWeierstrass F // E.1.1 = 0}))
    ⟨fun u v huv => Units.ext
      (congrArg (fun z : {E : ShortWeierstrass F // E.1.1 = 0} => z.1.1.2) huv), ?_⟩
  rintro ⟨E, hE⟩
  have hB : E.1.2 ≠ 0 := by
    intro hB
    apply nonsing F E
    linear_combination (4 * E.1.1 ^ 2) * hE + (27 * E.1.2) * hB
  refine ⟨Units.mk0 E.1.2 hB, ?_⟩
  apply Subtype.ext
  exact swExt F hE.symm rfl

/-! Fixed points of a scalar -/

theorem fixCard [Finite F] [DecidableEq Fˣ] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (u : Fˣ) :
    Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
      (Nat.card F - 1) * ((if u ^ 4 = 1 then 1 else 0) + (if u ^ 6 = 1 then 1 else 0) +
        (Nat.card F - 2) * (if u ^ 2 = 1 then 1 else 0)) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have e : ∀ d : ℕ, u ^ d = 1 ↔ (u : F) ^ d = 1 := fun d => by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have mem : ∀ E : ShortWeierstrass F, E ∈ MulAction.fixedBy (ShortWeierstrass F) u ↔
      ((u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2) :=
    fun E => MulAction.mem_fixedBy.trans (smulFixIff F u E)
  by_cases h2u : u ^ 2 = 1
  · have h4 : u ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2u, one_pow]
    have h6 : u ^ 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, h2u, one_pow]
    have a4 := (e 4).mp h4
    have a6 := (e 6).mp h6
    have hall : ∀ E : ShortWeierstrass F, E ∈ MulAction.fixedBy (ShortWeierstrass F) u :=
      fun E => (mem E).mpr ⟨by rw [a4, one_mul], by rw [a6, one_mul]⟩
    have hc : Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
        Nat.card (ShortWeierstrass F) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    have hq' : 1 + 1 + (Nat.card F - 2) * 1 = Nat.card F := by omega
    rw [if_pos h4, if_pos h6, if_pos h2u, hc, cardX F h2 h3, hq', Nat.mul_comm]
  · by_cases h4 : u ^ 4 = 1
    · have h6 : ¬ u ^ 6 = 1 := by
        intro h6
        apply h2u
        calc u ^ 2 = u ^ 4 * u ^ 2 := by rw [h4, one_mul]
          _ = u ^ 6 := (pow_add u 4 2).symm
          _ = 1 := h6
      have a4 := (e 4).mp h4
      have a6 : ¬ (u : F) ^ 6 = 1 := fun h => h6 ((e 6).mpr h)
      have hiff : ∀ E : ShortWeierstrass F,
          E ∈ MulAction.fixedBy (ShortWeierstrass F) u ↔ E.1.2 = 0 := by
        intro E
        rw [mem, a4, one_mul]
        constructor
        · rintro ⟨-, hB⟩
          have hB' : ((u : F) ^ 6 - 1) * E.1.2 = 0 := by linear_combination hB
          exact (mul_eq_zero.mp hB').resolve_left (sub_ne_zero.mpr a6)
        · intro hB
          exact ⟨rfl, by rw [hB, mul_zero]⟩
      have hc : Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
          Nat.card {E : ShortWeierstrass F // E.1.2 = 0} :=
        Nat.card_congr (Equiv.subtypeEquivRight hiff)
      rw [if_pos h4, if_neg h6, if_neg h2u, hc, cardB0 F h2]
      simp
    · by_cases h6 : u ^ 6 = 1
      · have a6 := (e 6).mp h6
        have a4 : ¬ (u : F) ^ 4 = 1 := fun h => h4 ((e 4).mpr h)
        have hiff : ∀ E : ShortWeierstrass F,
            E ∈ MulAction.fixedBy (ShortWeierstrass F) u ↔ E.1.1 = 0 := by
          intro E
          rw [mem, a6, one_mul]
          constructor
          · rintro ⟨hA, -⟩
            have hA' : ((u : F) ^ 4 - 1) * E.1.1 = 0 := by linear_combination hA
            exact (mul_eq_zero.mp hA').resolve_left (sub_ne_zero.mpr a4)
          · intro hA
            exact ⟨by rw [hA, mul_zero], rfl⟩
        have hc : Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
            Nat.card {E : ShortWeierstrass F // E.1.1 = 0} :=
          Nat.card_congr (Equiv.subtypeEquivRight hiff)
        rw [if_neg h4, if_pos h6, if_neg h2u, hc, cardA0 F h3]
        simp
      · have a4 : ¬ (u : F) ^ 4 = 1 := fun h => h4 ((e 4).mpr h)
        have a6 : ¬ (u : F) ^ 6 = 1 := fun h => h6 ((e 6).mpr h)
        have hemp : ∀ E : ShortWeierstrass F, E ∉ MulAction.fixedBy (ShortWeierstrass F) u := by
          intro E hE
          obtain ⟨hA, hB⟩ := (mem E).mp hE
          have hA' : ((u : F) ^ 4 - 1) * E.1.1 = 0 := by linear_combination hA
          have hB' : ((u : F) ^ 6 - 1) * E.1.2 = 0 := by linear_combination hB
          have hA0 := (mul_eq_zero.mp hA').resolve_left (sub_ne_zero.mpr a4)
          have hB0 := (mul_eq_zero.mp hB').resolve_left (sub_ne_zero.mpr a6)
          apply nonsing F E
          linear_combination (4 * E.1.1 ^ 2) * hA0 + (27 * E.1.2) * hB0
        haveI : IsEmpty (MulAction.fixedBy (ShortWeierstrass F) u) := ⟨fun E => hemp E.1 E.2⟩
        have hc : Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) = 0 := Nat.card_of_isEmpty
        rw [if_neg h4, if_neg h6, if_neg h2u, hc]
        simp

theorem countPow [Finite F] [Fintype Fˣ] [DecidableEq Fˣ] (d : ℕ) :
    ∑ u : Fˣ, (if u ^ d = 1 then 1 else 0) = Nat.gcd (Nat.card F - 1) d := by
  have h1 : ∑ u : Fˣ, (if u ^ d = 1 then 1 else 0) = Fintype.card {u : Fˣ // u ^ d = 1} := by
    rw [Fintype.card_subtype, Finset.card_filter]
  have h2 : Nat.card {u : Fˣ // u ^ d = 1} = Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun u => by
      simp only [MonoidHom.mem_ker, powMonoidHom_apply]))
  rw [h1, ← Nat.card_eq_fintype_card, h2, IsCyclic.card_powMonoidHom_ker, Nat.card_units]

theorem fixSum [Finite F] [Fintype Fˣ] [DecidableEq Fˣ] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ u : Fˣ, Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
      (Nat.card F - 1) * (Nat.gcd (Nat.card F - 1) 4 + Nat.gcd (Nat.card F - 1) 6 +
        (Nat.card F - 2) * Nat.gcd (Nat.card F - 1) 2) := by
  rw [Finset.sum_congr rfl (fun u _ => fixCard F h2 h3 u), ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, countPow F 4,
    countPow F 6, countPow F 2]

theorem gcdTwo [Fintype F] (h2 : (2 : F) ≠ 0) : Nat.gcd (Nat.card F - 1) 2 = 2 := by
  have hc : ringChar F ≠ 2 := by
    intro h
    apply h2
    have h' := (ringChar.spec F 2).mpr (by simp [h])
    exact_mod_cast h'
  have hodd := FiniteField.odd_card_of_char_ne_two hc
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [Nat.card_eq_fintype_card]
  apply Nat.gcd_eq_right
  omega

theorem cardModuli [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (EllipticModuli F) =
      2 * Nat.card F - 4 + Nat.gcd 4 (Nat.card F - 1) + Nat.gcd 6 (Nat.card F - 1) := by
  classical
  letI : Fintype (ShortWeierstrass F) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Fˣ (ShortWeierstrass F)
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [fixSum F h2 h3, ← Nat.card_congr (qe F), Nat.card_units, gcdTwo F h2] at hB
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h' := Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card F - 1 by omega)
    (hB.trans (Nat.mul_comm _ _))
  rw [← h', Nat.gcd_comm 4, Nat.gcd_comm 6]
  omega

/-! The mass formula -/

theorem mass [Finite F] [Fintype (EllipticModuli F)] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) = (Nat.card F : ℚ) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hm : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  have hm0 : (Nat.card Fˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [hm]; omega)
  have key : ∀ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
      (Nat.card {E : ShortWeierstrass F // cls F E = C} : ℚ) / (Nat.card Fˣ : ℚ) := by
    intro C
    obtain ⟨E, rfl⟩ : ∃ E, cls F E = C := Quotient.exists_rep C
    have hce := classMass F E
    have hcls : ellipticClassAutCard F (cls F E) = ellipticAutCard F E := rfl
    have ha0 : (ellipticAutCard F E : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => by
      rw [h0, mul_zero, hm] at hce
      omega)
    rw [hcls, div_eq_div_iff ha0 hm0, ← hce, Nat.cast_mul]
    ring
  have hsum : Nat.card (ShortWeierstrass F) =
      ∑ C : EllipticModuli F, Nat.card {E : ShortWeierstrass F // cls F E = C} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (cls F)), Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun C _ => key C), ← Finset.sum_div, ← Nat.cast_sum, ← hsum,
    cardX F h2 h3, Nat.cast_mul, ← hm, mul_div_assoc, div_self hm0, mul_one]

/-! The four parts -/

theorem part1 [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ellipticModuliCard F =
      2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
        Nat.gcd 6 (Fintype.card F - 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact cardModuli F h2 h3

theorem gcdOfMod (a n r : ℕ) (h : n % a = r) : Nat.gcd a n = Nat.gcd r a := by
  rw [Nat.gcd_rec a n, h]

theorem part2 [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (Fintype.card F % 12 = 1 → ellipticModuliCard F = 2 * Fintype.card F + 6) ∧
    (Fintype.card F % 12 = 5 → ellipticModuliCard F = 2 * Fintype.card F + 2) ∧
    (Fintype.card F % 12 = 7 → ellipticModuliCard F = 2 * Fintype.card F + 4) ∧
    (Fintype.card F % 12 = 11 → ellipticModuliCard F = 2 * Fintype.card F) := by
  have h1 := part1 F h2 h3
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e4 : Nat.gcd 4 (Fintype.card F - 1) = 4 :=
      (gcdOfMod 4 _ 0 (by omega)).trans (by norm_num)
    have e6 : Nat.gcd 6 (Fintype.card F - 1) = 6 :=
      (gcdOfMod 6 _ 0 (by omega)).trans (by norm_num)
    rw [h1, e4, e6]
    omega
  · have e4 : Nat.gcd 4 (Fintype.card F - 1) = 4 :=
      (gcdOfMod 4 _ 0 (by omega)).trans (by norm_num)
    have e6 : Nat.gcd 6 (Fintype.card F - 1) = 2 :=
      (gcdOfMod 6 _ 4 (by omega)).trans (by norm_num)
    rw [h1, e4, e6]
    omega
  · have e4 : Nat.gcd 4 (Fintype.card F - 1) = 2 :=
      (gcdOfMod 4 _ 2 (by omega)).trans (by norm_num)
    have e6 : Nat.gcd 6 (Fintype.card F - 1) = 6 :=
      (gcdOfMod 6 _ 0 (by omega)).trans (by norm_num)
    rw [h1, e4, e6]
    omega
  · have e4 : Nat.gcd 4 (Fintype.card F - 1) = 2 :=
      (gcdOfMod 4 _ 2 (by omega)).trans (by norm_num)
    have e6 : Nat.gcd 6 (Fintype.card F - 1) = 2 :=
      (gcdOfMod 6 _ 4 (by omega)).trans (by norm_num)
    rw [h1, e4, e6]
    omega

theorem part3 [Fintype F] [Fintype (EllipticModuli F)] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
      (Fintype.card F : ℚ) := by
  rw [← Nat.card_eq_fintype_card]
  exact mass F h2 h3

theorem part4 [Fintype F] :
    (Fintype.card F = 5 → ellipticModuliCard F = 12) ∧
    (Fintype.card F = 7 → ellipticModuliCard F = 18) ∧
    (Fintype.card F = 11 → ellipticModuliCard F = 22) ∧
    (Fintype.card F = 13 → ellipticModuliCard F = 32) := by
  have hc : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hc
    have hp : (5 : F) = 0 := by exact_mod_cast hc
    have h2 : (2 : F) ≠ 0 := fun h2 =>
      one_ne_zero (by linear_combination hp - 2 * h2 : (1 : F) = 0)
    have h3 : (3 : F) ≠ 0 := fun h3 =>
      one_ne_zero (by linear_combination 2 * hp - 3 * h3 : (1 : F) = 0)
    rw [part1 F h2 h3, h]
    norm_num
  · rw [h] at hc
    have hp : (7 : F) = 0 := by exact_mod_cast hc
    have h2 : (2 : F) ≠ 0 := fun h2 =>
      one_ne_zero (by linear_combination hp - 3 * h2 : (1 : F) = 0)
    have h3 : (3 : F) ≠ 0 := fun h3 =>
      one_ne_zero (by linear_combination hp - 2 * h3 : (1 : F) = 0)
    rw [part1 F h2 h3, h]
    norm_num
  · rw [h] at hc
    have hp : (11 : F) = 0 := by exact_mod_cast hc
    have h2 : (2 : F) ≠ 0 := fun h2 =>
      one_ne_zero (by linear_combination hp - 5 * h2 : (1 : F) = 0)
    have h3 : (3 : F) ≠ 0 := fun h3 =>
      one_ne_zero (by linear_combination 4 * h3 - hp : (1 : F) = 0)
    rw [part1 F h2 h3, h]
    norm_num
  · rw [h] at hc
    have hp : (13 : F) = 0 := by exact_mod_cast hc
    have h2 : (2 : F) ≠ 0 := fun h2 =>
      one_ne_zero (by linear_combination hp - 6 * h2 : (1 : F) = 0)
    have h3 : (3 : F) ≠ 0 := fun h3 =>
      one_ne_zero (by linear_combination hp - 4 * h3 : (1 : F) = 0)
    rw [part1 F h2 h3, h]
    norm_num

end Curves

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_405856.main := by
  exact ⟨fun F _ _ h2 h3 => Sol.part1 F h2 h3, fun F _ _ h2 h3 => Sol.part2 F h2 h3,
    fun F _ _ _ h2 h3 => Sol.part3 F h2 h3, fun F _ _ => Sol.part4 F⟩
