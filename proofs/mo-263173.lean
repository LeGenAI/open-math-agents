import OMAStatements.S_mo_263173
import Mathlib

namespace Sol

open OMA.S_mo_263173

-- Part 1: Steinberg symbol identities

theorem part1 : ∀ (F : Type) [Field F] (A : Type) [AddCommGroup A] (s : F → F → A),
    IsSteinbergSymbol F A s →
      (∀ a : F, a ≠ 0 → s a (-a) = 0) ∧
      (∀ a b : F, a ≠ 0 → b ≠ 0 → s a b + s b a = 0) ∧
      (∀ a : F, a ≠ 0 → s a a = s a (-1)) ∧
      ((∀ x : A, x + x = 0) →
        ∀ a b x y : F, a ≠ 0 → b ≠ 0 → a * x ^ 2 + b * y ^ 2 = 1 → s a b = 0) := by
  intro F _ A _ s hs
  obtain ⟨hm1, hm2, hst⟩ := hs
  have cancel : ∀ t : A, t = t + t → t = 0 := by
    intro t ht
    have h' : t + t = t + 0 := by rw [add_zero]; exact ht.symm
    exact add_left_cancel h'
  have one_left : ∀ c : F, c ≠ 0 → s 1 c = 0 := by
    intro c hc
    apply cancel
    have := hm1 1 1 c one_ne_zero one_ne_zero hc
    rwa [one_mul] at this
  have one_right : ∀ c : F, c ≠ 0 → s c 1 = 0 := by
    intro c hc
    apply cancel
    have := hm2 c 1 1 hc one_ne_zero one_ne_zero
    rwa [one_mul] at this
  have inv_left : ∀ a c : F, a ≠ 0 → c ≠ 0 → s a⁻¹ c = - s a c := by
    intro a c ha hc
    have := hm1 a a⁻¹ c ha (inv_ne_zero ha) hc
    rw [mul_inv_cancel₀ ha, one_left c hc] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact this.symm
  have neg_self : ∀ a : F, a ≠ 0 → s a (-a) = 0 := by
    intro a ha
    by_cases h1 : a = 1
    · subst h1; exact one_left _ (neg_ne_zero.mpr one_ne_zero)
    · have hinv1 : a⁻¹ ≠ 1 := by
        intro h; apply h1; rw [← inv_inv a, h, inv_one]
      have hb : (1 : F) - a⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hinv1)
      have hmi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
      have hfac : (1 : F) - a = (-a) * (1 - a⁻¹) := by linear_combination -hmi
      have h1' := hst a ha h1
      rw [hfac, hm2 a (-a) (1 - a⁻¹) ha (neg_ne_zero.mpr ha) hb] at h1'
      have h2' : s a (1 - a⁻¹) = 0 := by
        have := hst a⁻¹ (inv_ne_zero ha) hinv1
        rw [inv_left a _ ha hb] at this
        exact neg_eq_zero.mp this
      rw [h2', add_zero] at h1'
      exact h1'
  have skew : ∀ a b : F, a ≠ 0 → b ≠ 0 → s a b + s b a = 0 := by
    intro a b ha hb
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    have h := neg_self (a * b) hab
    rw [hm1 a b _ ha hb (neg_ne_zero.mpr hab)] at h
    have h1 : s a (-(a * b)) = s a b := by
      rw [show -(a * b) = (-a) * b by ring, hm2 a (-a) b ha (neg_ne_zero.mpr ha) hb,
        neg_self a ha, zero_add]
    have h2 : s b (-(a * b)) = s b a := by
      rw [show -(a * b) = a * (-b) by ring, hm2 b a (-b) hb ha (neg_ne_zero.mpr hb),
        neg_self b hb, add_zero]
    rw [h1, h2] at h
    exact h
  have saa : ∀ a : F, a ≠ 0 → s a a = s a (-1) := by
    intro a ha
    have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 : s a (-1) + s a a = 0 := by
      have := neg_self a ha
      rwa [show -a = (-1) * a by ring, hm2 a (-1) a ha hn1 ha] at this
    have h2 : s a (-1) + s a (-1) = 0 := by
      have := one_right a ha
      rwa [show (1 : F) = (-1) * (-1) by ring, hm2 a (-1) (-1) ha hn1 hn1] at this
    exact add_left_cancel (h1.trans h2.symm)
  refine ⟨neg_self, skew, saa, ?_⟩
  intro h2 a b x y ha hb hxy
  have sq_right : ∀ c d : F, c ≠ 0 → d ≠ 0 → s c (d ^ 2) = 0 := by
    intro c d hc hd
    rw [sq, hm2 c d d hc hd hd]; exact h2 _
  have sq_left : ∀ c d : F, c ≠ 0 → d ≠ 0 → s (d ^ 2) c = 0 := by
    intro c d hc hd
    rw [sq, hm1 d d c hd hd hc]; exact h2 _
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by rintro rfl; simp at hxy
    have hby : b * y ^ 2 = 1 := by rw [← hxy]; ring
    rw [eq_inv_of_mul_eq_one_left hby, ← inv_pow]
    exact sq_right a _ ha (inv_ne_zero hy)
  · by_cases hy : y = 0
    · subst hy
      have hax : a * x ^ 2 = 1 := by rw [← hxy]; ring
      rw [eq_inv_of_mul_eq_one_left hax, ← inv_pow]
      exact sq_left b _ hb (inv_ne_zero hx)
    · have hc0 : a * x ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx)
      have hd0 : b * y ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hy)
      have hc1 : a * x ^ 2 ≠ 1 := by
        intro h; apply hd0; linear_combination hxy - h
      have key := hst (a * x ^ 2) hc0 hc1
      rw [show (1 : F) - a * x ^ 2 = b * y ^ 2 by linear_combination -hxy] at key
      rw [hm1 a (x ^ 2) _ ha (pow_ne_zero _ hx) hd0, hm2 a b (y ^ 2) ha hb (pow_ne_zero _ hy),
        sq_right a y ha hy, add_zero, sq_left _ x hd0 hx, add_zero] at key
      exact key

-- Part 2: cup products

theorem part2a : ∀ (G : Type) [Group G] (χ₁ χ₁' χ₂ χ₂' : G → Bool),
    IsZ2Char G χ₁ → IsZ2Char G χ₁' → IsZ2Char G χ₂ → IsZ2Char G χ₂' →
      IsGrp2Cocycle2 G (grpCup2 χ₁ χ₂) ∧
      (∀ g h, grpCup2 (fun t => xor (χ₁ t) (χ₁' t)) χ₂ g h =
        xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁' χ₂ g h)) ∧
      (∀ g h, grpCup2 χ₁ (fun t => xor (χ₂ t) (χ₂' t)) g h =
        xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁ χ₂' g h)) ∧
      Grp2Cohomologous2 G (grpCup2 χ₁ χ₂) (grpCup2 χ₂ χ₁) := by
  intro G _ χ₁ χ₁' χ₂ χ₂' h1 _ h2 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsGrp2Cocycle2
    intro x y z
    simp only [grpCup2]
    rw [h1 x y, h2 y z]
    cases χ₁ x <;> cases χ₁ y <;> cases χ₂ y <;> cases χ₂ z <;> rfl
  · intro g h
    simp only [grpCup2]
    cases χ₁ g <;> cases χ₁' g <;> cases χ₂ h <;> rfl
  · intro g h
    simp only [grpCup2]
    cases χ₁ g <;> cases χ₂ h <;> cases χ₂' h <;> rfl
  · unfold Grp2Cohomologous2 IsGrp2Coboundary2
    refine ⟨fun t => χ₁ t && χ₂ t, ?_⟩
    intro x y
    simp only [grpCup2, grpDelta2]
    rw [h1 x y, h2 x y]
    cases χ₁ x <;> cases χ₁ y <;> cases χ₂ x <;> cases χ₂ y <;> rfl

theorem rs_one (c : ℤ) : realSignChar c 1 = false := by
  first
  | rfl
  | (simp [realSignChar]; done)
  | (simp [realSignChar]; decide)

theorem rs_tau (c : ℤ) : realSignChar c (Multiplicative.ofAdd 1) = decide (c < 0) := by
  first
  | rfl
  | simp [realSignChar]

theorem part2b : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
    (IsGrp2Coboundary2 (Multiplicative (ZMod 2)) (grpCup2 (realSignChar a) (realSignChar b)) ↔
      hilbertSymZ Place.inf a b = 1) := by
  intro a b _ _
  have hτ : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    first
    | rfl
    | decide
  constructor
  · rintro ⟨η, hη⟩
    have e1 := hη 1 1
    have e2 := hη (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    simp only [grpCup2, grpDelta2, rs_one, rs_tau, hτ, mul_one] at e1 e2
    simp only [hilbertSymZ]
    split_ifs with h
    · exfalso
      rw [decide_eq_true h.1, decide_eq_true h.2] at e2
      revert e1 e2
      cases η 1 <;> cases η (Multiplicative.ofAdd 1) <;> decide
    · rfl
  · intro h
    refine ⟨fun _ => false, ?_⟩
    intro x y
    have hn : ¬ (a < 0 ∧ b < 0) := by
      intro hab; simp [hilbertSymZ, hab] at h
    simp only [grpCup2, grpDelta2, realSignChar, Bool.xor_false]
    by_cases ha : a < 0
    · have hb : ¬ b < 0 := fun hb => hn ⟨ha, hb⟩
      simp [hb]
    · simp [ha]

-- Part 3: local Hilbert symbols

theorem dec_unique {p : ℕ} (hp : p.Prime) {a u : ℤ} {m : ℕ} (ha : a = (p : ℤ) ^ m * u)
    (hu : ¬ (p : ℤ) ∣ u) : a.natAbs.factorization p = m ∧ pFreePart p a = u := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hnat : a.natAbs = p ^ m * u.natAbs := by
    rw [ha]; simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu' : ¬ p ∣ u.natAbs := fun h => hu (Int.natCast_dvd.mpr h)
  have hfac : a.natAbs.factorization p = m := by
    rw [hnat, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Int.natAbs_ne_zero.mpr hu0),
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hu', add_zero]
  refine ⟨hfac, ?_⟩
  unfold pFreePart
  rw [hfac, ha]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))

theorem dec_exists {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    ∃ m : ℕ, ∃ u : ℤ, a = (p : ℤ) ^ m * u ∧ ¬ (p : ℤ) ∣ u := by
  obtain ⟨e, n', hn', he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr ha) p hp.one_lt.ne'
  have hn'' : ¬ (p : ℤ) ∣ (n' : ℤ) := by rwa [Int.natCast_dvd_natCast]
  rcases Int.natAbs_eq a with h | h
  · exact ⟨e, n', by rw [h, he]; push_cast; ring, hn''⟩
  · exact ⟨e, -n', by rw [h, he]; push_cast; ring, by rwa [dvd_neg]⟩

noncomputable def Hodd (p : ℕ) [Fact p.Prime] (m n : ℕ) (u w : ℤ) : ℤ :=
  (-1 : ℤ) ^ (m * n * (p / 2)) * legendreSym p u ^ n * legendreSym p w ^ m

noncomputable def H2 (m n : ℕ) (u w : ℤ) : ℤ :=
  (if ZMod.χ₄ (u : ZMod 4) = -1 ∧ ZMod.χ₄ (w : ZMod 4) = -1 then -1 else 1) *
    ZMod.χ₈ (w : ZMod 8) ^ m * ZMod.χ₈ (u : ZMod 8) ^ n

def E8 (s t : ZMod 8) : ℤ :=
  if ZMod.χ₄ (ZMod.cast s : ZMod 4) = -1 ∧ ZMod.χ₄ (ZMod.cast t : ZMod 4) = -1 then -1 else 1

def T8 (m n : ℕ) (s t : ZMod 8) : ℤ := E8 s t * ZMod.χ₈ t ^ m * ZMod.χ₈ s ^ n

abbrev Od8 (s : ZMod 8) : Prop := s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 7

theorem H2_eq (m n : ℕ) (u w : ℤ) : H2 m n u w = T8 m n (u : ZMod 8) (w : ZMod 8) := by
  simp only [H2, T8, E8, ZMod.cast_intCast (show 4 ∣ 8 by norm_num)]

theorem eval_odd (p : ℕ) [hF : Fact p.Prime] (hp2 : p ≠ 2) {a b u w : ℤ} {m n : ℕ}
    (ha : a = (p : ℤ) ^ m * u) (hu : ¬ (p : ℤ) ∣ u) (hb : b = (p : ℤ) ^ n * w)
    (hw : ¬ (p : ℤ) ∣ w) : hilbertSymZ (Place.fin p) a b = Hodd p m n u w := by
  obtain ⟨hva, hpa⟩ := dec_unique hF.out ha hu
  obtain ⟨hvb, hpb⟩ := dec_unique hF.out hb hw
  simp only [hilbertSymZ, dif_pos hF.out, if_neg hp2, hva, hvb, hpa, hpb, Hodd] <;> rfl

theorem eval_two {a b u w : ℤ} {m n : ℕ} (ha : a = 2 ^ m * u) (hu : ¬ (2 : ℤ) ∣ u)
    (hb : b = 2 ^ n * w) (hw : ¬ (2 : ℤ) ∣ w) : hilbertSymZ (Place.fin 2) a b = H2 m n u w := by
  have ha' : a = ((2 : ℕ) : ℤ) ^ m * u := by rw [ha]; norm_num
  have hb' : b = ((2 : ℕ) : ℤ) ^ n * w := by rw [hb]; norm_num
  have hu' : ¬ ((2 : ℕ) : ℤ) ∣ u := by exact_mod_cast hu
  have hw' : ¬ ((2 : ℕ) : ℤ) ∣ w := by exact_mod_cast hw
  obtain ⟨hva, hpa⟩ := dec_unique Nat.prime_two ha' hu'
  obtain ⟨hvb, hpb⟩ := dec_unique Nat.prime_two hb' hw'
  simp only [hilbertSymZ, dif_pos Nat.prime_two, if_pos rfl, ↓reduceIte, hva, hvb, hpa, hpb, H2]

theorem ndvd_neg_one {q : ℕ} (hq : q.Prime) : ¬ (q : ℤ) ∣ -1 := by
  intro h
  have := Int.natCast_dvd.mp h
  simp at this
  exact hq.ne_one this

theorem ndvd_one {q : ℕ} (hq : q.Prime) : ¬ (q : ℤ) ∣ 1 := by
  intro h
  have := Int.natCast_dvd.mp h
  simp at this
  exact hq.ne_one this

theorem ndvd_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) : ¬ (q : ℤ) ∣ (r : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)

theorem triv_fin {p : ℕ} (hp2 : p ≠ 2) {a b : ℤ} (h : p.Prime → ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b) :
    hilbertSymZ (Place.fin p) a b = 1 := by
  by_cases hp : p.Prime
  · haveI := Fact.mk hp
    rw [eval_odd p hp2 (m := 0) (n := 0) (u := a) (w := b) (by ring) (h hp).1 (by ring) (h hp).2]
    simp [Hodd]
  · simp [hilbertSymZ, hp]

theorem leg_unit (p : ℕ) [Fact p.Prime] {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    IsUnit (legendreSym p u) := by
  rw [Int.isUnit_iff]
  exact legendreSym.eq_one_or_neg_one p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])

theorem Hodd_unit (p : ℕ) [Fact p.Prime] (m n : ℕ) {u w : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (hw : ¬ (p : ℤ) ∣ w) : IsUnit (Hodd p m n u w) := by
  unfold Hodd
  exact ((isUnit_one.neg.pow _).mul ((leg_unit p hu).pow _)).mul ((leg_unit p hw).pow _)

theorem chi8_unit : ∀ t : ZMod 8, Od8 t → (ZMod.χ₈ t = 1 ∨ ZMod.χ₈ t = -1) := by decide

theorem T8_unit (m n : ℕ) {s t : ZMod 8} (hs : Od8 s) (ht : Od8 t) : IsUnit (T8 m n s t) := by
  unfold T8
  have hE : IsUnit (E8 s t) := by
    unfold E8
    split_ifs
    · exact isUnit_one.neg
    · exact isUnit_one
  exact (hE.mul ((Int.isUnit_iff.mpr (chi8_unit t ht)).pow _)).mul
    ((Int.isUnit_iff.mpr (chi8_unit s hs)).pow _)

theorem odd8 {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : Od8 (u : ZMod 8) := by
  have h : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hc : ((u % 8 : ℤ) : ZMod 8) = (u : ZMod 8) := by exact_mod_cast ZMod.intCast_mod u 8
  rw [← hc]
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem E8_mul : ∀ s₁ s₂ t : ZMod 8, Od8 s₁ → Od8 s₂ → Od8 t →
    E8 (s₁ * s₂) t = E8 s₁ t * E8 s₂ t := by decide

theorem E8_symm : ∀ s t : ZMod 8, E8 s t = E8 t s := by decide

theorem T8_mul (m₁ m₂ n : ℕ) {s₁ s₂ t : ZMod 8} (h1 : Od8 s₁) (h2 : Od8 s₂) (ht : Od8 t) :
    T8 (m₁ + m₂) n (s₁ * s₂) t = T8 m₁ n s₁ t * T8 m₂ n s₂ t := by
  unfold T8
  rw [E8_mul s₁ s₂ t h1 h2 ht, map_mul, pow_add, mul_pow]
  ring

theorem T8_symm (m n : ℕ) (s t : ZMod 8) : T8 m n s t = T8 n m t s := by
  unfold T8
  rw [E8_symm s t]
  ring

theorem dec_exists_two {a : ℤ} (ha : a ≠ 0) : ∃ m : ℕ, ∃ u : ℤ, a = 2 ^ m * u ∧ ¬ (2 : ℤ) ∣ u := by
  obtain ⟨m, u, h1, h2⟩ := dec_exists Nat.prime_two ha
  exact ⟨m, u, by simpa using h1, by simpa using h2⟩

theorem hs_unit (v : Place) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (hilbertSymZ v a b) := by
  cases v with
  | inf =>
    simp only [hilbertSymZ]
    split_ifs
    · exact isUnit_one.neg
    · exact isUnit_one
  | fin p =>
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨m, u, hau, hu⟩ := dec_exists_two ha
        obtain ⟨n, w, hbw, hw⟩ := dec_exists_two hb
        rw [eval_two hau hu hbw hw, H2_eq]
        exact T8_unit m n (odd8 hu) (odd8 hw)
      · haveI := Fact.mk hp
        obtain ⟨m, u, hau, hu⟩ := dec_exists hp ha
        obtain ⟨n, w, hbw, hw⟩ := dec_exists hp hb
        rw [eval_odd p hp2 hau hu hbw hw]
        exact Hodd_unit p m n hu hw
    · simp only [hilbertSymZ, dif_neg hp]
      exact isUnit_one

theorem hs_symm (v : Place) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSymZ v a b = hilbertSymZ v b a := by
  cases v with
  | inf => simp only [hilbertSymZ, and_comm]
  | fin p =>
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨m, u, hau, hu⟩ := dec_exists_two ha
        obtain ⟨n, w, hbw, hw⟩ := dec_exists_two hb
        rw [eval_two hau hu hbw hw, eval_two hbw hw hau hu, H2_eq, H2_eq, T8_symm]
      · haveI := Fact.mk hp
        obtain ⟨m, u, hau, hu⟩ := dec_exists hp ha
        obtain ⟨n, w, hbw, hw⟩ := dec_exists hp hb
        rw [eval_odd p hp2 hau hu hbw hw, eval_odd p hp2 hbw hw hau hu]
        unfold Hodd
        rw [Nat.mul_comm m n]
        ring
    · simp only [hilbertSymZ, dif_neg hp]

theorem hs_mul (v : Place) {a₁ a₂ b : ℤ} (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hb : b ≠ 0) :
    hilbertSymZ v (a₁ * a₂) b = hilbertSymZ v a₁ b * hilbertSymZ v a₂ b := by
  cases v with
  | inf =>
    simp only [hilbertSymZ, mul_neg_iff]
    split_ifs <;> omega
  | fin p =>
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨m₁, u₁, e1, hu1⟩ := dec_exists_two h1
        obtain ⟨m₂, u₂, e2, hu2⟩ := dec_exists_two h2
        obtain ⟨n, w, eb, hw⟩ := dec_exists_two hb
        have hu12 : ¬ (2 : ℤ) ∣ u₁ * u₂ := fun h => (Int.prime_two.dvd_or_dvd h).elim hu1 hu2
        have e12 : a₁ * a₂ = 2 ^ (m₁ + m₂) * (u₁ * u₂) := by rw [e1, e2]; ring
        rw [eval_two e12 hu12 eb hw, eval_two e1 hu1 eb hw, eval_two e2 hu2 eb hw,
          H2_eq, H2_eq, H2_eq]
        push_cast
        exact T8_mul _ _ _ (odd8 hu1) (odd8 hu2) (odd8 hw)
      · haveI := Fact.mk hp
        obtain ⟨m₁, u₁, e1, hu1⟩ := dec_exists hp h1
        obtain ⟨m₂, u₂, e2, hu2⟩ := dec_exists hp h2
        obtain ⟨n, w, eb, hw⟩ := dec_exists hp hb
        have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hu12 : ¬ (p : ℤ) ∣ u₁ * u₂ := fun h => (hpr.dvd_or_dvd h).elim hu1 hu2
        have e12 : a₁ * a₂ = (p : ℤ) ^ (m₁ + m₂) * (u₁ * u₂) := by rw [e1, e2]; ring
        rw [eval_odd p hp2 e12 hu12 eb hw, eval_odd p hp2 e1 hu1 eb hw,
          eval_odd p hp2 e2 hu2 eb hw]
        unfold Hodd
        rw [legendreSym.mul]
        ring
    · simp [hilbertSymZ, hp]

theorem hs_mul_right (v : Place) {a b₁ b₂ : ℤ} (ha : a ≠ 0) (h1 : b₁ ≠ 0) (h2 : b₂ ≠ 0) :
    hilbertSymZ v a (b₁ * b₂) = hilbertSymZ v a b₁ * hilbertSymZ v a b₂ := by
  rw [hs_symm v ha (mul_ne_zero h1 h2), hs_mul v h1 h2 ha, hs_symm v h1 ha, hs_symm v h2 ha]

theorem hs_sq_left (v : Place) {c b : ℤ} (hc : c ≠ 0) (hb : b ≠ 0) :
    hilbertSymZ v (c ^ 2) b = 1 := by
  rw [sq, hs_mul v hc hc hb]
  rcases Int.isUnit_iff.mp (hs_unit v hc hb) with h | h <;> rw [h] <;> norm_num

theorem hs_sq (v : Place) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    hilbertSymZ v (a * c ^ 2) (b * c ^ 2) = hilbertSymZ v a b := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc
  have hbc : b * c ^ 2 ≠ 0 := mul_ne_zero hb hc2
  rw [hs_mul v ha hc2 hbc, hs_sq_left v hc hbc, mul_one, hs_mul_right v ha hb hc2,
    hs_symm v ha hc2, hs_sq_left v hc ha, mul_one]

theorem hs_stein_inf {x y z : ℤ} (h : x + y = z) :
    hilbertSymZ Place.inf (x * z) (y * z) = 1 := by
  simp only [hilbertSymZ, mul_neg_iff]
  rw [if_neg]
  omega

theorem leg_congr (p : ℕ) [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

theorem leg_sq (p : ℕ) [Fact p.Prime] {a c : ℤ} (h : (a : ZMod p) = (c : ZMod p) ^ 2)
    (hc : ¬ (p : ℤ) ∣ c) : legendreSym p a = 1 := by
  rw [leg_congr p (b := c ^ 2) (by push_cast; exact h)]
  exact legendreSym.sq_one' p (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])

theorem stein_odd_x (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {x y z : ℤ} (k : ℕ)
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z)
    (hsum : (p : ℤ) ^ k * x + y = z) :
    hilbertSymZ (Place.fin p) ((p : ℤ) ^ k * x * z) (y * z) = 1 := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hxz : ¬ (p : ℤ) ∣ x * z := fun h => (hpr.dvd_or_dvd h).elim hx hz
  have hyz : ¬ (p : ℤ) ∣ y * z := fun h => (hpr.dvd_or_dvd h).elim hy hz
  rw [eval_odd p hp2 (m := k) (n := 0) (u := x * z) (w := y * z) (by ring) hxz (by ring) hyz]
  unfold Hodd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [leg_sq p (a := y * z) (c := z) ?_ hz]
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hzy : (z : ZMod p) = (y : ZMod p) := by
        rw [← hsum]; push_cast; rw [ZMod.natCast_self]; simp
      push_cast
      rw [hzy]; ring

theorem stein_odd_z (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {x y z : ℤ} (k : ℕ) (hk : 1 ≤ k)
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z)
    (hsum : x + y = (p : ℤ) ^ k * z) :
    hilbertSymZ (Place.fin p) (x * ((p : ℤ) ^ k * z)) (y * ((p : ℤ) ^ k * z)) = 1 := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hxz : ¬ (p : ℤ) ∣ x * z := fun h => (hpr.dvd_or_dvd h).elim hx hz
  have hyz : ¬ (p : ℤ) ∣ y * z := fun h => (hpr.dvd_or_dvd h).elim hy hz
  rw [eval_odd p hp2 (m := k) (n := k) (u := x * z) (w := y * z) (by ring) hxz (by ring) hyz]
  unfold Hodd
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  have hneg : (-1 : ℤ) ^ (p / 2) = legendreSym p (-1) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd]
  have hσ : legendreSym p (-1) = 1 ∨ legendreSym p (-1) = -1 :=
    legendreSym.eq_one_or_neg_one p (by
      rw [Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero)
  have hkk : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → σ ^ (k * k) = σ ^ k := by
    rintro σ (rfl | rfl)
    · simp
    · rcases Nat.even_or_odd k with he | ho
      · rw [Even.neg_one_pow (he.mul_right k), Even.neg_one_pow he]
      · rw [Odd.neg_one_pow (ho.mul ho), Odd.neg_one_pow ho]
  rw [show k * k * (p / 2) = (p / 2) * (k * k) by ring, pow_mul, hneg, hkk _ hσ,
    ← mul_pow, ← mul_pow, ← legendreSym.mul, ← legendreSym.mul]
  have hxy0 : (x : ZMod p) + (y : ZMod p) = 0 := by
    have := congrArg (fun t : ℤ => (t : ZMod p)) hsum
    push_cast at this
    rw [this, ZMod.natCast_self, zero_pow (by omega), zero_mul]
  have hy' : (y : ZMod p) = -(x : ZMod p) := by linear_combination hxy0
  rw [leg_sq p (a := -1 * (x * z) * (y * z)) (c := x * z) ?_ hxz, one_pow]
  push_cast
  rw [hy']
  ring

theorem st2_x1 : ∀ X Y : ZMod 8, Od8 X → Od8 Y →
    T8 1 0 (X * (2 * X + Y)) (Y * (2 * X + Y)) = 1 := by decide

theorem st2_x2 : ∀ X Y : ZMod 8, Od8 X → Od8 Y →
    T8 2 0 (X * (4 * X + Y)) (Y * (4 * X + Y)) = 1 := by decide

theorem st2_x3 : ∀ X Y : ZMod 8, Od8 X → Od8 Y →
    E8 (X * Y) (Y * Y) = 1 ∧ ZMod.χ₈ (Y * Y) = 1 := by decide

theorem st2_z1 : ∀ X Z : ZMod 8, Od8 X → Od8 Z →
    T8 1 1 (X * Z) ((2 * Z - X) * Z) = 1 := by decide

theorem st2_z2 : ∀ X Z : ZMod 8, Od8 X → Od8 Z →
    T8 2 2 (X * Z) ((4 * Z - X) * Z) = 1 := by decide

theorem st2_z3 : ∀ S : ZMod 8, Od8 S → E8 S (-S) = 1 ∧ ZMod.χ₈ (-S) * ZMod.χ₈ S = 1 := by
  decide

theorem two_pow_three_add (j : ℕ) : (2 : ZMod 8) ^ (j + 3) = 0 := by
  rw [pow_add]
  have : (2 : ZMod 8) ^ 3 = 0 := by decide
  rw [this, mul_zero]

theorem stein_two_x {x y z : ℤ} (k : ℕ) (hk : 1 ≤ k) (hx : ¬ (2 : ℤ) ∣ x) (hy : ¬ (2 : ℤ) ∣ y)
    (hsum : 2 ^ k * x + y = z) : hilbertSymZ (Place.fin 2) (2 ^ k * x * z) (y * z) = 1 := by
  have hz : ¬ (2 : ℤ) ∣ z := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : z = 2 * (2 ^ j * x) + y := by linear_combination -hsum
    rw [this]; omega
  have hxz : ¬ (2 : ℤ) ∣ x * z := fun h => (Int.prime_two.dvd_or_dvd h).elim hx hz
  have hyz : ¬ (2 : ℤ) ∣ y * z := fun h => (Int.prime_two.dvd_or_dvd h).elim hy hz
  rw [eval_two (m := k) (n := 0) (u := x * z) (w := y * z) (by ring) hxz (by ring) hyz, H2_eq]
  have hZ : (z : ZMod 8) = 2 ^ k * (x : ZMod 8) + (y : ZMod 8) := by
    rw [← hsum]; push_cast; ring
  push_cast
  rw [hZ]
  have hX := odd8 hx
  have hY := odd8 hy
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · rw [pow_one]; exact st2_x1 _ _ hX hY
  · rw [show (2 : ZMod 8) ^ 2 = 4 by decide]; exact st2_x2 _ _ hX hY
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [two_pow_three_add, zero_mul, zero_add]
    obtain ⟨hE, hC⟩ := st2_x3 _ _ hX hY
    unfold T8
    rw [hE, hC]
    simp

theorem stein_two_z {x y z : ℤ} (k : ℕ) (hk : 1 ≤ k) (hx : ¬ (2 : ℤ) ∣ x) (hz : ¬ (2 : ℤ) ∣ z)
    (hsum : x + y = 2 ^ k * z) :
    hilbertSymZ (Place.fin 2) (x * (2 ^ k * z)) (y * (2 ^ k * z)) = 1 := by
  have hy : ¬ (2 : ℤ) ∣ y := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : y = 2 * (2 ^ j * z) - x := by linear_combination hsum
    rw [this]; omega
  have hxz : ¬ (2 : ℤ) ∣ x * z := fun h => (Int.prime_two.dvd_or_dvd h).elim hx hz
  have hyz : ¬ (2 : ℤ) ∣ y * z := fun h => (Int.prime_two.dvd_or_dvd h).elim hy hz
  rw [eval_two (m := k) (n := k) (u := x * z) (w := y * z) (by ring) hxz (by ring) hyz, H2_eq]
  have hY : (y : ZMod 8) = 2 ^ k * (z : ZMod 8) - (x : ZMod 8) := by
    have : y = 2 ^ k * z - x := by linear_combination hsum
    rw [this]; push_cast; ring
  push_cast
  rw [hY]
  have hX := odd8 hx
  have hZ := odd8 hz
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · rw [pow_one]; exact st2_z1 _ _ hX hZ
  · rw [show (2 : ZMod 8) ^ 2 = 4 by decide]; exact st2_z2 _ _ hX hZ
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [two_pow_three_add, zero_mul, zero_sub, neg_mul]
    have hS := odd8 hxz
    push_cast at hS
    obtain ⟨hE, hC⟩ := st2_z3 _ hS
    unfold T8
    rw [hE, one_mul, ← mul_pow, hC, one_pow]

theorem stein_cop_px (p : ℕ) (hp : p.Prime) {x y : ℤ} (hx0 : x ≠ 0)
    (hcop : IsCoprime x y) (hpx : (p : ℤ) ∣ x) :
    hilbertSymZ (Place.fin p) (x * (x + y)) (y * (x + y)) = 1 := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : ¬ (p : ℤ) ∣ y := fun h => hpr.not_unit (hcop.isUnit_of_dvd' hpx h)
  have hpz : ¬ (p : ℤ) ∣ x + y := fun h => hpy (by have := dvd_sub h hpx; simpa using this)
  obtain ⟨k, x', hxe, hx'⟩ := dec_exists hp hx0
  by_cases hp2 : p = 2
  · subst hp2
    push_cast at hxe hx' hpx hpy hpz
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · exfalso; apply hx'; simpa [hxe] using hpx
      · exact h
    rw [hxe]
    exact stein_two_x k hk hx' hpy rfl
  · haveI := Fact.mk hp
    rw [hxe]
    exact stein_odd_x p hp2 k hx' hpy (by rwa [← hxe]) rfl

theorem stein_cop (v : Place) {x y : ℤ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : x + y ≠ 0)
    (hcop : IsCoprime x y) : hilbertSymZ v (x * (x + y)) (y * (x + y)) = 1 := by
  cases v with
  | inf => exact hs_stein_inf rfl
  | fin p =>
    by_cases hp : p.Prime
    · by_cases hpx : (p : ℤ) ∣ x
      · exact stein_cop_px p hp hx0 hcop hpx
      by_cases hpy : (p : ℤ) ∣ y
      · rw [hs_symm _ (mul_ne_zero hx0 hz0) (mul_ne_zero hy0 hz0), add_comm x y]
        exact stein_cop_px p hp hy0 hcop.symm hpy
      by_cases hpz : (p : ℤ) ∣ x + y
      · obtain ⟨k, z', hze, hz'⟩ := dec_exists hp hz0
        have hk : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | h
          · exfalso; apply hz'; simpa [hze] using hpz
          · exact h
        rw [hze]
        by_cases hp2 : p = 2
        · subst hp2
          push_cast at hze hz' hpx hpy ⊢
          exact stein_two_z k hk hpx hz' hze
        · haveI := Fact.mk hp
          exact stein_odd_z p hp2 k hk hpx hpy hz' hze
      · by_cases hp2 : p = 2
        · subst hp2
          exfalso
          push_cast at hpx hpy hpz
          omega
        · haveI := Fact.mk hp
          have := stein_odd_x p hp2 (x := x) (y := y) (z := x + y) 0 hpx hpy hpz (by ring)
          simpa using this
    · simp [hilbertSymZ, hp]

theorem hs_stein (v : Place) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y = z) :
    hilbertSymZ v (x * z) (y * z) = 1 := by
  obtain ⟨g, x', y', hg, hgcd, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hx' : x' ≠ 0 := by rintro rfl; simp at hx
  have hy' : y' ≠ 0 := by rintro rfl; simp at hy
  subst h
  have hz' : x' + y' ≠ 0 := by
    intro h0; apply hz; rw [← add_mul, h0, zero_mul]
  have e1 : x' * g * (x' * g + y' * g) = x' * (x' + y') * (g : ℤ) ^ 2 := by ring
  have e2 : y' * g * (x' * g + y' * g) = y' * (x' + y') * (g : ℤ) ^ 2 := by ring
  rw [e1, e2, hs_sq v (mul_ne_zero hx' hz') (mul_ne_zero hy' hz') hg0]
  exact stein_cop v hx' hy' hz' (Int.isCoprime_iff_gcd_eq_one.mpr hgcd)

-- Hilbert reciprocity

noncomputable def Glob (P : Finset ℕ) (a b : ℤ) : ℤ :=
  hilbertSymZ Place.inf a b * ∏ p ∈ P, hilbertSymZ (Place.fin p) a b

theorem glob_mul (P : Finset ℕ) {a₁ a₂ b : ℤ} (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hb : b ≠ 0) :
    Glob P (a₁ * a₂) b = Glob P a₁ b * Glob P a₂ b := by
  unfold Glob
  rw [hs_mul _ h1 h2 hb, Finset.prod_congr rfl (fun p _ => hs_mul (Place.fin p) h1 h2 hb),
    Finset.prod_mul_distrib]
  ring

theorem glob_symm (P : Finset ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Glob P a b = Glob P b a := by
  unfold Glob
  rw [hs_symm _ ha hb, Finset.prod_congr rfl (fun p _ => hs_symm (Place.fin p) ha hb)]

theorem mul_induct (P : Finset ℕ) (f : ℤ → ℤ)
    (hmul : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → f (x * y) = f x * f y)
    (hneg : f (-1) = 1) (hpr : ∀ q ∈ P, q.Prime → f q = 1) (a : ℤ) (ha : a ≠ 0)
    (hP : ∀ p ∈ a.natAbs.primeFactors, p ∈ P) : f a = 1 := by
  have h1 : f 1 = 1 := by
    have := hmul (-1) (-1) (by norm_num) (by norm_num)
    rw [show (-1 : ℤ) * (-1) = 1 by norm_num, hneg] at this
    rw [this]; norm_num
  have key : ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, p ∈ P) → f n = 1 := by
    intro n
    induction n using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _ _; simpa using h1
    | prime_mul p n hp ih =>
      intro hpn hPn
      have hn0 : n ≠ 0 := by rintro rfl; simp at hpn
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hn0' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
      rw [Nat.cast_mul, hmul _ _ hp0 hn0',
        hpr p (hPn p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p n, hpn⟩)) hp,
        ih hn0 (fun q hq => hPn q (Nat.primeFactors_mono (dvd_mul_left n p) hpn hq)), one_mul]
  have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rcases Int.natAbs_eq a with h | h
  · rw [h]; exact key _ hna hP
  · rw [h, neg_eq_neg_one_mul, hmul _ _ (by norm_num) (by exact_mod_cast hna), hneg,
      key _ hna hP, one_mul]

theorem glob_eval (P S : Finset ℕ) (hS : S ⊆ P) (a b : ℤ)
    (hrest : ∀ p ∈ P, p ∉ S → hilbertSymZ (Place.fin p) a b = 1) :
    Glob P a b = hilbertSymZ Place.inf a b * ∏ p ∈ S, hilbertSymZ (Place.fin p) a b := by
  unfold Glob
  rw [← Finset.prod_subset hS hrest]

theorem chi4_neg_one : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide

theorem chi4_pm {q : ℕ} (hq : q % 2 = 1) : ZMod.χ₄ (q : ZMod 4) = 1 ∨ ZMod.χ₄ (q : ZMod 4) = -1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  simp only [hq, one_ne_zero, if_false]
  split_ifs
  · left; rfl
  · right; rfl

theorem chi8_pm {q : ℕ} (hq : q % 2 = 1) : ZMod.χ₈ (q : ZMod 8) = 1 ∨ ZMod.χ₈ (q : ZMod 8) = -1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  simp only [hq, one_ne_zero, if_false]
  split_ifs
  · left; rfl
  · right; rfl

theorem two_ndvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ¬ (2 : ℤ) ∣ (q : ℤ) := by
  have := ndvd_prime Nat.prime_two hq (Ne.symm hq2)
  exact_mod_cast this

theorem glob_nn (P : Finset ℕ) (h2 : 2 ∈ P) : Glob P (-1) (-1) = 1 := by
  unfold Glob
  rw [Finset.prod_eq_single_of_mem 2 h2 (fun p _ hp =>
    triv_fin hp (fun hpp => ⟨ndvd_neg_one hpp, ndvd_neg_one hpp⟩))]
  rw [eval_two (m := 0) (n := 0) (u := -1) (w := -1) (by ring) (by omega) (by ring) (by omega),
    H2_eq]
  push_cast
  have : T8 0 0 (-1) (-1) = -1 := by decide
  rw [this]
  simp [hilbertSymZ]

theorem glob_n2 (P : Finset ℕ) (h2 : 2 ∈ P) : Glob P (-1) 2 = 1 := by
  unfold Glob
  rw [Finset.prod_eq_single_of_mem 2 h2 (fun p _ hp =>
    triv_fin hp (fun hpp => ⟨ndvd_neg_one hpp, by
      have := ndvd_prime hpp Nat.prime_two hp; exact_mod_cast this⟩))]
  rw [eval_two (m := 0) (n := 1) (u := -1) (w := 1) (by ring) (by omega) (by ring) (by omega),
    H2_eq]
  push_cast
  have : T8 0 1 (-1) 1 = 1 := by decide
  rw [this]
  simp [hilbertSymZ]

theorem glob_22 (P : Finset ℕ) (h2 : 2 ∈ P) : Glob P 2 2 = 1 := by
  unfold Glob
  rw [Finset.prod_eq_single_of_mem 2 h2 (fun p _ hp =>
    triv_fin hp (fun hpp => by
      have := ndvd_prime hpp Nat.prime_two hp
      exact ⟨by exact_mod_cast this, by exact_mod_cast this⟩))]
  rw [eval_two (m := 1) (n := 1) (u := 1) (w := 1) (by ring) (by omega) (by ring) (by omega),
    H2_eq]
  push_cast
  have : T8 1 1 1 1 = 1 := by decide
  rw [this]
  simp [hilbertSymZ]

theorem glob_nq (P : Finset ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∈ P) (hqP : q ∈ P) :
    Glob P (-1) q = 1 := by
  have hS : ({2, q} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [glob_eval P _ hS]
  · rw [Finset.prod_pair (Ne.symm hq2)]
    haveI := Fact.mk hq
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have hinf : hilbertSymZ Place.inf (-1) q = 1 := by simp [hilbertSymZ]
    have hv2 : hilbertSymZ (Place.fin 2) (-1) q =
        (if ZMod.χ₄ (q : ZMod 4) = -1 then -1 else 1) := by
      rw [eval_two (m := 0) (n := 0) (u := -1) (w := q) (by ring) (by omega) (by ring)
        (two_ndvd hq hq2)]
      simp only [H2, Int.cast_neg, Int.cast_one, Int.cast_natCast, chi4_neg_one, pow_zero,
        mul_one, eq_self_iff_true, true_and]
    have hvq : hilbertSymZ (Place.fin q) (-1) q = ZMod.χ₄ (q : ZMod 4) := by
      rw [eval_odd q hq2 (m := 0) (n := 1) (u := -1) (w := 1) (by ring) (ndvd_neg_one hq)
        (by ring) (ndvd_one hq)]
      simp [Hodd, legendreSym.at_neg_one hq2]
    rw [hinf, hv2, hvq]
    rcases chi4_pm hqo with h | h <;> simp [h]
  · intro p hp hpS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    exact triv_fin hpS.1 (fun hpp => ⟨ndvd_neg_one hpp, ndvd_prime hpp hq hpS.2⟩)

theorem glob_2r (P : Finset ℕ) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h2 : 2 ∈ P) (hrP : r ∈ P) :
    Glob P 2 r = 1 := by
  have hS : ({2, r} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [glob_eval P _ hS]
  · rw [Finset.prod_pair (Ne.symm hr2)]
    haveI := Fact.mk hr
    have hro : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
    have hinf : hilbertSymZ Place.inf 2 r = 1 := by simp [hilbertSymZ]
    have hv2 : hilbertSymZ (Place.fin 2) 2 r = ZMod.χ₈ (r : ZMod 8) := by
      rw [eval_two (m := 1) (n := 0) (u := 1) (w := r) (by ring) (by omega) (by ring)
        (two_ndvd hr hr2)]
      simp [H2]
    have hvr : hilbertSymZ (Place.fin r) 2 r = ZMod.χ₈ (r : ZMod 8) := by
      have h2r : ¬ (r : ℤ) ∣ 2 := by
        have := ndvd_prime hr Nat.prime_two hr2; exact_mod_cast this
      rw [eval_odd r hr2 (m := 0) (n := 1) (u := 2) (w := 1) (by ring) h2r
        (by ring) (ndvd_one hr)]
      simp [Hodd, legendreSym.at_two hr2]
    rw [hinf, hv2, hvr]
    rcases chi8_pm hro with h | h <;> simp [h]
  · intro p hp hpS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    exact triv_fin hpS.1 (fun hpp => ⟨by
      have := ndvd_prime hpp Nat.prime_two hpS.1; exact_mod_cast this,
      ndvd_prime hpp hr hpS.2⟩)

theorem glob_qq (P : Finset ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∈ P) (hqP : q ∈ P) :
    Glob P q q = 1 := by
  have hS : ({2, q} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [glob_eval P _ hS]
  · rw [Finset.prod_pair (Ne.symm hq2)]
    haveI := Fact.mk hq
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have hinf : hilbertSymZ Place.inf q q = 1 := by simp [hilbertSymZ]
    have hv2 : hilbertSymZ (Place.fin 2) q q =
        (if ZMod.χ₄ (q : ZMod 4) = -1 then -1 else 1) := by
      rw [eval_two (m := 0) (n := 0) (u := q) (w := q) (by ring) (two_ndvd hq hq2) (by ring)
        (two_ndvd hq hq2)]
      simp [H2]
    have hvq : hilbertSymZ (Place.fin q) q q = ZMod.χ₄ (q : ZMod 4) := by
      rw [eval_odd q hq2 (m := 1) (n := 1) (u := 1) (w := 1) (by ring) (ndvd_one hq)
        (by ring) (ndvd_one hq)]
      simp [Hodd, ZMod.χ₄_eq_neg_one_pow hqo]
    rw [hinf, hv2, hvq]
    rcases chi4_pm hqo with h | h <;> simp [h]
  · intro p hp hpS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    exact triv_fin hpS.1 (fun hpp => ⟨ndvd_prime hpp hq hpS.2, ndvd_prime hpp hq hpS.2⟩)

theorem sign_if (a b : ℕ) :
    (if (-1 : ℤ) ^ a = -1 ∧ (-1 : ℤ) ^ b = -1 then (-1 : ℤ) else 1) = (-1) ^ (a * b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · simp [ha.neg_one_pow, (ha.mul_right b).neg_one_pow]
  · simp [ha.neg_one_pow, (ha.mul_right b).neg_one_pow]
  · simp [hb.neg_one_pow, (hb.mul_left a).neg_one_pow]
  · simp [ha.neg_one_pow, hb.neg_one_pow, (ha.mul hb).neg_one_pow]

theorem glob_qr (P : Finset ℕ) {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2)
    (hr2 : r ≠ 2) (hqr : q ≠ r) (h2 : 2 ∈ P) (hqP : q ∈ P) (hrP : r ∈ P) :
    Glob P q r = 1 := by
  have hS : ({2, q, r} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rw [glob_eval P _ hS]
  · rw [Finset.prod_insert (by simp [Ne.symm hq2, Ne.symm hr2]), Finset.prod_pair hqr]
    haveI := Fact.mk hq
    haveI := Fact.mk hr
    have hqo : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have hro : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
    have hinf : hilbertSymZ Place.inf q r = 1 := by simp [hilbertSymZ]
    have hv2 : hilbertSymZ (Place.fin 2) q r =
        (if ZMod.χ₄ (q : ZMod 4) = -1 ∧ ZMod.χ₄ (r : ZMod 4) = -1 then -1 else 1) := by
      rw [eval_two (m := 0) (n := 0) (u := q) (w := r) (by ring) (two_ndvd hq hq2) (by ring)
        (two_ndvd hr hr2)]
      simp [H2]
    have hvq : hilbertSymZ (Place.fin q) q r = legendreSym q r := by
      rw [eval_odd q hq2 (m := 1) (n := 0) (u := 1) (w := r) (by ring) (ndvd_one hq)
        (by ring) (ndvd_prime hq hr hqr)]
      simp [Hodd]
    have hvr : hilbertSymZ (Place.fin r) q r = legendreSym r q := by
      rw [eval_odd r hr2 (m := 0) (n := 1) (u := q) (w := 1) (by ring) (ndvd_prime hr hq hqr.symm)
        (by ring) (ndvd_one hr)]
      simp [Hodd]
    rw [hinf, hv2, hvq, hvr, mul_comm (legendreSym q (r : ℤ)),
      legendreSym.quadratic_reciprocity hq2 hr2 hqr, ZMod.χ₄_eq_neg_one_pow hqo,
      ZMod.χ₄_eq_neg_one_pow hro, sign_if, ← mul_pow]
    norm_num
  · intro p hp hpS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
    exact triv_fin hpS.1 (fun hpp => ⟨ndvd_prime hpp hq hpS.2.1, ndvd_prime hpp hr hpS.2.2⟩)

theorem glob_atoms (P : Finset ℕ) (h2 : 2 ∈ P) {c d : ℤ}
    (hc : c = -1 ∨ ∃ q ∈ P, q.Prime ∧ c = q) (hd : d = -1 ∨ ∃ q ∈ P, q.Prime ∧ d = q) :
    Glob P c d = 1 := by
  have hpos : ∀ q : ℕ, q.Prime → (q : ℤ) ≠ 0 := fun q hq => by exact_mod_cast hq.ne_zero
  rcases hc with rfl | ⟨q, hqP, hq, rfl⟩ <;> rcases hd with rfl | ⟨r, hrP, hr, rfl⟩
  · exact glob_nn P h2
  · by_cases hr2 : r = 2
    · subst hr2; exact_mod_cast glob_n2 P h2
    · exact glob_nq P hr hr2 h2 hrP
  · rw [glob_symm P (hpos q hq) (by norm_num)]
    by_cases hq2 : q = 2
    · subst hq2; exact_mod_cast glob_n2 P h2
    · exact glob_nq P hq hq2 h2 hqP
  · by_cases hq2 : q = 2 <;> by_cases hr2 : r = 2
    · subst hq2; subst hr2; exact_mod_cast glob_22 P h2
    · subst hq2; exact_mod_cast glob_2r P hr hr2 h2 hrP
    · subst hr2
      rw [glob_symm P (hpos q hq) (hpos 2 Nat.prime_two)]
      exact_mod_cast glob_2r P hq hq2 h2 hqP
    · by_cases hqr : q = r
      · subst hqr; exact glob_qq P hq hq2 h2 hqP
      · exact glob_qr P hq hr hq2 hr2 hqr h2 hqP hrP

theorem recip (a b : ℤ) (P : Finset ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (h2 : 2 ∈ P)
    (hPa : ∀ p ∈ a.natAbs.primeFactors, p ∈ P) (hPb : ∀ p ∈ b.natAbs.primeFactors, p ∈ P) :
    hilbertSymZ Place.inf a b * ∏ p ∈ P, hilbertSymZ (Place.fin p) a b = 1 := by
  have hatom : ∀ c : ℤ, (c = -1 ∨ ∃ q ∈ P, q.Prime ∧ c = q) → c ≠ 0 := by
    rintro c (rfl | ⟨q, -, hq, rfl⟩)
    · norm_num
    · exact_mod_cast hq.ne_zero
  have step1 : ∀ c : ℤ, (c = -1 ∨ ∃ q ∈ P, q.Prime ∧ c = q) → Glob P c b = 1 := by
    intro c hc
    refine mul_induct P (fun d => Glob P c d) ?_ ?_ ?_ b hb hPb
    · intro x y hx hy
      show Glob P c (x * y) = Glob P c x * Glob P c y
      rw [glob_symm P (hatom c hc) (mul_ne_zero hx hy), glob_mul P hx hy (hatom c hc),
        glob_symm P hx (hatom c hc), glob_symm P hy (hatom c hc)]
    · exact glob_atoms P h2 hc (Or.inl rfl)
    · intro q hq hqp
      exact glob_atoms P h2 hc (Or.inr ⟨q, hq, hqp, rfl⟩)
  show Glob P a b = 1
  refine mul_induct P (fun c => Glob P c b) ?_ ?_ ?_ a ha hPa
  · intro x y hx hy
    exact glob_mul P hx hy hb
  · exact step1 (-1) (Or.inl rfl)
  · intro q hq hqp
    exact step1 q (Or.inr ⟨q, hq, hqp, rfl⟩)

-- Part 4: Moore reciprocity sequence

theorem part4a : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
    ∃ (s_inf : Bool) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) ∧
      (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = ε := by
  rintro ε (rfl | rfl)
  · exact ⟨false, ∅, by simp, by simp⟩
  · exact ⟨true, ∅, by simp, by simp⟩

theorem exists_nonres (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ legendreSym p q = -1 := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  by_contra hcon
  push_neg at hcon
  have key : ∀ n : ℕ, n ≠ 0 → n < p → legendreSym p n = 1 := by
    intro n
    induction n using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _ _; simp [legendreSym.at_one]
    | prime_mul q n hq ih =>
      intro hqn hlt
      have hn0 : n ≠ 0 := by rintro rfl; simp at hqn
      have hqle : q ≤ q * n := Nat.le_of_dvd (by omega) (dvd_mul_right q n)
      have hnle : n ≤ q * n := Nat.le_of_dvd (by omega) (dvd_mul_left n q)
      rw [Nat.cast_mul, legendreSym.mul, ih hn0 (by omega), mul_one]
      have hq0 : ((q : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd hq.pos hd
        omega
      rcases legendreSym.eq_one_or_neg_one p hq0 with h | h
      · exact h
      · exact absurd h (hcon q hq (by omega))
  have hv0 : a.val ≠ 0 := by
    intro h
    rw [ZMod.val_eq_zero] at h
    rw [h] at ha
    exact ha ⟨0, by simp⟩
  have hval := key a.val hv0 (ZMod.val_lt a)
  have hns : ¬ IsSquare ((a.val : ℕ) : ZMod p) := by rwa [ZMod.natCast_zmod_val]
  rw [← legendreSym.eq_neg_one_iff' p, hval] at hns
  norm_num at hns

theorem qp_val (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h1 : p % 4 = 1) (hq : q.Prime)
    (hqp : q < p) (hleg : legendreSym p q = -1) (r : ℕ) (hr : r.Prime) :
    hilbertSymZ (Place.fin r) q p = if r = q ∨ r = p then -1 else 1 := by
  have hp : p.Prime := Fact.out
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  by_cases hrp : r = p
  · rw [hrp, if_pos (Or.inr rfl), eval_odd p hp2 (m := 0) (n := 1) (u := q) (w := 1) (by ring)
      (ndvd_prime hp hq hqp.ne') (by ring) (ndvd_one hp)]
    simp [Hodd, hleg]
  by_cases hrq : r = q
  · rw [hrq, if_pos (Or.inl rfl)]
    by_cases hq2 : q = 2
    · subst hq2
      rw [eval_two (m := 1) (n := 0) (u := 1) (w := p) (by norm_num) (by omega) (by ring)
        (two_ndvd hp hp2)]
      have hat := legendreSym.at_two hp2
      have hT : ∀ t : ZMod 8, T8 1 0 1 t = ZMod.χ₈ t := by decide
      rw [H2_eq]
      push_cast
      rw [hT, ← hat]
      exact_mod_cast hleg
    · haveI := Fact.mk hq
      rw [eval_odd q hq2 (m := 1) (n := 0) (u := 1) (w := p) (by ring) (ndvd_one hq) (by ring)
        (ndvd_prime hq hp hqp.ne)]
      simp [Hodd]
      rw [legendreSym.quadratic_reciprocity_one_mod_four h1 hq2]
      exact hleg
  · rw [if_neg (by tauto)]
    by_cases hr2 : r = 2
    · subst hr2
      have hq2 : q ≠ 2 := Ne.symm hrq
      rw [eval_two (m := 0) (n := 0) (u := q) (w := p) (by ring) (two_ndvd hq hq2) (by ring)
        (two_ndvd hp hp2)]
      simp [H2, ZMod.χ₄_nat_one_mod_four h1]
    · exact triv_fin hr2 (fun _ => ⟨ndvd_prime hr hq hrq, ndvd_prime hr hp hrp⟩)

theorem moore_gen : ∀ p : ℕ, p.Prime → ∃ L : List (ℤ × ℤ), (∀ ab ∈ L, ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧
    (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = -1 ∧
    ∀ r : ℕ, r.Prime →
      (L.map fun ab => hilbertSymZ (Place.fin r) ab.1 ab.2).prod = if r = p then -1 else 1 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨[(-1, -1)], by simp, by simp [hilbertSymZ], ?_⟩
    intro r hr
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    by_cases hr2 : r = 2
    · subst hr2
      rw [if_pos rfl, eval_two (m := 0) (n := 0) (u := -1) (w := -1) (by ring) (by omega)
        (by ring) (by omega), H2_eq]
      push_cast
      decide
    · rw [if_neg hr2]
      exact triv_fin hr2 (fun hrp => ⟨ndvd_neg_one hrp, ndvd_neg_one hrp⟩)
  haveI := Fact.mk hp
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rcases (show p % 4 = 3 ∨ p % 4 = 1 by omega) with h3 | h1
  · refine ⟨[(-1, -(p : ℤ))], ?_, by simp [hilbertSymZ, hp.ne_zero], ?_⟩
    · simp [hp.ne_zero]
    intro r hr
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    by_cases hrp : r = p
    · rw [hrp, if_pos rfl, eval_odd p hp2 (m := 0) (n := 1) (u := -1) (w := -1) (by ring)
        (ndvd_neg_one hp) (by ring) (ndvd_neg_one hp)]
      simp [Hodd, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four h3]
    · rw [if_neg hrp]
      by_cases hr2 : r = 2
      · subst hr2
        rw [eval_two (m := 0) (n := 0) (u := -1) (w := -(p : ℤ)) (by ring) (by omega) (by ring)
          (by omega)]
        unfold H2
        rw [ZMod.χ₄_int_eq_if_mod_four, ZMod.χ₄_int_eq_if_mod_four]
        have e1 : (-(p : ℤ)) % 2 = 1 := by omega
        have e2 : (-(p : ℤ)) % 4 = 1 := by omega
        simp [e1, e2]
      · exact triv_fin hr2 (fun hrp' => ⟨ndvd_neg_one hrp', by
          rw [dvd_neg]; exact ndvd_prime hrp' hp hrp⟩)
  · obtain ⟨q, hq, hqp, hleg⟩ := exists_nonres p hp2
    obtain ⟨Lq, hLq0, hLqinf, hLqfin⟩ := ih q hqp hq
    refine ⟨((q : ℤ), (p : ℤ)) :: Lq, ?_, ?_, ?_⟩
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl | hab
      · exact ⟨show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne_zero,
          show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero⟩
      · exact hLq0 ab hab
    · rw [List.map_cons, List.prod_cons, hLqinf]
      simp [hilbertSymZ]
    · intro r hr
      rw [List.map_cons, List.prod_cons, hLqfin r hr, qp_val p q hp2 h1 hq hqp hleg r hr]
      by_cases hrp : r = p
      · rw [hrp]; simp [hqp.ne']
      · by_cases hrq : r = q
        · rw [hrq]; simp [hqp.ne]
        · simp [hrp, hrq]

theorem moore_set : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∃ L : List (ℤ × ℤ), (∀ ab ∈ L, ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧
      (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = (-1) ^ S.card ∧
      ∀ r : ℕ, r.Prime →
        (L.map fun ab => hilbertSymZ (Place.fin r) ab.1 ab.2).prod = if r ∈ S then -1 else 1 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨[], by simp, by simp, by simp⟩
  | insert p S hpS ih =>
    intro hS
    obtain ⟨L', h0', hinf', hfin'⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    obtain ⟨Lp, h0p, hinfp, hfinp⟩ := moore_gen p (hS p (Finset.mem_insert_self p S))
    refine ⟨Lp ++ L', ?_, ?_, ?_⟩
    · intro ab hab
      rcases List.mem_append.mp hab with h | h
      · exact h0p ab h
      · exact h0' ab h
    · rw [List.map_append, List.prod_append, hinfp, hinf', Finset.card_insert_of_notMem hpS,
        pow_succ]
      ring
    · intro r hr
      rw [List.map_append, List.prod_append, hfinp r hr, hfin' r hr]
      by_cases hrp : r = p
      · rw [hrp]; simp [hpS]
      · simp [hrp]

theorem part4b : ∀ (s_inf : Bool) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
    (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = 1 →
    ∃ L : List (ℤ × ℤ), (∀ ab ∈ L, ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧
      (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = (if s_inf then -1 else 1) ∧
      (∀ p : ℕ, Nat.Prime p →
        (L.map fun ab => hilbertSymZ (Place.fin p) ab.1 ab.2).prod =
          if p ∈ S then -1 else 1) := by
  intro s_inf S hS h
  obtain ⟨L, h0, hinf, hfin⟩ := moore_set S hS
  refine ⟨L, h0, ?_, hfin⟩
  rw [hinf]
  split_ifs at h ⊢ <;> linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_263173.main := by
  refine ⟨Sol.part1, Sol.part2a, Sol.part2b, ?_, ?_, ?_, ?_, Sol.part4a, Sol.part4b⟩
  · intro v a b ha hb
    exact ⟨Int.isUnit_iff.mp (Sol.hs_unit v ha hb), Sol.hs_symm v ha hb⟩
  · intro v a₁ a₂ b h1 h2 hb
    exact Sol.hs_mul v h1 h2 hb
  · intro v x y z hx hy hz h
    exact Sol.hs_stein v hx hy hz h
  · intro a b P ha hb h2 hPa hPb
    exact Sol.recip a b P ha hb h2 hPa hPb
