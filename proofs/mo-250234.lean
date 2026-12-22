import OMAStatements.S_mo_250234
import Mathlib

open OMA.S_mo_250234

namespace Sol

/-! ## General induced-character facts -/

noncomputable def extF {G : Type*} [Group G] {K : Type*} [Field K] (H : Subgroup G)
    (χ : H →* Kˣ) (y : G) : K := by
  classical
  exact if h : y ∈ H then ((χ ⟨y, h⟩ : Kˣ) : K) else 0

theorem extF_mem {G : Type*} [Group G] {K : Type*} [Field K] (H : Subgroup G)
    (χ : H →* Kˣ) {y : G} (hy : y ∈ H) : extF H χ y = ((χ ⟨y, hy⟩ : Kˣ) : K) := by
  unfold extF
  rw [dif_pos hy]

theorem extF_not {G : Type*} [Group G] {K : Type*} [Field K] (H : Subgroup G)
    (χ : H →* Kˣ) {y : G} (hy : y ∉ H) : extF H χ y = 0 := by
  unfold extF
  rw [dif_neg hy]

theorem indChar_eq {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K]
    (H : Subgroup G) (χ : H →* Kˣ) (g : G) :
    indChar H χ g = (Nat.card H : K)⁻¹ * ∑ x : G, extF H χ (x * g * x⁻¹) := by
  unfold indChar
  congr 1
  refine Finset.sum_congr (congrArg (@Finset.univ G) (Subsingleton.elim _ _)) (fun x _ => ?_)
  unfold extF
  split_ifs <;> rfl

theorem charInner_eq {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K]
    (φ ψ : G → K) :
    charInner φ ψ = (Nat.card G : K)⁻¹ * ∑ g : G, φ g * ψ g⁻¹ := by
  unfold charInner
  congr 1
  exact Finset.sum_congr (congrArg (@Finset.univ G) (Subsingleton.elim _ _)) (fun _ _ => rfl)

theorem card_ne_zero_K {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K] :
    (Nat.card G : K) ≠ 0 := by
  haveI : Nonempty G := ⟨1⟩
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem index_ne_zero' {G : Type*} [Group G] [Fintype G] (H : Subgroup G) : H.index ≠ 0 := by
  intro h0
  have hc := H.card_mul_index
  rw [h0, mul_zero] at hc
  haveI : Nonempty G := ⟨1⟩
  exact Nat.card_pos.ne' hc.symm

theorem indChar_class {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K]
    (H : Subgroup G) (χ : H →* Kˣ) : IsClassFunction (indChar H χ) := by
  intro t g
  rw [indChar_eq, indChar_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun x => by
    simp only [Equiv.coe_mulRight, mul_inv_rev, mul_assoc])

theorem indChar_central {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (H : Subgroup G) (χ : H →* Kˣ) (g : G) (hg : ∀ x : G, x * g * x⁻¹ = g) :
    indChar H χ g = (H.index : K) * extF H χ g := by
  rw [indChar_eq]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← H.card_mul_index]
  have hH : (Nat.card H : K) ≠ 0 := by
    haveI : Nonempty H := ⟨1⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Nat.cast_mul, mul_assoc, inv_mul_cancel_left₀ hH]

theorem indChar_one {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (H : Subgroup G) (χ : H →* Kˣ) : indChar H χ 1 = (H.index : K) := by
  rw [indChar_central H χ 1 (fun x => by simp), extF_mem H χ H.one_mem]
  have : ((χ ⟨1, H.one_mem⟩ : Kˣ) : K) = 1 := by
    rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one, Units.val_one]
  rw [this, mul_one]

theorem sum_sub {G : Type*} [Fintype G] {K : Type*} [AddCommMonoid K] (P : G → Prop)
    {inst : Fintype (Subtype P)} (F : G → K) (hF : ∀ y, ¬ P y → F y = 0) :
    @Finset.sum (Subtype P) K _ (@Finset.univ _ inst) (fun h => F h) = ∑ y : G, F y := by
  classical
  refine (Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) F).symm.trans ?_
  exact Finset.sum_filter_of_ne (fun y _ hy => Classical.byContradiction (fun hn => hy (hF y hn)))

theorem frob {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (H : Subgroup G) (χ : H →* Kˣ) (ψ : G → K) (hψ : IsClassFunction ψ) :
    charInner (indChar H χ) ψ = charInner (fun h : H => ((χ h : Kˣ) : K)) (fun h : H => ψ h) := by
  have instH : Fintype H := Fintype.ofFinite H
  have hG : (Nat.card G : K) ≠ 0 := card_ne_zero_K
  have key : ∀ x : G, ∑ g : G, extF H χ (x * g * x⁻¹) * ψ g⁻¹ =
      ∑ y : G, extF H χ y * ψ y⁻¹ := by
    intro x
    let e : G ≃ G := ⟨fun g => x * g * x⁻¹, fun y => x⁻¹ * y * x,
      fun g => by simp [mul_assoc], fun y => by simp [mul_assoc]⟩
    refine Fintype.sum_equiv e _ _ (fun g => ?_)
    show extF H χ (x * g * x⁻¹) * ψ g⁻¹ = extF H χ (x * g * x⁻¹) * ψ (x * g * x⁻¹)⁻¹
    rw [← hψ x g⁻¹]
    congr 2
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  have e1 : ∑ g : G, indChar H χ g * ψ g⁻¹ =
      (Nat.card H : K)⁻¹ * ((Nat.card G : K) * ∑ y : G, extF H χ y * ψ y⁻¹) := by
    calc ∑ g : G, indChar H χ g * ψ g⁻¹
        = ∑ g : G, (Nat.card H : K)⁻¹ * ∑ x : G, extF H χ (x * g * x⁻¹) * ψ g⁻¹ := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [indChar_eq, mul_assoc, Finset.sum_mul]
      _ = (Nat.card H : K)⁻¹ * ∑ x : G, ∑ g : G, extF H χ (x * g * x⁻¹) * ψ g⁻¹ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : K)⁻¹ * ((Nat.card G : K) * ∑ y : G, extF H χ y * ψ y⁻¹) := by
          simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Nat.card_eq_fintype_card]
  have e2 : ∑ h : H, ((χ h : Kˣ) : K) * ψ ((h⁻¹ : H) : G) = ∑ y : G, extF H χ y * ψ y⁻¹ := by
    refine Eq.trans ?_ (sum_sub (inst := instH) (fun y => y ∈ H) (fun y => extF H χ y * ψ y⁻¹)
      (fun y hy => by rw [extF_not H χ hy, zero_mul]))
    refine Finset.sum_congr rfl (fun h _ => ?_)
    show ((χ h : Kˣ) : K) * ψ ((h⁻¹ : H) : G) = extF H χ h * ψ (h : G)⁻¹
    rw [extF_mem H χ h.2]
    rfl
  simp only [charInner_eq]
  rw [e1, e2, mul_left_comm, inv_mul_cancel_left₀ hG]

noncomputable def dlt {G : Type*} {K : Type*} [Field K] (a b : G) : K := by
  classical
  exact if a = b then 1 else 0

theorem dlt_self {G : Type*} {K : Type*} [Field K] (a : G) : dlt (K := K) a a = 1 := by
  unfold dlt
  rw [if_pos rfl]

theorem dlt_ne {G : Type*} {K : Type*} [Field K] {a b : G} (h : a ≠ b) :
    dlt (K := K) a b = 0 := by
  unfold dlt
  rw [if_neg h]

noncomputable def testFn {G : Type*} [Group G] [Finite G] {K : Type*} [Field K] (g z : G) : K := by
  letI : Fintype G := Fintype.ofFinite G
  exact ∑ x : G, dlt (x * z⁻¹ * x⁻¹) g

theorem testFn_eq {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] (g z : G) :
    testFn (K := K) g z = ∑ x : G, dlt (x * z⁻¹ * x⁻¹) g := by
  unfold testFn
  exact Finset.sum_congr (congrArg (@Finset.univ G) (Subsingleton.elim _ _)) (fun _ _ => rfl)

theorem testFn_class {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] (g : G) :
    IsClassFunction (testFn (K := K) g) := by
  intro t z
  rw [testFn_eq, testFn_eq]
  exact Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun x => by
    simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, mul_assoc])

theorem charInner_testFn {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (φ : G → K) (hφ : IsClassFunction φ) (g : G) : charInner φ (testFn g) = φ g := by
  have hG : (Nat.card G : K) ≠ 0 := card_ne_zero_K
  have hx : ∀ x : G, ∑ y : G, φ y * dlt (x * y * x⁻¹) g = φ g := by
    intro x
    rw [Finset.sum_eq_single (x⁻¹ * g * x)]
    · rw [show x * (x⁻¹ * g * x) * x⁻¹ = g by group, dlt_self, mul_one]
      have := hφ x⁻¹ g
      rwa [inv_inv] at this
    · intro y _ hy
      rw [dlt_ne, mul_zero]
      intro h
      apply hy
      rw [← h]
      group
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hs : ∑ y : G, φ y * testFn g y⁻¹ = (Nat.card G : K) * φ g := by
    simp only [testFn_eq, inv_inv, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [charInner_eq, hs, inv_mul_cancel_left₀ hG]

theorem gassmann {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ) :
    indChar H₁ χ₁ = indChar H₂ χ₂ ↔
      ∀ ψ : G → K, IsClassFunction ψ →
        charInner (fun h : H₁ => ((χ₁ h : Kˣ) : K)) (fun h : H₁ => ψ h) =
          charInner (fun h : H₂ => ((χ₂ h : Kˣ) : K)) (fun h : H₂ => ψ h) := by
  constructor
  · intro h ψ hψ
    rw [← frob H₁ χ₁ ψ hψ, ← frob H₂ χ₂ ψ hψ, h]
  · intro h
    funext g
    rw [← charInner_testFn (indChar H₁ χ₁) (indChar_class H₁ χ₁) g,
      ← charInner_testFn (indChar H₂ χ₂) (indChar_class H₂ χ₂) g,
      frob H₁ χ₁ _ (testFn_class g), frob H₂ χ₂ _ (testFn_class g)]
    exact h _ (testFn_class g)

theorem index_eq_of {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ)
    (h : indChar H₁ χ₁ = indChar H₂ χ₂) : H₁.index = H₂.index := by
  have := congrFun h 1
  rw [indChar_one, indChar_one] at this
  exact_mod_cast this

theorem abelian {G : Type*} [CommGroup G] [Fintype G] {K : Type*} [Field K] [CharZero K]
    (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ)
    (h : indChar H₁ χ₁ = indChar H₂ χ₂) :
    H₁ = H₂ ∧ ∀ (g : G) (h₁ : g ∈ H₁) (h₂ : g ∈ H₂), χ₁ ⟨g, h₁⟩ = χ₂ ⟨g, h₂⟩ := by
  have hc : ∀ (H : Subgroup G) (χ : H →* Kˣ) (g : G),
      indChar H χ g = (H.index : K) * extF H χ g :=
    fun H χ g => indChar_central H χ g (fun x => by rw [mul_comm x g, mul_inv_cancel_right])
  have hidx : (H₁.index : K) = H₂.index := by exact_mod_cast index_eq_of H₁ H₂ χ₁ χ₂ h
  have hne : (H₁.index : K) ≠ 0 := Nat.cast_ne_zero.mpr (index_ne_zero' H₁)
  have he : ∀ g, extF H₁ χ₁ g = extF H₂ χ₂ g := by
    intro g
    have := congrFun h g
    rw [hc, hc, ← hidx] at this
    exact mul_left_cancel₀ hne this
  have hmem : ∀ g, g ∈ H₁ ↔ g ∈ H₂ := by
    intro g
    constructor
    · intro hg
      by_contra hg2
      have := he g
      rw [extF_mem H₁ χ₁ hg, extF_not H₂ χ₂ hg2] at this
      exact (Units.ne_zero _) this
    · intro hg
      by_contra hg1
      have := he g
      rw [extF_mem H₂ χ₂ hg, extF_not H₁ χ₁ hg1] at this
      exact (Units.ne_zero _) this.symm
  refine ⟨Subgroup.ext hmem, fun g h₁ h₂ => Units.ext ?_⟩
  have := he g
  rwa [extF_mem H₁ χ₁ h₁, extF_mem H₂ χ₂ h₂] at this

/-! ## Dihedral computations -/

open DihedralGroup

theorem m1_ne_one {K : Type*} [Field K] [CharZero K] : (-1 : K) ≠ 1 := by
  intro h
  have h2 : (2 : K) = 0 := by linear_combination -h
  exact two_ne_zero h2

theorem sum_shift_zero {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (a : ZMod n → K) (ha : ∀ i, a (i + 1) = -a i) : ∑ i, a i = 0 := by
  have h : ∑ i, a (i + 1) = ∑ i, a i :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
  simp only [ha, Finset.sum_neg_distrib] at h
  have h2 : (2 : K) * ∑ i, a i = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem sum_dihedral {n : ℕ} [NeZero n] {K : Type*} [AddCommMonoid K]
    (F : DihedralGroup n → K) :
    ∑ x, F x = ∑ i, F (r i) + ∑ i, F (sr i) := by
  rw [← (DihedralGroup.equivSum (n := n)).symm.sum_comp F, Fintype.sum_sum_type]
  rfl

theorem card_of_index_two {n : ℕ} (H : Subgroup (DihedralGroup n)) (h : H.index = 2) :
    Nat.card H = n := by
  have := H.card_mul_index
  rw [h, DihedralGroup.nat_card] at this
  omega

theorem indChar_r {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (H : Subgroup (DihedralGroup n)) (hH : Nat.card H = n) (χ : H →* Kˣ) (j : ZMod n) :
    indChar H χ (r j) = extF H χ (r j) + extF H χ (r (-j)) := by
  have h1 : ∀ i : ZMod n, r i * r j * (r i)⁻¹ = r j := by
    intro i
    simp only [inv_r, r_mul_r]
    congr 1
    ring
  have h2 : ∀ i : ZMod n, sr i * r j * (sr i)⁻¹ = r (-j) := by
    intro i
    simp only [inv_sr, sr_mul_r, sr_mul_sr]
    congr 1
    ring
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [indChar_eq, sum_dihedral, hH]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_add, inv_mul_cancel_left₀ hn]

theorem indChar_sr {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    (H : Subgroup (DihedralGroup n)) (χ : H →* Kˣ)
    (hs : ∀ k : ZMod n, extF H χ (sr (k + 2)) = -extF H χ (sr k)) (j : ZMod n) :
    indChar H χ (sr j) = 0 := by
  have h1 : ∀ i : ZMod n, r i * sr j * (r i)⁻¹ = sr (j - i + -i) := by
    intro i
    simp only [inv_r, r_mul_sr, sr_mul_r]
  have h2 : ∀ i : ZMod n, sr i * sr j * (sr i)⁻¹ = sr (i - (j - i)) := by
    intro i
    simp only [inv_sr, sr_mul_sr, r_mul_sr]
  have hA : ∑ i : ZMod n, extF H χ (sr (j - i + -i)) = 0 := sum_shift_zero _ (fun i => by
    have := hs (j - (i + 1) + -(i + 1))
    rw [show j - (i + 1) + -(i + 1) + 2 = j - i + -i by ring] at this
    rw [this, neg_neg])
  have hB : ∑ i : ZMod n, extF H χ (sr (i - (j - i))) = 0 := sum_shift_zero _ (fun i => by
    have := hs (i - (j - i))
    rw [show i - (j - i) + 2 = i + 1 - (j - (i + 1)) by ring] at this
    exact this)
  rw [indChar_eq, sum_dihedral]
  simp only [h1, h2, hA, hB, add_zero, mul_zero]

noncomputable def ev {K : Type*} [Monoid K] {n : ℕ} (ι : K) (k : ZMod n) : K := ι ^ k.val

theorem ev_add {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    (a b : ZMod n) : ev ι (a + b) = ev ι a * ev ι b := by
  have key : ∀ x : ℕ, ι ^ (x % n) = ι ^ x := by
    intro x
    conv_rhs => rw [← Nat.mod_add_div x n, pow_add, pow_mul, hn, one_pow, mul_one]
  unfold ev
  rw [ZMod.val_add, key, pow_add]

theorem ev_zero {K : Type*} [Field K] {n : ℕ} (ι : K) : ev ι (0 : ZMod n) = 1 := by
  unfold ev
  rw [ZMod.val_zero, pow_zero]

theorem ev_sq {K : Type*} [Field K] {n : ℕ} {ι : K} (hι : ι ^ 2 = -1) (k : ZMod n) :
    ev ι k ^ 2 = 1 ∨ ev ι k ^ 2 = -1 := by
  unfold ev
  rw [← pow_mul, mul_comm (ZMod.val k) 2, pow_mul, hι]
  exact neg_one_pow_eq_or K _

theorem ev_mul_neg {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    (a : ZMod n) : ev ι a * ev ι (-a) = 1 := by
  rw [← ev_add hn, add_neg_cancel, ev_zero]

theorem ev_neg_one {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    {a : ZMod n} (h : ev ι a ^ 2 = 1) : ev ι (-a) = ev ι a := by
  have hm := ev_mul_neg hn a
  linear_combination (-ev ι (-a)) * h + (ev ι a) * hm

theorem ev_neg_negone {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    {a : ZMod n} (h : ev ι a ^ 2 = -1) : ev ι (-a) = -ev ι a := by
  have hm := ev_mul_neg hn a
  linear_combination (ev ι (-a)) * h - (ev ι a) * hm

theorem ev_sq_neg {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    (hι : ι ^ 2 = -1) (a : ZMod n) : ev ι (-a) ^ 2 = ev ι a ^ 2 := by
  rcases ev_sq hι a with h | h
  · rw [ev_neg_one hn h]
  · rw [ev_neg_negone hn h, neg_sq]

theorem ev1sq {K : Type*} [Field K] {n : ℕ} {ι : K} (h1 : (1 : ZMod n).val = 1)
    (hι : ι ^ 2 = -1) : ev ι (1 : ZMod n) ^ 2 = -1 := by
  unfold ev
  rw [h1, pow_one, hι]

theorem ev_two {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    (h1 : (1 : ZMod n).val = 1) (hι : ι ^ 2 = -1) : ev ι (2 : ZMod n) = -1 := by
  have h2 : (2 : ZMod n) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, ev_add hn, ← sq, ev1sq h1 hι]

theorem Ev_add {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    {a b : ZMod n} (ha : ev ι a ^ 2 = 1) (hb : ev ι b ^ 2 = 1) : ev ι (a + b) ^ 2 = 1 := by
  rw [ev_add hn, mul_pow, ha, hb, one_mul]

theorem Ev_neg {K : Type*} [Field K] {n : ℕ} [NeZero n] {ι : K} (hn : ι ^ n = 1)
    {a : ZMod n} (ha : ev ι a ^ 2 = 1) : ev ι (-a) ^ 2 = 1 := by
  rw [ev_neg_one hn ha]
  exact ha

def rotP {n : ℕ} : DihedralGroup n → Prop
  | r _ => True
  | sr _ => False

def rotSub (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {g | rotP g}
  mul_mem' := by
    rintro (a | a) (b | b) ha hb
    · exact True.intro
    · exact (hb : False).elim
    · exact (ha : False).elim
    · exact (ha : False).elim
  one_mem' := True.intro
  inv_mem' := by
    rintro (a | a) ha
    · exact True.intro
    · exact (ha : False).elim

def parP {K : Type*} [Monoid K] {n : ℕ} (ι : K) (p : ZMod n) : DihedralGroup n → Prop
  | r k => ev ι k ^ 2 = 1
  | sr k => ev ι (k + p) ^ 2 = 1

def parSub {K : Type*} [Field K] {n : ℕ} [NeZero n] (ι : K) (hn : ι ^ n = 1) (p : ZMod n) :
    Subgroup (DihedralGroup n) where
  carrier := {g | parP ι p g}
  mul_mem' := by
    rintro (a | a) (b | b) ha hb
    · have ha' : ev ι a ^ 2 = 1 := ha
      have hb' : ev ι b ^ 2 = 1 := hb
      show ev ι (a + b) ^ 2 = 1
      exact Ev_add hn ha' hb'
    · have ha' : ev ι a ^ 2 = 1 := ha
      have hb' : ev ι (b + p) ^ 2 = 1 := hb
      show ev ι (b - a + p) ^ 2 = 1
      rw [show b - a + p = (b + p) + -a by ring]
      exact Ev_add hn hb' (Ev_neg hn ha')
    · have ha' : ev ι (a + p) ^ 2 = 1 := ha
      have hb' : ev ι b ^ 2 = 1 := hb
      show ev ι (a + b + p) ^ 2 = 1
      rw [show a + b + p = (a + p) + b by ring]
      exact Ev_add hn ha' hb'
    · have ha' : ev ι (a + p) ^ 2 = 1 := ha
      have hb' : ev ι (b + p) ^ 2 = 1 := hb
      show ev ι (b - a) ^ 2 = 1
      rw [show b - a = (b + p) + -(a + p) by ring]
      exact Ev_add hn hb' (Ev_neg hn ha')
  one_mem' := by
    show ev ι (0 : ZMod n) ^ 2 = 1
    rw [ev_zero, one_pow]
  inv_mem' := by
    rintro (a | a) ha
    · have ha' : ev ι a ^ 2 = 1 := ha
      show ev ι (-a) ^ 2 = 1
      exact Ev_neg hn ha'
    · exact ha

noncomputable def cf {K : Type*} [Monoid K] {n : ℕ} (ι : K) (p : ZMod n) : DihedralGroup n → K
  | r k => ev ι k
  | sr k => ev ι (k + p)

noncomputable def mkChar {G : Type*} [Group G] {K : Type*} [Field K] (H : Subgroup G)
    (c : G → K) (h1 : c 1 = 1) (hm : ∀ x y : G, x ∈ H → y ∈ H → c (x * y) = c x * c y) :
    H →* Kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun h => c h.1
      map_one' := h1
      map_mul' := fun x y => hm x.1 y.1 x.2 y.2 }

theorem cf_one {K : Type*} [Field K] {n : ℕ} (ι : K) (p : ZMod n) :
    cf ι p (1 : DihedralGroup n) = 1 := by
  show ev ι (0 : ZMod n) = 1
  exact ev_zero ι

theorem cf_hom_rot {K : Type*} [Field K] {n : ℕ} [NeZero n] (ι : K) (hn : ι ^ n = 1) :
    ∀ x y : DihedralGroup n, x ∈ rotSub n → y ∈ rotSub n →
      cf ι 0 (x * y) = cf ι 0 x * cf ι 0 y := by
  rintro (a | a) (b | b) ha hb
  · show ev ι (a + b) = ev ι a * ev ι b
    exact ev_add hn a b
  · exact (hb : False).elim
  · exact (ha : False).elim
  · exact (ha : False).elim

theorem cf_hom_par {K : Type*} [Field K] {n : ℕ} [NeZero n] (ι : K) (hn : ι ^ n = 1)
    (p : ZMod n) :
    ∀ x y : DihedralGroup n, x ∈ parSub ι hn p → y ∈ parSub ι hn p →
      cf ι p (x * y) = cf ι p x * cf ι p y := by
  rintro (a | a) (b | b) ha hb
  · show ev ι (a + b) = ev ι a * ev ι b
    exact ev_add hn a b
  · have ha' : ev ι a ^ 2 = 1 := ha
    show ev ι (b - a + p) = ev ι a * ev ι (b + p)
    rw [show b - a + p = (b + p) + -a by ring, ev_add hn, ev_neg_one hn ha', mul_comm]
  · show ev ι (a + b + p) = ev ι (a + p) * ev ι b
    rw [show a + b + p = (a + p) + b by ring, ev_add hn]
  · have ha' : ev ι (a + p) ^ 2 = 1 := ha
    show ev ι (b - a) = ev ι (a + p) * ev ι (b + p)
    rw [show b - a = (b + p) + -(a + p) by ring, ev_add hn, ev_neg_one hn ha', mul_comm]

noncomputable def chiRot {K : Type*} [Field K] {n : ℕ} [NeZero n] (ι : K) (hn : ι ^ n = 1) :
    rotSub n →* Kˣ :=
  mkChar (rotSub n) (cf ι 0) (cf_one ι 0) (cf_hom_rot ι hn)

noncomputable def chiPar {K : Type*} [Field K] {n : ℕ} [NeZero n] (ι : K) (hn : ι ^ n = 1)
    (p : ZMod n) : parSub ι hn p →* Kˣ :=
  mkChar (parSub ι hn p) (cf ι p) (cf_one ι p) (cf_hom_par ι hn p)

noncomputable def Phi {K : Type*} [Field K] {n : ℕ} (ι : K) : DihedralGroup n → K
  | r k => ev ι k + ev ι (-k)
  | sr _ => 0

theorem index_rot (n : ℕ) : (rotSub n).index = 2 := by
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨sr 0, fun h => (h : False), ?_⟩
  rintro (b | b)
  · exact Or.inr True.intro
  · exact Or.inl True.intro

theorem index_par {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n] (ι : K)
    (hn : ι ^ n = 1) (h1 : (1 : ZMod n).val = 1) (hι : ι ^ 2 = -1) (p : ZMod n) :
    (parSub ι hn p).index = 2 := by
  have e1 := ev1sq h1 hι
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    ⟨r 1, fun hm => m1_ne_one (e1.symm.trans (hm : ev ι 1 ^ 2 = 1)), ?_⟩
  rintro (b | b)
  · rcases ev_sq hι b with h | h
    · exact Or.inr h
    · left
      show ev ι (b + 1) ^ 2 = 1
      rw [ev_add hn, mul_pow, h, e1]
      norm_num
  · rcases ev_sq hι (b + p) with h | h
    · exact Or.inr h
    · left
      show ev ι (b + 1 + p) ^ 2 = 1
      rw [show b + 1 + p = (b + p) + 1 by ring, ev_add hn, mul_pow, h, e1]
      norm_num

theorem indChar_rot {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n] (ι : K)
    (hn : ι ^ n = 1) : indChar (rotSub n) (chiRot ι hn) = Phi ι := by
  have hc : Nat.card (rotSub n) = n := card_of_index_two _ (index_rot n)
  funext g
  rcases g with j | j
  · rw [indChar_r _ hc, extF_mem _ _ (show r j ∈ rotSub n from True.intro),
      extF_mem _ _ (show r (-j) ∈ rotSub n from True.intro)]
    rfl
  · rw [indChar_sr]
    · rfl
    · intro k
      rw [extF_not (rotSub n) (chiRot ι hn) (show sr (k + 2) ∉ rotSub n from fun h => (h : False)),
        extF_not (rotSub n) (chiRot ι hn) (show sr k ∉ rotSub n from fun h => (h : False)),
        neg_zero]

theorem indChar_par {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n] (ι : K)
    (hn : ι ^ n = 1) (h1 : (1 : ZMod n).val = 1) (hι : ι ^ 2 = -1) (p : ZMod n) :
    indChar (parSub ι hn p) (chiPar ι hn p) = Phi ι := by
  have hc : Nat.card (parSub ι hn p) = n := card_of_index_two _ (index_par ι hn h1 hι p)
  funext g
  rcases g with j | j
  · rw [indChar_r _ hc]
    rcases ev_sq hι j with h | h
    · rw [extF_mem _ _ (show r j ∈ parSub ι hn p from h),
        extF_mem _ _ (show r (-j) ∈ parSub ι hn p from Ev_neg hn h)]
      rfl
    · have hj : r j ∉ parSub ι hn p :=
        fun hm => m1_ne_one (h.symm.trans (hm : ev ι j ^ 2 = 1))
      have hj' : r (-j) ∉ parSub ι hn p := fun hm =>
        m1_ne_one (h.symm.trans ((ev_sq_neg hn hι j).symm.trans (hm : ev ι (-j) ^ 2 = 1)))
      rw [extF_not _ _ hj, extF_not _ _ hj']
      show (0 : K) + 0 = ev ι j + ev ι (-j)
      rw [ev_neg_negone hn h]
      ring
  · rw [indChar_sr]
    · rfl
    · intro k
      have e2 : ev ι (k + 2 + p) = -ev ι (k + p) := by
        rw [show k + 2 + p = (k + p) + 2 by ring, ev_add hn, ev_two hn h1 hι, mul_neg_one]
      rcases ev_sq hι (k + p) with h | h
      · have hm2 : sr (k + 2) ∈ parSub ι hn p := by
          show ev ι (k + 2 + p) ^ 2 = 1
          rw [e2, neg_sq]
          exact h
        rw [extF_mem _ _ hm2, extF_mem _ _ (show sr k ∈ parSub ι hn p from h)]
        show ev ι (k + 2 + p) = -ev ι (k + p)
        exact e2
      · have hk : sr k ∉ parSub ι hn p :=
          fun hm => m1_ne_one (h.symm.trans (hm : ev ι (k + p) ^ 2 = 1))
        have hk2 : sr (k + 2) ∉ parSub ι hn p := by
          intro hm
          have h3 : ev ι (k + 2 + p) ^ 2 = 1 := hm
          rw [e2, neg_sq] at h3
          exact m1_ne_one (h.symm.trans h3)
        rw [extF_not _ _ hk2, extF_not _ _ hk, neg_zero]

theorem charInner_Phi {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n] (ι : K)
    (hn : ι ^ n = 1) (h1 : (1 : ZMod n).val = 1) (hι : ι ^ 2 = -1) :
    charInner (Phi ι : DihedralGroup n → K) (Phi ι) = 1 := by
  have e1 := ev1sq h1 hι
  have hN : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm : ∀ j : ZMod n, Phi ι (r j) * Phi ι (r j)⁻¹ = 2 * ev ι j ^ 2 + 2 := by
    intro j
    show (ev ι j + ev ι (-j)) * (ev ι (-j) + ev ι (- -j)) = 2 * ev ι j ^ 2 + 2
    rw [neg_neg]
    linear_combination 2 * ev_mul_neg hn j + ev_sq_neg hn hι j
  have hterm2 : ∀ j : ZMod n, Phi ι (sr j) * Phi ι (sr j)⁻¹ = (0 : K) := fun j => by
    show (0 : K) * 0 = 0
    rw [mul_zero]
  have hsum : ∑ j : ZMod n, ev ι j ^ 2 = 0 := sum_shift_zero _ (fun i => by
    show ev ι (i + 1) ^ 2 = -(ev ι i ^ 2)
    rw [ev_add hn, mul_pow, e1, mul_neg_one])
  rw [charInner_eq, sum_dihedral, DihedralGroup.nat_card]
  simp only [hterm, hterm2, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum, mul_zero, zero_add, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : K) 2, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hN)]

theorem dihedral_part (m : ℕ) {K : Type*} [Field K] [CharZero K] (ι : K) (hι : ι ^ 2 = -1) :
    ∃ (H₁ H₂ H₃ : Subgroup (DihedralGroup (4 * m + 4)))
      (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ) (χ₃ : H₃ →* Kˣ),
      H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₂ ≠ H₃ ∧
      H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 ∧
      (∃ h : H₁, ((χ₁ h : Kˣ) : K) ^ 2 = -1) ∧
      ((∀ h : H₂, χ₂ h ^ 2 = 1) ∧ ∃ h : H₂, χ₂ h ≠ 1) ∧
      ((∀ h : H₃, χ₃ h ^ 2 = 1) ∧ ∃ h : H₃, χ₃ h ≠ 1) ∧
      indChar H₁ χ₁ = indChar H₂ χ₂ ∧
      indChar H₂ χ₂ = indChar H₃ χ₃ ∧
      charInner (indChar H₁ χ₁) (indChar H₁ χ₁) = 1 := by
  haveI : NeZero (4 * m + 4) := ⟨by omega⟩
  have hn : ι ^ (4 * m + 4) = 1 := by
    have h4 : ι ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hι]
      norm_num
    rw [show 4 * m + 4 = 4 * (m + 1) by ring, pow_mul, h4, one_pow]
  have h1 : (1 : ZMod (4 * m + 4)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have e1 := ev1sq h1 hι
  have e2 := ev_two hn h1 hι
  have sqc : ∀ p : ZMod (4 * m + 4), ∀ h : parSub ι hn p, chiPar ι hn p h ^ 2 = 1 := by
    intro p
    rintro ⟨(k | k), hk⟩
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact hk
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact hk
  have nec : ∀ p : ZMod (4 * m + 4), ∃ h : parSub ι hn p, chiPar ι hn p h ≠ 1 := by
    intro p
    have hmem : r 2 ∈ parSub ι hn p := by
      show ev ι (2 : ZMod (4 * m + 4)) ^ 2 = 1
      rw [e2]
      norm_num
    refine ⟨⟨r 2, hmem⟩, fun h => ?_⟩
    have h3 : ev ι (2 : ZMod (4 * m + 4)) = 1 := congrArg Units.val h
    exact m1_ne_one (e2.symm.trans h3)
  have ne_rp : ∀ p : ZMod (4 * m + 4), rotSub (4 * m + 4) ≠ parSub ι hn p := by
    intro p h
    have hm : (r 1 : DihedralGroup (4 * m + 4)) ∈ rotSub (4 * m + 4) := True.intro
    rw [h] at hm
    exact m1_ne_one (e1.symm.trans (hm : ev ι 1 ^ 2 = 1))
  refine ⟨rotSub _, parSub ι hn 0, parSub ι hn 1, chiRot ι hn, chiPar ι hn 0, chiPar ι hn 1,
    ne_rp 0, ne_rp 1, ?_, index_rot _, index_par ι hn h1 hι 0, index_par ι hn h1 hι 1,
    ⟨⟨r 1, True.intro⟩, e1⟩, ⟨sqc 0, nec 0⟩, ⟨sqc 1, nec 1⟩, ?_, ?_, ?_⟩
  · intro h
    have hm : (sr 0 : DihedralGroup (4 * m + 4)) ∈ parSub ι hn 0 := by
      show ev ι ((0 : ZMod (4 * m + 4)) + 0) ^ 2 = 1
      rw [add_zero, ev_zero, one_pow]
    rw [h] at hm
    have hm' : ev ι ((0 : ZMod (4 * m + 4)) + 1) ^ 2 = 1 := hm
    rw [zero_add] at hm'
    exact m1_ne_one (e1.symm.trans hm')
  · rw [indChar_rot ι hn, indChar_par ι hn h1 hι 0]
  · rw [indChar_par ι hn h1 hι 0, indChar_par ι hn h1 hι 1]
  · rw [indChar_rot ι hn]
    exact charInner_Phi ι hn h1 hι

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_250234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ K _ _
    have : Fintype G := Fintype.ofFinite G
    exact ⟨fun H χ => ⟨Sol.indChar_class H χ, Sol.indChar_one H χ,
        fun ψ hψ => Sol.frob H χ ψ hψ⟩,
      fun H₁ H₂ χ₁ χ₂ => ⟨Sol.gassmann H₁ H₂ χ₁ χ₂,
        fun h => ⟨Sol.index_eq_of H₁ H₂ χ₁ χ₂ h, fun g k => congrFun h (g ^ k)⟩⟩⟩
  · intro m K _ _ ι hι
    exact Sol.dihedral_part m ι hι
  · intro G _ _ K _ _ H₁ H₂ χ₁ χ₂ h
    have : Fintype G := Fintype.ofFinite G
    exact Sol.abelian H₁ H₂ χ₁ χ₂ h
