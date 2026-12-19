import OMAStatements.S_mo_224359
import Mathlib

namespace Sol

open OMA.S_mo_224359 MvPolynomial

/-! Part 1: the order of the wreath subgroup -/

def wMap (m n : ℕ) (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin m))) :
    Equiv.Perm (Fin n × Fin m) :=
  Equiv.prodShear p.1 p.2

theorem mem_wreath {m n : ℕ} (σ : Equiv.Perm (Fin n × Fin m)) :
    σ ∈ wreathSubgroup m n ↔ ∀ (i : Fin n) (j₁ j₂ : Fin m), (σ (i, j₁)).1 = (σ (i, j₂)).1 :=
  Iff.rfl

theorem wMap_mem (m n : ℕ) (p : Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin m))) :
    wMap m n p ∈ wreathSubgroup m n :=
  (mem_wreath _).2 fun _ _ _ => rfl

theorem wMap_inj {m n : ℕ} (hm : 0 < m) : Function.Injective (wMap m n) := by
  intro p q h
  have h' : ∀ x, wMap m n p x = wMap m n q x := fun x => by rw [h]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have e1 : p1 = q1 := Equiv.ext fun i => congrArg Prod.fst (h' (i, ⟨0, hm⟩))
  have e2 : p2 = q2 := funext fun i => Equiv.ext fun j => congrArg Prod.snd (h' (i, j))
  rw [e1, e2]

theorem wMap_surj {m n : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin n × Fin m))
    (hσ : σ ∈ wreathSubgroup m n) : ∃ p, wMap m n p = σ := by
  rw [mem_wreath] at hσ
  let j0 : Fin m := ⟨0, hm⟩
  let τ : Fin n → Fin n := fun i => (σ (i, j0)).1
  have hτs : Function.Surjective τ := by
    intro b
    refine ⟨(σ⁻¹ (b, j0)).1, ?_⟩
    show (σ ((σ⁻¹ (b, j0)).1, j0)).1 = b
    rw [hσ (σ⁻¹ (b, j0)).1 j0 (σ⁻¹ (b, j0)).2]
    exact congrArg Prod.fst (σ.apply_symm_apply (b, j0))
  have hτi : Function.Injective τ := Finite.injective_iff_surjective.mpr hτs
  let ρ : Fin n → Fin m → Fin m := fun i j => (σ (i, j)).2
  have hρi : ∀ i, Function.Injective (ρ i) := by
    intro i j j' h
    have h2 : σ (i, j) = σ (i, j') := Prod.ext (hσ i j j') h
    exact congrArg Prod.snd (σ.injective h2)
  refine ⟨(Equiv.ofBijective τ ⟨hτi, hτs⟩,
    fun i => Equiv.ofBijective (ρ i) ⟨hρi i, Finite.injective_iff_surjective.mp (hρi i)⟩), ?_⟩
  refine Equiv.ext fun x => Prod.ext ?_ ?_
  · show (σ (x.1, j0)).1 = (σ x).1
    exact hσ x.1 j0 x.2
  · rfl

noncomputable def wEquiv (m n : ℕ) (hm : 0 < m) :
    (Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin m))) ≃ wreathSubgroup m n :=
  Equiv.ofBijective (fun p => ⟨wMap m n p, wMap_mem m n p⟩)
    ⟨fun p q h => wMap_inj hm (congrArg Subtype.val h), fun σ => by
      obtain ⟨p, hp⟩ := wMap_surj hm σ.1 σ.2
      exact ⟨p, Subtype.ext hp⟩⟩

theorem wreath_card (m n : ℕ) (hm : 1 ≤ m) {inst : Fintype (wreathSubgroup m n)} :
    @Fintype.card (wreathSubgroup m n) inst = (Nat.factorial m) ^ n * Nat.factorial n := by
  rw [← @Nat.card_eq_fintype_card _ inst, ← Nat.card_congr (wEquiv m n hm),
    Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  ring

/-! Part 2: induced class functions and Frobenius reciprocity -/

open Classical in
theorem indChar_eq {G : Type} [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ) (g : G) :
    indChar H ψ g = ((Nat.card H : ℚ))⁻¹ *
      ∑ x : G, if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0 := by
  unfold indChar
  rw [← Nat.card_eq_fintype_card]
  all_goals exact congrArg _ (Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl)

theorem conj_sum {G : Type} [Group G] [Fintype G] (Fw : G → ℚ) (x g : G) :
    ∑ y : G, Fw (y⁻¹ * (x * g * x⁻¹) * y) = ∑ z : G, Fw (z⁻¹ * g * z) :=
  Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y => by
    simp only [Equiv.coe_mulLeft]
    congr 1
    group

open Classical in
theorem ind_class {G : Type} [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ) (x g : G) :
    indChar H ψ (x * g * x⁻¹) = indChar H ψ g := by
  rw [indChar_eq, indChar_eq]
  exact congrArg _ (conj_sum (fun w => if w ∈ H then ψ w else 0) x g)

open Classical in
theorem frob_recip {G : Type} [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ)
    {F : Fintype H} (χ : G → ℚ) (hχ : ∀ x g : G, χ (x * g * x⁻¹) = χ g) :
    charInner G (indChar H ψ) χ =
      ((@Fintype.card H F : ℚ))⁻¹ *
        @Finset.sum H ℚ _ (@Finset.univ H F) (fun h => ψ h * χ (h : G)⁻¹) := by
  have key : ∀ x : G, ∑ g : G, (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹ =
      ∑ g : G, (if g ∈ H then ψ g else 0) * χ g⁻¹ := by
    intro x
    refine Fintype.sum_equiv ⟨fun g => x⁻¹ * g * x, fun h => x * h * x⁻¹,
      fun g => by group, fun h => by group⟩ _ _ fun g => ?_
    have h1 : (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x⁻¹⁻¹ := by group
    show _ = (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ (x⁻¹ * g * x)⁻¹
    rw [h1, hχ]
  have hS : ∑ g : G, (if g ∈ H then ψ g else 0) * χ g⁻¹ =
      @Finset.sum H ℚ _ (@Finset.univ H F) (fun h => ψ h * χ (h : G)⁻¹) := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun y => by simp) (fun g => ψ g * χ g⁻¹)
  have step : ∀ (c : ℚ) (A : G → G → ℚ) (S : ℚ), (∀ x, ∑ g : G, A x g * χ g⁻¹ = S) →
      ∑ g : G, (c * ∑ x : G, A x g) * χ g⁻¹ = c * ((Fintype.card G : ℚ) * S) := by
    intro c A S hA
    have h1 : ∑ g : G, (c * ∑ x : G, A x g) * χ g⁻¹ =
        c * ∑ x : G, ∑ g : G, A x g * χ g⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [h1]
    simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold charInner
  simp only [indChar_eq]
  rw [step _ _ _ key, hS, ← @Nat.card_eq_fintype_card H F, mul_left_comm,
    inv_mul_cancel_left₀ hG]

/-! Part 3: linearity of the Frobenius characteristic -/

theorem frob_add {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (χ₁ χ₂ : Equiv.Perm α → ℚ) :
    frobeniusChar k (fun σ => χ₁ σ + χ₂ σ) = frobeniusChar k χ₁ + frobeniusChar k χ₂ := by
  unfold frobeniusChar
  simp only [map_add, add_mul, Finset.sum_add_distrib, smul_add]

theorem frob_smul {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (χ₁ : Equiv.Perm α → ℚ)
    (c : ℚ) : frobeniusChar k (fun σ => c * χ₁ σ) = c • frobeniusChar k χ₁ := by
  unfold frobeniusChar
  simp only [map_mul, mul_assoc, ← Finset.mul_sum, smul_eq_C_mul]
  ring

theorem frob_sum {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) {ι : Type} (s : Finset ι)
    (g : ι → Equiv.Perm α → ℚ) :
    frobeniusChar k (fun σ => ∑ i ∈ s, g i σ) = ∑ i ∈ s, frobeniusChar k (g i) := by
  unfold frobeniusChar
  simp only [map_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_comm

/-! Complete homogeneous and power sums -/

theorem hsymm_option {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) :
    hsymm (Option α) ℚ (k + 1) =
      X none * hsymm (Option α) ℚ k + rename (Option.some : α → Option α) (hsymm α ℚ (k + 1)) := by
  have e := (symOptionSuccEquiv (α := α) (n := k)).symm.sum_comp
    (fun s : Sym (Option α) (k + 1) =>
      (s.1.map (X : Option α → MvPolynomial (Option α) ℚ)).prod)
  simp only [hsymm]
  rw [← e, Fintype.sum_sum_type, Finset.mul_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    show ((none ::ₘ s.1).map X).prod = _
    rw [Multiset.map_cons, Multiset.prod_cons]
  · refine Finset.sum_congr rfl fun s _ => ?_
    show ((s.1.map Function.Embedding.some).map X).prod = _
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [rename_X]

theorem hsymm_fin_succ (n k : ℕ) :
    hsymm (Fin (n + 1)) ℚ (k + 1) =
      X 0 * hsymm (Fin (n + 1)) ℚ k + rename Fin.succ (hsymm (Fin n) ℚ (k + 1)) := by
  have hf : (⇑(finSuccEquiv n).symm ∘ Option.some : Fin n → Fin (n + 1)) = Fin.succ :=
    funext fun i => finSuccEquiv_symm_some i
  rw [← rename_hsymm (Option (Fin n)) ℚ (k + 1) (finSuccEquiv n).symm,
    ← rename_hsymm (Option (Fin n)) ℚ k (finSuccEquiv n).symm, hsymm_option, map_add, map_mul,
    rename_X, rename_rename, finSuccEquiv_symm_none, hf]

theorem hsymm_fin_zero (k : ℕ) : hsymm (Fin 0) ℚ (k + 1) = 0 := by
  unfold hsymm
  refine Finset.sum_eq_zero fun s _ => ?_
  have h : Multiset.card s.1 = k + 1 := s.2
  have hpos : 0 < Multiset.card s.1 := by rw [h]; exact Nat.succ_pos k
  obtain ⟨a, _⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact a.elim0

theorem psum_fin_succ (n j : ℕ) :
    psum (Fin (n + 1)) ℚ j = X 0 ^ j + rename Fin.succ (psum (Fin n) ℚ j) := by
  simp only [psum, Fin.sum_univ_succ, map_sum, map_pow, rename_X]

theorem hsymm_formulas (n : ℕ) :
    hsymm (Fin n) ℚ 1 = psum (Fin n) ℚ 1 ∧
    2 * hsymm (Fin n) ℚ 2 = psum (Fin n) ℚ 1 ^ 2 + psum (Fin n) ℚ 2 ∧
    6 * hsymm (Fin n) ℚ 3 = psum (Fin n) ℚ 1 ^ 3 + 3 * psum (Fin n) ℚ 1 * psum (Fin n) ℚ 2 +
      2 * psum (Fin n) ℚ 3 ∧
    24 * hsymm (Fin n) ℚ 4 = psum (Fin n) ℚ 1 ^ 4 + 6 * psum (Fin n) ℚ 1 ^ 2 * psum (Fin n) ℚ 2 +
      3 * psum (Fin n) ℚ 2 ^ 2 + 8 * psum (Fin n) ℚ 1 * psum (Fin n) ℚ 3 +
      6 * psum (Fin n) ℚ 4 := by
  induction n with
  | zero =>
    have h1 : hsymm (Fin 0) ℚ 1 = 0 := hsymm_fin_zero 0
    have h2 : hsymm (Fin 0) ℚ 2 = 0 := hsymm_fin_zero 1
    have h3 : hsymm (Fin 0) ℚ 3 = 0 := hsymm_fin_zero 2
    have h4 : hsymm (Fin 0) ℚ 4 = 0 := hsymm_fin_zero 3
    have hp : ∀ j, psum (Fin 0) ℚ j = 0 := fun j => by simp [psum]
    norm_num [h1, h2, h3, h4, hp]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have r1 := congrArg (rename (Fin.succ : Fin n → Fin (n + 1)) (R := ℚ)) i1
    have r2 := congrArg (rename (Fin.succ : Fin n → Fin (n + 1)) (R := ℚ)) i2
    have r3 := congrArg (rename (Fin.succ : Fin n → Fin (n + 1)) (R := ℚ)) i3
    have r4 := congrArg (rename (Fin.succ : Fin n → Fin (n + 1)) (R := ℚ)) i4
    simp only [map_add, map_mul, map_pow, map_ofNat] at r2 r3 r4
    have e1 : hsymm (Fin (n + 1)) ℚ 1 =
        X 0 * hsymm (Fin (n + 1)) ℚ 0 + rename Fin.succ (hsymm (Fin n) ℚ 1) :=
      hsymm_fin_succ n 0
    have e2 : hsymm (Fin (n + 1)) ℚ 2 =
        X 0 * hsymm (Fin (n + 1)) ℚ 1 + rename Fin.succ (hsymm (Fin n) ℚ 2) :=
      hsymm_fin_succ n 1
    have e3 : hsymm (Fin (n + 1)) ℚ 3 =
        X 0 * hsymm (Fin (n + 1)) ℚ 2 + rename Fin.succ (hsymm (Fin n) ℚ 3) :=
      hsymm_fin_succ n 2
    have e4 : hsymm (Fin (n + 1)) ℚ 4 =
        X 0 * hsymm (Fin (n + 1)) ℚ 3 + rename Fin.succ (hsymm (Fin n) ℚ 4) :=
      hsymm_fin_succ n 3
    rw [hsymm_zero] at e1
    have f1 := psum_fin_succ n 1
    have f2 := psum_fin_succ n 2
    have f3 := psum_fin_succ n 3
    have f4 := psum_fin_succ n 4
    rw [e4, e3, e2, e1, f1, f2, f3, f4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination r1
    · linear_combination 2 * (X 0 : MvPolynomial (Fin (n + 1)) ℚ) * r1 + r2
    · linear_combination 6 * (X 0 : MvPolynomial (Fin (n + 1)) ℚ) ^ 2 * r1 +
        3 * (X 0 : MvPolynomial (Fin (n + 1)) ℚ) * r2 + r3
    · linear_combination 24 * (X 0 : MvPolynomial (Fin (n + 1)) ℚ) ^ 3 * r1 +
        12 * (X 0 : MvPolynomial (Fin (n + 1)) ℚ) ^ 2 * r2 +
        4 * (X 0 : MvPolynomial (Fin (n + 1)) ℚ) * r3 + r4

theorem esymm4_eq : MvPolynomial.esymm (Fin 4) ℚ 4 = X 0 * X 1 * X 2 * X 3 := by
  have hu : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {Finset.univ} := by
    have h := Finset.powersetCard_self (Finset.univ : Finset (Fin 4))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  rw [MvPolynomial.esymm, hu, Finset.sum_singleton, Fin.prod_univ_four]

theorem e4_formula : 24 * MvPolynomial.esymm (Fin 4) ℚ 4 =
    psum (Fin 4) ℚ 1 ^ 4 - 6 * psum (Fin 4) ℚ 1 ^ 2 * psum (Fin 4) ℚ 2 +
      3 * psum (Fin 4) ℚ 2 ^ 2 + 8 * psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 3 -
      6 * psum (Fin 4) ℚ 4 := by
  rw [esymm4_eq]
  simp only [psum, Fin.sum_univ_four]
  ring

theorem h2_general (σ : Type) [Fintype σ] [DecidableEq σ] :
    2 * hsymm σ ℚ 2 = psum σ ℚ 1 ^ 2 + psum σ ℚ 2 := by
  apply MvPolynomial.rename_injective _ (Fintype.equivFin σ).injective
  simp only [map_mul, map_add, map_pow, map_ofNat, rename_hsymm, rename_psum]
  exact (hsymm_formulas _).2.1

/-! Conjugacy classes of the symmetric group on four letters -/

abbrev G4 := Equiv.Perm (Fin 2 × Fin 2)

def ctOf : Partition4 → Multiset ℕ
  | .p4 => {4}
  | .p31 => {3}
  | .p22 => {2, 2}
  | .p211 => {2}
  | .p1111 => 0

def ctSum : Partition4 → ℕ
  | .p4 => 4
  | .p31 => 3
  | .p22 => 4
  | .p211 => 2
  | .p1111 => 0

def fixN : Partition4 → ℕ
  | .p4 => 0
  | .p31 => 1
  | .p22 => 0
  | .p211 => 2
  | .p1111 => 4

def sgnExp : Partition4 → ℕ
  | .p4 => 5
  | .p31 => 4
  | .p22 => 6
  | .p211 => 3
  | .p1111 => 0

def ci (σ : G4) : Partition4 :=
  if σ.support.card = 0 then .p1111
  else if σ.support.card = 2 then .p211
  else if σ.support.card = 3 then .p31
  else if σ * σ = 1 then .p22
  else .p4

def fixOf : Partition4 → ℚ
  | .p4 => 0
  | .p31 => 1
  | .p22 => 0
  | .p211 => 2
  | .p1111 => 4

def fix2Of : Partition4 → ℚ
  | .p4 => 0
  | .p31 => 1
  | .p22 => 4
  | .p211 => 4
  | .p1111 => 4

def sgnOf : Partition4 → ℚ
  | .p4 => -1
  | .p31 => 1
  | .p22 => 1
  | .p211 => -1
  | .p1111 => 1

def csize : Partition4 → ℕ
  | .p4 => 6
  | .p31 => 8
  | .p22 => 3
  | .p211 => 6
  | .p1111 => 1

def chi : Partition4 → Partition4 → ℚ
  | .p4, _ => 1
  | .p31, .p4 => -1
  | .p31, .p31 => 0
  | .p31, .p22 => -1
  | .p31, .p211 => 1
  | .p31, .p1111 => 3
  | .p22, .p4 => 0
  | .p22, .p31 => -1
  | .p22, .p22 => 2
  | .p22, .p211 => 0
  | .p22, .p1111 => 2
  | .p211, .p4 => 1
  | .p211, .p31 => 0
  | .p211, .p22 => -1
  | .p211, .p211 => -1
  | .p211, .p1111 => 3
  | .p1111, .p4 => -1
  | .p1111, .p31 => 1
  | .p1111, .p22 => 1
  | .p1111, .p211 => -1
  | .p1111, .p1111 => 1

noncomputable def psOf : Partition4 → MvPolynomial (Fin 4) ℚ
  | .p4 => psum (Fin 4) ℚ 4
  | .p31 => psum (Fin 4) ℚ 3 * psum (Fin 4) ℚ 1
  | .p22 => psum (Fin 4) ℚ 2 * psum (Fin 4) ℚ 2
  | .p211 => psum (Fin 4) ℚ 2 * (psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 1)
  | .p1111 => psum (Fin 4) ℚ 1 * (psum (Fin 4) ℚ 1 * (psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 1))

theorem card_FF : Fintype.card (Fin 2 × Fin 2) = 4 := by
  rw [Fintype.card_prod, Fintype.card_fin]

theorem ctOf_sum (d : Partition4) : (ctOf d).sum = ctSum d := by
  cases d <;> decide

theorem ctOf_exp (d : Partition4) : (ctOf d).sum + Multiset.card (ctOf d) = sgnExp d := by
  cases d <;> decide

theorem fixN_eq (d : Partition4) : 4 - ctSum d = fixN d := by
  cases d <;> rfl

theorem ms_classify (m : Multiset ℕ) (hs : m.sum ≤ 4) (h2 : ∀ a ∈ m, 2 ≤ a) :
    ∃ c, m = ctOf c := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨.p1111, rfl⟩
  | cons a s ih =>
    rw [Multiset.sum_cons] at hs
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    obtain ⟨c, rfl⟩ := ih (by omega) (fun b hb => h2 b (Multiset.mem_cons_of_mem hb))
    rw [ctOf_sum] at hs
    cases c with
    | p4 =>
      exfalso
      have e : ctSum .p4 = 4 := rfl
      omega
    | p31 =>
      exfalso
      have e : ctSum .p31 = 3 := rfl
      omega
    | p22 =>
      exfalso
      have e : ctSum .p22 = 4 := rfl
      omega
    | p211 =>
      have e : ctSum .p211 = 2 := rfl
      obtain rfl : a = 2 := by omega
      exact ⟨.p22, rfl⟩
    | p1111 =>
      have e : ctSum .p1111 = 0 := rfl
      rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl
      · exact ⟨.p211, rfl⟩
      · exact ⟨.p31, rfl⟩
      · exact ⟨.p4, rfl⟩

theorem ct_classify (σ : G4) : ∃ c, σ.cycleType = ctOf c := by
  apply ms_classify
  · have h := Equiv.Perm.sum_cycleType_le σ
    rwa [card_FF] at h
  · exact fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha

theorem ci_of_ct (σ : G4) (c : Partition4) (h : σ.cycleType = ctOf c) : ci σ = c := by
  have hs : σ.support.card = ctSum c := by
    rw [← Equiv.Perm.sum_cycleType, h, ctOf_sum]
  have hsq : σ * σ = 1 ↔ (ctOf c).lcm ∣ 2 := by
    rw [← h, Equiv.Perm.lcm_cycleType, orderOf_dvd_iff_pow_eq_one, pow_two]
  cases c with
  | p4 =>
    have h2 : ¬ σ * σ = 1 := by rw [hsq]; decide
    simp [ci, hs, ctSum, h2]
  | p31 => simp [ci, hs, ctSum]
  | p22 =>
    have h2 : σ * σ = 1 := by rw [hsq]; decide
    simp [ci, hs, ctSum, h2]
  | p211 => simp [ci, hs, ctSum]
  | p1111 => simp [ci, hs, ctSum]

theorem ctOf_inj {c d : Partition4} (h : ctOf c = ctOf d) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

theorem ct_ci (σ : G4) (c : Partition4) : ci σ = c ↔ σ.cycleType = ctOf c := by
  obtain ⟨d, hd⟩ := ct_classify σ
  rw [ci_of_ct σ d hd, hd]
  exact ⟨congrArg ctOf, ctOf_inj⟩

theorem card_ci (c : Partition4) :
    (Finset.univ.filter fun σ : G4 => ci σ = c).card = csize c := by
  rw [Finset.filter_congr (fun σ _ => ct_ci σ c), Equiv.Perm.card_of_cycleType, card_FF]
  cases c <;> decide

theorem sumP4 {M : Type} [AddCommMonoid M] (F : Partition4 → M) :
    ∑ j, F j = F .p4 + F .p31 + F .p22 + F .p211 + F .p1111 := by
  show (({Partition4.p4, Partition4.p31, Partition4.p22, Partition4.p211, Partition4.p1111} :
    Finset Partition4).sum F) = _
  simp [add_assoc]

theorem classSum {M : Type} [AddCommMonoid M] (Φ : Partition4 → M) :
    ∑ σ : G4, Φ (ci σ) =
      6 • Φ .p4 + 8 • Φ .p31 + 3 • Φ .p22 + 6 • Φ .p211 + 1 • Φ .p1111 := by
  rw [← Finset.sum_fiberwise' Finset.univ ci Φ]
  simp only [Finset.sum_const, card_ci, sumP4, csize]

theorem cardG4 {inst : Fintype G4} : @Fintype.card G4 inst = 24 := by
  rw [← @Nat.card_eq_fintype_card _ inst]
  clear inst
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_FF]
  all_goals rfl

theorem fix_eq (σ : G4) : fixedPoints σ = 4 - (σ.support.card : ℚ) := by
  unfold fixedPoints
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (fun x => σ x = x)
  have hs : σ.support = Finset.univ.filter fun x => ¬ σ x = x := by
    ext x
    simp [Equiv.Perm.mem_support]
  rw [Finset.card_univ, card_FF] at h
  rw [hs]
  have h' : ((Finset.univ.filter fun x => σ x = x).card : ℚ) +
      ((Finset.univ.filter fun x => ¬ σ x = x).card : ℚ) = 4 := by exact_mod_cast h
  linarith

theorem fix_one : fixedPoints (1 : G4) = 4 := by
  rw [fix_eq, Equiv.Perm.support_one, Finset.card_empty]
  norm_num

theorem fix_val (σ : G4) (d : Partition4) (hd : σ.cycleType = ctOf d) :
    fixedPoints σ = fixOf d := by
  have hs : σ.support.card = ctSum d := by
    rw [← Equiv.Perm.sum_cycleType, hd, ctOf_sum]
  rw [fix_eq, hs]
  cases d <;> norm_num [ctSum, fixOf]

theorem fix2_val (σ : G4) (d : Partition4) (hd : σ.cycleType = ctOf d) :
    fixedPoints (σ * σ) = fix2Of d := by
  have hsq : σ * σ = 1 ↔ (ctOf d).lcm ∣ 2 := by
    rw [← hd, Equiv.Perm.lcm_cycleType, orderOf_dvd_iff_pow_eq_one, pow_two]
  have hs : σ.support.card = ctSum d := by
    rw [← Equiv.Perm.sum_cycleType, hd, ctOf_sum]
  cases d with
  | p4 =>
    have hcyc : σ.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp ((congrArg Multiset.card hd).trans (by decide))
    have huniv : σ.support = Finset.univ :=
      Finset.eq_univ_of_card _ (hs.trans card_FF.symm)
    have hne : ¬ σ * σ = 1 := by rw [hsq]; decide
    have hfix : ∀ x, ¬ (σ * σ) x = x := by
      intro x hx
      apply hne
      rw [← pow_two]
      refine hcyc.pow_eq_one_iff.mpr ⟨x, ?_, by rw [pow_two]; exact hx⟩
      rw [← Equiv.Perm.mem_support, huniv]
      exact Finset.mem_univ x
    unfold fixedPoints
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => hfix x)]
    simp [fix2Of]
  | p31 =>
    have h3 : σ ^ 3 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType, hd]
      decide
    have hinv : σ * σ = σ⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_three']; exact h3)
    rw [hinv, fix_eq, Equiv.Perm.support_inv, hs]
    norm_num [ctSum, fix2Of]
  | p22 => simp only [hsq.mpr (by decide), fix_one, fix2Of]
  | p211 => simp only [hsq.mpr (by decide), fix_one, fix2Of]
  | p1111 => simp only [hsq.mpr (by decide), fix_one, fix2Of]

theorem sign_val (σ : G4) (d : Partition4) (hd : σ.cycleType = ctOf d) :
    ((Equiv.Perm.sign σ : ℤ) : ℚ) = sgnOf d := by
  rw [Equiv.Perm.sign_of_cycleType, hd, ctOf_exp]
  cases d <;> norm_num [sgnExp, sgnOf]

theorem ps_val (σ : G4) (d : Partition4) (hd : σ.cycleType = ctOf d) :
    psumPart (Fin 4) ℚ σ.partition = psOf d := by
  have hs : σ.support.card = ctSum d := by
    rw [← Equiv.Perm.sum_cycleType, hd, ctOf_sum]
  unfold psumPart
  rw [Equiv.Perm.parts_partition, hd, hs, card_FF, fixN_eq]
  cases d <;> simp only [ctOf, fixN, psOf, Multiset.insert_eq_cons, Multiset.replicate_zero,
    Multiset.replicate_succ, Multiset.map_add, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_add, Multiset.prod_cons, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton] <;> ring

theorem ps_ci (σ : G4) : psumPart (Fin 4) ℚ σ.partition = psOf (ci σ) := by
  obtain ⟨d, hd⟩ := ct_classify σ
  rw [ci_of_ct σ d hd]
  exact ps_val σ d hd

theorem chi_eq (ν : Partition4) (σ : G4) : irredChar4 ν σ = chi ν (ci σ) := by
  obtain ⟨d, hd⟩ := ct_classify σ
  rw [ci_of_ct σ d hd]
  have h1 := fix_val σ d hd
  have h2 := fix2_val σ d hd
  have h3 := sign_val σ d hd
  cases ν <;> simp only [irredChar4, h1, h2, h3] <;> cases d <;>
    norm_num [fixOf, fix2Of, sgnOf, chi]

theorem ci_inv (σ : G4) : ci σ⁻¹ = ci σ := by
  obtain ⟨d, hd⟩ := ct_classify σ
  rw [ci_of_ct σ d hd, ci_of_ct σ⁻¹ d (by rw [Equiv.Perm.cycleType_inv, hd])]

theorem ci_conj (x g : G4) : ci (x * g * x⁻¹) = ci g := by
  obtain ⟨d, hd⟩ := ct_classify g
  rw [ci_of_ct g d hd, ci_of_ct (x * g * x⁻¹) d (by rw [Equiv.Perm.cycleType_conj, hd])]

theorem isConj_of_ci {σ τ : G4} (h : ci σ = ci τ) : IsConj σ τ := by
  obtain ⟨d, hd⟩ := ct_classify σ
  obtain ⟨e, he⟩ := ct_classify τ
  rw [ci_of_ct σ d hd, ci_of_ct τ e he] at h
  rw [Equiv.Perm.isConj_iff_cycleType_eq, hd, he, h]

theorem chi_class (ν : Partition4) :
    ∀ x g : G4, irredChar4 ν (x * g * x⁻¹) = irredChar4 ν g := by
  intro x g
  rw [chi_eq, chi_eq, ci_conj]

/-! Part 4: orthogonality -/

theorem orth (ν₁ ν₂ : Partition4) :
    charInner G4 (irredChar4 ν₁) (irredChar4 ν₂) = if ν₁ = ν₂ then 1 else 0 := by
  unfold charInner
  rw [cardG4]
  simp only [chi_eq, ci_inv]
  rw [classSum (fun c => chi ν₁ c * chi ν₂ c)]
  cases ν₁ <;> cases ν₂ <;> norm_num [chi] <;> decide

/-! Part 5: Frobenius images of the irreducible characters -/

theorem frob24 (χ : G4 → ℚ) :
    (24 : MvPolynomial (Fin 4) ℚ) * frobeniusChar 4 χ =
      ∑ σ : G4, C (χ σ) * psumPart (Fin 4) ℚ σ.partition := by
  unfold frobeniusChar
  have h : ((Nat.factorial (Fintype.card (Fin 2 × Fin 2)) : ℚ))⁻¹ = 24⁻¹ := by
    simp only [card_FF, show Nat.factorial 4 = 24 from rfl, Nat.cast_ofNat]
  have h24 : (24 : MvPolynomial (Fin 4) ℚ) * C (24⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat (C : ℚ →+* MvPolynomial (Fin 4) ℚ) 24, ← map_mul]
    norm_num
  rw [h, smul_eq_C_mul, ← mul_assoc, h24, one_mul]

theorem frob_class (Φ : Partition4 → ℚ) :
    (24 : MvPolynomial (Fin 4) ℚ) * frobeniusChar 4 (fun σ : G4 => Φ (ci σ)) =
      6 • (C (Φ .p4) * psOf .p4) + 8 • (C (Φ .p31) * psOf .p31) +
      3 • (C (Φ .p22) * psOf .p22) + 6 • (C (Φ .p211) * psOf .p211) +
      1 • (C (Φ .p1111) * psOf .p1111) := by
  rw [frob24]
  simp only [ps_ci]
  exact classSum (fun c => C (Φ c) * psOf c)

theorem frob_schur (ν : Partition4) : frobeniusChar 4 (irredChar4 ν) = schur4 ν := by
  have hfun : irredChar4 ν = fun σ => chi ν (ci σ) := funext fun σ => chi_eq ν σ
  apply mul_left_cancel₀ (show (24 : MvPolynomial (Fin 4) ℚ) ≠ 0 by norm_num)
  rw [hfun, frob_class]
  obtain ⟨I1, I2, I3, I4⟩ := hsymm_formulas 4
  have E5 := e4_formula
  cases ν <;> simp only [chi, psOf, schur4, map_one, map_zero, map_neg, map_ofNat,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
  · linear_combination -I4
  · linear_combination I4 - 4 * hsymm (Fin 4) ℚ 1 * I3 -
      4 * (psum (Fin 4) ℚ 1 ^ 3 + 3 * psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 2 +
        2 * psum (Fin 4) ℚ 3) * I1
  · linear_combination -6 * (2 * hsymm (Fin 4) ℚ 2 + (psum (Fin 4) ℚ 1 ^ 2 + psum (Fin 4) ℚ 2)) *
      I2 + 4 * hsymm (Fin 4) ℚ 1 * I3 +
      4 * (psum (Fin 4) ℚ 1 ^ 3 + 3 * psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 2 +
        2 * psum (Fin 4) ℚ 3) * I1
  · linear_combination (-12 * hsymm (Fin 4) ℚ 1 ^ 2 +
      6 * (2 * hsymm (Fin 4) ℚ 2 + (psum (Fin 4) ℚ 1 ^ 2 + psum (Fin 4) ℚ 2))) * I2 +
      (-12 * (psum (Fin 4) ℚ 1 ^ 2 + psum (Fin 4) ℚ 2) * (hsymm (Fin 4) ℚ 1 + psum (Fin 4) ℚ 1) +
        4 * (psum (Fin 4) ℚ 1 ^ 3 + 3 * psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 2 +
          2 * psum (Fin 4) ℚ 3)) * I1 +
      4 * hsymm (Fin 4) ℚ 1 * I3 - I4
  · linear_combination -E5

/-! Part 6: expansion of class functions -/

open Classical in
noncomputable def classRep (f : G4 → ℚ) (c : Partition4) : ℚ :=
  if h : ∃ τ : G4, ci τ = c then f h.choose else 0

theorem classRep_spec (f : G4 → ℚ) (hf : ∀ x g, f (x * g * x⁻¹) = f g) (σ : G4) :
    f σ = classRep f (ci σ) := by
  have h : ∃ τ : G4, ci τ = ci σ := ⟨σ, rfl⟩
  unfold classRep
  rw [dif_pos h]
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_of_ci h.choose_spec)
  calc f σ = f (c * h.choose * c⁻¹) := by rw [hc]
    _ = f h.choose := hf c h.choose

theorem inner_class (f : G4 → ℚ) (hf : ∀ x g, f (x * g * x⁻¹) = f g) (ν : Partition4) :
    charInner G4 f (irredChar4 ν) = (24 : ℚ)⁻¹ * (6 * (classRep f .p4 * chi ν .p4) +
      8 * (classRep f .p31 * chi ν .p31) + 3 * (classRep f .p22 * chi ν .p22) +
      6 * (classRep f .p211 * chi ν .p211) + 1 * (classRep f .p1111 * chi ν .p1111)) := by
  unfold charInner
  rw [cardG4]
  simp only [chi_eq, ci_inv, classRep_spec f hf]
  rw [classSum (fun c => classRep f c * chi ν c)]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]

theorem class_expand (f : G4 → ℚ) (hf : ∀ x g, f (x * g * x⁻¹) = f g) (σ : G4) :
    f σ = ∑ ν, charInner G4 f (irredChar4 ν) * irredChar4 ν σ := by
  simp only [inner_class f hf, chi_eq]
  rw [classRep_spec f hf σ, sumP4]
  generalize ci σ = c
  cases c <;> simp only [chi] <;> ring

theorem frob_expand (f : G4 → ℚ) (hf : ∀ x g, f (x * g * x⁻¹) = f g) :
    frobeniusChar 4 f = ∑ ν, charInner G4 f (irredChar4 ν) • schur4 ν := by
  have hfun : f = fun σ => ∑ ν, charInner G4 f (irredChar4 ν) * irredChar4 ν σ :=
    funext (class_expand f hf)
  conv_lhs => rw [hfun]
  rw [frob_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  show frobeniusChar 4 (fun σ => charInner G4 f (irredChar4 ν) * irredChar4 ν σ) = _
  rw [frob_smul, frob_schur]

/-! Part 7: the wreath subgroup of order eight and the plethysm -/

theorem card_perm2 : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  simp [Fintype.card_perm, Nat.factorial]

theorem one_ne_swap2 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
  decide

theorem univ_perm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  symm
  exact Finset.eq_univ_of_card _ ((Finset.card_pair one_ne_swap2).trans card_perm2.symm)

theorem sum_perm2 {M : Type} [AddCommMonoid M] (F : Equiv.Perm (Fin 2) → M) :
    ∑ x, F x = F 1 + F (Equiv.swap 0 1) := by
  rw [univ_perm2, Finset.sum_pair one_ne_swap2]

def tw (b c : Equiv.Perm (Fin 2)) : Fin 2 → Equiv.Perm (Fin 2) :=
  (piFinTwoEquiv fun _ => Equiv.Perm (Fin 2)).symm (b, c)

theorem sum_fun2 {M : Type} [AddCommMonoid M] (F : (Fin 2 → Equiv.Perm (Fin 2)) → M) :
    ∑ f, F f = ∑ b, ∑ c, F (tw b c) := by
  rw [← (piFinTwoEquiv fun _ => Equiv.Perm (Fin 2)).symm.sum_comp F, Fintype.sum_prod_type]
  all_goals rfl

theorem w1 : ci (wMap 2 2 (1, tw 1 1)) = .p1111 := by decide +kernel
theorem w2 : ci (wMap 2 2 (1, tw 1 (Equiv.swap 0 1))) = .p211 := by decide +kernel
theorem w3 : ci (wMap 2 2 (1, tw (Equiv.swap 0 1) 1)) = .p211 := by decide +kernel
theorem w4 : ci (wMap 2 2 (1, tw (Equiv.swap 0 1) (Equiv.swap 0 1))) = .p22 := by
  decide +kernel
theorem w5 : ci (wMap 2 2 (Equiv.swap 0 1, tw 1 1)) = .p22 := by decide +kernel
theorem w6 : ci (wMap 2 2 (Equiv.swap 0 1, tw 1 (Equiv.swap 0 1))) = .p4 := by decide +kernel
theorem w7 : ci (wMap 2 2 (Equiv.swap 0 1, tw (Equiv.swap 0 1) 1)) = .p4 := by decide +kernel
theorem w8 : ci (wMap 2 2 (Equiv.swap 0 1, tw (Equiv.swap 0 1) (Equiv.swap 0 1))) = .p22 := by
  decide +kernel

theorem Hsum {M : Type} [AddCommMonoid M] (Φ : Partition4 → M) :
    ∑ p : Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 2)), Φ (ci (wMap 2 2 p)) =
      2 • Φ .p4 + 3 • Φ .p22 + 2 • Φ .p211 + 1 • Φ .p1111 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_fun2, sum_perm2, w1, w2, w3, w4, w5, w6, w7, w8]
  abel

theorem sum_wreath22 {inst : Fintype (wreathSubgroup 2 2)} (f : G4 → ℚ) :
    @Finset.sum (wreathSubgroup 2 2) ℚ _ (@Finset.univ _ inst) (fun h => f h) =
      ∑ p : Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 2)), f (wMap 2 2 p) :=
  (Fintype.sum_equiv (wEquiv 2 2 (by norm_num)) (fun p => f (wMap 2 2 p)) (fun h => f h)
    fun _ => rfl).symm

theorem natcard_w22 : Nat.card (wreathSubgroup 2 2) = 8 := by
  haveI := Fintype.ofFinite (wreathSubgroup 2 2)
  rw [Nat.card_eq_fintype_card, wreath_card 2 2 (by norm_num)]
  all_goals rfl

theorem ind_one : indChar (wreathSubgroup 2 2) (fun _ : G4 => (1 : ℚ)) 1 = 3 := by
  rw [indChar_eq, natcard_w22]
  have hmem : ∀ x : G4, x⁻¹ * 1 * x ∈ wreathSubgroup 2 2 := fun x => by
    rw [mul_one, inv_mul_cancel]
    exact (wreathSubgroup 2 2).one_mem
  simp only [hmem, if_true]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [cardG4]
  norm_num

theorem ind_mult (ν : Partition4) :
    charInner G4 (indChar (wreathSubgroup 2 2) (fun _ : G4 => (1 : ℚ))) (irredChar4 ν) =
      if ν = .p4 ∨ ν = .p22 then 1 else 0 := by
  letI F : Fintype (wreathSubgroup 2 2) := Fintype.ofFinite _
  rw [frob_recip (wreathSubgroup 2 2) (fun _ => 1) (F := F) (irredChar4 ν) (chi_class ν),
    ← @Nat.card_eq_fintype_card _ F, natcard_w22,
    sum_wreath22 (inst := F) (fun g => 1 * irredChar4 ν g⁻¹)]
  simp only [one_mul, chi_eq, ci_inv]
  rw [Hsum (chi ν)]
  cases ν <;> norm_num [chi] <;> decide

theorem hB : aeval (fun i : Fin 4 => (X i : MvPolynomial (Fin 4) ℚ) ^ 2) (hsymm (Fin 4) ℚ 2) =
    ∑ s : Sym (Fin 4) 2, ((s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod) ^ 2 := by
  unfold hsymm
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_pow]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [aeval_X]

theorem Q1 : 2 * plethysmH2H2 = hsymm (Fin 4) ℚ 2 ^ 2 +
    aeval (fun i : Fin 4 => (X i : MvPolynomial (Fin 4) ℚ) ^ 2) (hsymm (Fin 4) ℚ 2) := by
  rw [hB]
  unfold plethysmH2H2
  rw [← map_ofNat (aeval (R := ℚ) (fun s : Sym (Fin 4) 2 =>
      ((s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod))) 2, ← map_mul, h2_general]
  simp only [map_add, map_pow, psum, map_sum, aeval_X, pow_one]
  all_goals rfl

theorem Q2 : 2 * aeval (fun i : Fin 4 => (X i : MvPolynomial (Fin 4) ℚ) ^ 2) (hsymm (Fin 4) ℚ 2) =
    psum (Fin 4) ℚ 2 ^ 2 + psum (Fin 4) ℚ 4 := by
  rw [← map_ofNat (aeval (R := ℚ) (fun i : Fin 4 => (X i : MvPolynomial (Fin 4) ℚ) ^ 2)) 2, ← map_mul,
    (hsymm_formulas 4).2.1]
  simp only [map_add, map_pow, psum, map_sum, aeval_X, Fin.sum_univ_four]
  ring

theorem pleth_eq : plethysmH2H2 = schur4 .p4 + schur4 .p22 := by
  apply mul_left_cancel₀ (show (24 : MvPolynomial (Fin 4) ℚ) ≠ 0 by norm_num)
  obtain ⟨I1, I2, I3, I4⟩ := hsymm_formulas 4
  have q1 := Q1
  have q2 := Q2
  simp only [schur4]
  linear_combination 12 * q1 + 6 * q2 - I4 -
    3 * (2 * hsymm (Fin 4) ℚ 2 + (psum (Fin 4) ℚ 1 ^ 2 + psum (Fin 4) ℚ 2)) * I2 +
    4 * hsymm (Fin 4) ℚ 1 * I3 +
    4 * (psum (Fin 4) ℚ 1 ^ 3 + 3 * psum (Fin 4) ℚ 1 * psum (Fin 4) ℚ 2 +
      2 * psum (Fin 4) ℚ 3) * I1

theorem frob_ind :
    frobeniusChar 4 (indChar (wreathSubgroup 2 2) (fun _ : G4 => (1 : ℚ))) = plethysmH2H2 := by
  rw [frob_expand (indChar (wreathSubgroup 2 2) (fun _ : G4 => (1 : ℚ)))
    (ind_class (wreathSubgroup 2 2) (fun _ : G4 => (1 : ℚ))), pleth_eq, sumP4]
  simp only [ind_mult]
  simp

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_224359.main := by
  refine ⟨fun m n hm => Sol.wreath_card m n hm,
    fun G _ _ H ψ => ⟨Sol.ind_class H ψ, fun χ hχ => Sol.frob_recip H ψ χ hχ⟩,
    fun α _ _ k χ₁ χ₂ c => ⟨Sol.frob_add k χ₁ χ₂, Sol.frob_smul k χ₁ c⟩,
    Sol.orth, Sol.frob_schur,
    fun f hf => ⟨Sol.class_expand f hf, Sol.frob_expand f hf⟩,
    Sol.frob_ind, Sol.ind_mult, Sol.pleth_eq, Sol.ind_one⟩
