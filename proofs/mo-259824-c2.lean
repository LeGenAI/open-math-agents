import OMAStatements.S_mo_259824_c2

namespace OMA.S_mo_259824_c2

open Equiv Equiv.Perm
open Function (minimalPeriod)
open scoped Pointwise

section Periods

variable {X : Type}

lemma period_dvd_iff (g : Perm X) (x : X) (k : ℕ) :
    minimalPeriod g x ∣ k ↔ (g ^ k) x = x :=
  (Function.isPeriodicPt_iff_minimalPeriod_dvd (f := ⇑g) (x := x) (n := k)).symm

lemma period_one_iff (g : Perm X) (x : X) :
    minimalPeriod g x = 1 ↔ g x = x :=
  Function.minimalPeriod_eq_one_iff_isFixedPt

variable [Fintype X] [DecidableEq X]

lemma period_on_factor {g u : Perm X} (hu : u ∈ g.cycleFactorsFinset)
    {x : X} (hx : x ∈ u.support) :
    minimalPeriod g x = u.support.card := by
  apply Nat.dvd_right_iff_eq.mp
  intro k
  rw [period_dvd_iff]
  exact (isCycleOn_support_of_mem_cycleFactorsFinset hu).pow_apply_eq hx

lemma period_factor {g : Perm X} {x : X} {d : ℕ} (hd : d ≠ 1)
    (hx : minimalPeriod g x = d) :
    g.cycleOf x ∈ g.cycleFactorsFinset ∧ d = (g.cycleOf x).support.card := by
  have h : g x ≠ x := fun he => hd (hx.symm.trans ((period_one_iff g x).mpr he))
  have hm : g.cycleOf x ∈ g.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)
  have hs : x ∈ (g.cycleOf x).support := by
    rw [mem_support, cycleOf_apply_self]
    exact h
  exact ⟨hm, hx.symm.trans (period_on_factor hm hs)⟩

lemma factor_fiber {g u : Perm X} {d : ℕ} (hu : u ∈ g.cycleFactorsFinset)
    (hd : d = u.support.card) :
    (Finset.univ.filter fun x => minimalPeriod g x = d).filter
      (fun x => g.cycleOf x = u) = u.support := by
  apply Finset.ext
  intro x
  rw [Finset.mem_filter, Finset.mem_filter_univ]
  constructor
  · rintro ⟨_, h⟩
    exact (eq_cycleOf_of_mem_cycleFactorsFinset_iff g u hu x).mp h.symm
  · intro h
    exact ⟨(period_on_factor hu h).trans hd.symm, (cycle_is_cycleOf h hu).symm⟩

lemma count_factors (g : Perm X) (d : ℕ) :
    g.cycleType.count d =
      (g.cycleFactorsFinset.filter fun u => d = u.support.card).card := by
  rw [cycleType_def, Multiset.count_map] <;> rfl

lemma moved_period_card (g : Perm X) {d : ℕ} (hd : d ≠ 1) :
    (Finset.univ.filter fun x => minimalPeriod g x = d).card =
      g.cycleType.count d * d := by
  let s := Finset.univ.filter fun x => minimalPeriod g x = d
  let t := g.cycleFactorsFinset.filter fun u => d = u.support.card
  have h : Set.MapsTo g.cycleOf (s : Set X) (t : Set (Perm X)) := by
    intro x hx
    change x ∈ Finset.univ.filter (fun y => minimalPeriod g y = d) at hx
    change g.cycleOf x ∈ g.cycleFactorsFinset.filter (fun u => d = u.support.card)
    exact Finset.mem_filter.mpr (period_factor hd (Finset.mem_filter.mp hx).2)
  rw [count_factors]
  change s.card = t.card * d
  rw [Finset.card_eq_sum_card_fiberwise h]
  apply Finset.sum_const_nat
  intro u hu
  obtain ⟨hu, he⟩ := Finset.mem_filter.mp hu
  exact (congrArg Finset.card (factor_fiber hu he)).trans he.symm

lemma fixed_period_card (g : Perm X) :
    (Finset.univ.filter fun x => minimalPeriod g x = 1).card =
      g.partition.parts.count 1 := by
  have h : (Finset.univ.filter fun x => minimalPeriod g x = 1) = g.supportᶜ := by
    apply Finset.ext
    intro x
    rw [Finset.mem_filter_univ, period_one_iff, Finset.mem_compl, notMem_support]
  have ho : 1 ∉ g.cycleType := fun hm => (Nat.lt_irrefl 1) (one_lt_of_mem_cycleType hm)
  rw [h, Finset.card_compl, parts_partition, Multiset.count_add,
    Multiset.count_eq_zero_of_notMem ho, Multiset.count_replicate_self, zero_add]

-- A cycle of length d contributes precisely d points of least period d.
lemma period_card (g : Perm X) (d : ℕ) :
    Nat.card {x : X // minimalPeriod g x = d} = g.partition.parts.count d * d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (p := fun x => minimalPeriod g x = d)
    (Finset.univ.filter fun x => minimalPeriod g x = d) (fun x => Finset.mem_filter_univ x)]
  by_cases hd : d = 1
  · subst d
    rw [mul_one, fixed_period_card]
  · rw [moved_period_card g hd, parts_partition, Multiset.count_add,
      Multiset.count_replicate, if_neg (Ne.symm hd), add_zero]

lemma period_prime_power {p a b : ℕ} (hp : p.Prime) (g : Perm X)
    (hc : Fintype.card X = p ^ a) (ho : orderOf g ∣ p ^ b) (x : X) :
    minimalPeriod g x ∣ p ^ a := by
  have hd : minimalPeriod g x ∣ p ^ b := by
    rw [period_dvd_iff, orderOf_dvd_iff_pow_eq_one.mp ho, one_apply]
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hl : minimalPeriod g x ≤ Fintype.card X := Function.minimalPeriod_le_card
  rw [hj, hc] at hl
  rw [hj]
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hl)

lemma power_part {d p a : ℕ} (hp : p.Prime) (hd : d ∣ p ^ a) :
    p ^ d.factorization p = d := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact Nat.ordProj_self_pow hp

lemma power_exp_le {d p a : ℕ} (hp : p.Prime) (hd : d ∣ p ^ a) :
    d.factorization p ≤ a := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [hp.factorization_pow, Finsupp.single_eq_same]
  exact hj

lemma power_exp_iff {d p a : ℕ} (hp : p.Prime) (hd : d ∣ p ^ a) (j : ℕ) :
    d.factorization p = j ↔ d = p ^ j := by
  constructor
  · intro h
    exact (power_part hp hd).symm.trans (congrArg (p ^ ·) h)
  · intro h
    rw [h, hp.factorization_pow, Finsupp.single_eq_same]

lemma local_mass {p a : ℕ} (hp : p.Prime) (g : Perm X)
    (hc : Fintype.card X = p ^ a) (h : ∀ x, minimalPeriod g x ∣ p ^ a) :
    ∑ j ∈ Finset.range (a + 1), g.partition.parts.count (p ^ j) * p ^ j = p ^ a := by
  let f := fun x : X => (minimalPeriod g x).factorization p
  have hm : Set.MapsTo f (↑(Finset.univ : Finset X)) (Finset.range (a + 1)) := by
    intro x _
    exact Finset.mem_range_succ_iff.mpr (power_exp_le hp (h x))
  calc
    _ = ∑ j ∈ Finset.range (a + 1), (Finset.univ.filter fun x => f x = j).card := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← period_card, Nat.card_eq_fintype_card]
      apply Fintype.card_of_subtype
      intro x
      rw [Finset.mem_filter_univ]
      exact power_exp_iff hp (h x) j
    _ = (Finset.univ : Finset X).card := (Finset.card_eq_sum_card_fiberwise hm).symm
    _ = p ^ a := hc

end Periods

section Arithmetic

variable {n : ℕ}

lemma divisor_product {d : ℕ} (hd : d ∈ n.divisors) :
    (∏ p : n.primeFactors, p.val ^ d.factorization p.val) = d := by
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  obtain ⟨h, hn⟩ := Nat.mem_divisors.mp hd
  rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ d.factorization p)]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hd0).symm
  symm
  apply Finset.prod_subset (Nat.primeFactors_mono h hn)
  intro p hp hpd
  have hnd : ¬p ∣ d := fun h' =>
    hpd ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors h' hd0)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

lemma powers_lcm (v : n.primeFactors → ℕ)
    (hv : ∀ p, v p ∣ p.val ^ n.factorization p.val) :
    Finset.univ.lcm v = ∏ p, v p := by
  apply Finset.lcm_eq_prod
  intro p _ q _ hne
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq := Nat.prime_of_mem_primeFactors q.property
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hv p)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp (hv q)
  change Nat.Coprime (v p) (v q)
  rw [hi, hj]
  exact Nat.coprime_pow_primes i j hp hq (fun h => hne (Subtype.ext h))

lemma product_part (v : n.primeFactors → ℕ)
    (hv : ∀ p, v p ∣ p.val ^ n.factorization p.val) (p : n.primeFactors) :
    p.val ^ (∏ q, v q).factorization p.val = v p := by
  have h0 : ∀ q ∈ Finset.univ, v q ≠ 0 := by
    intro q _
    exact ne_zero_of_dvd_ne_zero (Nat.ordProj_pos n q.val).ne' (hv q)
  rw [Nat.factorization_prod_apply h0, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · exact power_part (Nat.prime_of_mem_primeFactors p.property) (hv p)
  · intro q _ hqp
    have hq := Nat.prime_of_mem_primeFactors q.property
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp (hv q)
    rw [hj, hq.factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hqp (Subtype.ext h.symm)

lemma product_parts_iff (v : n.primeFactors → ℕ)
    (hv : ∀ p, v p ∣ p.val ^ n.factorization p.val) {d : ℕ} (hd : d ∈ n.divisors) :
    (∏ p, v p) = d ↔ ∀ p, v p = p.val ^ d.factorization p.val := by
  constructor
  · intro h p
    have he := product_part v hv p
    rw [h] at he
    exact he.symm
  · intro h
    refine Eq.trans ?_ (divisor_product hd)
    exact Finset.prod_congr rfl fun p _ => h p

end Arithmetic

section ProductAction

variable {ι X : Type} {Y : ι → Type} (g : Perm X) (f : ∀ i, Perm (Y i))
    (e : X ≃ (∀ i, Y i))

lemma coord_pow (he : ∀ x i, e (g x) i = f i (e x i)) (x : X) (i : ι) (m : ℕ) :
    e ((g ^ m) x) i = (f i ^ m) (e x i) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_apply, one_apply]
  | succ m ih => rw [pow_succ', pow_succ', mul_apply, mul_apply, he, ih]

lemma coord_period [Fintype ι] (he : ∀ x i, e (g x) i = f i (e x i)) (x : X) :
    minimalPeriod g x = Finset.univ.lcm (fun i => minimalPeriod (f i) (e x i)) := by
  apply Nat.dvd_right_iff_eq.mp
  intro m
  rw [period_dvd_iff, Finset.lcm_dvd_iff]
  constructor
  · intro h i _
    rw [period_dvd_iff, ← coord_pow g f e he, h]
  · intro h
    apply e.injective
    funext i
    rw [coord_pow g f e he]
    exact (period_dvd_iff _ _ _).mp (h i (Finset.mem_univ i))

end ProductAction

section ProductCounts

variable {n : ℕ} {Y : n.primeFactors → Type} (g : Perm (Fin n))
    (f : ∀ p, Perm (Y p)) (e : Fin n ≃ (∀ p, Y p))
    (he : ∀ x p, e (g x) p = f p (e x p))
    (hf : ∀ p x, minimalPeriod (f p) x ∣ p.val ^ n.factorization p.val)

include he hf

lemma prime_period (x : Fin n) :
    minimalPeriod g x = ∏ p, minimalPeriod (f p) (e x p) := by
  rw [coord_period g f e he]
  exact powers_lcm _ (fun p => hf p (e x p))

lemma period_product_card {d : ℕ} (hd : d ∈ n.divisors) :
    Nat.card {x : Fin n // minimalPeriod g x = d} =
      ∏ p, Nat.card {y : Y p // minimalPeriod (f p) y = p.val ^ d.factorization p.val} := by
  let A := fun (p : n.primeFactors) (y : Y p) =>
    minimalPeriod (f p) y = p.val ^ d.factorization p.val
  have h : ∀ x, minimalPeriod g x = d ↔ ∀ p, A p (e x p) := by
    intro x
    rw [prime_period g f e he hf]
    exact product_parts_iff _ (fun p => hf p (e x p)) hd
  let E : {x : Fin n // minimalPeriod g x = d} ≃ {y : ∀ p, Y p // ∀ p, A p (y p)} :=
    Equiv.subtypeEquiv (p := fun x => minimalPeriod g x = d)
      (q := fun y => ∀ p, A p (y p)) e h
  exact (Nat.card_congr (E.trans (Equiv.subtypePiEquivPi (p := A)))).trans Nat.card_pi

lemma product_count [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]
    {d : ℕ} (hd : d ∈ n.divisors) :
    g.partition.parts.count d =
      ∏ p, (f p).partition.parts.count (p.val ^ d.factorization p.val) := by
  apply Nat.mul_right_cancel (Nat.pos_of_mem_divisors hd)
  rw [← period_card, period_product_card g f e he hf hd]
  simp only [period_card, Finset.prod_mul_distrib, divisor_product hd]

lemma product_parts_dvd (hn : n ≠ 0) {d : ℕ} (hd : d ∈ g.partition.parts) : d ∣ n := by
  have hpos : 0 < Nat.card {x : Fin n // minimalPeriod g x = d} := by
    rw [period_card]
    exact Nat.mul_pos (Multiset.count_pos.mpr hd) (g.partition.parts_pos hd)
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  rw [← hx, prime_period g f e he hf]
  refine dvd_trans ?_ (dvd_of_eq (Nat.prod_primeFactors_coe_pow_factorization hn).symm)
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => hf p (e x p)

end ProductCounts

section Projection

variable {G P : Type} [Group G] [Group P] [Finite G] [Finite P]

lemma index_factorization (H : Subgroup G) (p : ℕ) :
    (Nat.card H).factorization p + H.index.factorization p =
      (Nat.card G).factorization p := by
  calc
    _ = (Nat.card H * H.index).factorization p := by
      rw [Nat.factorization_mul (Nat.card_pos (α := H)).ne'
        H.index_ne_zero_of_finite, Finsupp.add_apply]
    _ = _ := by rw [H.card_mul_index]

-- Projecting to a group of full p-part order preserves the p-part of the index.
lemma projection_index {p : ℕ} (hp : p.Prime) (H : Subgroup G)
    (π : G →* P) (hπ : Function.Surjective π)
    (hP : Nat.card P = p ^ (Nat.card G).factorization p) :
    (H.map π).index = p ^ H.index.factorization p := by
  have h₁ := index_factorization H p
  have h₂ := index_factorization (H.map π) p
  rw [hP, Nat.factorization_pow_self hp] at h₂
  have h₃ := (Nat.factorization_le_iff_dvd
    (Nat.card_pos (α := H.map π)).ne' (Nat.card_pos (α := H)).ne').mpr
    (H.card_map_dvd π) p
  have h₄ := (Nat.factorization_le_iff_dvd
    (H.map π).index_ne_zero_of_finite H.index_ne_zero_of_finite).mpr
    (H.index_map_dvd hπ) p
  have he : (H.map π).index.factorization p = H.index.factorization p := by omega
  have hd : (H.map π).index ∣ p ^ (Nat.card G).factorization p :=
    (H.map π).index_dvd_card.trans (dvd_of_eq hP)
  exact (power_part hp hd).symm.trans (congrArg (p ^ ·) he)

end Projection

-- This is the inner product used in Sylow.directProductOfNormal.
abbrev SylowFamily (G : Type) [Group G] (p : ℕ) := ∀ Q : Sylow p G, Q

section SylowCoordinates

variable (G : Type) [Group G] [Finite G] [Group.IsNilpotent G]

lemma sylow_family_card {p : ℕ} (hp : p.Prime) :
    Nat.card (SylowFamily G p) = p ^ (Nat.card G).factorization p := by
  letI : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p G := default
  letI : Unique (Sylow p G) := Sylow.unique_of_normal Q (by infer_instance)
  exact (Nat.card_congr (Equiv.piUnique (fun R : Sylow p G => ↥R))).trans
    (Sylow.card_eq_multiplicity (default : Sylow p G))

set_option maxHeartbeats 400000 in
lemma sylow_projections {n : ℕ} (hd : n ∣ Nat.card G) :
    ∃ π : ∀ p : n.primeFactors, G →* SylowFamily G p.val,
      Function.Surjective (fun x => fun p => π p x) := by
  let E : G ≃* (∀ p : (Nat.card G).primeFactors, SylowFamily G p.val) :=
    (Sylow.directProductOfNormal (G := G) (by
      intro p hp Q
      infer_instance)).symm
  let i : n.primeFactors → (Nat.card G).primeFactors := fun p =>
    ⟨p.val, Nat.primeFactors_mono hd Nat.card_pos.ne' p.property⟩
  let π : ∀ p : n.primeFactors, G →* SylowFamily G p.val := fun p =>
    { toFun := fun x => E x (i p)
      map_one' := congrFun (map_one E) (i p)
      map_mul' := fun x y => congrFun (map_mul E x y) (i p) }
  refine ⟨π, ?_⟩
  intro y
  let z : ∀ q : (Nat.card G).primeFactors, SylowFamily G q.val :=
    fun q => if h : q.val ∈ n.primeFactors then y ⟨q.val, h⟩ else 1
  refine ⟨E.symm z, ?_⟩
  funext p
  change E (E.symm z) (i p) = y p
  rw [E.apply_symm_apply]
  simp only [z, i, dif_pos p.property]

end SylowCoordinates

section Cosets

variable {G : Type} [Group G] {ι : Type} {P : ι → Type} [∀ i, Group (P i)]
    (H : Subgroup G) (π : ∀ i, G →* P i)

def cosetCoords (x : G ⧸ H) (i : ι) : P i ⧸ H.map (π i) :=
  Quotient.map' (s₁ := QuotientGroup.leftRel H) (s₂ := QuotientGroup.leftRel (H.map (π i)))
    (π i) (fun a b hab => by
      apply QuotientGroup.leftRel_apply.mpr
      rw [← map_inv, ← map_mul]
      exact Subgroup.mem_map_of_mem _ (QuotientGroup.leftRel_apply.mp hab)) x

lemma cosetCoords_smul (g : G) (x : G ⧸ H) (i : ι) :
    cosetCoords H π (g • x) i = π i g • cosetCoords H π x i := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  change (↑(π i (g * a)) : P i ⧸ H.map (π i)) = ↑(π i g * π i a)
  rw [map_mul]

lemma cosetCoords_surjective (hπ : Function.Surjective (fun x => fun i => π i x)) :
    Function.Surjective (cosetCoords H π) := by
  intro y
  have h : ∀ i, ∃ z : P i, (z : P i ⧸ H.map (π i)) = y i :=
    fun i => QuotientGroup.mk_surjective (y i)
  choose z hz using h
  obtain ⟨x, hx⟩ := hπ z
  refine ⟨(x : G ⧸ H), ?_⟩
  funext i
  have hi : π i x = z i := congrFun hx i
  change (↑(π i x) : P i ⧸ H.map (π i)) = y i
  rw [hi]
  exact hz i

lemma onto_coordinate (hπ : Function.Surjective (fun x => fun i => π i x)) (i : ι) :
    Function.Surjective (π i) := by
  intro y
  obtain ⟨z, hz⟩ := Function.surjective_eval (β := P) i y
  obtain ⟨x, hx⟩ := hπ z
  exact ⟨x, (congrFun hx i).trans hz⟩

end Cosets

section CosetProduct

variable {n : ℕ} {G : Type} [Group G] [Finite G]
    {P : n.primeFactors → Type} [∀ p, Group (P p)] [∀ p, Finite (P p)]
    (H : Subgroup G) (π : ∀ p, G →* P p)

lemma coset_card (hH : H.index = n)
    (hπ : Function.Surjective (fun x => fun p => π p x))
    (hP : ∀ p, Nat.card (P p) = p.val ^ (Nat.card G).factorization p.val)
    (p : n.primeFactors) :
    Nat.card (P p ⧸ H.map (π p)) = p.val ^ n.factorization p.val := by
  rw [← Subgroup.index_eq_card, projection_index (Nat.prime_of_mem_primeFactors p.property)
    H (π p) (onto_coordinate π hπ p) (hP p), hH]

lemma coset_bijective (hn : n ≠ 0) (hH : H.index = n)
    (hπ : Function.Surjective (fun x => fun p => π p x))
    (hc : ∀ p, Nat.card (P p ⧸ H.map (π p)) = p.val ^ n.factorization p.val) :
    Function.Bijective (cosetCoords H π) := by
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨cosetCoords_surjective H π hπ, ?_⟩
  rw [← Subgroup.index_eq_card, hH, Nat.card_pi]
  exact (Nat.prod_primeFactors_coe_pow_factorization hn).trans
    (Finset.prod_congr rfl (fun p _ => (hc p).symm))

lemma coset_period {p : ℕ} (hp : p.Prime) {Q : Type} [Group Q] [Finite Q]
    (K : Subgroup Q) [Fintype (Q ⧸ K)] [DecidableEq (Q ⧸ K)] (g : Q)
    {a b : ℕ} (hc : Nat.card (Q ⧸ K) = p ^ a) (hq : Nat.card Q = p ^ b) (x : Q ⧸ K) :
    minimalPeriod (MulAction.toPermHom Q (Q ⧸ K) g) x ∣ p ^ a := by
  have h : g ^ (p ^ b) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans (dvd_of_eq hq))
  rw [Nat.card_eq_fintype_card] at hc
  refine period_prime_power (b := b) hp (MulAction.toPermHom Q (Q ⧸ K) g) hc ?_ x
  rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, h, map_one]

end CosetProduct

def HasCounts {n : ℕ} (g : Perm (Fin n)) : Prop :=
  ∃ c : ℕ → ℕ → ℕ,
    (∀ p ∈ n.primeFactors,
      ∑ j ∈ Finset.range (n.factorization p + 1), c p j * p ^ j = p ^ n.factorization p) ∧
    (∀ d ∈ n.divisors,
      g.partition.parts.count d = ∏ p ∈ n.primeFactors, c p (d.factorization p))

def Realizable {n : ℕ} (g : Perm (Fin n)) : Prop :=
  ∃ G : Subgroup (Perm (Fin n)),
    (∀ a b : Fin n, ∃ h ∈ G, h a = b) ∧ Group.IsNilpotent G ∧ g ∈ G

section Necessity

variable {n : ℕ} (g : Perm (Fin n))

lemma counts_of_coords {Y : n.primeFactors → Type}
    [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]
    (f : ∀ p, Perm (Y p)) (e : Fin n ≃ (∀ p, Y p))
    (he : ∀ x p, e (g x) p = f p (e x p))
    (hc : ∀ p, Fintype.card (Y p) = p.val ^ n.factorization p.val)
    (hf : ∀ p x, minimalPeriod (f p) x ∣ p.val ^ n.factorization p.val) :
    HasCounts g := by
  let c := fun p j : ℕ => if hp : p ∈ n.primeFactors then
    (f ⟨p, hp⟩).partition.parts.count (p ^ j) else 0
  refine ⟨c, ?_, ?_⟩
  · intro p hp
    simp only [c, dif_pos hp]
    exact local_mass (Nat.prime_of_mem_primeFactors hp) (f ⟨p, hp⟩)
      (hc ⟨p, hp⟩) (hf ⟨p, hp⟩)
  · intro d hd
    rw [product_count g f e he hf hd,
      ← Finset.prod_coe_sort n.primeFactors (fun p => c p (d.factorization p))]
    apply Finset.prod_congr rfl
    intro p _
    simp only [c, dif_pos p.property]

set_option maxHeartbeats 400000 in
lemma counts_of_quotient (hn : n ≠ 0) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (u : G) (w : (G ⧸ H) ≃ Fin n)
    (hw : ∀ x, w (u • x) = g (w x))
    {P : n.primeFactors → Type} [∀ p, Group (P p)] [∀ p, Finite (P p)]
    (π : ∀ p, G →* P p)
    (hπ : Function.Surjective (fun x => fun p => π p x))
    (hP : ∀ p, Nat.card (P p) = p.val ^ (Nat.card G).factorization p.val) :
    HasCounts g := by
  classical
  have hH : H.index = n := Nat.card_eq_of_equiv_fin w
  let Y : n.primeFactors → Type := fun p => P p ⧸ H.map (π p)
  letI : ∀ p, Fintype (Y p) := fun p => Fintype.ofFinite _
  let f := fun p => MulAction.toPermHom (P p) (Y p) (π p u)
  have hc := coset_card H π hH hπ hP
  let v := Equiv.ofBijective (cosetCoords H π) (coset_bijective H π hn hH hπ hc)
  refine counts_of_coords g (Y := Y) f (w.symm.trans v) ?_ ?_ ?_
  · intro x p
    obtain ⟨y, rfl⟩ := w.surjective x
    change cosetCoords H π (w.symm (g (w y))) p =
      π p u • cosetCoords H π (w.symm (w y)) p
    rw [← hw, w.symm_apply_apply, w.symm_apply_apply, cosetCoords_smul]
  · intro p
    rw [← Nat.card_eq_fintype_card]
    exact hc p
  · intro p x
    exact coset_period (Nat.prime_of_mem_primeFactors p.property)
      (H.map (π p)) (π p u) (hc p) (hP p) x

lemma counts_of_nilpotent (hn : n ≠ 0) {G : Type} [Group G] [Finite G]
    [Group.IsNilpotent G] (H : Subgroup G) (u : G) (w : (G ⧸ H) ≃ Fin n)
    (hw : ∀ x, w (u • x) = g (w x)) : HasCounts g := by
  have hH : H.index = n := Nat.card_eq_of_equiv_fin w
  have hd : n ∣ Nat.card G := hH ▸ H.index_dvd_card
  obtain ⟨π, hπ⟩ := sylow_projections G hd
  exact counts_of_quotient g hn H u w hw (P := fun p => SylowFamily G p.val) π hπ
    (fun p => sylow_family_card G (Nat.prime_of_mem_primeFactors p.property))

lemma necessity (hn : 0 < n) (h : Realizable g) : HasCounts g := by
  obtain ⟨G, ht, hG, hg⟩ := h
  letI : Group.IsNilpotent G := hG
  let a : Fin n := ⟨0, hn⟩
  have hs : Function.Surjective (MulAction.ofQuotientStabilizer G a) := by
    intro b
    obtain ⟨u, hu, hub⟩ := ht a b
    exact ⟨QuotientGroup.mk (⟨u, hu⟩ : G), hub⟩
  let w := Equiv.ofBijective (MulAction.ofQuotientStabilizer G a)
    ⟨MulAction.injective_ofQuotientStabilizer G a, hs⟩
  exact counts_of_nilpotent g hn.ne' (MulAction.stabilizer G a) (⟨g, hg⟩ : G) w
    (MulAction.ofQuotientStabilizer_smul G a (⟨g, hg⟩ : G))

end Necessity

section PrescribedCycles

-- The fixed points are omitted here because cycleType only records moved points.
def movedLengths (p a : ℕ) (c : ℕ → ℕ) : Multiset ℕ :=
  ∑ j ∈ (Finset.range (a + 1)).erase 0, Multiset.replicate (c j) (p ^ j)

variable {p a : ℕ} {c : ℕ → ℕ}

lemma moved_sum (hs : ∑ j ∈ Finset.range (a + 1), c j * p ^ j = p ^ a) :
    c 0 + (movedLengths p a c).sum = p ^ a := by
  have h0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ (fun j => c j * p ^ j) h0, pow_zero, mul_one] at hs
  change c 0 + Multiset.sumAddMonoidHom
    (∑ j ∈ (Finset.range (a + 1)).erase 0, Multiset.replicate (c j) (p ^ j)) = p ^ a
  rw [map_sum]
  simpa only [Multiset.coe_sumAddMonoidHom, Multiset.sum_replicate, Nat.nsmul_eq_mul] using hs

lemma moved_mem {d : ℕ} (hd : d ∈ movedLengths p a c) :
    ∃ j : ℕ, j ≠ 0 ∧ j ≤ a ∧ d = p ^ j := by
  unfold movedLengths at hd
  obtain ⟨j, hj, hm⟩ := Multiset.mem_sum.mp hd
  obtain ⟨h0, hj⟩ := Finset.mem_erase.mp hj
  exact ⟨j, h0, Finset.mem_range_succ_iff.mp hj, Multiset.eq_of_mem_replicate hm⟩

lemma moved_count (hp : p.Prime) {j : ℕ} (h0 : j ≠ 0) (hj : j ≤ a) :
    (movedLengths p a c).count (p ^ j) = c j := by
  have hm : j ∈ (Finset.range (a + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨h0, Finset.mem_range_succ_iff.mpr hj⟩
  rw [movedLengths, Multiset.count_sum', Finset.sum_eq_single_of_mem j hm]
  · exact Multiset.count_replicate_self _ _
  · intro k _ hk
    rw [Multiset.count_replicate, if_neg]
    exact fun h => hk (Nat.pow_right_injective hp.two_le h)

lemma prescribed_order (g : Perm (Fin (p ^ a))) (hg : g.cycleType = movedLengths p a c) :
    orderOf g ∣ p ^ a := by
  rw [← lcm_cycleType, hg, Multiset.lcm_dvd]
  intro d hd
  obtain ⟨j, _, hj, rfl⟩ := moved_mem hd
  exact pow_dvd_pow p hj

lemma prescribed_count (hp : p.Prime)
    (hs : ∑ j ∈ Finset.range (a + 1), c j * p ^ j = p ^ a)
    (g : Perm (Fin (p ^ a))) (hg : g.cycleType = movedLengths p a c)
    (j : ℕ) (hj : j ≤ a) : g.partition.parts.count (p ^ j) = c j := by
  rw [parts_partition, Multiset.count_add]
  by_cases h0 : j = 0
  · subst j
    have hm : 1 ∉ g.cycleType := fun h => (Nat.lt_irrefl 1) (one_lt_of_mem_cycleType h)
    have hsum := moved_sum hs
    rw [← hg, sum_cycleType] at hsum
    rw [pow_zero, Multiset.count_eq_zero_of_notMem hm, Multiset.count_replicate_self,
      Fintype.card_fin, zero_add]
    omega
  · rw [hg, moved_count hp h0 hj, Multiset.count_replicate,
      if_neg (Nat.one_lt_pow h0 hp.one_lt).ne, add_zero]

lemma prescribed_perm (hp : p.Prime)
    (hs : ∑ j ∈ Finset.range (a + 1), c j * p ^ j = p ^ a) :
    ∃ g : Perm (Fin (p ^ a)), orderOf g ∣ p ^ a ∧
      ∀ j ≤ a, g.partition.parts.count (p ^ j) = c j := by
  have hsum : (movedLengths p a c).sum ≤ Fintype.card (Fin (p ^ a)) := by
    rw [Fintype.card_fin]
    have := moved_sum hs
    omega
  have hmin : ∀ d ∈ movedLengths p a c, 2 ≤ d := by
    intro d hd
    obtain ⟨j, h0, _, rfl⟩ := moved_mem hd
    exact Nat.one_lt_pow h0 hp.one_lt
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (Fin (p ^ a))
    (m := movedLengths p a c)).mpr ⟨hsum, hmin⟩
  exact ⟨g, prescribed_order g hg, prescribed_count hp hs g hg⟩

end PrescribedCycles

section Transitivity

lemma sylow_contains {p a : ℕ} {G : Type} [Group G] (g : G) (h : orderOf g ∣ p ^ a) :
    ∃ Q : Sylow p G, g ∈ Q := by
  have hd : Nat.card (Subgroup.zpowers g) ∣ p ^ a := by rw [Nat.card_zpowers]; exact h
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card_dvd_pow hd).exists_le_sylow
  exact ⟨Q, hQ (Subgroup.mem_zpowers g)⟩

lemma full_rotation {m : ℕ} (hm : 2 ≤ m) :
    orderOf (finRotate m) = m ∧ ∀ x y : Fin m, ∃ k : ℤ, (finRotate m ^ k) x = y := by
  have hrot := isCycle_finRotate_of_le hm
  have hmov : ∀ x : Fin m, finRotate m x ≠ x := by
    intro x
    rw [← mem_support, support_finRotate_of_le hm]
    exact Finset.mem_univ x
  constructor
  · rw [hrot.orderOf, support_finRotate_of_le hm, Finset.card_univ, Fintype.card_fin]
  · exact fun x y => hrot.sameCycle (hmov x) (hmov y)

lemma sylow_conj_mem {p : ℕ} {G : Type} [Group G] (Q : Sylow p G)
    (u g : G) (hg : g ∈ Q) : u * g * u⁻¹ ∈ u • Q := by
  exact Subgroup.smul_mem_pointwise_smul g (MulAut.conj u) (Q : Subgroup G) hg

lemma sylow_transitive {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (Q : Sylow p (Perm (Fin (p ^ a)))) (x y : Fin (p ^ a)) :
    ∃ g ∈ Q, g x = y := by
  letI : Fact p.Prime := ⟨hp⟩
  have hm : 2 ≤ p ^ a := Nat.one_lt_pow ha hp.one_lt
  obtain ⟨ho, ht⟩ := full_rotation hm
  obtain ⟨R, hR⟩ := sylow_contains (p := p) (a := a) (finRotate (p ^ a)) (dvd_of_eq ho)
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (Perm (Fin (p ^ a))) R Q
  obtain ⟨k, hk⟩ := ht (u⁻¹ x) (u⁻¹ y)
  refine ⟨u * (finRotate (p ^ a) ^ k) * u⁻¹, ?_, ?_⟩
  · rw [← hu]
    have hk' : finRotate (p ^ a) ^ k ∈ (R : Subgroup (Perm (Fin (p ^ a)))) :=
      Subgroup.zpow_mem _ hR k
    exact sylow_conj_mem R u _ hk'
  · rw [mul_apply, mul_apply, hk]
    exact u.apply_symm_apply y

lemma local_group {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (g : Perm (Fin (p ^ a))) (ho : orderOf g ∣ p ^ a) :
    ∃ H : Subgroup (Perm (Fin (p ^ a))), Group.IsNilpotent H ∧ g ∈ H ∧
      ∀ x y : Fin (p ^ a), ∃ h ∈ H, h x = y := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hg⟩ := sylow_contains g ho
  exact ⟨Q.toSubgroup, Q.isPGroup'.isNilpotent, hg, sylow_transitive hp ha Q⟩

end Transitivity

section Transport

variable {n : ℕ}

lemma transported_action {X K : Type} [Group K] [Group.IsNilpotent K]
    (e : X ≃ Fin n) (φ : K →* Perm X)
    (ht : ∀ x y : X, ∃ v, φ v x = y) (u : K) :
    Realizable (e.permCongr (φ u)) := by
  let ψ := e.permCongrHom.toMonoidHom.comp φ
  refine ⟨ψ.range, ?_, Group.nilpotent_of_surjective ψ.rangeRestrict
    ψ.rangeRestrict_surjective, ⟨u, rfl⟩⟩
  intro a b
  obtain ⟨v, hv⟩ := ht (e.symm a) (e.symm b)
  refine ⟨ψ v, ⟨v, rfl⟩, ?_⟩
  change e (φ v (e.symm a)) = b
  rw [hv, e.apply_symm_apply]

lemma conjugate_action {f g : Perm (Fin n)} (h : Realizable f) (hc : IsConj f g) :
    Realizable g := by
  obtain ⟨H, ht, hnil, hf⟩ := h
  letI : Group.IsNilpotent H := hnil
  obtain ⟨e, he⟩ := isConj_iff.mp hc
  have ht' : ∀ x y : Fin n, ∃ v, H.subtype v x = y := by
    intro x y
    obtain ⟨v, hv, hvx⟩ := ht x y
    exact ⟨⟨v, hv⟩, hvx⟩
  rw [← he]
  exact transported_action e H.subtype ht' ⟨f, hf⟩

variable {ι : Type} {Y : ι → Type}

def tupleHom (H : ∀ i, Subgroup (Perm (Y i))) :
    (∀ i, H i) →* Perm (∀ i, Y i) where
  toFun u := Equiv.piCongrRight (fun i => (u i).val)
  map_one' := by
    apply Equiv.ext
    intro x
    funext i
    rfl
  map_mul' u v := by
    apply Equiv.ext
    intro x
    funext i
    rfl

lemma tuple_transitive (H : ∀ i, Subgroup (Perm (Y i)))
    (ht : ∀ i, ∀ x y : Y i, ∃ h ∈ H i, h x = y) (x y : ∀ i, Y i) :
    ∃ v, tupleHom H v x = y := by
  have hl : ∀ i, ∃ h : H i, h.val (x i) = y i := by
    intro i
    obtain ⟨h, hh, he⟩ := ht i (x i) (y i)
    exact ⟨⟨h, hh⟩, he⟩
  choose v hv using hl
  exact ⟨v, funext hv⟩

lemma product_action [Finite ι] (e : Fin n ≃ (∀ i, Y i)) (f : ∀ i, Perm (Y i))
    (hl : ∀ i, ∃ H : Subgroup (Perm (Y i)), Group.IsNilpotent H ∧ f i ∈ H ∧
      ∀ x y : Y i, ∃ h ∈ H, h x = y) :
    Realizable (e.symm.permCongr (Equiv.piCongrRight f)) := by
  choose H hH using hl
  letI : ∀ i, Group.IsNilpotent (H i) := fun i => (hH i).1
  let u : ∀ i, H i := fun i => ⟨f i, (hH i).2.1⟩
  exact transported_action e.symm (tupleHom H)
    (tuple_transitive H (fun i => (hH i).2.2)) u

lemma model_coords (e : Fin n ≃ (∀ i, Y i)) (f : ∀ i, Perm (Y i)) (x : Fin n) (i : ι) :
    e (e.symm.permCongr (Equiv.piCongrRight f) x) i = f i (e x i) := by
  change e (e.symm (Equiv.piCongrRight f (e x))) i = _
  rw [e.apply_symm_apply] <;> rfl

end Transport

section Completeness

-- If one partition is contained in the other, positivity excludes any extra parts.
lemma partition_eq_of_le {m : ℕ} {A B : Nat.Partition m} (h : A.parts ≤ B.parts) :
    A = B := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp h
  have hs := B.parts_sum
  rw [ht, Multiset.sum_add, A.parts_sum] at hs
  have hz : t.sum = 0 := by omega
  have he : t = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro d hd
    have hm : d ∈ B.parts := by
      rw [ht]
      exact Multiset.mem_add.mpr (Or.inr hd)
    exact (B.parts_pos hm).ne' (Multiset.sum_eq_zero_iff.mp hz d hd)
  rw [he, add_zero] at ht
  exact Nat.Partition.ext ht.symm

lemma match_divisors {n : ℕ} (hn : n ≠ 0) (f g : Perm (Fin n))
    (hf : ∀ d ∈ f.partition.parts, d ∣ n)
    (he : ∀ d ∈ n.divisors, f.partition.parts.count d = g.partition.parts.count d) :
    IsConj f g := by
  apply partition_eq_of_isConj.mpr
  apply partition_eq_of_le
  apply Multiset.le_iff_count.mpr
  intro d
  by_cases h : d ∈ f.partition.parts
  · exact (he d (Nat.mem_divisors.mpr ⟨hf d h, hn⟩)).le
  · rw [Multiset.count_eq_zero_of_notMem h]
    exact Nat.zero_le _

abbrev LocalPoints (n : ℕ) (p : n.primeFactors) :=
  Fin (p.val ^ n.factorization p.val)

variable {n : ℕ}

lemma points_card (hn : n ≠ 0) :
    Fintype.card (Fin n) = Fintype.card (∀ p, LocalPoints n p) := by
  rw [Fintype.card_pi, Fintype.card_fin]
  refine (Nat.prod_primeFactors_coe_pow_factorization hn).trans ?_
  apply Finset.prod_congr rfl
  intro p _
  exact (Fintype.card_fin _).symm

lemma realize_product (hn : n ≠ 0) (e : Fin n ≃ (∀ p, LocalPoints n p))
    (f : ∀ p, Perm (LocalPoints n p))
    (ho : ∀ p, orderOf (f p) ∣ p.val ^ n.factorization p.val) :
    Realizable (e.symm.permCongr (Equiv.piCongrRight f)) := by
  apply product_action e f
  intro p
  have hp := Nat.prime_of_mem_primeFactors p.property
  have ha := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property)
  exact local_group hp ha.ne' (f p) (ho p)

lemma local_periods (f : ∀ p, Perm (LocalPoints n p))
    (ho : ∀ p, orderOf (f p) ∣ p.val ^ n.factorization p.val) :
    ∀ p x, minimalPeriod (f p) x ∣ p.val ^ n.factorization p.val := by
  intro p x
  exact period_prime_power (Nat.prime_of_mem_primeFactors p.property) (f p)
    (Fintype.card_fin _) (ho p) x

lemma model_count (e : Fin n ≃ (∀ p, LocalPoints n p))
    (f : ∀ p, Perm (LocalPoints n p))
    (ho : ∀ p, orderOf (f p) ∣ p.val ^ n.factorization p.val)
    (c : ℕ → ℕ → ℕ)
    (hc : ∀ p : n.primeFactors, ∀ j ≤ n.factorization p.val,
      (f p).partition.parts.count (p.val ^ j) = c p.val j)
    {d : ℕ} (hd : d ∈ n.divisors) :
    (e.symm.permCongr (Equiv.piCongrRight f)).partition.parts.count d =
      ∏ p ∈ n.primeFactors, c p (d.factorization p) := by
  rw [product_count _ f e (model_coords e f) (local_periods f ho) hd,
    ← Finset.prod_coe_sort n.primeFactors (fun p => c p (d.factorization p))]
  apply Finset.prod_congr rfl
  intro p _
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  obtain ⟨hdn, hn⟩ := Nat.mem_divisors.mp hd
  exact hc p _ ((Nat.factorization_le_iff_dvd hd0 hn).mpr hdn p.val)

lemma sufficiency (hn : 0 < n) (g : Perm (Fin n)) (h : HasCounts g) : Realizable g := by
  obtain ⟨c, hs, hc⟩ := h
  have hl : ∀ p : n.primeFactors, ∃ f : Perm (LocalPoints n p),
      orderOf f ∣ p.val ^ n.factorization p.val ∧
      ∀ j ≤ n.factorization p.val, f.partition.parts.count (p.val ^ j) = c p.val j :=
    fun p => prescribed_perm (Nat.prime_of_mem_primeFactors p.property) (hs p.val p.property)
  choose f hf using hl
  have ho := fun p => (hf p).1
  let e := Fintype.equivOfCardEq (points_card hn.ne')
  let u := e.symm.permCongr (Equiv.piCongrRight f)
  apply conjugate_action (realize_product hn.ne' e f ho)
  apply match_divisors hn.ne' u g
  · intro d hd
    exact product_parts_dvd u f e (model_coords e f) (local_periods f ho) hn.ne' hd
  · intro d hd
    exact (model_count e f ho c (fun p => (hf p).2) hd).trans (hc d hd).symm

end Completeness

theorem main_proof :
    ∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin n),
      (∃ G : Subgroup (Equiv.Perm (Fin n)),
          (∀ a b : Fin n, ∃ h ∈ G, h a = b) ∧ Group.IsNilpotent G ∧ g ∈ G) ↔
      ∃ c : ℕ → ℕ → ℕ,
        (∀ p ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization p + 1), c p j * p ^ j = p ^ n.factorization p) ∧
        (∀ d ∈ n.divisors,
          g.partition.parts.count d = ∏ p ∈ n.primeFactors, c p (d.factorization p)) := by
  intro n hn g
  exact ⟨necessity g hn, sufficiency hn g⟩

end OMA.S_mo_259824_c2
theorem OMA.solution : type_of% @OMA.S_mo_259824_c2.main := OMA.S_mo_259824_c2.main_proof
