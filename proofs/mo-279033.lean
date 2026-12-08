import OMAStatements.S_mo_279033

namespace AtomicBFMonoidProof

open OMA.S_mo_279033

abbrev AtomSet (H : Type) [CommMonoid H] : Set (Associates H) :=
  {c : Associates H | ∃ a : H, Irreducible a ∧ Associates.mk a = c}

lemma associates_unit_cancel {H : Type} [CommMonoid H]
    (huc : ∀ x y : H, x * y = x → IsUnit y)
    {X Y : Associates H} (h : X * Y = X) : Y = 1 := by
  obtain ⟨x, rfl⟩ := Associates.exists_rep X
  obtain ⟨y, rfl⟩ := Associates.exists_rep Y
  rw [Associates.mk_mul_mk, Associates.mk_eq_mk_iff_associated] at h
  obtain ⟨u, hu⟩ := h
  rw [mul_assoc] at hu
  have hyu : IsUnit (y * (u : H)) := huc x (y * (u : H)) hu
  have hy : IsUnit y := (associated_mul_unit_left y (u : H) u.isUnit).isUnit hyu
  exact Associates.mk_eq_one.mpr hy

lemma associates_eq_one_of_mul_eq_one {H : Type} [CommMonoid H]
    {a b : Associates H} (h : a * b = 1) : a = 1 := by
  have hba : b * a = 1 := by
    rw [mul_comm]
    exact h
  have hu : IsUnit a := ⟨⟨a, b, h, hba⟩, rfl⟩
  exact (Associates.isUnit_iff_eq_one a).mp hu

lemma exists_exponents {H : Type} [CommMonoid H] [Fintype ↥(AtomSet H)]
    (s : Multiset H) (hs : ∀ a ∈ s, Irreducible a) :
    ∃ v : ↥(AtomSet H) → ℕ,
      (∑ i : ↥(AtomSet H), v i) = Multiset.card s ∧
      (∏ i : ↥(AtomSet H), i.1 ^ v i) = Associates.mk s.prod := by
  classical
  revert hs
  refine Multiset.induction_on s ?_ ?_
  · intro _
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp only [Finset.sum_const_zero, Multiset.card_zero]
    · simp only [pow_zero, Finset.prod_const_one, Multiset.prod_zero, Associates.mk_one]
  · intro a s ih hs
    have ha : Irreducible a := hs a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hs' : ∀ b ∈ s, Irreducible b :=
      fun b hb => hs b (Multiset.mem_cons.mpr (Or.inr hb))
    obtain ⟨v, hv_sum, hv_prod⟩ := ih hs'
    let c : ↥(AtomSet H) := ⟨Associates.mk a, ⟨a, ha, rfl⟩⟩
    let v' : ↥(AtomSet H) → ℕ := fun i => if i = c then v i + 1 else v i
    have hvc : v' c = v c + 1 := if_pos rfl
    refine ⟨v', ?_, ?_⟩
    · have hsum_erase :
          ∑ i ∈ Finset.univ.erase c, v' i = ∑ i ∈ Finset.univ.erase c, v i :=
        Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
      have hsum_split :
          v' c + ∑ i ∈ Finset.univ.erase c, v' i = ∑ i : ↥(AtomSet H), v' i :=
        Finset.add_sum_erase Finset.univ v' (Finset.mem_univ c)
      have hsum_split_v :
          v c + ∑ i ∈ Finset.univ.erase c, v i = ∑ i : ↥(AtomSet H), v i :=
        Finset.add_sum_erase Finset.univ v (Finset.mem_univ c)
      rw [← hsum_split, hvc, hsum_erase, add_right_comm, hsum_split_v, hv_sum, Multiset.card_cons]
    · have hprod_erase :
          ∏ i ∈ Finset.univ.erase c, i.1 ^ v' i =
            ∏ i ∈ Finset.univ.erase c, i.1 ^ v i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hvi : v' i = v i := if_neg (Finset.mem_erase.mp hi).1
        rw [hvi]
      have hvc_pow : c.1 ^ v' c = c.1 * c.1 ^ v c := by
        rw [hvc, pow_succ']
      have hprod_split :
          c.1 ^ v' c * ∏ i ∈ Finset.univ.erase c, i.1 ^ v' i =
            ∏ i : ↥(AtomSet H), i.1 ^ v' i :=
        Finset.mul_prod_erase Finset.univ (fun i : ↥(AtomSet H) => i.1 ^ v' i) (Finset.mem_univ c)
      have hprod_split_v :
          c.1 ^ v c * ∏ i ∈ Finset.univ.erase c, i.1 ^ v i =
            ∏ i : ↥(AtomSet H), i.1 ^ v i :=
        Finset.mul_prod_erase Finset.univ (fun i : ↥(AtomSet H) => i.1 ^ v i) (Finset.mem_univ c)
      rw [← hprod_split, hvc_pow, hprod_erase, mul_assoc, hprod_split_v, hv_prod,
          Multiset.prod_cons]
      exact Associates.mk_mul_mk

lemma antichain_exponents {H : Type} [CommMonoid H] [Fintype ↥(AtomSet H)]
    (huc : ∀ x y : H, x * y = x → IsUnit y) (x : H) :
    IsAntichain (· ≤ ·)
      {v : ↥(AtomSet H) → ℕ | (∏ i : ↥(AtomSet H), i.1 ^ v i) = Associates.mk x} := by
  classical
  intro v₁ hv₁ v₂ hv₂ hne hle
  have hv₁' : (∏ i : ↥(AtomSet H), i.1 ^ v₁ i) = Associates.mk x := hv₁
  have hv₂' : (∏ i : ↥(AtomSet H), i.1 ^ v₂ i) = Associates.mk x := hv₂
  have hsplit : ∀ i : ↥(AtomSet H), i.1 ^ v₂ i = i.1 ^ v₁ i * i.1 ^ (v₂ i - v₁ i) := by
    intro i
    have hadd : v₁ i + (v₂ i - v₁ i) = v₂ i := by
      have hlei : v₁ i ≤ v₂ i := hle i
      omega
    rw [← pow_add, hadd]
  have hprod : (∏ i : ↥(AtomSet H), i.1 ^ v₂ i) =
      (∏ i : ↥(AtomSet H), i.1 ^ v₁ i) * (∏ i : ↥(AtomSet H), i.1 ^ (v₂ i - v₁ i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hsplit i
  have hmul_eq : Associates.mk x * (∏ i : ↥(AtomSet H), i.1 ^ (v₂ i - v₁ i)) = Associates.mk x := by
    calc Associates.mk x * (∏ i : ↥(AtomSet H), i.1 ^ (v₂ i - v₁ i))
        = (∏ i : ↥(AtomSet H), i.1 ^ v₁ i) * (∏ i : ↥(AtomSet H), i.1 ^ (v₂ i - v₁ i)) := by
          rw [hv₁']
      _ = ∏ i : ↥(AtomSet H), i.1 ^ v₂ i := hprod.symm
      _ = Associates.mk x := hv₂'
  have h1 : (∏ i : ↥(AtomSet H), i.1 ^ (v₂ i - v₁ i)) = 1 :=
    associates_unit_cancel huc hmul_eq
  have hj_exists : ∃ j : ↥(AtomSet H), v₁ j < v₂ j := by
    by_contra hall
    apply hne
    funext i
    have hnotlt : ¬ v₁ i < v₂ i := fun hlt => hall ⟨i, hlt⟩
    have hlei : v₁ i ≤ v₂ i := hle i
    omega
  obtain ⟨j, hj⟩ := hj_exists
  have hpos : v₂ j - v₁ j = (v₂ j - v₁ j - 1) + 1 := by omega
  have h1_split :
      j.1 ^ (v₂ j - v₁ j) * ∏ i ∈ Finset.univ.erase j, i.1 ^ (v₂ i - v₁ i) =
        ∏ i : ↥(AtomSet H), i.1 ^ (v₂ i - v₁ i) :=
    Finset.mul_prod_erase Finset.univ (fun i : ↥(AtomSet H) => i.1 ^ (v₂ i - v₁ i))
      (Finset.mem_univ j)
  rw [← h1_split, hpos, pow_succ', mul_assoc] at h1
  have hj1 : j.1 = 1 := associates_eq_one_of_mul_eq_one h1
  have hj_mem : ∃ a : H, Irreducible a ∧ Associates.mk a = j.1 := j.2
  obtain ⟨a, ha_irr, ha_mk⟩ := hj_mem
  rw [hj1] at ha_mk
  exact ha_irr.not_isUnit (Associates.mk_eq_one.mp ha_mk)

lemma lengths_finite_of_fintype {H : Type} [CommMonoid H] [Fintype ↥(AtomSet H)]
    (huc : ∀ x y : H, x * y = x → IsUnit y) (x : H) :
    {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
      Multiset.card s = k}.Finite := by
  let E : Set (↥(AtomSet H) → ℕ) :=
    {v | (∏ i : ↥(AtomSet H), i.1 ^ v i) = Associates.mk x}
  have hE_anti : IsAntichain (· ≤ ·) E := antichain_exponents huc x
  have hE_fin : E.Finite := WellQuasiOrderedLE.finite_of_isAntichain hE_anti
  let f : (↥(AtomSet H) → ℕ) → ℕ := fun v => ∑ i : ↥(AtomSet H), v i
  have himg : (f '' E).Finite := hE_fin.image f
  have hsub :
      {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
        Multiset.card s = k} ⊆ f '' E := by
    rintro k ⟨s, hs_irr, hs_prod, hs_card⟩
    obtain ⟨v, hv_sum, hv_prod⟩ := exists_exponents s hs_irr
    refine ⟨v, ?_, ?_⟩
    · change (∏ i : ↥(AtomSet H), i.1 ^ v i) = Associates.mk x
      rw [hv_prod, hs_prod]
    · change (∑ i : ↥(AtomSet H), v i) = k
      rw [hv_sum, hs_card]
  exact himg.subset hsub

theorem main_proof : ∀ (H : Type) [CommMonoid H],
    (∀ x : H, ¬ IsUnit x →
      ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x) →
    {c : Associates H | ∃ a : H, Irreducible a ∧ Associates.mk a = c}.Finite →
    (∀ x y : H, x * y = x → IsUnit y) →
    ∀ x : H, ¬ IsUnit x →
      {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
        Multiset.card s = k}.Finite ∧
      {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
        Multiset.card s = k}.Nonempty := by
  intro H _ hatomic hfin huc x hx
  constructor
  · have : Fintype ↥(AtomSet H) := hfin.fintype
    exact lengths_finite_of_fintype huc x
  · obtain ⟨s, hs_irr, hs_prod⟩ := hatomic x hx
    exact ⟨Multiset.card s, s, hs_irr, hs_prod, rfl⟩

end AtomicBFMonoidProof

theorem OMA.solution : type_of% @OMA.S_mo_279033.main := AtomicBFMonoidProof.main_proof
