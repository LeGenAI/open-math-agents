import OMAStatements.S_mo_262598

namespace PrimeProductProof

open OMA.S_mo_262598

-- If x were the only fixed point, the action on its complement would be free.
lemma another_fixed_point {A X : Type} [Group A] [MulAction A X] [Finite X]
    (ha : (Nat.card A).Prime) (x : X) (hx : ∀ g : A, g • x = x)
    (hn : ¬ (Nat.card A ∣ Nat.card X - 1)) :
    ∃ y : X, y ≠ x ∧ ∀ g : A, g • y = y := by
  classical
  letI : Fact (Nat.card A).Prime := ⟨ha⟩
  letI : Fintype X := Fintype.ofFinite X
  letI : MulAction A {y : X // y ≠ x} :=
    { smul := fun g y =>
        ⟨g • y.val, fun h => y.property (smul_left_cancel g (h.trans (hx g).symm))⟩
      one_smul := fun y => Subtype.ext (one_smul A y.val)
      mul_smul := fun g k y => Subtype.ext (mul_smul g k y.val) }
  by_contra h
  have hfree : ∀ y : {y : X // y ≠ x}, MulAction.stabilizer A y = ⊥ := by
    intro y
    rcases (MulAction.stabilizer A y).eq_bot_or_eq_top_of_prime_card with hb | ht
    · exact hb
    · exfalso
      refine h ⟨y.val, y.property, fun g => ?_⟩
      have hg : g ∈ MulAction.stabilizer A y := by
        rw [ht]
        exact Subgroup.mem_top g
      have he : g • y = y := MulAction.mem_stabilizer_iff.mp hg
      exact congrArg (fun z : {z : X // z ≠ x} => z.val) he
  have hc : Nat.card {y : X // y ≠ x} = Nat.card X - 1 := by
    change Nat.card {y : X // ¬ y = x} = Nat.card X - 1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun y : X => y = x), Fintype.card_subtype_eq]
  apply hn
  rw [← hc, Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree), Nat.card_prod]
  exact dvd_mul_left _ _

-- A second fixed coset gives a normalizing element outside H.
lemma normal_of_prime_card_index {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ha : (Nat.card H).Prime) (hb : H.index.Prime)
    (hn : ¬ (Nat.card H ∣ H.index - 1)) : H.Normal := by
  have hbase : ∀ g : H, g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    intro g
    change ((g.val * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one]
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    rw [inv_one, one_mul]
    exact g.property
  obtain ⟨y, hy, hfix⟩ := another_fixed_point (A := H) ha ((1 : G) : G ⧸ H) hbase hn
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have hx : x ∈ Subgroup.normalizer (H : Set G) := by
    apply (Subgroup.normalizer (H : Set G)).inv_mem_iff.mp
    apply Subgroup.mem_normalizer_fintype
    intro n hn'
    have he : (x : G ⧸ H) = ((n * x : G) : G ⧸ H) := (hfix ⟨n, hn'⟩).symm
    rw [inv_inv, mul_assoc]
    exact QuotientGroup.eq.mp he
  have hle : H ≤ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer
  rcases (Nat.dvd_prime hb).mp (Subgroup.relIndex_dvd_index_of_le hle) with h1 | he
  · have hxH : x ∈ H := (Subgroup.relIndex_eq_one.mp h1) hx
    exfalso
    apply hy
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    rw [inv_one, one_mul]
    exact hxH
  · apply Subgroup.normalizer_eq_top_iff.mp
    apply Subgroup.index_eq_one.mp
    have hm := Subgroup.relIndex_mul_index hle
    rw [he] at hm
    exact (mul_right_inj' hb.ne_zero).mp (hm.trans (mul_one H.index).symm)

lemma central_of_coprime_aut {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (hc : Nat.Coprime (Nat.card G) (Nat.card (MulAut H))) :
    H ≤ Subgroup.center G := by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro g
  have htriv : MulAut.conjNormal (H := H) g = 1 := by
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes hc
      ((orderOf_map_dvd (MulAut.conjNormal (H := H)) g).trans (orderOf_dvd_natCard g))
      (orderOf_dvd_natCard _)
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    g * x * g⁻¹ = (MulAut.conjNormal (H := H) g (⟨x, hx⟩ : H) : G) :=
      (MulAut.conjNormal_apply g (⟨x, hx⟩ : H)).symm
    _ = x := by rw [htriv, MulAut.one_apply]

lemma cyclic_of_central_kernel {G Q : Type} [Group G] [Group Q] (f : G →* Q)
    [IsCyclic f.ker] [IsCyclic Q] (hf : Function.Surjective f)
    (hker : f.ker ≤ Subgroup.center G)
    (hc : Nat.Coprime (Nat.card f.ker) (Nat.card Q)) : IsCyclic G := by
  letI : CommGroup G := commGroupOfCyclicCenterQuotient f hker
  exact Group.isCyclic_of_coprime_card_ker f hc hf

lemma cyclic_of_subgroup {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : Nat.Coprime a b) (hn : ¬ (a ∣ b - 1)) (hm : ¬ (b ∣ a - 1))
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = a * b)
    (H : Subgroup G) (hH : Nat.card H = a) : IsCyclic G := by
  have hi : H.index = b := by
    apply (mul_right_inj' ha.ne_zero).mp
    calc
      a * H.index = Nat.card H * H.index := by rw [hH]
      _ = Nat.card G := H.card_mul_index
      _ = a * b := hG
  letI : H.Normal := normal_of_prime_card_index H
    (by rw [hH]; exact ha) (by rw [hi]; exact hb) (by rw [hH, hi]; exact hn)
  letI : IsCyclic H := isCyclic_of_prime_card (hp := ⟨ha⟩) hH
  have hQ : Nat.card (G ⧸ H) = b := hi
  letI : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (hp := ⟨hb⟩) hQ
  have hc : Nat.Coprime (Nat.card G) (Nat.card (MulAut H)) := by
    rw [IsCyclic.card_mulAut H, hH, Nat.totient_prime ha, hG, Nat.coprime_mul_iff_left]
    exact ⟨(Nat.coprime_self_sub_right ha.one_lt.le).mpr (Nat.coprime_one_right a),
      hb.coprime_iff_not_dvd.mpr hm⟩
  letI : IsCyclic (QuotientGroup.mk' H).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  refine cyclic_of_central_kernel (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H) ?_ ?_
  · rw [QuotientGroup.ker_mk']
    exact central_of_coprime_aut H hc
  · rw [QuotientGroup.ker_mk', hH, hQ]
    exact hab

lemma cyclic_of_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hn : ¬ (p ∣ q - 1))
    (G : Type) [Group G] (hG : Nat.card G = p * q) : IsCyclic G := by
  have hne : Nat.card G ≠ 0 := by
    rw [hG]
    exact mul_ne_zero hp.ne_zero hq.ne_zero
  letI : Finite G := Nat.finite_of_card_ne_zero hne
  have hbig : 1 < Nat.card G := by
    rw [hG]
    exact one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hbig
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd
    (show orderOf x ≠ 1 from fun he => hx (orderOf_eq_one_iff.mp he))
  let H := Subgroup.zpowers (x ^ (orderOf x / r))
  have hH : Nat.card H = r :=
    (Nat.card_zpowers (x ^ (orderOf x / r))).trans
      (orderOf_pow_orderOf_div (orderOf_pos x).ne' hrd)
  have hd : r ∣ p * q := by
    rw [← hG]
    exact hrd.trans (orderOf_dvd_natCard x)
  have hcop := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hm : ¬ (q ∣ p - 1) :=
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) ((Nat.sub_le p 1).trans_lt hlt)
  rcases hr.dvd_mul.mp hd with h | h
  · exact cyclic_of_subgroup hp hq hcop hn hm hG H
      (hH.trans ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
  · exact cyclic_of_subgroup hq hp hcop.symm hm hn (hG.trans (mul_comm p q)) H
      (hH.trans ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))

lemma iso_of_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hn : ¬ (p ∣ q - 1))
    (G H : Type) [Group G] [Group H] (hG : Nat.card G = p * q) (hH : Nat.card H = p * q) :
    Nonempty (G ≃* H) := by
  letI : IsCyclic G := cyclic_of_card hp hq hlt hn G hG
  letI : IsCyclic H := cyclic_of_card hp hq hlt hn H hH
  exact ⟨mulEquivOfCyclicCardEq (hG.trans hH.symm)⟩

theorem main_proof :
    (∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ (p ∣ q - 1) →
      (∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) ∧
      (∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H))) ∧
    (¬ Nat.Prime 15 ∧
      ∀ (G H : Type) [Group G] [Group H],
        Nat.card G = 15 → Nat.card H = 15 → Nonempty (G ≃* H)) := by
  constructor
  · intro p q hp hq hlt hn
    exact ⟨cyclic_of_card hp hq hlt hn, iso_of_card hp hq hlt hn⟩
  · exact ⟨by decide, iso_of_card (p := 3) (q := 5) (by decide) (by decide)
      (by decide) (by decide)⟩

end PrimeProductProof

theorem OMA.solution : type_of% @OMA.S_mo_262598.main := PrimeProductProof.main_proof
