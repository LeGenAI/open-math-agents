import OMAStatements.S_mo_381883

namespace Sol

open Cardinal OMA.S_mo_381883

/-- Every cardinal below `ℵ_ω` lies below some `ℵ_n`. -/
theorem lt_aleph_nat {x : Cardinal.{0}} (hx : x < alephOmega) : ∃ n : ℕ, x < aleph.{0} n := by
  rcases lt_or_ge x ℵ₀ with h | h
  · refine ⟨0, ?_⟩
    simpa using h
  · obtain ⟨o, rfl⟩ := mem_range_aleph_iff.2 h
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (aleph_lt_aleph.1 hx)
    refine ⟨n + 1, aleph_lt_aleph.2 ?_⟩
    exact_mod_cast Nat.lt_succ_self n

theorem aleph_nat_lt (n : ℕ) : aleph.{0} n < alephOmega :=
  aleph_lt_aleph.2 (Ordinal.natCast_lt_omega0 n)

theorem aleph0_lt_alephOmega : ℵ₀ < alephOmega :=
  aleph0_lt_aleph.2 Ordinal.omega0_pos

theorem aleph0_le_alephOmega : ℵ₀ ≤ alephOmega :=
  aleph0_le_aleph _

theorem part1 : (alephOmega.ord.cof = Cardinal.aleph0.{0} ∧
      (Cardinal.IsStrongLimit alephOmega ↔ ∀ n : ℕ, 2 ^ Cardinal.aleph.{0} n < alephOmega)) := by
  refine ⟨?_, ?_, ?_⟩
  · show (aleph.{0} Ordinal.omega0).ord.cof = ℵ₀
    rw [ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  · intro h n
    exact h.isStrongPrelimit (aleph_nat_lt n)
  · intro h
    refine ⟨(aleph_pos _).ne', ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := lt_aleph_nat hx
    exact (power_le_power_left two_ne_zero hn.le).trans_lt (h n)

theorem part2 : alephOmega < ((2 : Cardinal.{0}) ^ alephOmega).ord.cof ∧
      Cardinal.aleph.{0} (Ordinal.omega0 + 1) ≤ 2 ^ alephOmega := by
  refine ⟨lt_cof_ord_power aleph0_le_alephOmega one_lt_two, ?_⟩
  rw [← succ_aleph]
  exact Order.succ_le_of_lt (cantor _)

theorem sum_aleph_nat : Cardinal.sum (fun n : ℕ => aleph.{0} n) = alephOmega := by
  apply le_antisymm
  · calc Cardinal.sum (fun n : ℕ => aleph.{0} n) ≤ Cardinal.sum (fun _ : ℕ => alephOmega) :=
          sum_le_sum _ _ fun n => (aleph_nat_lt n).le
      _ = alephOmega := by
          rw [sum_const', mk_nat, aleph0_mul_eq aleph0_le_alephOmega]
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨n, hn⟩ := lt_aleph_nat hc
    exact hn.trans_le (le_sum.{0, 0} (fun n : ℕ => aleph.{0} n) n)

theorem two_pow_eq_prod :
    (2 : Cardinal.{0}) ^ alephOmega = Cardinal.prod (fun n : ℕ => 2 ^ Cardinal.aleph.{0} n) := by
  rw [← sum_aleph_nat, power_sum.{0, 0}]

/-- The coding map used to compare `ℵ_ω ^ ℵ₀` with `∏ ℵ_n`. -/
noncomputable def phi (h : ℕ → Set.Iio alephOmega.ord) (k : ℕ) : Set.Iio (aleph.{0} k).ord :=
  if hk : (h (Nat.unpair k).2).1 < (aleph.{0} k).ord then ⟨(h (Nat.unpair k).2).1, hk⟩
  else ⟨0, Cardinal.ord_pos.2 (aleph_pos _)⟩

theorem phi_injective : Function.Injective phi := by
  intro h h' hh
  funext m
  have hm : (h m).1 < alephOmega.ord := (h m).2
  have hm' : (h' m).1 < alephOmega.ord := (h' m).2
  obtain ⟨n1, hn1⟩ := lt_aleph_nat (lt_ord.1 hm)
  obtain ⟨n2, hn2⟩ := lt_aleph_nat (lt_ord.1 hm')
  have hle : ∀ n : ℕ, n ≤ Nat.pair (max n1 n2) m →
      (aleph.{0} n).ord ≤ (aleph.{0} (Nat.pair (max n1 n2) m)).ord := fun n hn =>
    ord_le_ord.2 (aleph_le_aleph.2 (Nat.cast_le.2 hn))
  have ha : (h m).1 < (aleph.{0} (Nat.pair (max n1 n2) m)).ord :=
    (lt_ord.2 hn1).trans_le (hle n1 ((le_max_left _ _).trans (Nat.left_le_pair _ _)))
  have hb : (h' m).1 < (aleph.{0} (Nat.pair (max n1 n2) m)).ord :=
    (lt_ord.2 hn2).trans_le (hle n2 ((le_max_right _ _).trans (Nat.left_le_pair _ _)))
  have e := congrFun hh (Nat.pair (max n1 n2) m)
  simp only [phi, Nat.unpair_pair] at e
  rw [dif_pos ha, dif_pos hb] at e
  exact Subtype.ext (Subtype.mk.inj e)

theorem mk_seq :
    Cardinal.mk (ℕ → Set.Iio alephOmega.ord) = lift.{1} (alephOmega ^ ℵ₀) := by
  rw [mk_arrow, mk_Iio_ordinal, card_ord, mk_nat, lift_power, lift_aleph0, lift_uzero]

theorem mk_pi_aleph :
    Cardinal.mk (∀ k : ℕ, Set.Iio (aleph.{0} k).ord) =
      lift.{1} (Cardinal.prod (fun n : ℕ => aleph.{0} n)) := by
  rw [mk_pi, lift_prod]
  refine congrArg Cardinal.prod (funext fun k => ?_)
  rw [mk_Iio_ordinal, card_ord]

theorem aleph_pow_le_prod : alephOmega ^ ℵ₀ ≤ Cardinal.prod (fun n : ℕ => aleph.{0} n) := by
  have key : lift.{1} (alephOmega ^ ℵ₀) ≤ lift.{1} (Cardinal.prod (fun n : ℕ => aleph.{0} n)) := by
    rw [← mk_seq, ← mk_pi_aleph]
    exact mk_le_of_injective phi_injective
  exact lift_le.1 key

theorem prod_le_aleph_pow : Cardinal.prod (fun n : ℕ => aleph.{0} n) ≤ alephOmega ^ ℵ₀ := by
  calc Cardinal.prod (fun n : ℕ => aleph.{0} n) ≤ Cardinal.prod (fun _ : ℕ => alephOmega) :=
        prod_le_prod _ _ fun n => (aleph_nat_lt n).le
    _ = alephOmega ^ ℵ₀ := by rw [prod_const', mk_nat]

theorem part3b (h : Cardinal.IsStrongLimit alephOmega) :
    2 ^ alephOmega = alephOmega ^ Cardinal.aleph0.{0} ∧
      alephOmega ^ Cardinal.aleph0.{0} = Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm aleph_pow_le_prod prod_le_aleph_pow⟩
  · rw [two_pow_eq_prod]
    calc Cardinal.prod (fun n : ℕ => 2 ^ aleph.{0} n) ≤ Cardinal.prod (fun _ : ℕ => alephOmega) :=
          prod_le_prod _ _ fun n => (h.isStrongPrelimit (aleph_nat_lt n)).le
      _ = alephOmega ^ ℵ₀ := by rw [prod_const', mk_nat]
  · calc alephOmega ^ ℵ₀ ≤ alephOmega ^ alephOmega :=
          power_le_power_left (aleph_pos _).ne' aleph0_le_alephOmega
      _ = 2 ^ alephOmega := power_self_eq aleph0_le_alephOmega

theorem pow_aleph0_le {c : Cardinal.{1}} (h : Cardinal.IsStrongLimit alephOmega)
    (hc : c < lift.{1} alephOmega) : c ^ ℵ₀ ≤ lift.{1} alephOmega := by
  obtain ⟨a, ha, rfl⟩ := lt_lift_iff.1 hc
  have ht : max a ℵ₀ < alephOmega := max_lt ha aleph0_lt_alephOmega
  have h0 : max a ℵ₀ ≠ 0 := (aleph0_pos.trans_le (le_max_right _ _)).ne'
  have hpow : a ^ ℵ₀ ≤ alephOmega :=
    calc a ^ ℵ₀ ≤ (max a ℵ₀) ^ ℵ₀ := power_le_power_right (le_max_left _ _)
      _ ≤ (max a ℵ₀) ^ (max a ℵ₀) := power_le_power_left h0 (le_max_right _ _)
      _ = 2 ^ (max a ℵ₀) := power_self_eq (le_max_right _ _)
      _ ≤ alephOmega := (h.isStrongPrelimit ht).le
  calc lift.{1} a ^ ℵ₀ = lift.{1} (a ^ ℵ₀) := by rw [lift_power, lift_aleph0]
    _ ≤ lift.{1} alephOmega := lift_le.2 hpow

/-- Sequences with range inside `S`. -/
def fnsInto (S : Set (Set.Iio alephOmega.ord)) : Set (ℕ → Set.Iio alephOmega.ord) :=
  {f | Set.range f ⊆ S}

theorem mem_fnsInto {S : Set (Set.Iio alephOmega.ord)} {f : ℕ → Set.Iio alephOmega.ord} :
    f ∈ fnsInto S ↔ Set.range f ⊆ S :=
  Iff.rfl

theorem mk_fnsInto_le (S : Set (Set.Iio alephOmega.ord)) :
    Cardinal.mk (fnsInto S) ≤ Cardinal.mk S ^ ℵ₀ := by
  have hinj : Function.Injective
      (fun g : fnsInto S => fun n : ℕ => (⟨g.1 n, mem_fnsInto.1 g.2 (Set.mem_range_self n)⟩ : S)) := by
    intro g g' hg
    apply Subtype.ext
    funext n
    have := congrFun hg n
    exact congrArg Subtype.val this
  calc Cardinal.mk (fnsInto S) ≤ Cardinal.mk (ℕ → S) := mk_le_of_injective hinj
    _ = Cardinal.mk S ^ ℵ₀ := by rw [mk_arrow, lift_uzero, mk_nat, lift_aleph0]

theorem part4 (h : Cardinal.IsStrongLimit alephOmega)
    (𝒞 : Set (Set (Set.Iio alephOmega.ord)))
    (hsmall : ∀ S ∈ 𝒞, Cardinal.mk S < Cardinal.lift.{1, 0} alephOmega)
    (hcov : ∀ f : ℕ → Set.Iio alephOmega.ord, ∃ S ∈ 𝒞, Set.range f ⊆ S) :
    Cardinal.lift.{1, 0} (2 ^ alephOmega) ≤
      max (Cardinal.mk 𝒞) (Cardinal.lift.{1, 0} alephOmega) := by
  have hmem : ∀ f : ℕ → Set.Iio alephOmega.ord, f ∈ ⋃ S ∈ 𝒞, fnsInto S := fun f => by
    obtain ⟨S, hS, hf⟩ := hcov f
    exact Set.mem_biUnion hS (mem_fnsInto.2 hf)
  have e2 : Cardinal.mk (ℕ → Set.Iio alephOmega.ord) ≤ Cardinal.mk (⋃ S ∈ 𝒞, fnsInto S) :=
    mk_le_of_injective (f := fun f => (⟨f, hmem f⟩ : (⋃ S ∈ 𝒞, fnsInto S)))
      (fun f g hfg => congrArg Subtype.val hfg)
  have e4 : (⨆ x : 𝒞, Cardinal.mk (fnsInto x.1)) ≤ lift.{1} alephOmega := by
    apply ciSup_le'
    intro x
    exact (mk_fnsInto_le x.1).trans (pow_aleph0_le h (hsmall x.1 x.2))
  have hA : ℵ₀ ≤ lift.{1} alephOmega := aleph0_le_lift.2 aleph0_le_alephOmega
  calc lift.{1} (2 ^ alephOmega) = lift.{1} (alephOmega ^ ℵ₀) := by rw [(part3b h).1]
    _ = Cardinal.mk (ℕ → Set.Iio alephOmega.ord) := mk_seq.symm
    _ ≤ Cardinal.mk (⋃ S ∈ 𝒞, fnsInto S) := e2
    _ ≤ Cardinal.mk 𝒞 * ⨆ x : 𝒞, Cardinal.mk (fnsInto x.1) := mk_biUnion_le _ _
    _ ≤ Cardinal.mk 𝒞 * lift.{1} alephOmega := mul_le_mul' le_rfl e4
    _ ≤ max (max (Cardinal.mk 𝒞) (lift.{1} alephOmega)) ℵ₀ := mul_le_max _ _
    _ = max (Cardinal.mk 𝒞) (lift.{1} alephOmega) := max_eq_left (le_max_of_le_right hA)

theorem part5 (P : Type 0) [Preorder P] (κ : Cardinal.{0}) (hκ : κ ≤ alephOmega)
    (hP : Cardinal.mk P ≤ 2 ^ alephOmega)
    (hanti : ∀ A : Set P, IsForcingAntichain A → Cardinal.mk A ≤ κ) :
    Cardinal.mk (NiceName P) ≤ Cardinal.lift.{1, 0} (2 ^ alephOmega) := by
  have hA0 : ℵ₀ ≤ alephOmega := aleph0_le_alephOmega
  have h2 : (2 : Cardinal.{0}) ^ alephOmega ≠ 0 := ((aleph_pos _).trans (cantor alephOmega)).ne'
  have hX : Cardinal.mk {A : Set P // IsForcingAntichain A} ≤ 2 ^ alephOmega :=
    calc Cardinal.mk {A : Set P // IsForcingAntichain A}
          ≤ Cardinal.mk {t : Set P // Cardinal.mk t ≤ κ} := mk_subtype_mono fun A hA => hanti A hA
      _ ≤ max (Cardinal.mk P) ℵ₀ ^ κ := mk_bounded_set_le P κ
      _ ≤ (2 ^ alephOmega) ^ κ :=
          power_le_power_right (max_le hP (hA0.trans (cantor _).le))
      _ ≤ (2 ^ alephOmega) ^ alephOmega := power_le_power_left h2 hκ
      _ = 2 ^ alephOmega := by rw [← power_mul, mul_eq_self hA0]
  have hY : Cardinal.mk {A : Set P // IsForcingAntichain A} ^ alephOmega ≤ 2 ^ alephOmega :=
    calc Cardinal.mk {A : Set P // IsForcingAntichain A} ^ alephOmega
          ≤ (2 ^ alephOmega) ^ alephOmega := power_le_power_right hX
      _ = 2 ^ alephOmega := by rw [← power_mul, mul_eq_self hA0]
  calc Cardinal.mk (NiceName P)
        = Cardinal.mk (Set.Iio alephOmega.ord → {A : Set P // IsForcingAntichain A}) := rfl
    _ = lift.{1} (Cardinal.mk {A : Set P // IsForcingAntichain A} ^ alephOmega) := by
        rw [mk_arrow, mk_Iio_ordinal, card_ord, lift_uzero, lift_power]
    _ ≤ lift.{1} (2 ^ alephOmega) := lift_le.2 hY

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_381883.main := by
  exact ⟨Sol.part1, Sol.part2, ⟨Sol.two_pow_eq_prod, Sol.part3b⟩, Sol.part4, Sol.part5⟩
