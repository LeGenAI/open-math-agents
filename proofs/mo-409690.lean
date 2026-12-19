import OMAStatements.S_mo_409690
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic

open OMA.S_mo_409690

namespace Sol

/-- `Q/Z` is divisible, hence injective: homomorphisms extend along injections. -/
theorem extend {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : M →+ N)
    (hi : Function.Injective i) (g : M →+ QModZ) : ∃ h : N →+ QModZ, h.comp i = g :=
  (Module.Baer.of_divisible QModZ).extension_property_addMonoidHom i hi g

/-- A homomorphism whose kernel contains an open subgroup is continuous into discrete `Q/Z`. -/
theorem cont_of_le_ker {P : Type} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] (ψ : P →+ QModZ) (V : AddSubgroup P)
    (hV : IsOpen (V : Set P)) (hle : V ≤ ψ.ker) : @Continuous P QModZ _ ⊥ ψ := by
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hopen : IsOpen ((fun y => y - x) ⁻¹' (V : Set P)) :=
    hV.preimage (continuous_sub_right x)
  have hx0 : x ∈ (fun y => y - x) ⁻¹' (V : Set P) := by
    show x - x ∈ (V : Set P)
    rw [sub_self]
    exact V.zero_mem
  refine Filter.mem_of_superset (hopen.mem_nhds hx0) ?_
  intro y hy
  have hy' : y - x ∈ V := hy
  have h1 : ψ (y - x) = 0 := AddMonoidHom.mem_ker.mp (hle hy')
  rw [map_sub, sub_eq_zero] at h1
  show ψ y ∈ s
  rw [h1]
  exact hx

/-- Every open neighbourhood of `0` contains an open subgroup. -/
theorem exists_openSubgroup_subset {P : Type} [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] (hP : HasCompactOpenProfiniteSubgroup P)
    {O : Set P} (hO : IsOpen O) (h0 : (0 : P) ∈ O) :
    ∃ V : AddSubgroup P, IsOpen (V : Set P) ∧ (V : Set P) ⊆ O := by
  obtain ⟨U, hUo, hUc, hsep⟩ := hP
  haveI : Nonempty {V : AddSubgroup P // IsOpen (V : Set P)} :=
    ⟨⟨⊤, by rw [AddSubgroup.coe_top]; exact isOpen_univ⟩⟩
  have hK : IsCompact ((U : Set P) \ O) := hUc.diff hO
  have hst : ((U : Set P) \ O) ∩ ⋂ i : {V : AddSubgroup P // IsOpen (V : Set P)},
      ((i.1 : AddSubgroup P) : Set P) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hxU, hxO⟩, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxO h0
    obtain ⟨W, hWo, hxW⟩ := hsep x hxU hx0
    exact hxW (Set.mem_iInter.mp hx ⟨W, hWo⟩)
  have hdt : Directed (· ⊇ ·)
      (fun i : {V : AddSubgroup P // IsOpen (V : Set P)} => ((i.1 : AddSubgroup P) : Set P)) := by
    intro i j
    refine ⟨⟨i.1 ⊓ j.1, ?_⟩, ?_, ?_⟩
    · rw [AddSubgroup.coe_inf]
      exact i.2.inter j.2
    · intro x (hx : x ∈ i.1 ⊓ j.1)
      exact (AddSubgroup.mem_inf.mp hx).1
    · intro x (hx : x ∈ i.1 ⊓ j.1)
      exact (AddSubgroup.mem_inf.mp hx).2
  obtain ⟨i, hi⟩ := hK.elim_directed_family_closed
    (fun i : {V : AddSubgroup P // IsOpen (V : Set P)} => ((i.1 : AddSubgroup P) : Set P))
    (fun i => AddSubgroup.isClosed_of_isOpen i.1 i.2) hst hdt
  refine ⟨i.1 ⊓ U, ?_, ?_⟩
  · rw [AddSubgroup.coe_inf]
    exact i.2.inter hUo
  · intro y hy
    have hy' : y ∈ i.1 ⊓ U := hy
    rw [AddSubgroup.mem_inf] at hy'
    by_contra hyO
    exact Set.eq_empty_iff_forall_notMem.mp hi y ⟨⟨hy'.2, hyO⟩, hy'.1⟩

/-- Discreteness of the image gives an open set meeting the image only in `0`. -/
theorem sep_open {H P : Type} [AddCommGroup H] [AddCommGroup P] [TopologicalSpace P]
    (f : H →+ P) (hd : DiscreteTopology (Set.range f)) :
    ∃ O : Set P, IsOpen O ∧ (0 : P) ∈ O ∧ ∀ h : H, f h ∈ O → f h = 0 := by
  have h1 : IsOpen ({⟨0, 0, map_zero f⟩} : Set (Set.range f)) := @isOpen_discrete _ _ hd _
  obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.mp h1
  refine ⟨t, ht, ?_, fun h hh => ?_⟩
  · have hm : (⟨0, 0, map_zero f⟩ : Set.range f) ∈ Subtype.val ⁻¹' t := by
      rw [hteq]
      exact Set.mem_singleton _
    exact hm
  · have hm : (⟨f h, h, rfl⟩ : Set.range f) ∈ Subtype.val ⁻¹' t := hh
    rw [hteq] at hm
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hm)

/-- A character vanishing on `ker f` factors through a continuous character of `P`. -/
theorem factor {H P : Type} [AddCommGroup H] [AddCommGroup P] [TopologicalSpace P]
    [IsTopologicalAddGroup P] (hP : HasCompactOpenProfiniteSubgroup P)
    (f : H →+ P) (hd : DiscreteTopology (Set.range f)) (φ : H →+ QModZ)
    (hφ : φ.comp f.ker.subtype = 0) : ∃ ψ : ContChar P, ψ.toHom.comp f = φ := by
  obtain ⟨O, hO, h0O, hOf⟩ := sep_open f hd
  obtain ⟨V, hVo, hVO⟩ := exists_openSubgroup_subset hP hO h0O
  let k : H →+ P ⧸ V := (QuotientAddGroup.mk' V).comp f
  have hle : k.ker ≤ φ.ker := by
    intro h hh
    rw [AddMonoidHom.mem_ker] at hh
    rw [AddMonoidHom.mem_ker]
    have h1 : f h ∈ V := (QuotientAddGroup.eq_zero_iff (f h)).mp hh
    have h2 : f h = 0 := hOf h (hVO h1)
    have h3 : h ∈ f.ker := AddMonoidHom.mem_ker.mpr h2
    exact DFunLike.congr_fun hφ ⟨h, h3⟩
  obtain ⟨χ, hχ⟩ := extend (QuotientAddGroup.kerLift k) (QuotientAddGroup.kerLift_injective k)
    (QuotientAddGroup.lift k.ker φ hle)
  refine ⟨⟨χ.comp (QuotientAddGroup.mk' V), cont_of_le_ker _ V hVo ?_⟩, ?_⟩
  · intro x hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]
  · ext h
    have := DFunLike.congr_fun hχ (h : H ⧸ k.ker)
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, QuotientAddGroup.lift_mk] at this
    exact this

/-- Characters coming from `P` vanish on `ker f`. -/
theorem vanish {H P : Type} [AddCommGroup H] [AddCommGroup P] [TopologicalSpace P]
    (f : H →+ P) (φ : H →+ QModZ) (h : ∃ ψ : ContChar P, ψ.toHom.comp f = φ) :
    φ.comp f.ker.subtype = 0 := by
  obtain ⟨ψ, rfl⟩ := h
  ext ⟨x, hx⟩
  have hx' : f x = 0 := AddMonoidHom.mem_ker.mp hx
  simp [hx']

/-- Restriction of characters to a subgroup. -/
def restr {H : Type} [AddCommGroup H] (K : AddSubgroup H) : (H →+ QModZ) →+ (K →+ QModZ) where
  toFun φ := φ.comp K.subtype
  map_zero' := by
    ext
    simp
  map_add' _ _ := by
    ext
    simp

/-- The cokernel isomorphism. -/
theorem coker {H : Type} [AddCommGroup H] (K : AddSubgroup H) {C : Type} [AddCommGroup C]
    (g : (H →+ QModZ) →+ C) (hg : Function.Surjective g)
    (hsurj : ∀ χ : K →+ QModZ, ∃ φ : H →+ QModZ, φ.comp K.subtype = χ)
    (hker : ∀ φ : H →+ QModZ, g φ = 0 ↔ φ.comp K.subtype = 0) :
    ∃ e : C ≃+ (K →+ QModZ), ∀ φ : H →+ QModZ, e (g φ) = φ.comp K.subtype := by
  have hr : Function.Surjective (restr K) := hsurj
  have hk : g.ker = (restr K).ker := by
    ext φ
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    exact hker φ
  refine ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (restr K) hr)), fun φ => ?_⟩
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm (g φ) =
      ((φ : H →+ QModZ) : (H →+ QModZ) ⧸ g.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, h1]
  rfl

/-- Bounded exponent: discrete and Euclidean continuity into `Q/Z` agree. -/
theorem part4 {P : Type} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    (n : ℕ) (hn : 0 < n) (hP : ∀ p : P, n • p = 0) (ψ : P →+ QModZ) :
    @Continuous P QModZ _ ⊥ ψ ↔ Continuous ψ := by
  constructor
  · intro h
    exact continuous_le_rng bot_le h
  · intro h
    have hcl : IsClosed ((AddSubgroup.zmultiples (1 : ℚ) : AddSubgroup ℚ) : Set ℚ) := by
      have hr := Int.isClosedEmbedding_coe_rat.isClosed_range
      convert hr using 1
      ext x
      simp [AddSubgroup.mem_zmultiples_iff]
    haveI : T1Space QModZ := QuotientAddGroup.t1Space_iff.mpr hcl
    have hfin : ({u : QModZ | n • u = 0} \ {0}).Finite :=
      (AddCircle.finite_torsion (1 : ℚ) hn).subset Set.diff_subset
    have hW : IsOpen ({u : QModZ | n • u = 0} \ {0})ᶜ := hfin.isClosed.isOpen_compl
    have hpre : IsOpen (ψ ⁻¹' ({u : QModZ | n • u = 0} \ {0})ᶜ) := hW.preimage h
    have hker : IsOpen (ψ.ker : Set P) := by
      apply AddSubgroup.isOpen_of_mem_nhds ψ.ker (g := 0)
      have h0 : (0 : P) ∈ ψ ⁻¹' ({u : QModZ | n • u = 0} \ {0})ᶜ := by
        simp
      refine Filter.mem_of_superset (hpre.mem_nhds h0) ?_
      intro x hx
      have htor : n • ψ x = 0 := by
        rw [← map_nsmul, hP, map_zero]
      have hx' : ψ x ∉ ({u : QModZ | n • u = 0} \ {0}) := hx
      have hz : ψ x = 0 := by
        by_contra hne
        exact hx' ⟨htor, hne⟩
      exact AddMonoidHom.mem_ker.mpr hz
    exact cont_of_le_ker ψ ψ.ker hker le_rfl

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  intro H P _ _ _ _ _ hP f hd
  have p1 : ∀ χ : f.ker →+ QModZ, ∃ φ : H →+ QModZ, φ.comp f.ker.subtype = χ :=
    fun χ => Sol.extend f.ker.subtype (AddSubgroup.subtype_injective _) χ
  have p2 : ∀ φ : H →+ QModZ,
      φ.comp f.ker.subtype = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ :=
    fun φ => ⟨fun h => Sol.factor hP f hd φ h, fun h => Sol.vanish f φ h⟩
  refine ⟨p1, p2, ?_, ?_⟩
  · intro C _ g hg hker
    exact Sol.coker f.ker g hg p1 (fun φ => (hker φ).trans (p2 φ).symm)
  · intro n hn hnP ψ
    exact Sol.part4 n hn hnP ψ
