import OMAStatements.S_mo_487505
import Mathlib

namespace Sol

open OMA.S_mo_487505

universe u

-- Generic set-level helpers

theorem fun_eq_of_surj {α β K : Type*} (q : α → β) (hq : Function.Surjective q) {V : Set β}
    (f₁ f₂ : V → K) (h : ∀ (y : α) (hy : q y ∈ V), f₁ ⟨q y, hy⟩ = f₂ ⟨q y, hy⟩) : f₁ = f₂ := by
  funext z
  obtain ⟨z, hz⟩ := z
  obtain ⟨y, rfl⟩ := hq z
  exact h y hz

theorem exists_desc {α β K : Type*} (q : α → β) (hq : Function.Surjective q) (W : Set β)
    (F : q ⁻¹' W → K) (hconst : ∀ y₁ y₂ : q ⁻¹' W, q y₁.1 = q y₂.1 → F y₁ = F y₂) :
    ∃ f : W → K, ∀ y : q ⁻¹' W, f ⟨q y.1, y.2⟩ = F y := by
  have hmem : ∀ z : W, Classical.choose (hq z.1) ∈ q ⁻¹' W := by
    intro z
    show q (Classical.choose (hq z.1)) ∈ W
    rw [Classical.choose_spec (hq z.1)]
    exact z.2
  refine ⟨fun z => F ⟨Classical.choose (hq z.1), hmem z⟩, fun y => ?_⟩
  exact hconst ⟨Classical.choose (hq (q y.1)), hmem ⟨q y.1, y.2⟩⟩ y
    (Classical.choose_spec (hq (q y.1)))

theorem mem_of_mem_image {α : Type u} {U : Set α} {W : Set U} {a : α}
    (h : a ∈ Subtype.val '' W) : a ∈ U := by
  obtain ⟨x, _, rfl⟩ := h
  exact x.2

theorem mk_mem_of_mem_image {α : Type u} {U : Set α} {W : Set U} {a : α}
    (h : a ∈ Subtype.val '' W) : (⟨a, mem_of_mem_image h⟩ : U) ∈ W := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hx

-- Unfolding lemmas for the structure sheaves

theorem openSubspace_isReg_iff {k : Type u} [CommRing k] {α : Type u} {tα : TopologicalSpace α}
    (sX : FunctionRingedSpace k α) (U : Set α) (hU : IsOpen U) (W : Set U) (hW : IsOpen W)
    (f : W → k) :
    f ∈ (sX.openSubspace U hU).isReg W hW ↔
      (fun y : Subtype.val '' W => f ⟨⟨y.1, mem_of_mem_image y.2⟩, mk_mem_of_mem_image y.2⟩) ∈
        sX.isReg (Subtype.val '' W) (hU.isOpenMap_subtype_val W hW) :=
  Iff.rfl

theorem isReg_congr {k : Type u} [CommRing k] {α : Type u} {tα : TopologicalSpace α}
    (sX : FunctionRingedSpace k α) {U : Set α} (hU : IsOpen U) {f g : U → k}
    (hf : f ∈ sX.isReg U hU) (h : ∀ x, g x = f x) : g ∈ sX.isReg U hU := by
  have e : g = f := funext h
  rw [e]
  exact hf

theorem mem_invariantRegSubring {G : Type u} [Group G] {k : Type u} [CommRing k] {α : Type u}
    {tα : TopologicalSpace α} {sY : FunctionRingedSpace k α} (act : RingedGroupAction G sY)
    (U : Set α) (hU : IsOpen U) (hSt : IsGStable act U) (f : U → k) :
    f ∈ invariantRegSubring act U hU hSt ↔
      (f ∈ sY.isReg U hU ∧
        ∀ (g : G) (y : U), f ⟨(act.actHom g).toFun y.1, hSt g y.1 y.2⟩ = f y) :=
  Iff.rfl

-- A criterion for geometric quotients

theorem pullback_injective {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) (hInv : IsGInvariant act q)
    (hsurj : Function.Surjective q.toFun) (V : Set β) (hV : IsOpen V) :
    Function.Injective (pullbackToInvariants act q hInv V hV) := by
  intro f₁ f₂ h
  apply Subtype.ext
  apply fun_eq_of_surj q.toFun hsurj
  intro y hy
  have h2 := congrArg Subtype.val h
  exact congrFun h2 ⟨y, hy⟩

theorem isGeometricQuotient_of {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) (hInv : IsGInvariant act q)
    (hsurj : Function.Surjective q.toFun)
    (horb : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ → ∃ g : G, (act.actHom g).toFun y₁ = y₂)
    (hopen : IsOpenMap q.toFun)
    (hdesc : ∀ (V : Set β) (hV : IsOpen V) (F : q.toFun ⁻¹' V → k),
      F ∈ sY.isReg (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun) →
      (∀ y₁ y₂ : q.toFun ⁻¹' V, q.toFun y₁.1 = q.toFun y₂.1 → F y₁ = F y₂) →
      ∃ f : V → k, f ∈ sZ.isReg V hV ∧ ∀ y : q.toFun ⁻¹' V, f ⟨q.toFun y.1, y.2⟩ = F y) :
    IsGeometricQuotient act q :=
  { invariant := hInv
    surjective := hsurj
    fibers_eq_orbits := fun y₁ y₂ =>
      ⟨horb y₁ y₂, fun ⟨g, hg⟩ => by rw [← hg, hInv g y₁]⟩
    isOpenMap := hopen
    isQuotientMap := hopen.isQuotientMap q.continuous_toFun hsurj
    sheaf_iso := fun V hV => by
      refine ⟨pullback_injective act q hInv hsurj V hV, ?_⟩
      intro F
      have hF := (mem_invariantRegSubring _ _ _ _ _).mp F.2
      obtain ⟨f, hf, hfF⟩ := hdesc V hV F.1 hF.1 (by
        intro y₁ y₂ e
        obtain ⟨g, hg⟩ := horb y₁.1 y₂.1 e
        exact (hF.2 g y₁).symm.trans (congrArg F.1 (Subtype.ext hg)))
      exact ⟨⟨f, hf⟩, Subtype.ext (funext hfF)⟩ }

/-- Descent of invariant regular functions along a geometric quotient. -/
theorem desc_of_geom {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hq : IsGeometricQuotient act q) (V : Set β) (hV : IsOpen V)
    (F : q.toFun ⁻¹' V → k) (hF : F ∈ sY.isReg (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun))
    (hconst : ∀ y₁ y₂ : q.toFun ⁻¹' V, q.toFun y₁.1 = q.toFun y₂.1 → F y₁ = F y₂) :
    ∃ f : V → k, f ∈ sZ.isReg V hV ∧ ∀ y : q.toFun ⁻¹' V, f ⟨q.toFun y.1, y.2⟩ = F y := by
  obtain ⟨f, hf⟩ := (hq.sheaf_iso V hV).2 ⟨F, (mem_invariantRegSubring _ _ _ _ _).mpr
    ⟨hF, fun g y => hconst ⟨(act.actHom g).toFun y.1, (by
        show q.toFun ((act.actHom g).toFun y.1) ∈ V
        rw [hq.invariant g y.1]
        exact y.2)⟩ y (hq.invariant g y.1)⟩⟩
  exact ⟨f.1, f.2, fun y => congrFun (congrArg Subtype.val hf) y⟩

-- Part 1: geometric quotients are categorical quotients

theorem geom_to_cat {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hq : IsGeometricQuotient act q) : IsCategoricalQuotient act q := by
  refine ⟨hq.invariant, ?_⟩
  intro γ tγ sW h hh
  have hconst : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ → h.toFun y₁ = h.toFun y₂ := by
    intro y₁ y₂ e
    obtain ⟨g, hg⟩ := (hq.fibers_eq_orbits y₁ y₂).mp e
    rw [← hg, hh g y₁]
  obtain ⟨hb, key⟩ : ∃ hb : β → γ, ∀ y, hb (q.toFun y) = h.toFun y :=
    ⟨fun z => h.toFun (Classical.choose (hq.surjective z)), fun y =>
      hconst (Classical.choose (hq.surjective (q.toFun y))) y
        (Classical.choose_spec (hq.surjective (q.toFun y)))⟩
  have hcont : Continuous hb := by
    rw [hq.isQuotientMap.continuous_iff]
    have e : hb ∘ q.toFun = h.toFun := funext key
    rw [e]
    exact h.continuous_toFun
  have hpb : ∀ (V : Set γ) (hV : IsOpen V) (f : V → k), f ∈ sW.isReg V hV →
      (fun x : hb ⁻¹' V => f ⟨hb x.1, x.2⟩) ∈ sZ.isReg (hb ⁻¹' V) (hV.preimage hcont) := by
    intro V hV f hf
    have hV' : IsOpen (hb ⁻¹' V) := hV.preimage hcont
    have hsub : q.toFun ⁻¹' (hb ⁻¹' V) ⊆ h.toFun ⁻¹' V := by
      intro y hy
      show h.toFun y ∈ V
      rw [← key]
      exact hy
    obtain ⟨f', hf'reg, hf'⟩ := desc_of_geom act q hq (hb ⁻¹' V) hV' _
      (sY.res_mem (hV.preimage h.continuous_toFun) (hV'.preimage q.continuous_toFun) hsub _
        (h.pullback_mem V hV f hf))
      (fun y₁ y₂ e => congrArg f (Subtype.ext (hconst y₁.1 y₂.1 e)))
    have heq : (fun x : hb ⁻¹' V => f ⟨hb x.1, x.2⟩) = f' :=
      fun_eq_of_surj q.toFun hq.surjective _ _ (fun y hy => by
        have hy2 : y ∈ q.toFun ⁻¹' (hb ⁻¹' V) := hy
        have e1 : f' ⟨q.toFun y, hy⟩ = f ⟨h.toFun y, hsub hy2⟩ := hf' ⟨y, hy⟩
        have e2 : f ⟨hb (q.toFun y), hy⟩ = f ⟨h.toFun y, hsub hy2⟩ :=
          congrArg f (Subtype.ext (key y))
        exact e2.trans e1.symm)
    rw [heq]
    exact hf'reg
  refine ⟨⟨hb, hcont, hpb⟩, key, ?_⟩
  intro hbar' hspec
  obtain ⟨φ, hφc, hφp⟩ := hbar'
  have hφ : φ = hb := by
    funext z
    obtain ⟨y, rfl⟩ := hq.surjective z
    exact (hspec y).trans (key y).symm
  subst hφ
  rfl

-- Part 2: quotients with a section

theorem geom_of_section {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ) (s : RingedMorphism sZ sY)
    (hInv : IsGInvariant act q) (hqs : ∀ z, q.toFun (s.toFun z) = z)
    (horb : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ → ∃ g : G, (act.actHom g).toFun y₁ = y₂) :
    IsGeometricQuotient act q := by
  have hsurj : Function.Surjective q.toFun := fun z => ⟨s.toFun z, hqs z⟩
  have hopen : IsOpenMap q.toFun := by
    intro O hO
    have heq : q.toFun '' O = s.toFun ⁻¹' (⋃ g : G, (act.actHom g).toFun ⁻¹' O) := by
      ext z
      constructor
      · rintro ⟨y, hyO, rfl⟩
        obtain ⟨g, hg⟩ := horb (s.toFun (q.toFun y)) y (hqs _)
        rw [Set.mem_preimage, Set.mem_iUnion]
        refine ⟨g, ?_⟩
        show (act.actHom g).toFun (s.toFun (q.toFun y)) ∈ O
        rw [hg]
        exact hyO
      · intro hz
        rw [Set.mem_preimage, Set.mem_iUnion] at hz
        obtain ⟨g, hg⟩ := hz
        exact ⟨(act.actHom g).toFun (s.toFun z), hg, by rw [hInv g (s.toFun z), hqs]⟩
    rw [heq]
    exact (isOpen_iUnion fun g => hO.preimage (act.actHom g).continuous_toFun).preimage
      s.continuous_toFun
  refine isGeometricQuotient_of act q hInv hsurj horb hopen ?_
  intro V hV F hF hconst
  have hmem : ∀ z : V, s.toFun z.1 ∈ q.toFun ⁻¹' V := by
    intro z
    show q.toFun (s.toFun z.1) ∈ V
    rw [hqs]
    exact z.2
  refine ⟨fun z => F ⟨s.toFun z.1, hmem z⟩, ?_, ?_⟩
  · exact sZ.res_mem ((hV.preimage q.continuous_toFun).preimage s.continuous_toFun) hV
      (fun z hz => hmem ⟨z, hz⟩) _ (s.pullback_mem _ _ F hF)
  · intro y
    exact hconst ⟨s.toFun (q.toFun y.1), hmem ⟨q.toFun y.1, y.2⟩⟩ y (hqs (q.toFun y.1))

theorem trivial_geom {G : Type u} [Group G] {k : Type u} [CommRing k]
    (T : TrivialAssociatedData k G) :
    @IsGeometricQuotient G _ k _ _ _ T.topXGF T.topXF T.sXGF T.sXF T.diagAct T.phi := by
  have hmul : ∀ (a b : G) (f : T.F),
      T.fiberAct.smul a (T.fiberAct.smul b f) = T.fiberAct.smul (a * b) f :=
    fun a b f => (T.fiberAct.mul_smul a b f).symm
  have hone : ∀ f : T.F, T.fiberAct.smul 1 f = f := T.fiberAct.one_smul
  refine geom_of_section T.diagAct T.phi T.sec ?_ ?_ ?_
  · rintro h ⟨⟨x, g⟩, f⟩
    rw [T.diagAct_eq, T.phi_eq, T.phi_eq, hmul, inv_mul_cancel_right]
  · rintro ⟨x, f⟩
    rw [T.sec_eq, T.phi_eq, hone]
  · rintro ⟨⟨x₁, g₁⟩, f₁⟩ ⟨⟨x₂, g₂⟩, f₂⟩ e
    rw [T.phi_eq, T.phi_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, hf⟩ := e
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    rw [T.diagAct_eq, mul_inv_rev, inv_inv, mul_inv_cancel_left, ← hmul, hf, hmul,
      inv_mul_cancel, hone]

-- Part 3: being a geometric quotient is local on the target

theorem geom_of_local {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
    {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hInv : IsGInvariant act q)
    {ι : Type u} (V : ι → Set β) (hV : ∀ i, IsOpen (V i))
    (hcov : (Set.univ : Set β) ⊆ ⋃ i, V i)
    (hloc : ∀ i, IsGeometricQuotient
        (act.restrict (q.toFun ⁻¹' V i) ((hV i).preimage q.continuous_toFun)
          (fun g y hy => by
            change q.toFun ((act.actHom g).toFun y) ∈ V i
            rw [hInv g y]
            exact hy))
        (q.restrictToOpen (V i) (hV i))) :
    IsGeometricQuotient act q := by
  have hsurj : Function.Surjective q.toFun := by
    intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ z))
    obtain ⟨y, hy⟩ := (hloc i).surjective ⟨z, hi⟩
    exact ⟨y.1, congrArg Subtype.val hy⟩
  have horb : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ → ∃ g : G, (act.actHom g).toFun y₁ = y₂ := by
    intro y₁ y₂ e
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (q.toFun y₁)))
    have h₂ : q.toFun y₂ ∈ V i := by
      rw [← e]
      exact hi
    obtain ⟨g, hg⟩ := ((hloc i).fibers_eq_orbits ⟨y₁, hi⟩ ⟨y₂, h₂⟩).mp (Subtype.ext e)
    exact ⟨g, congrArg Subtype.val hg⟩
  have hopen : IsOpenMap q.toFun := by
    intro O hO
    have heq : q.toFun '' O = ⋃ i, (Subtype.val : V i → β) ''
        ((q.restrictToOpen (V i) (hV i)).toFun '' ((Subtype.val : q.toFun ⁻¹' V i → α) ⁻¹' O)) := by
      ext z
      constructor
      · rintro ⟨y, hyO, rfl⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (q.toFun y)))
        exact Set.mem_iUnion.mpr ⟨i, ⟨q.toFun y, hi⟩, ⟨⟨y, hi⟩, hyO, rfl⟩, rfl⟩
      · intro hz
        obtain ⟨i, w, ⟨y, hyO, hyw⟩, hwz⟩ := Set.mem_iUnion.mp hz
        exact ⟨y.1, hyO, (congrArg Subtype.val hyw).trans hwz⟩
    rw [heq]
    exact isOpen_iUnion fun i => (hV i).isOpenMap_subtype_val _
      ((hloc i).isOpenMap _ (hO.preimage continuous_subtype_val))
  refine isGeometricQuotient_of act q hInv hsurj horb hopen ?_
  intro W hW F hF hconst
  obtain ⟨f, hfq⟩ := exists_desc q.toFun hsurj W F hconst
  refine ⟨f, ?_, hfq⟩
  refine sZ.sheaf_glue hW f (fun i => Subtype.val '' ((Subtype.val : V i → β) ⁻¹' W))
    (fun i => (hV i).isOpenMap_subtype_val _ (hW.preimage continuous_subtype_val))
    (fun i => by
      rintro _ ⟨x, hx, rfl⟩
      exact hx) ?_ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ z))
    exact Set.mem_iUnion.mpr ⟨i, ⟨z, hi⟩, hz, rfl⟩
  · intro i
    have hWi : IsOpen ((Subtype.val : V i → β) ⁻¹' W) := hW.preimage continuous_subtype_val
    have hFi : (fun y : (q.restrictToOpen (V i) (hV i)).toFun ⁻¹' ((Subtype.val : V i → β) ⁻¹' W) =>
          F ⟨y.1.1, y.2⟩) ∈
        (sY.openSubspace (q.toFun ⁻¹' V i) ((hV i).preimage q.continuous_toFun)).isReg
          ((q.restrictToOpen (V i) (hV i)).toFun ⁻¹' ((Subtype.val : V i → β) ⁻¹' W))
          (hWi.preimage (q.restrictToOpen (V i) (hV i)).continuous_toFun) :=
      (openSubspace_isReg_iff _ _ _ _ _ _).mpr
        (sY.res_mem (hW.preimage q.continuous_toFun) _ (by
          rintro _ ⟨y, hy, rfl⟩
          exact hy) F hF)
    obtain ⟨fi, hfi_reg, hfi⟩ := desc_of_geom _ _ (hloc i) _ hWi _ hFi
      (fun y₁ y₂ e => hconst ⟨y₁.1.1, y₁.2⟩ ⟨y₂.1.1, y₂.2⟩ (congrArg Subtype.val e))
    refine isReg_congr sZ _ ((openSubspace_isReg_iff _ _ _ _ _ _).mp hfi_reg) ?_
    rintro ⟨z, hz⟩
    obtain ⟨⟨w, hwV⟩, hwW, rfl⟩ := hz
    obtain ⟨y, hy⟩ := (hloc i).surjective ⟨w, hwV⟩
    have hyw : q.toFun y.1 = w := congrArg Subtype.val hy
    subst hyw
    exact (hfq ⟨y.1, hwW⟩).trans (hfi ⟨y, hwW⟩).symm

-- Transport along isomorphisms

theorem geom_transport {G : Type u} [Group G] {k : Type u} [CommRing k]
    {α β α' β' : Type u} {tα : TopologicalSpace α} {tβ : TopologicalSpace β}
    {tα' : TopologicalSpace α'} {tβ' : TopologicalSpace β'}
    {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
    {sY' : FunctionRingedSpace k α'} {sZ' : FunctionRingedSpace k β'}
    (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (act' : RingedGroupAction G sY') (q' : RingedMorphism sY' sZ')
    (a : RingedIso sY sY') (b : RingedIso sZ sZ')
    (hequiv : ∀ (g : G) (y : α),
      a.toHom.toFun ((act.actHom g).toFun y) = (act'.actHom g).toFun (a.toHom.toFun y))
    (hcomm : ∀ y : α, b.toHom.toFun (q.toFun y) = q'.toFun (a.toHom.toFun y))
    (hq' : IsGeometricQuotient act' q') : IsGeometricQuotient act q := by
  have hqform : ∀ y, q.toFun y = b.invHom.toFun (q'.toFun (a.toHom.toFun y)) := by
    intro y
    rw [← hcomm, b.left_inv]
  have hInv : IsGInvariant act q := by
    intro g y
    rw [hqform, hqform, hequiv, hq'.invariant g (a.toHom.toFun y)]
  have hsurj : Function.Surjective q.toFun := by
    intro z
    obtain ⟨y', hy'⟩ := hq'.surjective (b.toHom.toFun z)
    refine ⟨a.invHom.toFun y', ?_⟩
    rw [hqform, a.right_inv, hy', b.left_inv]
  have horb : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ → ∃ g : G, (act.actHom g).toFun y₁ = y₂ := by
    intro y₁ y₂ e
    have e' : q'.toFun (a.toHom.toFun y₁) = q'.toFun (a.toHom.toFun y₂) := by
      rw [← hcomm, ← hcomm, e]
    obtain ⟨g, hg⟩ := (hq'.fibers_eq_orbits _ _).mp e'
    refine ⟨g, ?_⟩
    have h3 := congrArg a.invHom.toFun ((hequiv g y₁).trans hg)
    rwa [a.left_inv, a.left_inv] at h3
  have hopen : IsOpenMap q.toFun := by
    intro O hO
    have heq : q.toFun '' O = b.toHom.toFun ⁻¹' (q'.toFun '' (a.invHom.toFun ⁻¹' O)) := by
      ext z
      constructor
      · rintro ⟨y, hyO, rfl⟩
        refine ⟨a.toHom.toFun y, ?_, (hcomm y).symm⟩
        show a.invHom.toFun (a.toHom.toFun y) ∈ O
        rw [a.left_inv]
        exact hyO
      · rintro ⟨y', hy'O, hy'⟩
        refine ⟨a.invHom.toFun y', hy'O, ?_⟩
        rw [hqform, a.right_inv, hy', b.left_inv]
    rw [heq]
    exact (hq'.isOpenMap _ (hO.preimage a.invHom.continuous_toFun)).preimage
      b.toHom.continuous_toFun
  refine isGeometricQuotient_of act q hInv hsurj horb hopen ?_
  intro V hV F hF hconst
  have hV' : IsOpen (b.invHom.toFun ⁻¹' V) := hV.preimage b.invHom.continuous_toFun
  have hmemA : ∀ y' : q'.toFun ⁻¹' (b.invHom.toFun ⁻¹' V),
      a.invHom.toFun y'.1 ∈ q.toFun ⁻¹' V := by
    intro y'
    show q.toFun (a.invHom.toFun y'.1) ∈ V
    rw [hqform, a.right_inv]
    exact y'.2
  have hF' : (fun y' : q'.toFun ⁻¹' (b.invHom.toFun ⁻¹' V) =>
        F ⟨a.invHom.toFun y'.1, hmemA y'⟩) ∈
      sY'.isReg (q'.toFun ⁻¹' (b.invHom.toFun ⁻¹' V)) (hV'.preimage q'.continuous_toFun) :=
    sY'.res_mem ((hV.preimage q.continuous_toFun).preimage a.invHom.continuous_toFun) _
      (fun y' hy' => hmemA ⟨y', hy'⟩) _
      (a.invHom.pullback_mem (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun) F hF)
  obtain ⟨f', hf'reg, hf'⟩ := desc_of_geom act' q' hq' _ hV' _ hF' (by
    intro y₁ y₂ e
    apply hconst
    show q.toFun (a.invHom.toFun y₁.1) = q.toFun (a.invHom.toFun y₂.1)
    rw [hqform, hqform, a.right_inv, a.right_inv, e])
  have hmemB : ∀ z : V, b.toHom.toFun z.1 ∈ b.invHom.toFun ⁻¹' V := by
    intro z
    show b.invHom.toFun (b.toHom.toFun z.1) ∈ V
    rw [b.left_inv]
    exact z.2
  refine ⟨fun z => f' ⟨b.toHom.toFun z.1, hmemB z⟩, ?_, ?_⟩
  · exact sZ.res_mem (hV'.preimage b.toHom.continuous_toFun) hV (fun z hz => hmemB ⟨z, hz⟩) _
      (b.toHom.pullback_mem _ hV' f' hf'reg)
  · intro y
    have hy' : a.toHom.toFun y.1 ∈ q'.toFun ⁻¹' (b.invHom.toFun ⁻¹' V) := by
      show b.invHom.toFun (q'.toFun (a.toHom.toFun y.1)) ∈ V
      rw [← hqform]
      exact y.2
    have h1 : f' ⟨q'.toFun (a.toHom.toFun y.1), hy'⟩ =
        F ⟨a.invHom.toFun (a.toHom.toFun y.1), hmemA ⟨a.toHom.toFun y.1, hy'⟩⟩ :=
      hf' ⟨a.toHom.toFun y.1, hy'⟩
    have h2 : F ⟨a.invHom.toFun (a.toHom.toFun y.1), hmemA ⟨a.toHom.toFun y.1, hy'⟩⟩ = F y :=
      congrArg F (Subtype.ext (a.left_inv y.1))
    have h3 : f' ⟨b.toHom.toFun (q.toFun y.1), hmemB ⟨q.toFun y.1, y.2⟩⟩ =
        f' ⟨q'.toFun (a.toHom.toFun y.1), hy'⟩ :=
      congrArg f' (Subtype.ext (hcomm y.1))
    exact h3.trans (h1.trans h2)

-- Part 4: Zariski locally trivial associated bundles

theorem bundle_geom {G : Type u} [Group G] {k : Type u} [CommRing k]
    (B : ZariskiAssociatedBundleData k G) :
    @IsGeometricQuotient G _ k _ _ _ B.topPF B.topE B.sPF B.sE B.actPF B.q := by
  letI := B.topPF
  letI := B.topE
  letI := B.topX
  refine geom_of_local B.actPF B.q B.q_inv (fun i => B.piE.toFun ⁻¹' B.U i)
    (fun i => (B.hU_open i).preimage B.piE.continuous_toFun) ?_ ?_
  · intro e _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (B.hU_cov (Set.mem_univ (B.piE.toFun e)))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro i
    exact geom_transport _ _ (B.triv i).diagAct (B.triv i).phi (B.isoPF i) (B.isoE i)
      (B.isoPF_equiv i) (B.comm i) (trivial_geom (B.triv i))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_487505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ G _ α β _ _ sY sZ act q hq
    exact Sol.geom_to_cat act q hq
  · intro k _ G _ T
    exact ⟨Sol.trivial_geom T, Sol.geom_to_cat _ _ (Sol.trivial_geom T)⟩
  · intro k _ G _ α β _ _ sY sZ act q hInv ι V hV hcov hloc
    exact Sol.geom_of_local act q hInv V hV hcov hloc
  · intro k _ G _ B
    exact ⟨Sol.bundle_geom B, Sol.geom_to_cat _ _ (Sol.bundle_geom B)⟩
