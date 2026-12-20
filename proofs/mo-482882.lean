import OMAStatements.S_mo_482882
import Mathlib

namespace Sol

open OMA.S_mo_482882
open scoped commutatorElement

theorem perfect_of_surjective {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (h : commutator A = ⊤) : commutator B = ⊤ := by
  rw [commutator_def] at h ⊢
  rw [← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_commutator, h]

theorem comm_mul_central {H : Type} [Group H] (a b u v : H) (hu : ∀ g, g * u = u * g)
    (hv : ∀ g, g * v = v * g) : ⁅a * u, b * v⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * u * (b * v) * (a * u)⁻¹ * (b * v)⁻¹
      = a * (u * (b * v)) * u⁻¹ * a⁻¹ * (v⁻¹ * b⁻¹) := by group
    _ = a * ((b * v) * u) * u⁻¹ * a⁻¹ * (v⁻¹ * b⁻¹) := by rw [← hu (b * v)]
    _ = a * b * (v * a⁻¹) * v⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * v) * v⁻¹ * b⁻¹ := by rw [← hv a⁻¹]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem comm_central_eq {H : Type} [Group H] (a b a' b' : H)
    (ha : a⁻¹ * a' ∈ Subgroup.center H) (hb : b⁻¹ * b' ∈ Subgroup.center H) :
    ⁅a', b'⁆ = ⁅a, b⁆ := by
  rw [Subgroup.mem_center_iff] at ha hb
  have h := comm_mul_central a b (a⁻¹ * a') (b⁻¹ * b') ha hb
  rwa [mul_inv_cancel_left, mul_inv_cancel_left] at h

theorem fix_of_central {H : Type} [Group H] (hp : commutator H = ⊤) (φ : H →* H)
    (hc : ∀ g : H, g⁻¹ * φ g ∈ Subgroup.center H) (g : H) : φ g = g := by
  let K : Subgroup H :=
    { carrier := {y | φ y = y}
      mul_mem' := fun {a b} ha hb => by
        show φ (a * b) = a * b
        have ha' : φ a = a := ha
        have hb' : φ b = b := hb
        rw [map_mul, ha', hb']
      one_mem' := map_one φ
      inv_mem' := fun {a} ha => by
        show φ a⁻¹ = a⁻¹
        have ha' : φ a = a := ha
        rw [map_inv, ha'] }
  have hle : commutator H ≤ K := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    show φ ⁅a, b⁆ = ⁅a, b⁆
    rw [map_commutatorElement]
    exact comm_central_eq a b (φ a) (φ b) (hc a) (hc b)
  have hg : g ∈ commutator H := by
    rw [hp]
    exact Subgroup.mem_top g
  exact hle hg

theorem core_almost {G : Type} [Group G] (G₀ : Subgroup G) (hG₀ : G₀.Normal)
    (N : Subgroup G) [N.Normal]
    (hperf : commutator G₀ = ⊤) (hcent : Subgroup.centralizer (G₀ : Set G) = N)
    (hNZ : N.comap G₀.subtype = Subgroup.center G₀)
    (hsimple : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀)) :
    IsAlmostSimpleGroup (G ⧸ N) := by
  have hker : ((QuotientGroup.mk' N).comp G₀.subtype).ker = Subgroup.center G₀ := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', hNZ]
  have hrange : ((QuotientGroup.mk' N).comp G₀.subtype).range = G₀.map (QuotientGroup.mk' N) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have eS : (G₀ ⧸ Subgroup.center G₀) ≃* G₀.map (QuotientGroup.mk' N) :=
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange ((QuotientGroup.mk' N).comp G₀.subtype))).trans
      (MulEquiv.subgroupCongr hrange)
  refine ⟨G₀.map (QuotientGroup.mk' N), hG₀.map _ (QuotientGroup.mk'_surjective N), ?_, ?_, ?_⟩
  · haveI : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀) := hsimple
    exact eS.symm.isSimpleGroup
  · have hsurj : Function.Surjective
        (eS.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G₀))) := by
      intro y
      obtain ⟨z, rfl⟩ := eS.surjective y
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G₀) z
      exact ⟨w, rfl⟩
    exact perfect_of_surjective _ hsurj hperf
  · rw [eq_bot_iff]
    intro y hy
    rw [Subgroup.mem_centralizer_iff] at hy
    rw [Subgroup.mem_bot]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← hcent, Subgroup.mem_centralizer_iff]
    haveI := hG₀
    have hc : ∀ g : G₀, g⁻¹ * (MulAut.conjNormal x⁻¹).toMonoidHom g ∈ Subgroup.center G₀ := by
      intro g
      rw [← hNZ, Subgroup.mem_comap]
      have h1 := (hy (QuotientGroup.mk' N g) (Subgroup.mem_map_of_mem (QuotientGroup.mk' N) g.2)).symm
      rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq] at h1
      have e1 : G₀.subtype (g⁻¹ * (MulAut.conjNormal x⁻¹).toMonoidHom g) =
          (x * (g : G))⁻¹ * ((g : G) * x) := by
        have e2 : G₀.subtype (g⁻¹ * (MulAut.conjNormal x⁻¹).toMonoidHom g) =
            (g : G)⁻¹ * (x⁻¹ * (g : G) * x⁻¹⁻¹) := by
          first
          | rfl
          | simp
        rw [e2]
        group
      rw [e1]
      exact h1
    have hfix := fix_of_central hperf (MulAut.conjNormal x⁻¹).toMonoidHom hc
    intro h hh
    have h2 : x⁻¹ * h * x⁻¹⁻¹ = h := by
      have h3 := congrArg Subtype.val (hfix ⟨h, hh⟩)
      first
      | exact h3
      | simpa using h3
    calc h * x = x * (x⁻¹ * h * x⁻¹⁻¹) := by group
      _ = x * h := by rw [h2]

theorem top_comap_center (G : Type) [Group G] :
    (Subgroup.center G).comap (⊤ : Subgroup G).subtype = Subgroup.center (⊤ : Subgroup G) := by
  ext g
  rw [Subgroup.mem_comap, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro hg k
    exact Subtype.ext (hg k)
  · intro hg k
    exact congrArg Subtype.val (hg ⟨k, Subgroup.mem_top k⟩)

theorem p1 : ∀ (G : Type) [Group G], IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  intro G _
  have hs : Function.Surjective (⊤ : Subgroup G).subtype :=
    fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  have hNZ := top_comap_center G
  have hmap : (Subgroup.center (⊤ : Subgroup G)).map (⊤ : Subgroup G).subtype =
      Subgroup.center G := by
    rw [← hNZ, Subgroup.map_comap_eq_self_of_surjective hs]
  have hcT : Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = centerSubgroup (⊤ : Subgroup G) := by
    unfold centerSubgroup
    rw [hmap, Subgroup.coe_top, Subgroup.centralizer_univ]
  have hmapc : (Subgroup.center (⊤ : Subgroup G)).map
      (Subgroup.topEquiv (G := G) : (⊤ : Subgroup G) →* G) = Subgroup.center G := by
    have h : (Subgroup.topEquiv (G := G) : (⊤ : Subgroup G) →* G) = (⊤ : Subgroup G).subtype :=
      MonoidHom.ext fun _ => rfl
    rw [h, hmap]
  have e : ((⊤ : Subgroup G) ⧸ Subgroup.center (⊤ : Subgroup G)) ≃* (G ⧸ Subgroup.center G) :=
    QuotientGroup.congr (Subgroup.center (⊤ : Subgroup G)) (Subgroup.center G)
      (Subgroup.topEquiv (G := G)) hmapc
  constructor
  · intro h
    obtain ⟨_, h2, _, h4⟩ := h
    refine ⟨perfect_of_surjective (⊤ : Subgroup G).subtype hs h2, ?_⟩
    haveI := h4
    exact e.symm.isSimpleGroup
  · intro h
    obtain ⟨h1, h2⟩ := h
    refine ⟨⟨fun _ _ _ => Subgroup.mem_top _⟩,
      perfect_of_surjective (Subgroup.topEquiv (G := G)).symm.toMonoidHom
        (Subgroup.topEquiv (G := G)).symm.surjective h1, hcT, ?_⟩
    haveI := h2
    exact e.isSimpleGroup

theorem p2 : ∀ (G : Type) [Group G] (G₀ : Subgroup G),
    Subgroup.center G₀ = ⊥ →
      (IsNearlySimple G₀ ↔
        G₀.Normal ∧ IsSimpleGroup G₀ ∧ commutator G₀ = ⊤ ∧
        Subgroup.centralizer (G₀ : Set G) = ⊥) := by
  intro G _ G₀ hZ
  have hcs : centerSubgroup G₀ = ⊥ := by
    unfold centerSubgroup
    rw [hZ, Subgroup.map_bot]
  have e : (G₀ ⧸ Subgroup.center G₀) ≃* G₀ :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, ?_, h2, h3.trans hcs⟩
    haveI := h4
    exact e.symm.isSimpleGroup
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h3, h4.trans hcs.symm, ?_⟩
    haveI := h2
    exact e.isSimpleGroup

theorem p3 : ∀ (G : Type) [Group G] (G₀ : Subgroup G),
    IsNearlySimple G₀ →
      (centerSubgroup G₀).Normal ∧
      Subgroup.center G ≤ centerSubgroup G₀ ∧
      ∀ [hN : (centerSubgroup G₀).Normal],
        IsAlmostSimpleGroup (G ⧸ centerSubgroup G₀) := by
  intro G _ G₀ h
  obtain ⟨hnorm, hperf, hcent, hsimple⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcent]
    haveI := hnorm
    infer_instance
  · rw [← hcent]
    exact Subgroup.center_le_centralizer _
  · intro hN
    exact core_almost G₀ hnorm (centerSubgroup G₀) hperf hcent
      (Subgroup.comap_map_eq_self_of_injective G₀.subtype_injective _) hsimple

theorem p4 : ∀ (G : Type) [Group G],
    IsQuasisimple G →
      ¬ (∀ x y : G, x * y = y * x) ∧
      IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
  intro G _ hq
  have hns := (p1 G).mpr hq
  obtain ⟨h1, h2, _, h4⟩ := hns
  obtain ⟨_, hsimp⟩ := hq
  constructor
  · intro hab
    haveI := hsimp
    obtain ⟨a, b, hne⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
    apply hne
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have ha : a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun g => hab g a)
    have hb : b ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (fun g => hab g b)
    rw [(QuotientGroup.eq_one_iff a).mpr ha, (QuotientGroup.eq_one_iff b).mpr hb]
  · have hcT : Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = Subgroup.center G := by
      rw [Subgroup.coe_top, Subgroup.centralizer_univ]
    exact core_almost (⊤ : Subgroup G) h1 (Subgroup.center G) h2 hcT (top_comap_center G) h4

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_482882.main :=
  ⟨Sol.p1, Sol.p2, Sol.p3, Sol.p4⟩
