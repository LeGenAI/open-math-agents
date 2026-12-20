import OMAStatements.S_mo_214931
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Commute.Basic

namespace Sol

open OMA.S_mo_214931

/-! The defining relation and the universal property -/

theorem hnn_rel {G H : Type*} [Group G] [Group H] (α β : H →* G) (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  rw [← mul_inv_eq_one]
  have hm : ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) : Monoid.Coprod G (Multiplicative ℤ)) *
      Monoid.Coprod.inl (α h) * (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
      (Monoid.Coprod.inl (β h))⁻¹) ∈ hnnRel α β :=
    Subgroup.subset_normalClosure (Set.mem_range_self h)
  have h2 := (QuotientGroup.eq_one_iff _).2 hm
  first
    | (rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h2; exact h2)
    | exact h2
    | simpa [hnnStable, hnnInl] using h2

noncomputable def liftHom {G H K : Type*} [Group G] [Group H] [Group K] (α β : H →* G)
    (f : G →* K) (t : K) (hf : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) : HNNExt α β →* K :=
  QuotientGroup.lift (hnnRel α β) (Monoid.Coprod.lift f (zpowersHom K t)) (by
    refine Subgroup.normalClosure_le_normal ?_
    intro x hx
    obtain ⟨h, rfl⟩ := hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    first
      | (simp only [map_mul, map_inv, Monoid.Coprod.lift_apply_inl,
          Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd, zpow_one];
         rw [hf h, mul_inv_cancel])
      | simp [hf h])

theorem liftHom_inl {G H K : Type*} [Group G] [Group H] [Group K] (α β : H →* G)
    (f : G →* K) (t : K) (hf : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) (g : G) :
    liftHom α β f t hf (hnnInl α β g) = f g := by
  first
    | rfl
    | simp [liftHom, hnnInl]

theorem liftHom_stable {G H K : Type*} [Group G] [Group H] [Group K] (α β : H →* G)
    (f : G →* K) (t : K) (hf : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    liftHom α β f t hf (hnnStable α β) = t := by
  first
    | (show Monoid.Coprod.lift f (zpowersHom K t)
          (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) = t
       rw [Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd, zpow_one])
    | simp [liftHom, hnnStable]

theorem hom_ext' {G H K : Type*} [Group G] [Group H] [Group K] (α β : H →* G)
    {Φ Ψ : HNNExt α β →* K} (h1 : ∀ g, Φ (hnnInl α β g) = Ψ (hnnInl α β g))
    (h2 : Φ (hnnStable α β) = Ψ (hnnStable α β)) : Φ = Ψ := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · first
      | exact MonoidHom.ext fun g => h1 g
      | (ext g; simpa [hnnInl] using h1 g)
  · first
      | exact MonoidHom.ext_mint h2
      | (ext; simpa [hnnStable] using h2)

theorem part1 {G H : Type*} [Group G] [Group H] (α β : H →* G) :
    (∀ h : H, hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h)) ∧
      (∀ (K : Type) [Group K] (f : G →* K) (t : K),
        (∀ h : H, t * f (α h) * t⁻¹ = f (β h)) →
        ∃! Φ : HNNExt α β →* K,
          Φ.comp (hnnInl α β) = f ∧ Φ (hnnStable α β) = t) := by
  refine ⟨hnn_rel α β, ?_⟩
  intro K _ f t hf
  refine ⟨liftHom α β f t hf,
    ⟨MonoidHom.ext fun g => liftHom_inl α β f t hf g, liftHom_stable α β f t hf⟩, ?_⟩
  rintro Φ ⟨h1, h2⟩
  apply hom_ext' α β
  · intro g
    rw [liftHom_inl]
    exact DFunLike.congr_fun h1 g
  · rw [h2, liftHom_stable]

/-! The map onto the integers -/

noncomputable def piHom {G H : Type*} [Group G] [Group H] (α β : H →* G) :
    HNNExt α β →* Multiplicative ℤ :=
  liftHom α β 1 (Multiplicative.ofAdd 1) (fun h => by
    first
      | simp only [MonoidHom.one_apply, mul_one, mul_inv_cancel]
      | simp)

theorem part3 {G H : Type*} [Group G] [Group H] (α β : H →* G) :
    (∃ π : HNNExt α β →* Multiplicative ℤ,
        Function.Surjective π ∧
        (∀ g : G, π (hnnInl α β g) = 1) ∧
        π (hnnStable α β) = Multiplicative.ofAdd (1 : ℤ)) ∧
      (Function.Injective α → Function.Injective β →
        ∀ n : ℤ, (hnnStable α β) ^ n ∈ (hnnInl α β).range ↔ n = 0) := by
  have hπg : ∀ g : G, piHom α β (hnnInl α β g) = 1 := by
    intro g
    first
      | exact liftHom_inl α β _ _ _ g
      | simp only [piHom, liftHom_inl, MonoidHom.one_apply]
  have hπt : piHom α β (hnnStable α β) = Multiplicative.ofAdd (1 : ℤ) := by
    first
      | exact liftHom_stable α β _ _ _
      | simp only [piHom, liftHom_stable]
  have hπn : ∀ n : ℤ, piHom α β (hnnStable α β ^ n) = Multiplicative.ofAdd n := by
    intro n
    rw [map_zpow, hπt, ← Int.ofAdd_mul, one_mul]
  refine ⟨⟨piHom α β, fun m => ⟨hnnStable α β ^ (Multiplicative.toAdd m), ?_⟩, hπg, hπt⟩, ?_⟩
  · rw [hπn, ofAdd_toAdd]
  · intro _ _ n
    constructor
    · intro hmem
      obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hmem
      have h1 := congrArg (piHom α β) hg
      rw [hπg, hπn] at h1
      exact ofAdd_eq_one.1 h1.symm
    · rintro rfl
      exact MonoidHom.mem_range.2 ⟨1, by rw [map_one, zpow_zero]⟩

/-! Comparison with the Mathlib HNN extension and Britton's lemma -/

noncomputable def phi {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) : α.range ≃* β.range :=
  (MonoidHom.ofInjective hα).symm.trans (MonoidHom.ofInjective hβ)

theorem phi_apply {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) (h : H) :
    ((phi α β hα hβ ⟨α h, MonoidHom.mem_range.2 ⟨h, rfl⟩⟩ : β.range) : G) = β h := by
  have hk : (MonoidHom.ofInjective hα).symm ⟨α h, MonoidHom.mem_range.2 ⟨h, rfl⟩⟩ = h :=
    @hα _ h (MonoidHom.apply_ofInjective_symm hα _)
  first
    | rw [phi, MulEquiv.trans_apply, hk, MonoidHom.ofInjective_apply]
    | simp only [phi, MulEquiv.trans_apply, hk, MonoidHom.ofInjective_apply]
    | simp [phi, hk, MonoidHom.ofInjective_apply]

noncomputable def toHE {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    HNNExt α β →* HNNExtension G α.range β.range (phi α β hα hβ) :=
  liftHom α β HNNExtension.of HNNExtension.t (fun h => by
    have e := HNNExtension.equiv_eq_conj (φ := phi α β hα hβ)
      ⟨α h, MonoidHom.mem_range.2 ⟨h, rfl⟩⟩
    rw [phi_apply] at e
    exact e.symm)

theorem toHE_inl {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) (g : G) :
    toHE α β hα hβ (hnnInl α β g) = HNNExtension.of g := by
  first
    | exact liftHom_inl α β _ _ _ g
    | (simp only [toHE]; exact liftHom_inl α β _ _ _ g)

theorem toHE_stable {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    toHE α β hα hβ (hnnStable α β) = HNNExtension.t := by
  first
    | exact liftHom_stable α β _ _ _
    | (simp only [toHE]; exact liftHom_stable α β _ _ _)

/-- The sign attached to a stable letter. -/
def sgnB : Bool → ℤˣ
  | true => 1
  | false => -1

/-- Translation of a signed step into the Mathlib word format. -/
def toPair {G : Type*} (p : Bool × G) : ℤˣ × G := (sgnB p.1, p.2)

theorem chain_pair {G H : Type*} [Group G] [Group H] (α β : H →* G) :
    ∀ w : List (Bool × G), IsPinchFree α β w →
      List.IsChain (fun a b : Bool × G =>
        (toPair a).2 ∈ HNNExtension.toSubgroup α.range β.range (toPair a).1 →
          (toPair a).1 = (toPair b).1) w := by
  intro w
  induction w with
  | nil => intro _; exact List.isChain_nil
  | cons a l ih =>
    intro hw
    cases l with
    | nil => exact List.isChain_singleton _
    | cons b rest =>
      obtain ⟨ab, ag⟩ := a
      obtain ⟨bb, bg⟩ := b
      cases ab <;> cases bb
      · have hw' : IsPinchFree α β ((false, bg) :: rest) := by
          first
            | exact hw
            | simpa only [IsPinchFree] using hw
            | (unfold IsPinchFree at hw; exact hw)
        exact List.isChain_cons_cons.2 ⟨fun _ => rfl, ih hw'⟩
      · have hw' : ag ∉ β.range ∧ IsPinchFree α β ((true, bg) :: rest) := by
          first
            | exact hw
            | simpa only [IsPinchFree] using hw
            | (unfold IsPinchFree at hw; exact hw)
        refine List.isChain_cons_cons.2 ⟨fun hm => ?_, ih hw'.2⟩
        have hm' : ag ∈ HNNExtension.toSubgroup α.range β.range (-1) := hm
        rw [HNNExtension.toSubgroup_neg_one] at hm'
        exact absurd hm' hw'.1
      · have hw' : ag ∉ α.range ∧ IsPinchFree α β ((false, bg) :: rest) := by
          first
            | exact hw
            | simpa only [IsPinchFree] using hw
            | (unfold IsPinchFree at hw; exact hw)
        refine List.isChain_cons_cons.2 ⟨fun hm => ?_, ih hw'.2⟩
        have hm' : ag ∈ HNNExtension.toSubgroup α.range β.range 1 := hm
        rw [HNNExtension.toSubgroup_one] at hm'
        exact absurd hm' hw'.1
      · have hw' : IsPinchFree α β ((true, bg) :: rest) := by
          first
            | exact hw
            | simpa only [IsPinchFree] using hw
            | (unfold IsPinchFree at hw; exact hw)
        exact List.isChain_cons_cons.2 ⟨fun _ => rfl, ih hw'⟩

/-- The reduced word attached to a pinch-free list of steps. -/
def mkRW {G H : Type*} [Group G] [Group H] (α β : H →* G) (g₀ : G) (w : List (Bool × G))
    (hpf : IsPinchFree α β w) : HNNExtension.NormalWord.ReducedWord G α.range β.range where
  head := g₀
  toList := w.map toPair
  chain := (List.isChain_map toPair).2 (chain_pair α β w hpf)

theorem toHE_eval {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) (w : List (Bool × G)) :
    toHE α β hα hβ (evalHNNTail α β w) =
      ((w.map toPair).map (fun x : ℤˣ × G =>
        (HNNExtension.t : HNNExtension G α.range β.range (phi α β hα hβ)) ^ (x.1 : ℤ) *
          HNNExtension.of x.2)).prod := by
  induction w with
  | nil =>
    first
      | exact map_one _
      | simp [evalHNNTail]
  | cons a rest ih =>
    obtain ⟨b, g⟩ := a
    cases b
    · have e : evalHNNTail α β ((false, g) :: rest) =
          (hnnStable α β)⁻¹ * hnnInl α β g * evalHNNTail α β rest := by
        first
          | rfl
          | simp only [evalHNNTail]
      rw [e, map_mul, map_mul, map_inv, ih, toHE_inl, toHE_stable, List.map_cons, List.map_cons,
        List.prod_cons]
      first
        | simp only [toPair, sgnB, Units.val_neg, Units.val_one, zpow_neg, zpow_one, mul_assoc]
        | simp [toPair, sgnB, mul_assoc]
    · have e : evalHNNTail α β ((true, g) :: rest) =
          hnnStable α β * hnnInl α β g * evalHNNTail α β rest := by
        first
          | rfl
          | simp only [evalHNNTail]
      rw [e, map_mul, map_mul, ih, toHE_inl, toHE_stable, List.map_cons, List.map_cons,
        List.prod_cons]
      first
        | simp only [toPair, sgnB, Units.val_one, zpow_one, mul_assoc]
        | simp [toPair, sgnB, mul_assoc]

theorem part2 {G H : Type*} [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    Function.Injective (hnnInl α β) ∧
      (∀ (g₀ : G) (w : List (Bool × G)), w ≠ [] → IsPinchFree α β w →
        hnnInl α β g₀ * evalHNNTail α β w ∉ (hnnInl α β).range) := by
  refine ⟨fun x y hxy => ?_, fun g₀ w hne hpf hmem => ?_⟩
  · apply HNNExtension.of_injective (φ := phi α β hα hβ)
    rw [← toHE_inl α β hα hβ x, ← toHE_inl α β hα hβ y, hxy]
  · obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hmem
    have hprod : HNNExtension.NormalWord.ReducedWord.prod (phi α β hα hβ) (mkRW α β g₀ w hpf) ∈
        (HNNExtension.of : G →* HNNExtension G α.range β.range (phi α β hα hβ)).range := by
      refine MonoidHom.mem_range.2 ⟨g, ?_⟩
      rw [← toHE_inl α β hα hβ g, hg, map_mul, toHE_inl, toHE_eval]
      first
        | rfl
        | done
    have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range
      (φ := phi α β hα hβ) (w := mkRW α β g₀ w hpf) (hw := hprod)
    have h3 : w.map toPair = [] := hnil
    exact hne (List.map_eq_nil_iff.1 h3)

/-! The case of the identity maps -/

noncomputable def fwd (G : Type*) [Group G] :
    HNNExt (MonoidHom.id G) (MonoidHom.id G) →* G × Multiplicative ℤ :=
  liftHom (MonoidHom.id G) (MonoidHom.id G) (MonoidHom.inl G (Multiplicative ℤ))
    ((1 : G), Multiplicative.ofAdd (1 : ℤ)) (fun h => by
      first
        | (ext <;> simp)
        | (refine Prod.ext ?_ ?_ <;> simp))

theorem commute_id {G : Type*} [Group G] (g : G) :
    Commute (hnnInl (MonoidHom.id G) (MonoidHom.id G) g)
      (hnnStable (MonoidHom.id G) (MonoidHom.id G)) := by
  have e := hnn_rel (MonoidHom.id G) (MonoidHom.id G) g
  first
    | exact (mul_inv_eq_iff_eq_mul.1 e).symm
    | (rw [MonoidHom.id_apply, mul_inv_eq_iff_eq_mul] at e; exact e.symm)

noncomputable def bwd (G : Type*) [Group G] :
    G × Multiplicative ℤ →* HNNExt (MonoidHom.id G) (MonoidHom.id G) :=
  MonoidHom.noncommCoprod (hnnInl (MonoidHom.id G) (MonoidHom.id G))
    (zpowersHom _ (hnnStable (MonoidHom.id G) (MonoidHom.id G)))
    (fun g n => Commute.zpow_right (commute_id g) (Multiplicative.toAdd n))

theorem bwd_mk {G : Type*} [Group G] (g : G) (n : Multiplicative ℤ) :
    bwd G (g, n) = hnnInl (MonoidHom.id G) (MonoidHom.id G) g *
      hnnStable (MonoidHom.id G) (MonoidHom.id G) ^ (Multiplicative.toAdd n) := by
  first
    | rfl
    | simp [bwd]

theorem fwd_inl {G : Type*} [Group G] (g : G) :
    fwd G (hnnInl (MonoidHom.id G) (MonoidHom.id G) g) = (g, 1) := by
  first
    | exact liftHom_inl _ _ _ _ _ g
    | simp only [fwd, liftHom_inl, MonoidHom.inl_apply]

theorem fwd_stable {G : Type*} [Group G] :
    fwd G (hnnStable (MonoidHom.id G) (MonoidHom.id G)) =
      ((1 : G), Multiplicative.ofAdd (1 : ℤ)) := by
  first
    | exact liftHom_stable _ _ _ _ _
    | simp only [fwd, liftHom_stable]

theorem bwd_fwd (G : Type*) [Group G] : (bwd G).comp (fwd G) = MonoidHom.id _ := by
  apply hom_ext'
  · intro g
    rw [MonoidHom.comp_apply, fwd_inl, MonoidHom.id_apply, bwd_mk, toAdd_one, zpow_zero,
      mul_one]
  · rw [MonoidHom.comp_apply, fwd_stable, MonoidHom.id_apply, bwd_mk, toAdd_ofAdd, zpow_one,
      map_one (hnnInl (MonoidHom.id G) (MonoidHom.id G)), one_mul]

theorem fwd_bwd (G : Type*) [Group G] : (fwd G).comp (bwd G) = MonoidHom.id _ := by
  refine MonoidHom.ext fun p => ?_
  obtain ⟨g, n⟩ := p
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, bwd_mk, map_mul, map_zpow, fwd_inl, fwd_stable]
  have e3 : ((1 : G), Multiplicative.ofAdd (1 : ℤ)) =
      MonoidHom.inr G (Multiplicative ℤ) (Multiplicative.ofAdd 1) := rfl
  rw [e3, ← map_zpow (MonoidHom.inr G (Multiplicative ℤ)), ← Int.ofAdd_mul, one_mul,
    ofAdd_toAdd]
  exact Prod.fst_mul_snd (g, n)

noncomputable def equiv4 (G : Type*) [Group G] :
    HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ :=
  MonoidHom.toMulEquiv (fwd G) (bwd G) (bwd_fwd G) (fwd_bwd G)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_214931.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H _ _ α β
    exact Sol.part1 α β
  · intro G H _ _ α β hα hβ
    exact Sol.part2 α β hα hβ
  · intro G H _ _ α β
    exact Sol.part3 α β
  · intro G _
    exact ⟨Sol.equiv4 G⟩
