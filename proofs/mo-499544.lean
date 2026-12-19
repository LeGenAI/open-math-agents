import OMAStatements.S_mo_499544

namespace Sol

open OMA.S_mo_499544

variable {R : Type} [CommRing R] {σ : R →+* R} {r : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

theorem nsmul_val_apply {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    (m : ℕ) (f : Hom F E) (x : X) : (m • f).val x = m • f.val x :=
  map_nsmul (homEval (F := F) (E := E) x) m f

theorem apply_of_nsmul_eq {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    {m : ℕ} {f g : Hom F E} (h : m • f = g) (x : X) : m • f.val x = g.val x := by
  rw [← nsmul_val_apply, h]

theorem hom_ext {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    {f g : Hom F E} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (LinearMap.ext h)

theorem iter_transition {p : ℕ} {A : FilteredFrobenius σ r Y} {D : FilteredFrobenius σ r Z}
    (P : PeriodMaps p A D) (n : ℕ) (a : Y) : p ^ n • (P.j n).val a = (P.j 0).val a := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, P.transition n a, ih]

theorem sep_ext {p : ℕ} {A : FilteredFrobenius σ r Y} {D : FilteredFrobenius σ r Z}
    (P : PeriodMaps p A D) {a b : Y} (h : ∀ n, (P.j n).val a = (P.j n).val b) : a = b :=
  P.separated (funext h)

/-- A compatible system of maps into the torsion levels glues to a map into `A`. -/
theorem lift {p : ℕ} {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D) (t : ℕ → Hom F D)
    (ht1 : ∀ n x, p ^ (n + 1) • (t n).val x = 0)
    (ht2 : ∀ n x, p • (t (n + 1)).val x = (t n).val x) :
    ∃ f : Hom F A, ∀ n x, (P.j n).val (f.val x) = (t n).val x := by
  choose a ha using fun x : X =>
    P.complete (fun n => (t n).val x) (fun n => ht1 n x) (fun n => ht2 n x)
  have ha' : ∀ x n, (P.j n).val (a x) = (t n).val x := ha
  let fl : X →ₗ[R] Y :=
    { toFun := a
      map_add' := fun x y => by
        show a (x + y) = a x + a y
        exact sep_ext P fun n => by
          rw [map_add (P.j n).val, ha', ha', ha', map_add (t n).val]
      map_smul' := fun c x => by
        show a (c • x) = c • a x
        exact sep_ext P fun n => by
          rw [(P.j n).val.map_smul, ha', ha', (t n).val.map_smul] }
  have hfl : ∀ x n, (P.j n).val (fl x) = (t n).val x := ha'
  have hpres : Preserves F A fl := by
    intro i x
    have hmem : fl x ∈ A.fil i :=
      P.fil_reflect i (fl x) fun n => by
        obtain ⟨h, -⟩ := (t n).property i x
        rw [hfl]
        exact h
    refine ⟨hmem, sep_ext P fun n => ?_⟩
    obtain ⟨h1, h2⟩ := (P.j n).property i ⟨fl x, hmem⟩
    obtain ⟨h3, h4⟩ := (t n).property i x
    calc (P.j n).val (A.phi i ⟨fl x, hmem⟩)
        = D.phi i ⟨(P.j n).val (fl x), h1⟩ := h2.symm
      _ = D.phi i ⟨(t n).val x, h3⟩ := congrArg (D.phi i) (Subtype.ext (hfl x n))
      _ = (t n).val (F.phi i x) := h4
      _ = (P.j n).val (fl (F.phi i x)) := (hfl _ n).symm
  exact ⟨⟨fl, hpres⟩, fun n x => hfl x n⟩

/-- Successive lifting through the torsion levels. -/
theorem tower_exists {H : Type} [AddCommGroup H] (p : ℕ) (f0 : H) (hf0 : p • f0 = 0)
    (hEx : ∀ (n : ℕ) (f : H), p ^ (n + 1) • f = 0 → ∃ f' : H, p • f' = f) :
    ∃ t : ℕ → H, t 0 = f0 ∧ (∀ n, p ^ (n + 1) • t n = 0) ∧ ∀ n, p • t (n + 1) = t n := by
  classical
  let up : H → H := fun t => if h : ∃ t', p • t' = t then h.choose else 0
  have hup : ∀ t, (∃ t', p • t' = t) → p • up t = t := by
    intro t h
    show p • (if h : ∃ t', p • t' = t then h.choose else 0) = t
    rw [dif_pos h]
    exact h.choose_spec
  have hk : ∀ n, p ^ (n + 1) • up^[n] f0 = 0 := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact hf0
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_smul, hup _ (hEx n _ ih)]
      exact ih
  refine ⟨fun n => up^[n] f0, rfl, hk, fun n => ?_⟩
  show p • up^[n + 1] f0 = up^[n] f0
  rw [Function.iterate_succ_apply']
  exact hup _ (hEx n _ (hk n))

theorem general {G : Type} [Group G] (p : ℕ) (F : FilteredFrobenius σ r X)
    (A : FilteredFrobenius σ r Y) (D : FilteredFrobenius σ r Z) (P : PeriodMaps p A D)
    (gA : G →* (Y ≃ₗ[R] Y)) (gD : G →* (Z ≃ₗ[R] Z))
    (hA : ∀ g, Preserves A A (gA g).toLinearMap)
    (hD : ∀ g, Preserves D D (gD g).toLinearMap)
    (hG : ∀ n g a, (P.j n).val (gA g a) = gD g ((P.j n).val a))
    (hExact : ∀ (n : ℕ) (f : Hom F D), p ^ (n + 1) • f = 0 →
      ∃ f' : Hom F D, p • f' = f) :
    ∃ e : Hom F A ⧸ (timesNat p (Hom F A)).range ≃+ Torsion p F D,
      (∀ f : Hom F A, e (QuotientAddGroup.mk f) = compare P f) ∧
      ∀ (g : G) (f : Hom F A),
        e (QuotientAddGroup.mk (postcompose ⟨(gA g).toLinearMap, hA g⟩ f)) =
          torsionPostcompose ⟨(gD g).toLinearMap, hD g⟩ (e (QuotientAddGroup.mk f)) := by
  have hsurj : Function.Surjective (compare (F := F) P) := by
    rintro ⟨f0, hf0⟩
    obtain ⟨t, ht0, ht1, ht2⟩ := tower_exists p f0 hf0 hExact
    obtain ⟨f, hf⟩ := lift P t (fun n x => apply_of_nsmul_eq (ht1 n) x)
      (fun n x => apply_of_nsmul_eq (ht2 n) x)
    refine ⟨f, Subtype.ext (hom_ext fun x => ?_)⟩
    exact (hf 0 x).trans (congrArg (fun h : Hom F D => h.val x) ht0)
  have hker : (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
    ext f
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨g, rfl⟩
      apply Subtype.ext
      apply hom_ext
      intro x
      show (P.j 0).val ((p • g).val x) = 0
      rw [nsmul_val_apply, map_nsmul]
      have hk := P.killed 0 (g.val x)
      rw [zero_add, pow_one] at hk
      exact hk
    · intro hf
      have h0 : ∀ x, (P.j 0).val (f.val x) = 0 := fun x =>
        congrArg (fun t : Torsion p F D => t.val.val x) hf
      obtain ⟨g, hg⟩ := lift P (fun n => postcompose (F := F) (P.j (n + 1)) f)
        (fun n x => by
          show p ^ (n + 1) • (P.j (n + 1)).val (f.val x) = 0
          rw [iter_transition P]
          exact h0 x)
        (fun n x => P.transition (n + 1) (f.val x))
      refine ⟨g, hom_ext fun x => ?_⟩
      show (p • g).val x = f.val x
      rw [nsmul_val_apply]
      apply sep_ext P
      intro n
      rw [map_nsmul, hg n x]
      exact P.transition n (f.val x)
  obtain ⟨e, he⟩ : ∃ e : Hom F A ⧸ (timesNat p (Hom F A)).range ≃+ Torsion p F D,
      ∀ f : Hom F A, e (QuotientAddGroup.mk f) = compare P f :=
    ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (compare P) hsurj), fun f => rfl⟩
  refine ⟨e, he, fun g f => ?_⟩
  rw [he, he]
  apply Subtype.ext
  apply hom_ext
  intro x
  exact hG 0 g (f.val x)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  exact Sol.general p F A D P gA gD hA hD hG hExact
