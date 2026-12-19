import OMAStatements.S_mo_418979

open ZFSet Cardinal Ordinal

namespace Sol

theorem part1 (M : Set ZFSet.{0})
    (hT : ∀ x ∈ M, ∀ y, y ∈ x → y ∈ M)
    (hSep : ∀ X ∈ M, ∀ P : ZFSet.{0} → Prop, X.sep P ∈ M)
    (hRefl : ∀ S : Finset ZFSet.{0}, (∀ x ∈ S, x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ S, x ∈ V_ α)
    (hInf : ∃ α : Ordinal.{0}, V_ α ∈ M ∧ (∅ : ZFSet.{0}) ∈ V_ α ∧
        ∀ x ∈ V_ α, insert x x ∈ V_ α)
    (hImg : ∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ α : Ordinal.{0}, V_ α ∈ M ∧ ∀ x ∈ A, F x ∈ V_ α) :
    (∅ : ZFSet.{0}) ∈ M ∧
      (∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M) ∧
      (∀ A ∈ M, ⋃₀ A ∈ M) ∧
      (∀ A ∈ M, powerset A ∈ M) ∧
      ZFSet.omega.{0} ∈ M ∧
      (∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
        ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y) ∧
      (∀ A ∈ M, (∀ x ∈ A, x.Nonempty) →
        ∃ G ∈ M, ∀ x ∈ A, ∃ y ∈ x, ZFSet.pair x y ∈ G ∧
          ∀ z, ZFSet.pair x z ∈ G → z = y) := by
  classical
  have subM : ∀ X ∈ M, ∀ Y : ZFSet.{0}, Y ⊆ X → Y ∈ M := by
    intro X hX Y hY
    have h : X.sep (fun z => z ∈ Y) = Y := by
      ext z
      rw [ZFSet.mem_sep]
      exact ⟨fun h => h.2, fun h => ⟨ZFSet.subset_def.1 hY h, h⟩⟩
    rw [← h]
    exact hSep X hX _
  have inV : ∀ A ∈ M, ∃ α : Ordinal.{0}, V_ α ∈ M ∧ A ∈ V_ α := by
    intro A hA
    obtain ⟨α, hα, hS⟩ := hRefl {A} (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hA)
    exact ⟨α, hα, hS A (Finset.mem_singleton_self A)⟩
  have hempty : (∅ : ZFSet.{0}) ∈ M := by
    obtain ⟨α, hα, h0, -⟩ := hInf
    exact hT _ hα _ h0
  have hpair : ∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{0}) ∈ M := by
    intro a ha b hb
    obtain ⟨α, hα, hS⟩ := hRefl {a, b} (by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact ha
      · rw [hx]; exact hb)
    refine subM _ hα _ (ZFSet.subset_def.2 fun z hz => ?_)
    rw [ZFSet.mem_pair] at hz
    rcases hz with hz | hz
    · rw [hz]; exact hS _ (Finset.mem_insert_self _ _)
    · rw [hz]; exact hS _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hunion : ∀ A ∈ M, ⋃₀ A ∈ M := by
    intro A hA
    obtain ⟨α, hα, hAα⟩ := inV A hA
    refine subM _ hα _ (ZFSet.subset_def.2 fun z hz => ?_)
    rw [ZFSet.mem_sUnion] at hz
    obtain ⟨y, hy, hzy⟩ := hz
    rw [ZFSet.mem_vonNeumann] at hAα ⊢
    exact (ZFSet.rank_lt_of_mem hzy).trans ((ZFSet.rank_lt_of_mem hy).trans hAα)
  have hpow : ∀ A ∈ M, ZFSet.powerset A ∈ M := by
    intro A hA
    obtain ⟨α, hα, hAα⟩ := inV A hA
    refine subM _ hα _ (ZFSet.subset_def.2 fun z hz => ?_)
    rw [ZFSet.mem_powerset] at hz
    exact ZFSet.mem_vonNeumann_of_subset hz hAα
  have homega : ZFSet.omega.{0} ∈ M := by
    obtain ⟨α, hα, h0, hs⟩ := hInf
    have key : ∀ n : ℕ, ZFSet.mk (PSet.ofNat n) ∈ V_ α := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih =>
        have e : ZFSet.mk (PSet.ofNat (n + 1)) =
            insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) := rfl
        rw [e]
        exact hs _ ih
    refine subM _ hα _ (ZFSet.subset_def.2 fun z hz => ?_)
    have hz' : ZFSet.mk z.out ∈ ZFSet.mk PSet.omega := by
      rw [ZFSet.mk_out]
      exact hz
    obtain ⟨⟨n⟩, hn⟩ := ZFSet.mk_mem_iff.1 hz'
    rw [← ZFSet.mk_out z, ZFSet.sound hn]
    exact key n
  have hrep : ∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
      ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y := by
    intro A hA F hF
    obtain ⟨α, hα, hFα⟩ := hImg A hA F hF
    refine ⟨(V_ α).sep (fun y => ∃ x ∈ A, F x = y), hSep _ hα _, fun y => ?_⟩
    rw [ZFSet.mem_sep]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hFα x hx, x, hx, rfl⟩
  refine ⟨hempty, hpair, hunion, hpow, homega, hrep, ?_⟩
  intro A hA hne
  let c : ZFSet.{0} → ZFSet.{0} := fun x => Classical.epsilon (fun y => y ∈ x)
  have hc : ∀ x ∈ A, c x ∈ x := by
    intro x hx
    exact Classical.epsilon_spec ((ZFSet.nonempty_def x).1 (hne x hx))
  have hF : ∀ x ∈ A, ZFSet.pair x (c x) ∈ M := by
    intro x hx
    have hxM : x ∈ M := hT A hA x hx
    have hcM : c x ∈ M := hT x hxM _ (hc x hx)
    have h1 : ({x} : ZFSet.{0}) ∈ M := by
      rw [← ZFSet.pair_eq_singleton x]
      exact hpair x hxM x hxM
    show ({{x}, {x, c x}} : ZFSet.{0}) ∈ M
    exact hpair _ h1 _ (hpair x hxM _ hcM)
  obtain ⟨G, hGM, hG⟩ := hrep A hA (fun x => ZFSet.pair x (c x)) hF
  refine ⟨G, hGM, fun x hx => ⟨c x, hc x hx, (hG _).2 ⟨x, hx, rfl⟩, fun z hz => ?_⟩⟩
  obtain ⟨x', _, he⟩ := (hG _).1 hz
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 he
  subst h1
  exact h2.symm

theorem bound_exists (f : ℕ → ZFSet.{0} → ZFSet.{0})
    (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) (γ : Ordinal.{0}) :
    ∃ o : Ordinal.{0}, γ ≤ o ∧ ∀ n, ∀ x ∈ V_ γ, ∀ y ∈ V_ γ,
      ZFSet.rank (f n x) < o ∧ ZFSet.rank (g n x y) < o := by
  obtain ⟨o, ho⟩ := Ordinal.bddAbove_of_small (s := Set.range
    (fun p : ℕ × {x // x ∈ V_ γ} × {x // x ∈ V_ γ} =>
      max (ZFSet.rank (f p.1 p.2.1.1)) (ZFSet.rank (g p.1 p.2.1.1 p.2.2.1))))
  refine ⟨max γ (Order.succ o), le_max_left _ _, fun n x hx y hy => ?_⟩
  have h : max (ZFSet.rank (f n x)) (ZFSet.rank (g n x y)) ≤ o :=
    ho (Set.mem_range_self ((n, ⟨x, hx⟩, ⟨y, hy⟩) : ℕ × {x // x ∈ V_ γ} × {x // x ∈ V_ γ}))
  have hlt : o < max γ (Order.succ o) :=
    lt_of_lt_of_le (Order.lt_succ o) (le_max_right _ _)
  exact ⟨lt_of_le_of_lt (le_trans (le_max_left _ _) h) hlt,
    lt_of_le_of_lt (le_trans (le_max_right _ _) h) hlt⟩

theorem part2 (β : Ordinal.{0}) (S : Finset ZFSet.{0})
    (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :
    ∃ α : Ordinal.{0}, β ≤ α ∧
      (∀ x ∈ S, x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, f n x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, ∀ y ∈ V_ α, g n x y ∈ V_ α) := by
  choose H hH1 hH2 using bound_exists f g
  obtain ⟨β', hβ'1, hβ'2⟩ : ∃ β' : Ordinal.{0}, β ≤ β' ∧
      ∀ x ∈ S, ZFSet.rank x < β' := by
    refine ⟨max β (S.sup (fun x => Order.succ (ZFSet.rank x))), le_max_left _ _,
      fun x hx => ?_⟩
    exact lt_of_lt_of_le (Order.lt_succ _)
      (le_trans (Finset.le_sup (f := fun x => Order.succ (ZFSet.rank x)) hx)
        (le_max_right _ _))
  obtain ⟨s, hs0, hsS⟩ : ∃ s : ℕ → Ordinal.{0}, s 0 = β' ∧ ∀ n, s (n + 1) = H (s n) :=
    ⟨fun n => H^[n] β', rfl, fun n => Function.iterate_succ_apply' H n β'⟩
  have hmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hsS n]
    exact hH1 _
  have hbdd : BddAbove (Set.range s) := Ordinal.bddAbove_of_small
  have hle : ∀ n, s n ≤ iSup s := fun n => le_ciSup hbdd n
  refine ⟨iSup s, ?_, ?_, ?_, ?_⟩
  · exact le_trans hβ'1 (hs0 ▸ hle 0)
  · intro x hx
    rw [ZFSet.mem_vonNeumann]
    exact lt_of_lt_of_le (hβ'2 x hx) (hs0 ▸ hle 0)
  · intro m x hx
    rw [ZFSet.mem_vonNeumann] at hx ⊢
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' hbdd).1 hx
    have hxn : x ∈ V_ (s n) := ZFSet.mem_vonNeumann.2 hn
    have h1 := (hH2 (s n) m x hxn x hxn).1
    rw [← hsS n] at h1
    exact lt_of_lt_of_le h1 (hle (n + 1))
  · intro m x hx y hy
    rw [ZFSet.mem_vonNeumann] at hx hy ⊢
    obtain ⟨n1, hn1⟩ := (lt_ciSup_iff' hbdd).1 hx
    obtain ⟨n2, hn2⟩ := (lt_ciSup_iff' hbdd).1 hy
    have hx' : x ∈ V_ (s (max n1 n2)) :=
      ZFSet.mem_vonNeumann.2 (lt_of_lt_of_le hn1 (hmono (le_max_left _ _)))
    have hy' : y ∈ V_ (s (max n1 n2)) :=
      ZFSet.mem_vonNeumann.2 (lt_of_lt_of_le hn2 (hmono (le_max_right _ _)))
    have h1 := (hH2 (s (max n1 n2)) m x hx' y hy').2
    rw [← hsS (max n1 n2)] at h1
    exact lt_of_lt_of_le h1 (hle _)

theorem KL (α : Ordinal.{0})
    (hR : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)
    (a : ZFSet.{0}) (ha : a ∈ V_ α) (H : ZFSet.{0} → Ordinal.{0})
    (hH : ∀ x ∈ a, H x < α) : ∃ β < α, ∀ x ∈ a, H x < β := by
  obtain ⟨Y, hY, hYm⟩ := hR a ha (fun x => V_ (H x))
    (fun x hx => ZFSet.vonNeumann_mem_vonNeumann_iff.2 (hH x hx))
  refine ⟨ZFSet.rank Y, ZFSet.mem_vonNeumann.1 hY, fun x hx => ?_⟩
  have h1 : V_ (H x) ∈ Y := (hYm _).2 ⟨x, hx, rfl⟩
  have h2 := ZFSet.rank_lt_of_mem h1
  rwa [ZFSet.rank_vonNeumann] at h2

theorem cof_bound (α : Ordinal.{0}) (hα : 0 < α)
    (hR : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y)
    (a : ZFSet.{0}) (ha : a ∈ V_ α) : ZFSet.card a < Ordinal.cof α := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (Set.Iio α)
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof] at hcard
  have hle : Cardinal.mk s ≤ Cardinal.mk a := by
    rw [hcard, ZFSet.cardinalMk_coe_sort]
    exact Cardinal.lift_le.2 hcon
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hle
  haveI hne : Nonempty s := by
    obtain ⟨y, hy, -⟩ := hs ⟨0, hα⟩
    exact ⟨⟨y, hy⟩⟩
  let e : s → ZFSet.{0} := fun i => (emb i).1
  have he : Function.Injective e := fun i j hij => emb.injective (Subtype.ext hij)
  obtain ⟨β, hβα, hβ⟩ := KL α hR a ha (fun x => (Function.invFun e x).1.1)
    (fun x _ => (Function.invFun e x).1.2)
  obtain ⟨y, hy, hle'⟩ := hs ⟨β, hβα⟩
  have h1 : (Function.invFun e (e ⟨y, hy⟩)).1.1 < β := hβ _ (emb ⟨y, hy⟩).2
  rw [Function.leftInverse_invFun he ⟨y, hy⟩] at h1
  exact (not_le.2 h1) hle'

theorem forward (α : Ordinal.{0}) (hω : ω < α)
    (hP : ∀ x ∈ V_ α, powerset x ∈ V_ α)
    (hR : ∀ a ∈ V_ α, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ α) →
          ∃ Y ∈ V_ α, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y) :
    ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit ∧ α = κ.ord := by
  have hα0 : 0 < α := Ordinal.omega0_pos.trans hω
  have hA := cof_bound α hα0 hR
  have hcofle : Ordinal.cof α ≤ α.card := Ordinal.cof_le_card α
  have hord : α.card.ord = α := by
    refine le_antisymm (Cardinal.ord_card_le α) ?_
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hA _ (ZFSet.vonNeumann_mem_vonNeumann_iff.2 hlt)
    rw [ZFSet.card_vonNeumann] at h1
    exact absurd (lt_of_lt_of_le h1 hcofle) (not_lt.2 (Cardinal.le_preBeth_ord _))
  have hal : ℵ₀ ≤ α.card := Ordinal.aleph0_le_card.2 hω.le
  refine ⟨α.card, ?_, ⟨hal, ?_⟩, ⟨?_, ?_⟩, hord.symm⟩
  · refine lt_of_le_of_ne hal ?_
    intro h
    have : α = ω := by rw [← hord, ← h, Cardinal.ord_aleph0]
    exact hω.ne this.symm
  · rw [hord]
    by_contra hlt
    rw [not_le] at hlt
    have hδ : (Ordinal.cof α).ord < α := (Cardinal.ord_lt_ord.2 hlt).trans_eq hord
    have h1 := hA _ (ZFSet.vonNeumann_mem_vonNeumann_iff.2 hδ)
    rw [ZFSet.card_vonNeumann] at h1
    exact absurd h1 (not_lt.2 (Cardinal.le_preBeth_ord _))
  · exact (lt_of_lt_of_le Cardinal.aleph0_pos hal).ne'
  · intro μ hμ
    have hδ : μ.ord < α := (Cardinal.ord_lt_ord.2 hμ).trans_eq hord
    have hp := hP _ (ZFSet.vonNeumann_mem_vonNeumann_iff.2 hδ)
    have h1 := hA _ hp
    rw [ZFSet.card_powerset, ZFSet.card_vonNeumann] at h1
    calc (2 : Cardinal.{0}) ^ μ ≤ 2 ^ Cardinal.preBeth μ.ord :=
          Cardinal.power_le_power_left two_ne_zero (Cardinal.le_preBeth_ord μ)
      _ < Ordinal.cof α := h1
      _ ≤ α.card := hcofle

theorem backward (κ : Cardinal.{0}) (h1 : ℵ₀ < κ) (h2 : κ.IsRegular)
    (h3 : κ.IsStrongLimit) :
    (∀ x ∈ V_ κ.ord, powerset x ∈ V_ κ.ord) ∧
      (∀ a ∈ V_ κ.ord, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ a, F x ∈ V_ κ.ord) →
        ∃ Y ∈ V_ κ.ord, ∀ y, y ∈ Y ↔ ∃ x ∈ a, F x = y) := by
  have hinacc : κ.IsInaccessible := Cardinal.isInaccessible_def.2 ⟨h1, h2, h3⟩
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord h1.le
  refine ⟨fun x hx => ?_, fun a ha F hF => ?_⟩
  · rw [ZFSet.mem_vonNeumann] at hx ⊢
    rw [ZFSet.rank_powerset]
    exact hlim.succ_lt hx
  · refine ⟨(V_ κ.ord).sep (fun y => ∃ x ∈ a, F x = y), ?_, fun y => ?_⟩
    · have hca : ZFSet.card a < κ := by
        calc ZFSet.card a ≤ ZFSet.card (V_ (ZFSet.rank a)) :=
              ZFSet.card_mono (ZFSet.subset_vonNeumann_self a)
          _ = Cardinal.preBeth (ZFSet.rank a) := ZFSet.card_vonNeumann _
          _ < Cardinal.preBeth κ.ord :=
              Cardinal.preBeth_strictMono (ZFSet.mem_vonNeumann.1 ha)
          _ = κ := hinacc.preBeth_ord
      have hsup : (⨆ x : a, ZFSet.rank (F x.1) + 1) < κ.ord := by
        apply Ordinal.lift_iSup_add_one_lt_of_lt_cof
        · rw [Cardinal.lift_uzero, ← Ordinal.lift_cof, h2.cof_ord,
            ZFSet.cardinalMk_coe_sort, Cardinal.lift_lt]
          exact hca
        · intro x
          exact ZFSet.mem_vonNeumann.1 (hF x.1 x.2)
      rw [ZFSet.mem_vonNeumann]
      refine lt_of_le_of_lt ?_ hsup
      rw [ZFSet.rank_le_iff]
      intro y hy
      rw [ZFSet.mem_sep] at hy
      obtain ⟨-, x, hx, rfl⟩ := hy
      exact lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl)
        (le_ciSup (f := fun x : a => ZFSet.rank (F x.1) + 1)
          Ordinal.bddAbove_of_small ⟨x, hx⟩)
    · rw [ZFSet.mem_sep]
      constructor
      · exact fun h => h.2
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hF x hx, x, hx, rfl⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_418979.main := by
  refine ⟨fun M hT hSep hRefl hInf hImg => Sol.part1 M hT hSep hRefl hInf hImg,
    Sol.part2, ?_⟩
  intro α hω
  constructor
  · rintro ⟨hP, hR⟩
    exact Sol.forward α hω hP hR
  · rintro ⟨κ, h1, h2, h3, rfl⟩
    exact Sol.backward κ h1 h2 h3
