import OMAStatements.S_mo_439440
import Mathlib

namespace Sol

open OMA.S_mo_439440

/- Cardinal bookkeeping -/

/-- A countable union of sets of size `< κ` has size `< κ` when `cof κ > ℵ₀`. -/
theorem iUnion_nat_lt {α : Type} {κ : Cardinal.{0}} (hκ : Cardinal.aleph0 < κ)
    (hcof : Cardinal.aleph0 < κ.ord.cof) (C : ℕ → Set α)
    (hC : ∀ n, Cardinal.mk (C n) < κ) : Cardinal.mk (⋃ n, C n) < κ := by
  refine lt_of_le_of_lt (Cardinal.mk_iUnion_le C) ?_
  have h1 : Cardinal.mk ℕ < κ := by rw [Cardinal.mk_nat]; exact hκ
  have h2 : (⨆ n, Cardinal.mk (C n)) < κ :=
    Cardinal.iSup_lt_of_lt_cof_ord (by rw [Cardinal.mk_nat]; exact hcof) hC
  exact Cardinal.mul_lt_of_lt hκ.le h1 h2

/- Part 1: Q-sets -/

theorem part1 (X : Set ℝ) (hX : Cardinal.aleph0 < Cardinal.mk X)
    (hcof : Cardinal.aleph0 < (Cardinal.mk X).ord.cof) (hQ : IsQSet X) :
    HasUncountableDisjointClosed X := by
  obtain ⟨e⟩ : Nonempty (↥X × ↥X ≃ ↥X) := by
    rw [← Cardinal.eq]
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_eq_self hX.le
  have hA_card : ∀ i : X, Cardinal.mk (Set.range fun y : X => e (i, y)) = Cardinal.mk X := by
    intro i
    apply Cardinal.mk_range_eq
    intro y z hyz
    have := e.injective hyz
    exact (Prod.ext_iff.mp this).2
  have hA_disj : ∀ i j : X, i ≠ j →
      Disjoint (Set.range fun y : X => e (i, y)) (Set.range fun y : X => e (j, y)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    have := e.injective hz
    exact hij (Prod.ext_iff.mp this).1.symm
  unfold IsQSet at hQ
  choose C hCclosed hCeq using fun i : X => hQ (Set.range fun y : X => e (i, y))
  have hex : ∀ i : X, ∃ n, Cardinal.mk (C i n) = Cardinal.mk X := by
    intro i
    by_contra hne
    push_neg at hne
    have hlt : ∀ n, Cardinal.mk (C i n) < Cardinal.mk X :=
      fun n => lt_of_le_of_ne (Cardinal.mk_set_le _) (hne n)
    have := iUnion_nat_lt hX hcof (C i) hlt
    rw [← hCeq i, hA_card i] at this
    exact lt_irrefl _ this
  choose n hn using hex
  have hsub : ∀ k : X, C k (n k) ⊆ Set.range fun y : X => e (k, y) := by
    intro k
    rw [hCeq k]
    exact Set.subset_iUnion (C k) (n k)
  have hnc : ¬ Countable X := by
    intro hc
    exact absurd hX (not_lt.mpr (Cardinal.mk_le_aleph0_iff.mpr hc))
  exact ⟨X, hnc, fun i => C i (n i), fun i => hCclosed i (n i), hn,
    fun i j hij => (hA_disj i j hij).mono (hsub i) (hsub j)⟩

/- Part 2: countable cofinality -/

/-- A set of size `κ` with `cof κ = ℵ₀` splits along a map to `ℕ` whose finite
initial pieces are small. -/
theorem cof_seq (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 < κ)
    (hcof : κ.ord.cof = Cardinal.aleph0) :
    ∃ (T : Type) (g : T → ℕ), Cardinal.mk T = κ ∧
      ∀ N : ℕ, Cardinal.mk {t | g t < N} < κ := by
  classical
  obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType, hcof] at hscard
  have hsc : s.Countable := Cardinal.le_aleph0_iff_set_countable.mp hscard.le
  have hsne : s.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Cardinal.mk_emptyCollection] at hscard
    exact Cardinal.aleph0_ne_zero hscard.symm
  obtain ⟨c, hc⟩ := hsc.exists_eq_range hsne
  have hcf : ∀ t : κ.ord.ToType, ∃ n, t ≤ c n := by
    intro t
    obtain ⟨b, hb, htb⟩ := hs t
    rw [hc] at hb
    obtain ⟨n, rfl⟩ := hb
    exact ⟨n, htb⟩
  refine ⟨κ.ord.ToType, fun t => Nat.find (hcf t), Cardinal.mk_ord_toType κ, ?_⟩
  intro N
  have hsub : {t | Nat.find (hcf t) < N} ⊆ ⋃ n : Fin N, Set.Iic (c n) := by
    intro t ht
    have ht' : Nat.find (hcf t) < N := ht
    exact Set.mem_iUnion.mpr ⟨⟨Nat.find (hcf t), ht'⟩, Nat.find_spec (hcf t)⟩
  refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
  refine lt_of_le_of_lt (Cardinal.mk_iUnion_le _) ?_
  have hIic : ∀ n : Fin N, Cardinal.mk (Set.Iic (c n)) < κ := by
    intro n
    rw [← Set.Iio_insert]
    refine lt_of_le_of_lt Cardinal.mk_insert_le ?_
    have h1 : Cardinal.mk (Set.Iio (c n)) < κ := by
      have := Cardinal.mk_Iio_lt (α := κ.ord.ToType) (c n)
        (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      rwa [Cardinal.mk_ord_toType] at this
    exact Cardinal.add_lt_of_lt hκ.le h1 (Cardinal.one_lt_aleph0.trans hκ)
  have hfin : Cardinal.mk (Fin N) < κ := by
    rw [Cardinal.mk_fin]; exact (Cardinal.nat_lt_aleph0 N).trans hκ
  have hsup : (⨆ n : Fin N, Cardinal.mk (Set.Iic (c n))) < κ :=
    Cardinal.iSup_lt_of_lt_cof_ord
      (by rw [Cardinal.mk_fin, hcof]; exact Cardinal.nat_lt_aleph0 N) hIic
  exact Cardinal.mul_lt_of_lt hκ.le hfin hsup

/-- Injective placement of `T` into `(0, ∞)` with `e t < 1 / (g t + 1)`. -/
theorem embed (T : Type) (g : T → ℕ) (hT : Cardinal.mk T ≤ Cardinal.continuum) :
    ∃ e : T → ℝ, Function.Injective e ∧ (∀ t, 0 < e t) ∧
      ∀ t, e t < 1 / ((g t : ℝ) + 1) := by
  have hI : ∀ n : ℕ, ∃ f : T → ℝ, Function.Injective f ∧
      ∀ t, f t ∈ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) := by
    intro n
    have hab : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    obtain ⟨emb⟩ := (Cardinal.le_def T (Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)))).mp
      (hT.trans (Cardinal.mk_Ioo_real hab).ge)
    exact ⟨fun t => (emb t : ℝ), fun a b hab' => emb.injective (Subtype.ext hab'),
      fun t => (emb t).2⟩
  choose f hfi hfm using hI
  have key : ∀ t s : T, g t < g s → f (g s) s < f (g t) t := by
    intro t s hlt
    have h1 := (hfm (g s) s).2
    have h2 := (hfm (g t) t).1
    have h3 : 1 / ((g s : ℝ) + 1) ≤ 1 / ((g t : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h4 : g t + 1 ≤ g s := hlt
      have h5 : ((g t : ℝ) + 1) ≤ (g s : ℝ) := by exact_mod_cast h4
      linarith
    linarith
  refine ⟨fun t => f (g t) t, ?_, ?_, ?_⟩
  · intro t s hts
    have hts' : f (g t) t = f (g s) s := hts
    have hg : g t = g s := by
      rcases lt_trichotomy (g t) (g s) with h | h | h
      · exact absurd hts' (key t s h).ne'
      · exact h
      · exact absurd hts' (key s t h).ne
    have h' : f (g t) t = f (g t) s := by rw [hts', hg]
    exact hfi (g t) h'
  · intro t
    exact lt_trans (by positivity) (hfm (g t) t).1
  · intro t
    exact (hfm (g t) t).2

/-- In `insert 0 (range e)`, every closed set of size `κ` contains `0`. -/
theorem zero_mem_closed (κ : Cardinal.{0}) (T : Type) (g : T → ℕ)
    (hg : ∀ N : ℕ, Cardinal.mk {t | g t < N} < κ) (e : T → ℝ) (hpos : ∀ t, 0 < e t)
    (hlt : ∀ t, e t < 1 / ((g t : ℝ) + 1))
    (A : Set ↥(insert (0 : ℝ) (Set.range e))) (hA : IsClosed A) (hAc : Cardinal.mk A = κ) :
    (⟨0, Set.mem_insert 0 _⟩ : ↥(insert (0 : ℝ) (Set.range e))) ∈ A := by
  by_contra h0
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hA.isOpen_compl ⟨0, Set.mem_insert 0 _⟩ h0
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hsub : (Subtype.val '' A) ⊆ e '' {t | g t < N} := by
    rintro _ ⟨a, ha, rfl⟩
    rcases a.2 with h | ⟨t, ht⟩
    · exfalso
      apply h0
      have ha0 : a = ⟨0, Set.mem_insert 0 _⟩ := Subtype.ext h
      rw [← ha0]
      exact ha
    · refine ⟨t, ?_, ht⟩
      show g t < N
      by_contra hge
      push_neg at hge
      have hdist : dist a ⟨0, Set.mem_insert 0 _⟩ < ε := by
        rw [Subtype.dist_eq, Real.dist_eq]
        show |(a : ℝ) - 0| < ε
        rw [sub_zero, ← ht, abs_of_pos (hpos t)]
        have h1 : 1 / ((g t : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (N : ℝ) ≤ g t := by exact_mod_cast hge
          linarith
        linarith [hlt t]
      exact hball (Metric.mem_ball.mpr hdist) ha
  have himg : Cardinal.mk (Subtype.val '' A) = Cardinal.mk A :=
    Cardinal.mk_image_eq Subtype.val_injective
  have h1 : Cardinal.mk A ≤ Cardinal.mk {t | g t < N} := by
    rw [← himg]
    exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le
  rw [hAc] at h1
  exact absurd (hg N) (not_lt.mpr h1)

theorem part2 (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 < κ) (hc : κ ≤ Cardinal.continuum)
    (hcof : κ.ord.cof = Cardinal.aleph0) :
    ∃ X : Set ℝ, Cardinal.mk X = κ ∧ ¬ HasUncountableDisjointClosed X ∧
      (∀ A B : Set X, IsClosed A → IsClosed B →
        Cardinal.mk A = κ → Cardinal.mk B = κ → (A ∩ B).Nonempty) := by
  obtain ⟨T, g, hT, hg⟩ := cof_seq κ hκ hcof
  obtain ⟨e, he, hpos, hlt⟩ := embed T g (by rw [hT]; exact hc)
  have hX0 : (0 : ℝ) ∉ Set.range e := by
    rintro ⟨t, ht⟩
    exact (hpos t).ne' ht
  have hXcard : Cardinal.mk ↥(insert (0 : ℝ) (Set.range e)) = κ := by
    rw [Cardinal.mk_insert hX0, Cardinal.mk_range_eq e he, hT, Cardinal.add_one_eq hκ.le]
  have hkey : ∀ A : Set ↥(insert (0 : ℝ) (Set.range e)), IsClosed A → Cardinal.mk A = κ →
      (⟨0, Set.mem_insert 0 _⟩ : ↥(insert (0 : ℝ) (Set.range e))) ∈ A :=
    fun A hA hAc => zero_mem_closed κ T g hg e hpos hlt A hA hAc
  refine ⟨insert (0 : ℝ) (Set.range e), hXcard, ?_, ?_⟩
  · unfold HasUncountableDisjointClosed
    rintro ⟨ι, hι, F, hFc, hFcard, hFdisj⟩
    obtain ⟨i, j, hij⟩ : ∃ i j : ι, i ≠ j := by
      by_contra hcon
      push_neg at hcon
      haveI : Subsingleton ι := ⟨hcon⟩
      exact hι inferInstance
    have hi := hkey (F i) (hFc i) ((hFcard i).trans hXcard)
    have hj := hkey (F j) (hFc j) ((hFcard j).trans hXcard)
    exact Set.disjoint_left.mp (hFdisj hij) hi hj
  · intro A B hA hB hAc hBc
    exact ⟨_, hkey A hA hAc, hkey B hB hBc⟩

/- Part 3: concentrated sets -/

theorem part3 (X : Set ℝ) (hX : Cardinal.aleph0 < Cardinal.mk X)
    (hconc : IsConcentratedOnCountable X) : ¬ HasUncountableDisjointClosed X := by
  unfold HasUncountableDisjointClosed
  rintro ⟨ι, hι, F, hFc, hFcard, hFdisj⟩
  obtain ⟨D, hDX, hDc, hU⟩ := hconc
  obtain ⟨i, hi⟩ : ∃ i, ∀ x ∈ F i, (x : ℝ) ∉ D := by
    by_contra h
    push_neg at h
    choose x hxF hxD using h
    haveI : Countable D := hDc.to_subtype
    apply hι
    refine Function.Injective.countable (f := fun i => (⟨x i, hxD i⟩ : D)) ?_
    intro i j hij
    have h1 := congrArg (Subtype.val : D → ℝ) hij
    have h2 : x i = x j := Subtype.ext h1
    by_contra hne
    exact Set.disjoint_left.mp (hFdisj hne) (hxF i) (by rw [h2]; exact hxF j)
  obtain ⟨K, hKc, hKF⟩ := isClosed_induced_iff.mp (hFc i)
  have hDU : D ⊆ Kᶜ := by
    intro d hd hdK
    exact hi ⟨d, hDX hd⟩ (by rw [← hKF]; exact hdK) hd
  have hcount := hU Kᶜ hKc.isOpen_compl hDU
  have himg : ((Subtype.val : X → ℝ) '' F i).Countable := by
    refine hcount.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    rw [← hKF] at hy
    exact not_not_intro hy
  have hle : Cardinal.mk (F i) ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_image_eq Subtype.val_injective]
    exact Cardinal.le_aleph0_iff_set_countable.mpr himg
  rw [hFcard i] at hle
  exact absurd hX (not_lt.mpr hle)

/- Part 4: the real line -/

/-- Even-coordinate projection of Cantor space. -/
def ev (x : ℕ → Bool) : ℕ → Bool := fun n => x (2 * n)

/-- Interleaving: `b` on even coordinates, `y` on odd ones. -/
def il (b y : ℕ → Bool) (m : ℕ) : Bool := if m % 2 = 0 then b (m / 2) else y (m / 2)

theorem ev_il (b y : ℕ → Bool) : ev (il b y) = b := by
  funext n
  show il b y (2 * n) = b n
  unfold il
  rw [if_pos (show 2 * n % 2 = 0 by omega), show 2 * n / 2 = n by omega]

theorem il_inj (b : ℕ → Bool) : Function.Injective (il b) := by
  intro y z h
  funext n
  have h1 : il b y (2 * n + 1) = il b z (2 * n + 1) := congrFun h (2 * n + 1)
  have hm : ¬ ((2 * n + 1) % 2 = 0) := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  unfold il at h1
  rw [if_neg hm, if_neg hm, hd] at h1
  exact h1

theorem continuous_ev : Continuous ev :=
  continuous_pi fun n => continuous_apply (2 * n)

theorem card_cantor : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]

theorem part4 : HasUncountableDisjointClosed (Set.univ : Set ℝ) := by
  obtain ⟨φ, -, hφc, hφi⟩ :=
    isClosed_univ.exists_nat_bool_injection_of_not_countable (α := ℝ)
      Cardinal.not_countable_real
  have hS : ∀ b : ℕ → Bool, Cardinal.mk ↥(ev ⁻¹' {b}) = Cardinal.continuum := by
    intro b
    apply le_antisymm
    · rw [← card_cantor]
      exact Cardinal.mk_set_le _
    · rw [← card_cantor]
      refine Cardinal.mk_le_of_injective (f := fun y => (⟨il b y, ev_il b y⟩ : ↥(ev ⁻¹' {b}))) ?_
      intro y z hyz
      exact il_inj b (congrArg Subtype.val hyz)
  have hK : ∀ b : ℕ → Bool, IsClosed (φ '' (ev ⁻¹' {b})) := fun b =>
    ((isClosed_singleton.preimage continuous_ev).isCompact.image hφc).isClosed
  have hcard : ∀ b : ℕ → Bool,
      Cardinal.mk ↥((Subtype.val ⁻¹' (φ '' (ev ⁻¹' {b}))) : Set ↥(Set.univ : Set ℝ)) =
        Cardinal.mk ↥(Set.univ : Set ℝ) := by
    intro b
    rw [Cardinal.mk_preimage_of_injective_of_subset_range _ _ Subtype.val_injective (by simp),
      Cardinal.mk_univ_real, Cardinal.mk_image_eq hφi, hS b]
  have hnc : ¬ Countable (ℕ → Bool) := by
    intro hcount
    have h1 := Cardinal.mk_le_aleph0_iff.mpr hcount
    rw [card_cantor] at h1
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.mpr h1)
  have hdisj : Pairwise fun b c : ℕ → Bool =>
      Disjoint ((Subtype.val ⁻¹' (φ '' (ev ⁻¹' {b}))) : Set ↥(Set.univ : Set ℝ))
        ((Subtype.val ⁻¹' (φ '' (ev ⁻¹' {c}))) : Set ↥(Set.univ : Set ℝ)) := by
    intro b c hbc
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz : y = z := hφi (hyx.trans hzx.symm)
    subst hyz
    have hy' : ev y = b := hy
    have hz' : ev y = c := hz
    exact hbc (hy'.symm.trans hz')
  exact ⟨ℕ → Bool, hnc, fun b => Subtype.val ⁻¹' (φ '' (ev ⁻¹' {b})),
    fun b => (hK b).preimage continuous_subtype_val, hcard, hdisj⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_439440.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
