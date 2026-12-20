import OMAStatements.S_mo_223486

namespace Sol

open FirstOrder FirstOrder.Language Filter OMA.S_mo_223486

/-! Ultrafilters from families closed under intersection -/

/-- The filter of supersets of the good members of a family. -/
def genFilter {α ι : Type*} (D : ι → Set α) (good : ι → Prop) (h0 : ∃ i, good i)
    (hinter : ∀ i j, good i → good j → ∃ k, good k ∧ D k ⊆ D i ∩ D j) : Filter α where
  sets := {t | ∃ i, good i ∧ D i ⊆ t}
  univ_sets := by
    obtain ⟨i, hi⟩ := h0
    exact ⟨i, hi, Set.subset_univ _⟩
  sets_of_superset := by
    rintro x y ⟨i, hi, hx⟩ hxy
    exact ⟨i, hi, hx.trans hxy⟩
  inter_sets := by
    rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
    obtain ⟨k, hk, hkij⟩ := hinter i j hi hj
    exact ⟨k, hk, hkij.trans (Set.inter_subset_inter hx hy)⟩

theorem exists_ultra {α ι : Type*} (D : ι → Set α) (good : ι → Prop) (h0 : ∃ i, good i)
    (hinter : ∀ i j, good i → good j → ∃ k, good k ∧ D k ⊆ D i ∩ D j)
    (hnon : ∀ i, good i → (D i).Nonempty) : ∃ U : Ultrafilter α, ∀ i, good i → D i ∈ U := by
  haveI hne : (genFilter D good h0 hinter).NeBot := by
    refine ⟨fun hbot => ?_⟩
    have h1 : (∅ : Set α) ∈ genFilter D good h0 hinter := by
      rw [hbot]
      exact Filter.mem_bot
    obtain ⟨i, hi, hsub⟩ := h1
    obtain ⟨x, hx⟩ := hnon i hi
    exact hsub hx
  exact ⟨Ultrafilter.of (genFilter D good h0 hinter), fun i hi =>
    Ultrafilter.of_le (genFilter D good h0 hinter) ⟨i, hi, subset_rfl⟩⟩

/-! Embedding a model of the common theory into an ultraproduct -/

theorem realize_forallNot {L : Language} {N : Type*} [L.Structure N] {β : Type*} [Finite β]
    (ψ : L.Formula β) :
    N ⊨ Formula.iAlls β (ψ.relabel (Sum.inr : β → Empty ⊕ β)).not ↔
      ∀ x : β → N, ¬ ψ.Realize x := by
  refine (Formula.realize_iAlls).trans ?_
  refine forall_congr' fun x => ?_
  rw [Formula.realize_not, Formula.realize_relabel]
  first
    | rfl
    | done
    | exact Iff.rfl

/-- The set of target indices whose valuation satisfies a condition. -/
def condSet {L : Language.{0, 0}} {I : Type} (T : I → Type) [∀ i, L.Structure (T i)] (P : Type)
    (c : Σ s : Finset P, L.Formula s) : Set (TargetIndex I T P) :=
  {a | c.2.Realize (fun q : c.1 => a.2 q.1)}

/-- A condition is good if it holds in `P` at its own parameters. -/
def condGood {L : Language.{0, 0}} (P : Type) [L.Structure P] (c : Σ s : Finset P, L.Formula s) :
    Prop :=
  c.2.Realize (fun q : c.1 => q.1)

theorem condGood_top {L : Language.{0, 0}} (P : Type) [L.Structure P] :
    condGood P (⟨∅, ⊤⟩ : Σ s : Finset P, L.Formula s) :=
  (Formula.realize_top).2 trivial

def inclL {P : Type} [DecidableEq P] (s t : Finset P) (q : s) : ↥(s ∪ t) :=
  ⟨q.1, Finset.mem_union_left t q.2⟩

def inclR {P : Type} [DecidableEq P] (s t : Finset P) (q : t) : ↥(s ∪ t) :=
  ⟨q.1, Finset.mem_union_right s q.2⟩

theorem cond_inter {L : Language.{0, 0}} {I : Type} (T : I → Type) [∀ i, L.Structure (T i)]
    (P : Type) [L.Structure P] [DecidableEq P] (c d : Σ s : Finset P, L.Formula s)
    (hc : condGood P c) (hd : condGood P d) :
    ∃ k : Σ s : Finset P, L.Formula s,
      condGood P k ∧ condSet T P k ⊆ condSet T P c ∩ condSet T P d := by
  refine ⟨⟨c.1 ∪ d.1, c.2.relabel (inclL c.1 d.1) ⊓ d.2.relabel (inclR c.1 d.1)⟩, ?_, ?_⟩
  · show (c.2.relabel (inclL c.1 d.1) ⊓ d.2.relabel (inclR c.1 d.1)).Realize
      (fun q : ↥(c.1 ∪ d.1) => q.1)
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
    exact ⟨hc, hd⟩
  · intro a ha
    have ha' : (c.2.relabel (inclL c.1 d.1) ⊓ d.2.relabel (inclR c.1 d.1)).Realize
        (fun q : ↥(c.1 ∪ d.1) => a.2 q.1) := ha
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel] at ha'
    exact ⟨ha'.1, ha'.2⟩

theorem cond_nonempty {L : Language.{0, 0}} {I : Type} (T : I → Type) [∀ i, L.Structure (T i)]
    [∀ i, Nonempty (T i)] (P : Type) [L.Structure P]
    (hP : ∀ φ : L.Sentence, (∀ i, T i ⊨ φ) → P ⊨ φ)
    (c : Σ s : Finset P, L.Formula s) (hc : condGood P c) : (condSet T P c).Nonempty := by
  classical
  by_contra hne
  have hall : ∀ i, T i ⊨ Formula.iAlls (↥c.1) (c.2.relabel (Sum.inr : ↥c.1 → Empty ⊕ ↥c.1)).not := by
    intro i
    refine (realize_forallNot c.2).2 ?_
    intro x hx
    apply hne
    refine ⟨⟨i, fun p => if h : p ∈ c.1 then x ⟨p, h⟩ else Classical.arbitrary (T i)⟩, ?_⟩
    show c.2.Realize
      (fun q : c.1 => if h : q.1 ∈ c.1 then x ⟨q.1, h⟩ else Classical.arbitrary (T i))
    have hfx : (fun q : c.1 => if h : q.1 ∈ c.1 then x ⟨q.1, h⟩ else Classical.arbitrary (T i)) =
        x := by
      funext q
      rw [dif_pos q.2]
    rw [hfx]
    exact hx
  exact (realize_forallNot (N := P) c.2).1 (hP _ hall) (fun q => q.1) hc

def finIncl {P : Type} [DecidableEq P] {n : ℕ} (x : Fin n → P) (i : Fin n) :
    ↥(Finset.univ.image x) :=
  ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩

theorem into_product {L : Language.{0, 0}} {I : Type} (T : I → Type) [∀ i, L.Structure (T i)]
    [∀ i, Nonempty (T i)] (P : Type) [L.Structure P]
    (hP : ∀ φ : L.Sentence, (∀ i, T i ⊨ φ) → P ⊨ φ) : IntoProduct (L := L) T P := by
  classical
  obtain ⟨W, hW⟩ := exists_ultra (condSet (L := L) T P) (condGood (L := L) P)
    ⟨⟨∅, ⊤⟩, condGood_top P⟩ (fun c d hc hd => cond_inter T P c d hc hd)
    (fun c hc => cond_nonempty T P hP c hc)
  have key : ∀ {n : ℕ} (ψ : L.Formula (Fin n)) (x : Fin n → P), ψ.Realize x →
      ∀ᶠ a in (W : Filter (TargetIndex I T P)), ψ.Realize (fun i => a.2 (x i)) := by
    intro n ψ x hψ
    have hg : condGood P (⟨Finset.univ.image x, ψ.relabel (finIncl x)⟩ :
        Σ s : Finset P, L.Formula s) := by
      show (ψ.relabel (finIncl x)).Realize (fun q => q.1)
      rw [Formula.realize_relabel]
      exact hψ
    refine Filter.mem_of_superset (hW _ hg) ?_
    intro a ha
    have ha' : (ψ.relabel (finIncl x)).Realize (fun q => a.2 q.1) := ha
    rw [Formula.realize_relabel] at ha'
    exact ha'
  refine ⟨W, ⟨{ toFun := fun p => ((fun a : TargetIndex I T P => a.2 p : ∀ a : TargetIndex I T P, T a.1) :
                  (W : Filter (TargetIndex I T P)).Product (fun a => T a.1))
                map_formula' := ?_ }⟩⟩
  intro n φ x
  refine (Ultraproduct.realize_formula_cast (M := fun a : TargetIndex I T P => T a.1) (u := W) φ
    (fun i (a : TargetIndex I T P) => a.2 (x i))).trans ?_
  constructor
  · intro h
    by_contra hn
    have h2 := key φ.not x ((Formula.realize_not).2 hn)
    obtain ⟨a, ha1, ha2⟩ := (h.and h2).exists
    exact (Formula.realize_not).1 ha2 ha1
  · exact key φ x

/-! The two directions -/

theorem refl_to_crit {M J : Type} [Nonempty M] (E : M → M → Prop) (A : Set M) (V : J → Set M)
    [∀ j, Nonempty (V j)] (h : Reflects E A V) : Criterion E A V := by
  obtain ⟨U, hU⟩ := exists_ultra
    (fun θ : lang.Sentence => {j : J | ∀ Y : Set (V j), Level E A V j Y ⊨ θ})
    (fun θ : lang.Sentence => ∀ X : Set M, Expansion E A X ⊨ θ)
    ⟨⊤, fun X => Sentence.realize_top _⟩
    (by
      intro θ₁ θ₂ h₁ h₂
      refine ⟨θ₁ ⊓ θ₂, fun X => (Sentence.realize_inf _).2 ⟨h₁ X, h₂ X⟩, ?_⟩
      intro j hj
      have hj' : ∀ Y : Set (V j), Level E A V j Y ⊨ θ₁ ⊓ θ₂ := hj
      show (∀ Y : Set (V j), Level E A V j Y ⊨ θ₁) ∧ (∀ Y : Set (V j), Level E A V j Y ⊨ θ₂)
      exact ⟨fun Y => ((Sentence.realize_inf _).1 (hj' Y)).1,
        fun Y => ((Sentence.realize_inf _).1 (hj' Y)).2⟩)
    (fun θ hθ => h θ hθ)
  refine ⟨U, fun X => ?_⟩
  apply into_product
  intro φ hφ
  rw [Ultraproduct.sentence_realize]
  exact Filter.mem_of_superset (hU φ hφ) (fun j hj => hj (X j))

theorem crit_to_refl {M J : Type} [Nonempty M] (E : M → M → Prop) (A : Set M) (V : J → Set M)
    [∀ j, Nonempty (V j)] (h : Criterion E A V) : Reflects E A V := by
  obtain ⟨U, hU⟩ := h
  intro φ hφ
  by_contra hcon
  have hcon' : ∀ j, ∃ Y : Set (V j), ¬ Level E A V j Y ⊨ φ := by
    intro j
    by_contra hj
    exact hcon ⟨j, fun Y => by
      by_contra hY
      exact hj ⟨Y, hY⟩⟩
  choose X hX using hcon'
  obtain ⟨W, ⟨e⟩⟩ := hU X
  have h1 := (e.map_sentence φ).2 ((Ultraproduct.sentence_realize φ).2
    (Filter.Eventually.of_forall fun a => hφ a.1))
  have h3 := (Ultraproduct.sentence_realize φ).1 h1
  obtain ⟨j, hj⟩ := h3.exists
  exact hX j hj

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_223486.main := by
  intro M J _ E A V _
  exact ⟨Sol.refl_to_crit E A V, Sol.crit_to_refl E A V⟩
