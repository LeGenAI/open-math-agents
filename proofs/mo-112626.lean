import OMAStatements.S_mo_112626

namespace HypergraphColoringProof

open OMA.S_mo_112626

private def extendColoring {V : Type*} [Fintype V] [DecidableEq V]
    (e : Finset V) (p : Bool × (↥(eᶜ : Finset V) → Bool)) (x : V) : Bool :=
  if hx : x ∈ e then p.1 else p.2 ⟨x, Finset.mem_compl.mpr hx⟩

private def badColorings {V : Type*} [Fintype V] [DecidableEq V]
    (e : Finset V) : Finset (V → Bool) :=
  Finset.univ.image (extendColoring e)

private theorem mem_badColorings {V : Type*} [Fintype V] [DecidableEq V]
    (e : Finset V) (c : V → Bool) (b : Bool) (h : ∀ x ∈ e, c x = b) :
    c ∈ badColorings e := by
  unfold badColorings
  refine Finset.mem_image.mpr ⟨(b, fun x => c x.val), Finset.mem_univ _, ?_⟩
  funext x
  by_cases hx : x ∈ e
  · simpa only [extendColoring, dif_pos hx] using (h x hx).symm
  · simp only [extendColoring, dif_neg hx]

private theorem card_badColorings {V : Type*} [Fintype V] [DecidableEq V]
    (e : Finset V) (he : e.card = 3) :
    (badColorings e).card ≤ 2 * 2 ^ (Fintype.card V - 3) := by
  unfold badColorings
  calc
    _ ≤ (Finset.univ : Finset (Bool × (↥(eᶜ : Finset V) → Bool))).card :=
      Finset.card_image_le
    _ = _ := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Finset.card_compl, he]

private theorem fewEdges (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V))
    (hu : ∀ e ∈ E, e.card = 3) (hE : E.card < 4) : IsTwoColorable E := by
  by_cases hn : 3 ≤ Fintype.card V
  · let q : ℕ := 2 ^ (Fintype.card V - 3)
    have hpos : 0 < q := pow_pos (by decide : 0 < (2 : ℕ)) _
    have hcount : (E.biUnion badColorings).card ≤ E.card * (2 * q) :=
      Finset.card_biUnion_le_card_mul E badColorings (2 * q)
        (fun e he => card_badColorings e (hu e he))
    have hsplit : Fintype.card V = 3 + (Fintype.card V - 3) := by omega
    have htotal : (Finset.univ : Finset (V → Bool)).card = 8 * q := by
      calc
        _ = 2 ^ Fintype.card V := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
        _ = 2 ^ (3 + (Fintype.card V - 3)) :=
          congrArg (fun k : ℕ => (2 : ℕ) ^ k) hsplit
        _ = 8 * q := by
          change (2 : ℕ) ^ (3 + (Fintype.card V - 3)) = 8 * 2 ^ (Fintype.card V - 3)
          rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    have hlt : (E.biUnion badColorings).card < (Finset.univ : Finset (V → Bool)).card := by
      rw [htotal]
      calc
        _ ≤ E.card * (2 * q) := hcount
        _ ≤ 3 * (2 * q) := Nat.mul_le_mul_right _ (by omega)
        _ < 8 * q := by omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨c, ?_⟩
    intro e he
    have hmono (b : Bool) : ¬ (∀ x ∈ e, c x = b) := fun h =>
      hc (Finset.mem_biUnion.mpr ⟨e, he, mem_badColorings e c b h⟩)
    exact ⟨hmono true, hmono false⟩
  · refine ⟨fun _ => false, ?_⟩
    intro e he
    exfalso
    apply hn
    simpa only [hu e he] using e.card_le_univ

private theorem fourColorable :
    IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))) := by
  have ht : ∀ i : Fin 4, decide (i.val < 2) = true →
      i ∈ ({0, 1} : Finset (Fin 4)) := by decide
  have hf : ∀ i : Fin 4, decide (i.val < 2) = false →
      i ∈ ({2, 3} : Finset (Fin 4)) := by decide
  refine ⟨fun i => decide (i.val < 2), ?_⟩
  intro e he
  have hcard : e.card = 3 := Finset.mem_powersetCard_univ.mp he
  constructor
  · intro h
    have hs : e ⊆ ({0, 1} : Finset (Fin 4)) := fun i hi => ht i (h i hi)
    have hle := Finset.card_le_card hs
    have hp : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    omega
  · intro h
    have hs : e ⊆ ({2, 3} : Finset (Fin 4)) := fun i hi => hf i (h i hi)
    have hle := Finset.card_le_card hs
    have hp : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    omega

private theorem fiveNotColorable :
    ¬ IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 5))) := by
  rintro ⟨c, hc⟩
  let t := (Finset.univ : Finset (Fin 5)).filter (fun x => c x = true)
  let f := (Finset.univ : Finset (Fin 5)).filter (fun x => c x ≠ true)
  have hcard : t.card + f.card = 5 := by
    simpa only [t, f, Finset.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (fun x => c x = true))
  by_cases ht : 3 ≤ t.card
  · obtain ⟨e, he, hsize⟩ := Finset.exists_subset_card_eq ht
    refine (hc e (Finset.mem_powersetCard_univ.mpr hsize)).1 ?_
    intro x hx
    have hmem : x ∈ t := he hx
    exact (Finset.mem_filter.mp hmem).2
  · have hf : 3 ≤ f.card := by omega
    obtain ⟨e, he, hsize⟩ := Finset.exists_subset_card_eq hf
    refine (hc e (Finset.mem_powersetCard_univ.mpr hsize)).2 ?_
    intro x hx
    have hmem : x ∈ f := he hx
    exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp hmem).2

private theorem fanoTruthTable (a b c d e f g : Bool) :
    (¬ (a = b ∧ b = c)) → (¬ (a = d ∧ d = e)) → (¬ (a = f ∧ f = g)) →
    (¬ (b = d ∧ d = f)) → (¬ (b = e ∧ e = g)) → (¬ (c = d ∧ d = g)) →
    (¬ (c = e ∧ e = f)) → False := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> decide

private theorem fanoNotColorable : ¬ IsTwoColorable fanoEdges := by
  rintro ⟨c, hc⟩
  have hline (i j k : Fin 7) (he : ({i, j, k} : Finset (Fin 7)) ∈ fanoEdges) :
      ¬ (c i = c j ∧ c j = c k) := by
    rintro ⟨hij, hjk⟩
    have hs : ∀ x ∈ ({i, j, k} : Finset (Fin 7)), c x = c i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxi | hxj | hxk
      · exact congrArg c hxi
      · exact (congrArg c hxj).trans hij.symm
      · exact (congrArg c hxk).trans (hij.trans hjk).symm
    by_cases hb : c i = true
    · exact (hc _ he).1 (fun x hx => (hs x hx).trans hb)
    · exact (hc _ he).2 (fun x hx => (hs x hx).trans (Bool.eq_false_iff.mpr hb))
  exact fanoTruthTable (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    (hline 0 1 2 (by unfold fanoEdges; decide))
    (hline 0 3 4 (by unfold fanoEdges; decide))
    (hline 0 5 6 (by unfold fanoEdges; decide))
    (hline 1 3 5 (by unfold fanoEdges; decide))
    (hline 1 4 6 (by unfold fanoEdges; decide))
    (hline 2 3 6 (by unfold fanoEdges; decide))
    (hline 2 4 5 (by unfold fanoEdges; decide))

theorem main_proof :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
      (∀ e ∈ E, e.card = 3) → E.card < 4 → IsTwoColorable E) ∧
    (IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)))) ∧
    (¬ IsTwoColorable (Finset.powersetCard 3 (Finset.univ : Finset (Fin 5)))) ∧
    (¬ IsTwoColorable fanoEdges) := by
  exact ⟨fewEdges, fourColorable, fiveNotColorable, fanoNotColorable⟩

end HypergraphColoringProof

theorem OMA.solution : type_of% @OMA.S_mo_112626.main := HypergraphColoringProof.main_proof
