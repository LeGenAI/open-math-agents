import OMAStatements.S_mo_324598

namespace Sol

open OMA.S_mo_324598

theorem seq_exists {α : Type} (P : Nat → α → Prop) (Q : Nat → α → α → Prop)
    (h0 : ∃ a, P 0 a) (hs : ∀ i a, P i a → ∃ b, P (i + 1) b ∧ Q i b a) :
    ∃ g : Nat → α, ∀ i, P i (g i) ∧ Q i (g (i + 1)) (g i) := by
  let s : (i : Nat) → {a // P i a} := fun i =>
    Nat.rec (motive := fun i => {a // P i a}) ⟨h0.choose, h0.choose_spec⟩
      (fun i x => ⟨(hs i x.1 x.2).choose, (hs i x.1 x.2).choose_spec.1⟩) i
  exact ⟨fun i => (s i).1, fun i => ⟨(s i).2, (hs i (s i).1 (s i).2).choose_spec.2⟩⟩

theorem step {X Y : Type} (R : Rules X Y) (A B : Nat → X → Prop) (T : Nat → Y → Prop)
    (f : X → Y) (hAB : ∀ i, Sub (A i) (B i)) (hAA : ∀ i, Sub (A i) (A (i + 1)))
    (hBB : ∀ i, Sub (B i) (B (i + 1))) (hTT : ∀ i, Sub (T i) (T (i + 1)))
    (hcap : ∀ i x, A (i + 1) x → B i x → A i x)
    (htriv : ∀ i, R.trivial (A i) (B i)) (hkan : ∀ i, R.kan (T i))
    (hgood : ∀ i, R.good (A i) (T i) f)
    (i : Nat) (g : X → Y) (hg1 : R.good (B i) (T i) g) (hg2 : Agree (A i) g f) :
    ∃ g', (R.good (B (i + 1)) (T (i + 1)) g' ∧ Agree (A (i + 1)) g' f) ∧
      Agree (B i) g' g := by
  have hgw : R.good (B i) (T (i + 1)) g := R.widen _ _ _ _ hg1 (hTT i)
  obtain ⟨h, hh, hhA, hhB⟩ := R.glue (A (i + 1)) (B i) (T (i + 1)) f g (hgood (i + 1)) hgw
    (fun x hA hB => (hg2 x (hcap i x hA hB)).symm)
  have ht1 : R.trivial (A (i + 1)) (union (A (i + 1)) (B i)) :=
    R.cobase (A i) (A (i + 1)) (B i) (htriv i) (hAA i) (hcap i)
  have hsub : Sub (union (A (i + 1)) (B i)) (B (i + 1)) := by
    intro x hx
    rcases hx with hx | hx
    · exact hAB (i + 1) x hx
    · exact hBB i x hx
  have ht2 : R.trivial (union (A (i + 1)) (B i)) (B (i + 1)) :=
    R.cancel _ _ _ ht1 (htriv (i + 1)) hsub
  obtain ⟨g', hg'1, hg'2⟩ := R.fill _ _ _ h ht2 (hkan (i + 1)) hh
  refine ⟨g', ⟨hg'1, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [hg'2 x (Or.inl hx), hhA x hx]
  · rw [hg'2 x (Or.inr hx), hhB x hx]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_324598.main := by
  intro X Y R A B T f hAB hAA hBB hTT hcap htriv hkan hgood
  obtain ⟨g, hg⟩ := Sol.seq_exists
    (fun i g => R.good (B i) (T i) g ∧ OMA.S_mo_324598.Agree (A i) g f)
    (fun i g' g => OMA.S_mo_324598.Agree (B i) g' g)
    (R.fill _ _ _ _ (htriv 0) (hkan 0) (hgood 0))
    (fun i g hg => Sol.step R A B T f hAB hAA hBB hTT hcap htriv hkan hgood i g hg.1 hg.2)
  exact ⟨g, fun i => ⟨(hg i).1.1, (hg i).1.2, (hg i).2⟩⟩
