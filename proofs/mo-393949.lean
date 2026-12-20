import OMAStatements.S_mo_393949

namespace Sol

open OMA.S_mo_393949

variable {D : Type}

theorem clause1 (X : Divisors D) :
    ∀ x y, X.deg x = X.deg y → (X.test (X.sub x y) = true ↔ X.equiv x y) := by
  intro x y h
  have h0 : X.deg (X.sub x y) = 0 := by
    rw [X.degSub, h, Int.sub_self]
  constructor
  · intro ht
    obtain ⟨e, he, hd, hq⟩ := (X.sections (X.sub x y)).mp ht
    have hz : e = X.zero := X.eff0 e he (hd.trans h0)
    rw [hz] at hq
    exact (X.eq0 x y).mp hq
  · intro hq
    refine (X.sections (X.sub x y)).mpr ⟨X.zero, X.effZero, ?_, (X.eq0 x y).mpr hq⟩
    rw [X.degZero, h0]

theorem reduce_some (X : Divisors D) (d : D) (l : List D)
    (h0 : ∃ e0, e0 ∈ l ∧ X.test (X.sub d e0) = true) :
    ∃ e, e ∈ l ∧ reduceDiv X d l = some e ∧ X.test (X.sub d e) = true := by
  induction l with
  | nil =>
    obtain ⟨e0, h, _⟩ := h0
    simp at h
  | cons e l ih =>
    obtain ⟨e0, h, ht⟩ := h0
    by_cases hte : X.test (X.sub d e) = true
    · refine ⟨e, by simp, ?_, hte⟩
      first
        | rw [reduceDiv, if_pos hte]
        | simp [reduceDiv, hte]
    · have hn : e0 ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · rw [h] at ht
          exact absurd ht hte
        · exact h
      obtain ⟨e', h1, h2, h3⟩ := ih ⟨e0, hn, ht⟩
      refine ⟨e', by simp [h1], ?_, h3⟩
      first
        | rw [reduceDiv, if_neg hte, h2]
        | simp [reduceDiv, hte, h2]

theorem key (X : Divisors D) (B : D) (l : List D) (hB : X.genus ≤ X.deg B)
    (hl : ∀ e, e ∈ l ↔ X.eff e ∧ X.deg e = X.deg B) (d : D) (hd : X.deg d = X.deg B) :
    ∃ e, e ∈ l ∧ reduceDiv X d l = some e ∧ X.equiv d e := by
  have ht : X.test d = true := X.rr d (by rw [hd]; exact hB)
  obtain ⟨e0, he0, hdeg0, heq0⟩ := (X.sections d).mp ht
  have he0l : e0 ∈ l := (hl e0).mpr ⟨he0, hdeg0.trans hd⟩
  have ht0 : X.test (X.sub d e0) = true := (clause1 X d e0 hdeg0.symm).mpr heq0
  obtain ⟨e, hel, hred, hte⟩ := reduce_some X d l ⟨e0, he0l, ht0⟩
  have hde : X.deg d = X.deg e := hd.trans ((hl e).mp hel).2.symm
  exact ⟨e, hel, hred, (clause1 X d e hde).mp hte⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_393949.main := by
  intro D X B l hB hl
  refine ⟨Sol.clause1 X, ?_, ?_⟩
  · intro d hd
    exact Sol.key X B l hB hl (X.plus d B) (by rw [X.degPlus, hd, Int.zero_add])
  · intro a b ha hb
    have ha' : X.deg a = X.deg B := ((hl a).mp ha).2
    have hb' : X.deg b = X.deg B := ((hl b).mp hb).2
    exact Sol.key X B l hB hl (X.sub (X.plus a b) B)
      (by rw [X.degSub, X.degPlus, ha', hb']; omega)
