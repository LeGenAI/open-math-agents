import OMAStatements.S_mo_369153

namespace Sol

open OMA.S_mo_369153

theorem deq {R : Type} [Zero R] {d e : Int} (a : ChartIso (R:=R) d e) : d = e := by
  rcases Int.lt_trichotomy d e with h | h | h
  · exfalso
    have h1 : a.invA (e - e) = a.invB (e - d) := a.invGlue e
    have h2 : a.invB (e - d) = 0 := a.invBZero (e - d) (by omega)
    rw [Int.sub_self, h2] at h1
    exact a.invAUnit h1
  · exact h
  · exfalso
    have h1 : a.a (d - d) = a.b (d - e) := a.glue d
    have h2 : a.b (d - e) = 0 := a.bZero (d - e) (by omega)
    rw [Int.sub_self, h2] at h1
    exact a.aUnit h1

theorem same {R : Type} [Zero R] {d : Int} (a : ChartIso (R:=R) d d) :
    a.a 0 = a.b 0 ∧ ∀ i, i ≠ 0 → a.a i = 0 ∧ a.b i = 0 := by
  have hg : ∀ i, a.a i = a.b i := by
    intro i
    have h : a.a (i + d - d) = a.b (i + d - d) := a.glue (i + d)
    rw [Int.add_sub_cancel] at h
    exact h
  refine ⟨hg 0, fun i hi => ?_⟩
  rcases Int.lt_trichotomy i 0 with h | h | h
  · have h1 : a.a i = 0 := a.aZero i h
    exact ⟨h1, (hg i).symm.trans h1⟩
  · exact absurd h hi
  · have h2 : a.b i = 0 := a.bZero i h
    exact ⟨(hg i).trans h2, h2⟩

theorem clause1 {R : Type} [Zero R] {d e : Int} (a : ChartIso (R:=R) d e) :
    d = e ∧ a.a 0 = a.b 0 ∧ ∀ i, i ≠ 0 → a.a i = 0 ∧ a.b i = 0 := by
  have hde := deq a
  subst hde
  exact ⟨rfl, same a⟩

theorem compat (R : Type) [Zero R] : Compatible R := by
  refine ⟨fun {d e} a i x => ⟨x.val, fun h => x.property (by rw [deq a]; exact h)⟩, ?_, ?_⟩
  · intro d e a i x
    rfl
  · intro d e f a b c i x
    rfl

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_369153.main := by
  intro R inst u hu
  refine ⟨fun a => Sol.clause1 a, Sol.compat R, ?_, ?_, ?_⟩
  · intro d i h x
    exact x.property h
  · intro d
    exact ⟨fun x => ⟨x, fun h => (h rfl).elim⟩, fun x => rfl⟩
  · intro B H hH hex
    obtain ⟨φ, hφ⟩ := hex
    have hxy := hφ (B + 1) (B + 1) ⟨u, fun h => (h rfl).elim⟩ ⟨0, fun _ => rfl⟩
      (hH (B + 1) (B + 1) (by omega) _ _)
    exact hu (congrArg Subtype.val hxy)
