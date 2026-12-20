import OMAStatements.S_mo_294628
import Mathlib.Data.Nat.Init

namespace Sol

open OMA.S_mo_294628

/-- A test on level `t.n` is equivalent, on sections, to an open set on any higher level. -/
theorem raise {D : Tower} (t : Test D) (M : Nat) (hM : t.n ≤ M) :
    ∃ U : D.C M → Prop, D.Op M U ∧ ∀ s : Section D, (t.U (s.val t.n) ↔ U (s.val M)) := by
  induction M, hM using Nat.le_induction with
  | base => exact ⟨t.U, t.op, fun s => Iff.rfl⟩
  | succ M hM ih =>
    obtain ⟨U, hU, hs⟩ := ih
    refine ⟨fun p => U (D.res M p), D.cont M U hU, fun s => ?_⟩
    show t.U (s.val t.n) ↔ U (D.res M (s.val (M + 1)))
    rw [s.compat M]
    exact hs s

/-- A finite list of tests is equivalent, on sections, to a single open set on every
sufficiently high level. -/
theorem combine {D : Tower} (L : List (Test D)) : ∃ N, ∀ M, N ≤ M →
    ∃ U : D.C M → Prop, D.Op M U ∧ ∀ s : Section D, (passes s L ↔ U (s.val M)) := by
  induction L with
  | nil =>
    refine ⟨0, fun M _ => ⟨fun _ => True, D.all M, fun s => ?_⟩⟩
    simp [passes]
  | cons t L ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N t.n, fun M hM => ?_⟩
    obtain ⟨U, hU, hs⟩ := hN M (Nat.le_trans (Nat.le_max_left _ _) hM)
    obtain ⟨V, hV, hv⟩ := raise t M (Nat.le_trans (Nat.le_max_right _ _) hM)
    refine ⟨fun p => V p ∧ U p, D.inter M V U hV hU, fun s => ?_⟩
    show passes s (t :: L) ↔ V (s.val M) ∧ U (s.val M)
    rw [← hs s, ← hv s]
    simp only [passes, List.forall_mem_cons]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_294628.main := by
  intro D A B j f hdense W hW hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨L, hpass, hL⟩ := hW x hx
  obtain ⟨N, hN⟩ := Sol.combine L
  obtain ⟨U, hU, hs⟩ := hN N (Nat.le_refl N)
  obtain ⟨a, ha⟩ := hdense N U hU ⟨(j x).val N, (hs (j x)).mp hpass⟩
  exact ⟨a, hL (f a) ((hs (j (f a))).mpr ha)⟩
