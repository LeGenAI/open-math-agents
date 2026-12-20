import OMAStatements.S_mo_23347
import Mathlib

namespace Sol

open OMA.S_mo_23347 FreeAbelianGroup

/-- Both ends of a step are families. -/
theorem step_family {X : Type*} {T : X → X → X → Prop} {a b : FreeAbelianGroup X}
    (h : Step T a b) : Family a ∧ Family b := by
  induction h with
  | keep hu => exact ⟨hu, hu⟩
  | split _ => exact ⟨Family.single _, Family.sum (Family.single _) (Family.single _)⟩
  | sum _ _ ih1 ih2 => exact ⟨Family.sum ih1.1 ih2.1, Family.sum ih1.2 ih2.2⟩

/-- A step does not change the class modulo the triangle relations. -/
theorem step_mem {X : Type*} {T : X → X → X → Prop} {a b : FreeAbelianGroup X}
    (h : Step T a b) : a - b ∈ relations T := by
  induction h with
  | keep _ =>
    rw [sub_self]
    exact zero_mem _
  | split ht =>
    unfold relations
    apply AddSubgroup.subset_closure
    exact ⟨_, _, _, ht, rfl⟩
  | sum _ _ ih1 ih2 =>
    rw [add_sub_add_comm]
    exact add_mem ih1 ih2

/-- Every relation is a difference of two differences of steps. -/
theorem mem_decomp {X : Type*} {T : X → X → X → Prop} {r : FreeAbelianGroup X}
    (hr : r ∈ relations T) :
    ∃ a b c d, Step T a b ∧ Step T c d ∧ r = (a - b) - (c - d) := by
  unfold relations at hr
  refine AddSubgroup.closure_induction
    (p := fun r _ => ∃ a b c d, Step T a b ∧ Step T c d ∧ r = (a - b) - (c - d))
    ?_ ?_ ?_ ?_ hr
  · intro v hv
    obtain ⟨a, b, c, h, rfl⟩ := hv
    exact ⟨_, _, 0, 0, Step.split h, Step.keep Family.empty, by rw [sub_self, sub_zero]⟩
  · exact ⟨0, 0, 0, 0, Step.keep Family.empty, Step.keep Family.empty, by simp⟩
  · intro v w _ _ ih1 ih2
    obtain ⟨a1, b1, c1, d1, s1, t1, rfl⟩ := ih1
    obtain ⟨a2, b2, c2, d2, s2, t2, rfl⟩ := ih2
    exact ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, Step.sum s1 s2, Step.sum t1 t2, by abel⟩
  · intro v _ ih
    obtain ⟨a, b, c, d, s, t, rfl⟩ := ih
    exact ⟨c, d, a, b, t, s, by abel⟩

/-- Multiples of families are families. -/
theorem family_nsmul {X : Type*} {x : FreeAbelianGroup X} (hx : Family x) (n : ℕ) :
    Family (n • x) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact Family.empty
  | succ k ih =>
    rw [succ_nsmul]
    exact Family.sum ih hx

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_23347.main := by
  intro X T x y hx hy
  constructor
  · rintro ⟨n, hn, h⟩
    rw [← map_nsmul (QuotientAddGroup.mk' (OMA.S_mo_23347.relations T)) n (x - y),
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨a, b, c, d, s, t, hr⟩ := Sol.mem_decomp h
    have fa := (Sol.step_family s).1
    have fc := (Sol.step_family t).1
    have fnx := Sol.family_nsmul hx n
    have fny := Sol.family_nsmul hy n
    have key : n • y + a + d = n • x + b + c := by
      rw [smul_sub] at hr
      rw [← sub_eq_zero,
        show n • y + a + d - (n • x + b + c) = (a - b - (c - d)) - (n • x - n • y) by abel,
        ← hr, sub_self]
    refine ⟨n, hn, a + c, n • x + b + c, OMA.S_mo_23347.Family.sum fa fc, ?_, ?_⟩
    · rw [← add_assoc]
      exact OMA.S_mo_23347.Step.sum
        (OMA.S_mo_23347.Step.sum (OMA.S_mo_23347.Step.keep fnx) s)
        (OMA.S_mo_23347.Step.keep fc)
    · rw [← add_assoc, ← key]
      exact OMA.S_mo_23347.Step.sum
        (OMA.S_mo_23347.Step.sum (OMA.S_mo_23347.Step.keep fny)
          (OMA.S_mo_23347.Step.keep fa)) t
  · rintro ⟨n, hn, u, z, _, s1, s2⟩
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul (QuotientAddGroup.mk' (OMA.S_mo_23347.relations T)) n (x - y),
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hm := sub_mem (Sol.step_mem s1) (Sol.step_mem s2)
    have e : n • (x - y) = (n • x + u - z) - (n • y + u - z) := by
      rw [smul_sub]
      abel
    rw [e]
    exact hm
