import OMAStatements.S_mo_484138
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Tactic.Abel

namespace Sol

open OMA.S_mo_484138

theorem leib_zero {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (h : IsDGAlgebra A gr d) {a : A} (ha : a ∈ gr 0) (b : A) :
    d (a * b) = d a * b + a * d b := by
  have h2 := h.2.2.2.2 0 a b ha
  rw [if_pos (show (0 : ℤ) % 2 = 0 by omega)] at h2
  exact h2

theorem leib_right {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (h : IsDGAlgebra A gr d) {m : ℤ} {a b : A} (ha : a ∈ gr m) (hb : d b = 0) :
    d (a * b) = d a * b := by
  rw [h.2.2.2.2 m a b ha, hb]
  simp

theorem d_one {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (h : IsDGAlgebra A gr d) : d 1 = 0 := by
  have h2 := leib_zero h h.1 1
  simp only [mul_one, one_mul] at h2
  have h3 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact h2.symm
  exact add_left_cancel h3

theorem mem_T_neg {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A} {n : ℤ}
    (hn : n < 0) : truncLe0 A gr d n = gr n := by
  unfold truncLe0
  rw [if_pos hn]

theorem mem_T_zero {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A} {x : A} :
    x ∈ truncLe0 A gr d 0 ↔ x ∈ gr 0 ∧ d x = 0 := by
  unfold truncLe0
  rw [if_neg (lt_irrefl (0 : ℤ)), if_pos (rfl : (0 : ℤ) = 0)]
  exact Iff.rfl

theorem mem_T_pos {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A} {n : ℤ} {x : A}
    (hn : 0 < n) : x ∈ truncLe0 A gr d n ↔ x = 0 := by
  unfold truncLe0
  rw [if_neg (show ¬ n < 0 by omega), if_neg (show ¬ n = 0 by omega)]
  exact AddSubgroup.mem_bot

theorem T_le {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A} {n : ℤ} {x : A}
    (hx : x ∈ truncLe0 A gr d n) : x ∈ gr n := by
  rcases lt_trichotomy n 0 with h | h | h
  · rwa [mem_T_neg h] at hx
  · subst h
    exact (mem_T_zero.1 hx).1
  · rw [(mem_T_pos h).1 hx]
    exact zero_mem _

theorem T_isDG {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (h : IsDGAlgebra A gr d) : IsDGAlgebra A (truncLe0 A gr d) d := by
  refine ⟨mem_T_zero.2 ⟨h.1, d_one h⟩, ?_, h.2.2.1, ?_, ?_⟩
  · intro m n a b ha hb
    by_cases hm : 0 < m
    · rw [(mem_T_pos hm).1 ha, zero_mul]
      exact zero_mem _
    by_cases hn : 0 < n
    · rw [(mem_T_pos hn).1 hb, mul_zero]
      exact zero_mem _
    by_cases hmn : m + n < 0
    · rw [mem_T_neg hmn]
      exact h.2.1 m n a b (T_le ha) (T_le hb)
    · obtain rfl : m = 0 := by omega
      obtain rfl : n = 0 := by omega
      have ha' := mem_T_zero.1 ha
      have hb' := mem_T_zero.1 hb
      rw [add_zero, mem_T_zero]
      refine ⟨?_, ?_⟩
      · have h4 := h.2.1 0 0 a b ha'.1 hb'.1
        rwa [add_zero] at h4
      · rw [leib_zero h ha'.1, ha'.2, hb'.2, zero_mul, mul_zero, add_zero]
  · intro n x hx
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [mem_T_neg hn] at hx
      by_cases h' : n + 1 < 0
      · rw [mem_T_neg h']
        exact h.2.2.2.1 n x hx
      · have e : n + 1 = 0 := by omega
        rw [e, mem_T_zero]
        refine ⟨?_, h.2.2.1 x⟩
        have h4 := h.2.2.2.1 n x hx
        rwa [e] at h4
    · subst hn
      rw [(mem_T_zero.1 hx).2]
      exact zero_mem _
    · rw [(mem_T_pos hn).1 hx, map_zero]
      exact zero_mem _
  · intro m a b ha
    exact h.2.2.2.2 m a b (T_le ha)

theorem T_cohom {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (hac : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) (n : ℤ) :
    IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n := by
  refine ⟨?_, ?_⟩
  · rintro x hx - ⟨y', hy', hdy'⟩
    by_cases hn : 0 < n
    · rw [(mem_T_pos hn).1 hx]
      exact ⟨0, zero_mem _, map_zero d⟩
    · refine ⟨y', ?_, hdy'⟩
      rw [mem_T_neg (show n - 1 < 0 by omega)]
      exact hy'
  · intro x' hx' hdx'
    rcases lt_trichotomy n 0 with hn | hn | hn
    · refine ⟨x', ?_, hdx', 0, zero_mem _, ?_⟩
      · rw [mem_T_neg hn]
        exact hx'
      · simp
    · subst hn
      exact ⟨x', mem_T_zero.2 ⟨hx', hdx'⟩, hdx', 0, zero_mem _, by simp⟩
    · obtain ⟨y, hy, hdy⟩ := hac n (by omega) x' hx' hdx'
      refine ⟨0, zero_mem _, map_zero d, y, hy, ?_⟩
      simp [hdy]

theorem T_acyc {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (hac : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) (n : ℤ) (hn : n ≠ 0) :
    IsSubAcyclicAt A (truncLe0 A gr d) d n := by
  intro x hx hdx
  rcases lt_trichotomy n 0 with h | h | h
  · rw [mem_T_neg h] at hx
    obtain ⟨y, hy, hdy⟩ := hac n hn x hx hdx
    refine ⟨y, ?_, hdy⟩
    rw [mem_T_neg (show n - 1 < 0 by omega)]
    exact hy
  · exact absurd h hn
  · rw [(mem_T_pos h).1 hx]
    exact ⟨0, zero_mem _, map_zero d⟩

theorem conc_acyc (H : Type) [Ring H] (n : ℤ) (hn : n ≠ 0) :
    IsSubAcyclicAt H (concDeg0 H) 0 n := by
  intro x hx _
  have hx0 : x = 0 := by
    unfold concDeg0 at hx
    rw [if_neg hn] at hx
    exact AddSubgroup.mem_bot.1 hx
  exact ⟨0, zero_mem _, by simp [hx0]⟩

def Z0 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (h : IsDGAlgebra A gr d) :
    Subring A where
  carrier := {x | x ∈ gr 0 ∧ d x = 0}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · have h4 := h.2.1 0 0 a b ha1 hb1
      rwa [add_zero] at h4
    · rw [leib_zero h ha1, ha2, hb2, zero_mul, mul_zero, add_zero]
  one_mem' := ⟨h.1, d_one h⟩
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨add_mem ha1 hb1, by rw [map_add, ha2, hb2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, map_zero d⟩
  neg_mem' := by
    rintro a ⟨ha1, ha2⟩
    exact ⟨neg_mem ha1, by rw [map_neg, ha2, neg_zero]⟩

theorem Z0_mem {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (h : IsDGAlgebra A gr d) {x : A} : x ∈ Z0 A gr d h ↔ x ∈ gr 0 ∧ d x = 0 :=
  Iff.rfl

def zcon (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A) (h : IsDGAlgebra A gr d) :
    RingCon (Z0 A gr d h) where
  r x y := ∃ z, z ∈ gr (-1) ∧ d z = (x : A) - (y : A)
  iseqv := by
    refine ⟨fun x => ⟨0, zero_mem _, by rw [map_zero, sub_self]⟩, ?_, ?_⟩
    · rintro x y ⟨z, hz, hdz⟩
      exact ⟨-z, neg_mem hz, by rw [map_neg, hdz]; abel⟩
    · rintro x y w ⟨z, hz, hdz⟩ ⟨v, hv, hdv⟩
      exact ⟨z + v, add_mem hz hv, by rw [map_add, hdz, hdv]; abel⟩
  add' := by
    rintro w x y z ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    refine ⟨a + b, add_mem ha hb, ?_⟩
    have e1 : ((w + y : Z0 A gr d h) : A) = (w : A) + (y : A) := rfl
    have e2 : ((x + z : Z0 A gr d h) : A) = (x : A) + (z : A) := rfl
    rw [map_add, hda, hdb, e1, e2]
    abel
  mul' := by
    rintro w x y z ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    have hy := (Z0_mem h).1 y.2
    have hx := (Z0_mem h).1 x.2
    refine ⟨a * (y : A) + (x : A) * b, ?_, ?_⟩
    · have h1 := h.2.1 (-1) 0 a y ha hy.1
      have h2 := h.2.1 0 (-1) x b hx.1 hb
      rw [add_zero] at h1
      rw [zero_add] at h2
      exact add_mem h1 h2
    · have e1 : ((w * y : Z0 A gr d h) : A) = (w : A) * (y : A) := rfl
      have e2 : ((x * z : Z0 A gr d h) : A) = (x : A) * (z : A) := rfl
      rw [map_add, leib_right h ha hy.2, leib_zero h hx.1, hx.2, zero_mul, zero_add, hda, hdb,
        e1, e2, sub_mul, mul_sub]
      abel

theorem mk_eq_iff {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}
    (h : IsDGAlgebra A gr d) (x y : Z0 A gr d h) :
    (zcon A gr d h).mk' x = (zcon A gr d h).mk' y ↔
      ∃ z, z ∈ gr (-1) ∧ d z = (x : A) - (y : A) :=
  RingCon.eq (zcon A gr d h) (a := x) (b := y)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ gr d h hac
    refine ⟨Sol.T_isDG h, ⟨fun n x hx => Sol.T_le hx, fun x => rfl⟩, Sol.T_cohom hac,
      Sol.Z0 A gr d h, (Sol.zcon A gr d h).Quotient, inferInstance, (Sol.zcon A gr d h).mk',
      ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x => (Sol.Z0_mem h).trans Sol.mem_T_zero.symm
    · intro x y hy
      have hdy : d y ∈ gr 0 := by
        have h4 := h.2.2.2.1 (-1) y hy
        rwa [show (-1 : ℤ) + 1 = 0 by omega] at h4
      obtain ⟨dy, hdyv⟩ : ∃ dy : Sol.Z0 A gr d h, (dy : A) = d y :=
        ⟨⟨d y, (Sol.Z0_mem h).2 ⟨hdy, h.2.2.1 y⟩⟩, rfl⟩
      refine ⟨dy, hdyv, (Sol.mk_eq_iff h _ _).2 ⟨y, hy, ?_⟩⟩
      have e : ((x + dy : Sol.Z0 A gr d h) : A) = (x : A) + (dy : A) := rfl
      rw [e, hdyv]
      abel
    · intro x hx
      obtain ⟨z, hz, hdz⟩ := (Sol.mk_eq_iff h x 0).1 (by rw [hx, map_zero])
      refine ⟨z, hz, ?_⟩
      rw [hdz]
      simp
    · intro q
      exact (Sol.zcon A gr d h).mk'_surjective q
    · intro n hn
      exact ⟨Sol.T_acyc hac n hn, Sol.conc_acyc _ n hn⟩
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ?_, ?_, ?_⟩
    · refine ⟨AddSubgroup.mem_top _, fun _ _ _ _ _ _ => AddSubgroup.mem_top _, fun _ => rfl,
        fun _ _ _ => AddSubgroup.mem_top _, fun m a b _ => ?_⟩
      simp
    · intro hac
      obtain ⟨y, _, hy⟩ := hac 1 (AddSubgroup.mem_top _) rfl
      simp at hy
    · intro H0 _ φ hφ hiso
      have hφ1 : φ 1 = 0 := by
        have h1 := hφ.1 1 1 (AddSubgroup.mem_top _)
        unfold OMA.S_mo_484138.concDeg0 at h1
        rw [if_neg (show ¬ ((1 : ℤ) = 0) by omega)] at h1
        exact AddSubgroup.mem_bot.1 h1
      obtain ⟨y, _, hy⟩ := hiso.1 1 (AddSubgroup.mem_top _) rfl
        ⟨0, zero_mem _, by simp only [hφ1, AddMonoidHom.zero_apply]⟩
      simp at hy
  · intro R _ B C _ _ _ _ dB dC p σ hdB hdC hp hpσ hcon
    obtain ⟨s, hs⟩ := hcon
    refine ⟨fun n c hc => ⟨s n c, ?_⟩,
      fun n => (dB n).comp ((σ n).comp (s n)) + (σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1))),
      ?_, ?_⟩
    · have h1 := hs n c
      rw [hc, map_zero, add_zero] at h1
      exact h1
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hp, hpσ]
      exact hs n c
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hdB, hdC, map_zero,
        zero_add, add_zero]
