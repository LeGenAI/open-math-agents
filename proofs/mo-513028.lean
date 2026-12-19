import OMAStatements.S_mo_513028
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common

namespace Sol

open OMA.S_mo_513028

/-! General filtered cochain complexes. -/

section General

variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C n →+ C (n + 1)}
  {F : ℕ → ∀ n, AddSubgroup (C n)}

theorem filt_anti (hF : IsFilteredComplex C d F) {p q : ℕ} (h : p ≤ q) (n : ℕ) :
    F q n ≤ F p n := by
  obtain ⟨k, rfl⟩ : ∃ k, q = p + k := ⟨q - p, by omega⟩
  clear h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (hF.2.1 (p + k) n) ih

theorem mem_anti (hF : IsFilteredComplex C d F) {p q n : ℕ} (h : p ≤ q) {x : C n}
    (hx : x ∈ F q n) : x ∈ F p n :=
  filt_anti hF h n hx

theorem bound_succ_def (r p m : ℕ) (x : C (m + 1)) :
    IsSSBound C d F r p (m + 1) x =
      if r = 0 then x ∈ F (p + 1) (m + 1)
      else ∃ y : C m, y ∈ F (p + 1 - r) m ∧ x - d m y ∈ F (p + 1) (m + 1) := rfl

theorem bound_r0 (p n : ℕ) (x : C n) : IsSSBound C d F 0 p n x ↔ x ∈ F (p + 1) n := by
  cases n with
  | zero => exact Iff.rfl
  | succ m => rw [bound_succ_def, if_pos rfl]

theorem bound_succ_iff (hF : IsFilteredComplex C d F) (r p m : ℕ) (x : C (m + 1)) :
    IsSSBound C d F r p (m + 1) x ↔
      ∃ y : C m, y ∈ F (p + 1 - r) m ∧ x - d m y ∈ F (p + 1) (m + 1) := by
  rw [bound_succ_def]
  split_ifs with hr
  · subst hr
    constructor
    · intro hx
      exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact hx⟩
    · rintro ⟨y, hy, hxy⟩
      have h1 : d m y ∈ F (p + 1) (m + 1) := hF.2.2 (p + 1) m y hy
      have h2 := add_mem hxy h1
      rwa [sub_add_cancel] at h2
  · exact Iff.rfl

/-- `b` is `d y` for some `y ∈ F^k` one degree lower (and `b = 0` in degree `0`). -/
def DIm (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C n →+ C (n + 1))
    (F : ℕ → ∀ n, AddSubgroup (C n)) (k : ℕ) : ∀ n, C n → Prop
  | 0, b => b = 0
  | m + 1, b => ∃ y : C m, y ∈ F k m ∧ d m y = b

theorem dim_d (hC : IsCochainComplex C d) {k n : ℕ} {b : C n} (h : DIm C d F k n b) :
    d n b = 0 := by
  cases n with
  | zero =>
    have hb : b = 0 := h
    rw [hb, map_zero]
  | succ m =>
    obtain ⟨y, -, rfl⟩ := h
    exact hC m y

theorem dim_anti (hF : IsFilteredComplex C d F) {k k' n : ℕ} (hk : k' ≤ k) {b : C n}
    (h : DIm C d F k n b) : DIm C d F k' n b := by
  cases n with
  | zero => exact h
  | succ m =>
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, filt_anti hF hk m hy, rfl⟩

theorem dim_cob {k n : ℕ} {b : C n} (h : DIm C d F k n b) : IsCoboundaryAt C d n b := by
  cases n with
  | zero => exact h
  | succ m =>
    obtain ⟨y, -, rfl⟩ := h
    exact ⟨y, rfl⟩

theorem cob_zero (n : ℕ) : IsCoboundaryAt C d n 0 := by
  cases n with
  | zero => exact rfl
  | succ m => exact ⟨0, map_zero _⟩

theorem cob_add {n : ℕ} {a b : C n} (ha : IsCoboundaryAt C d n a)
    (hb : IsCoboundaryAt C d n b) : IsCoboundaryAt C d n (a + b) := by
  cases n with
  | zero =>
    have ha' : a = 0 := ha
    have hb' : b = 0 := hb
    show a + b = 0
    rw [ha', hb', add_zero]
  | succ m =>
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    exact ⟨y + z, map_add _ _ _⟩

theorem bound_iff (hF : IsFilteredComplex C d F) (r p n : ℕ) (x : C n) :
    IsSSBound C d F r p n x ↔ ∃ b, DIm C d F (p + 1 - r) n b ∧ x - b ∈ F (p + 1) n := by
  cases n with
  | zero =>
    constructor
    · intro hx
      exact ⟨0, rfl, by rw [sub_zero]; exact hx⟩
    · rintro ⟨b, hb, hxb⟩
      have hb' : b = 0 := hb
      rw [hb', sub_zero] at hxb
      exact hxb
  | succ m =>
    rw [bound_succ_iff hF]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨d m y, ⟨y, hy, rfl⟩, hxy⟩
    · rintro ⟨b, ⟨y, hy, rfl⟩, hxb⟩
      exact ⟨y, hy, hxb⟩

theorem bound_mono (hF : IsFilteredComplex C d F) {r s p n : ℕ} (hrs : r ≤ s) {x : C n}
    (h : IsSSBound C d F r p n x) : IsSSBound C d F s p n x := by
  rw [bound_iff hF] at h ⊢
  obtain ⟨b, hb, hxb⟩ := h
  exact ⟨b, dim_anti hF (by omega) hb, hxb⟩

section Two

variable {C' : ℕ → Type} [∀ n, AddCommGroup (C' n)] {d' : ∀ n, C' n →+ C' (n + 1)}
  {G : ℕ → ∀ n, AddSubgroup (C' n)} {φ : ∀ n, C n →+ C' n}

theorem iso_step (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) (r : ℕ)
    (H : ∀ p n, IsSSIsoAt C d F C' d' G φ r p n) (p n : ℕ) :
    IsSSIsoAt C d F C' d' G φ (r + 1) p n := by
  refine ⟨?_, ?_⟩
  · intro x hx hbx
    have hxr : IsSSCycle C d F r p n x := ⟨hx.1, mem_anti hF (by omega) hx.2⟩
    by_cases hpr : p < r
    · apply bound_mono hF (Nat.le_succ r)
      apply (H p n).1 x hxr
      rw [bound_iff hG] at hbx ⊢
      obtain ⟨b, hb, hxb⟩ := hbx
      refine ⟨b, ?_, hxb⟩
      rwa [show p + 1 - r = p + 1 - (r + 1) by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, p = k + r := ⟨p - r, by omega⟩
      cases n with
      | zero =>
        apply bound_mono hF (Nat.le_succ r)
        exact (H (k + r) 0).1 x hxr hbx
      | succ m =>
        rw [bound_succ_iff hG] at hbx
        obtain ⟨y', hy', hxy'⟩ := hbx
        have hy'k : y' ∈ G k m := by
          rwa [show k + r + 1 - (r + 1) = k by omega] at hy'
        have hdy' : d' m y' ∈ G (k + r) (m + 1) := by
          have h1 : φ (m + 1) x ∈ G (k + r) (m + 1) := hφF _ _ x hx.1
          have h2 : φ (m + 1) x - d' m y' ∈ G (k + r) (m + 1) :=
            mem_anti hG (Nat.le_succ _) hxy'
          have h3 := sub_mem h1 h2
          rwa [sub_sub_cancel] at h3
        obtain ⟨y0, hy0, hb0⟩ := (H k m).2 y' ⟨hy'k, hdy'⟩
        rw [bound_iff hG] at hb0
        obtain ⟨c', hc', ht'⟩ := hb0
        have hx1 : IsSSCycle C d F r (k + r) (m + 1) (x - d m y0) := by
          refine ⟨sub_mem hx.1 hy0.2, ?_⟩
          rw [map_sub, hC m y0, sub_zero]
          exact mem_anti hF (by omega) hx.2
        have hbx1 : IsSSBound C' d' G r (k + r) (m + 1) (φ (m + 1) (x - d m y0)) := by
          rw [bound_succ_iff hG]
          refine ⟨y' - φ m y0 - c', ?_, ?_⟩
          · rwa [show k + r + 1 - r = k + 1 by omega]
          · have e : φ (m + 1) (x - d m y0) - d' m (y' - φ m y0 - c') =
                φ (m + 1) x - d' m y' := by
              simp only [map_sub]
              rw [hφ m y0, dim_d hC' hc']
              abel
            rw [e]
            exact hxy'
        have hb1 := (H (k + r) (m + 1)).1 _ hx1 hbx1
        rw [bound_succ_iff hF] at hb1
        obtain ⟨y1, hy1, hxy1⟩ := hb1
        rw [bound_succ_iff hF]
        refine ⟨y0 + y1, ?_, ?_⟩
        · rw [show k + r + 1 - (r + 1) = k by omega]
          have hy1' : y1 ∈ F (k + 1) m := by
            rwa [show k + r + 1 - r = k + 1 by omega] at hy1
          exact add_mem hy0.1 (mem_anti hF (Nat.le_succ k) hy1')
        · rw [map_add, ← sub_sub]
          exact hxy1
  · intro x' hx'
    have hx'r : IsSSCycle C' d' G r p n x' := ⟨hx'.1, mem_anti hG (by omega) hx'.2⟩
    obtain ⟨x0, hx0, hb0⟩ := (H p n).2 x' hx'r
    rw [bound_iff hG] at hb0
    obtain ⟨b', hb', hz⟩ := hb0
    have hdx0 : IsSSCycle C d F r (p + r) (n + 1) (d n x0) :=
      ⟨hx0.2, by rw [hC n x0]; exact zero_mem _⟩
    have hbdx0 : IsSSBound C' d' G r (p + r) (n + 1) (φ (n + 1) (d n x0)) := by
      rw [bound_succ_iff hG]
      refine ⟨-(x' - φ n x0 - b'), ?_, ?_⟩
      · rw [show p + r + 1 - r = p + 1 by omega]
        exact neg_mem hz
      · have e : φ (n + 1) (d n x0) - d' n (-(x' - φ n x0 - b')) = d' n x' := by
          simp only [map_sub, map_neg]
          rw [hφ n x0, dim_d hC' hb']
          abel
        rw [e]
        exact hx'.2
    have hb1 := (H (p + r) (n + 1)).1 _ hdx0 hbdx0
    rw [bound_succ_iff hF] at hb1
    obtain ⟨y, hy, hdy⟩ := hb1
    have hy' : y ∈ F (p + 1) n := by
      rwa [show p + r + 1 - r = p + 1 by omega] at hy
    refine ⟨x0 - y, ⟨sub_mem hx0.1 (mem_anti hF (Nat.le_succ p) hy'), ?_⟩, ?_⟩
    · rw [map_sub]
      exact hdy
    · rw [bound_iff hG]
      refine ⟨b', dim_anti hG (by omega) hb', ?_⟩
      have e : x' - φ n (x0 - y) - b' = (x' - φ n x0 - b') + φ n y := by
        rw [map_sub]
        abel
      rw [e]
      exact add_mem hz (hφF _ _ y hy')

theorem iso_propagate (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) (r : ℕ)
    (H : ∀ p n, IsSSIsoAt C d F C' d' G φ r p n) (s : ℕ) (hs : r ≤ s) (p n : ℕ) :
    IsSSIsoAt C d F C' d' G φ s p n := by
  obtain ⟨k, rfl⟩ : ∃ k, s = r + k := ⟨s - r, by omega⟩
  clear hs
  revert p n
  induction k with
  | zero => exact H
  | succ k ih => exact fun p n => iso_step hC hC' hF hG hφ hφF (r + k) ih p n

theorem cohom_iso (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ)
    (hFfin : IsFiniteFiltration C F) (hGfin : IsFiniteFiltration C' G)
    (H : ∀ s, 2 ≤ s → ∀ p n, IsSSIsoAt C d F C' d' G φ s p n) (n : ℕ) :
    IsCohomIsoAt C d C' d' φ n := by
  refine ⟨?_, ?_⟩
  · intro x hx hcob
    cases n with
    | zero =>
      have hcob' : φ 0 x = 0 := hcob
      have hcyc : IsSSCycle C d F 2 0 0 x :=
        ⟨by rw [hF.1 0]; exact AddSubgroup.mem_top x, by rw [hx]; exact zero_mem _⟩
      have hb : IsSSBound C' d' G 2 0 0 (φ 0 x) := by
        show φ 0 x ∈ G (0 + 1) 0
        rw [hcob']
        exact zero_mem _
      have h : x ∈ F (0 + 1) 0 := (H 2 le_rfl 0 0).1 x hcyc hb
      rw [hFfin 0] at h
      exact AddSubgroup.mem_bot.1 h
    | succ m =>
      obtain ⟨y', hy'⟩ := hcob
      have claim : ∀ p, ∃ y : C m, x - d m y ∈ F p (m + 1) := by
        intro p
        induction p with
        | zero =>
          refine ⟨0, ?_⟩
          rw [hF.1]
          exact AddSubgroup.mem_top _
        | succ p ih =>
          obtain ⟨y, hy⟩ := ih
          have hcyc : IsSSCycle C d F (p + 2) p (m + 1) (x - d m y) := by
            refine ⟨hy, ?_⟩
            rw [map_sub, hx, hC m y, sub_zero]
            exact zero_mem _
          have hbd : IsSSBound C' d' G (p + 2) p (m + 1) (φ (m + 1) (x - d m y)) := by
            rw [bound_succ_iff hG]
            refine ⟨y' - φ m y, ?_, ?_⟩
            · rw [show p + 1 - (p + 2) = 0 by omega, hG.1]
              exact AddSubgroup.mem_top _
            · have e : φ (m + 1) (x - d m y) - d' m (y' - φ m y) = 0 := by
                simp only [map_sub]
                rw [hφ m y, hy']
                abel
              rw [e]
              exact zero_mem _
          have h := (H (p + 2) (by omega) p (m + 1)).1 _ hcyc hbd
          rw [bound_succ_iff hF] at h
          obtain ⟨y1, -, hy1⟩ := h
          refine ⟨y + y1, ?_⟩
          rw [map_add, ← sub_sub]
          exact hy1
      obtain ⟨y, hy⟩ := claim (m + 1 + 1)
      rw [hFfin (m + 1)] at hy
      exact ⟨y, (sub_eq_zero.1 (AddSubgroup.mem_bot.1 hy)).symm⟩
  · intro x' hx'
    have claim : ∀ k p, n + 1 ≤ p + k → ∀ z : C' n, z ∈ G p n → d' n z = 0 →
        ∃ x : C n, d n x = 0 ∧ IsCoboundaryAt C' d' n (z - φ n x) := by
      intro k
      induction k with
      | zero =>
        intro p hp z hz _
        have hz0 : z = 0 := by
          have h1 : z ∈ G (n + 1) n := mem_anti hG (by omega) hz
          rw [hGfin n] at h1
          exact AddSubgroup.mem_bot.1 h1
        refine ⟨0, map_zero _, ?_⟩
        rw [hz0, map_zero, sub_zero]
        exact cob_zero n
      | succ k ih =>
        intro p hp z hz hdz
        have hcyc : IsSSCycle C' d' G (n + 2) p n z := ⟨hz, by rw [hdz]; exact zero_mem _⟩
        obtain ⟨x0, hx0, hb0⟩ := (H (n + 2) (by omega) p n).2 z hcyc
        have hdx0 : d n x0 = 0 := by
          have h1 : d n x0 ∈ F (n + 1 + 1) (n + 1) := mem_anti hF (by omega) hx0.2
          rw [hFfin (n + 1)] at h1
          exact AddSubgroup.mem_bot.1 h1
        rw [bound_iff hG] at hb0
        obtain ⟨b', hb', hzb⟩ := hb0
        have hdz' : d' n (z - φ n x0 - b') = 0 := by
          simp only [map_sub, hdz, dim_d hC' hb', ← hφ n x0, hdx0, map_zero, sub_zero,
            sub_self]
        obtain ⟨x1, hx1, hcob1⟩ := ih (p + 1) (by omega) (z - φ n x0 - b') hzb hdz'
        refine ⟨x0 + x1, by rw [map_add, hdx0, hx1, add_zero], ?_⟩
        have e : z - φ n (x0 + x1) = (z - φ n x0 - b' - φ n x1) + b' := by
          rw [map_add]
          abel
        rw [e]
        exact cob_add hcob1 (dim_cob hb')
    exact claim (n + 1) 0 (by omega) x'
      (by rw [hG.1]; exact AddSubgroup.mem_top _) hx'

end Two

end General

/-! The Koszul filtration on the total complex of a bicomplex. -/

section Bi

variable {A : ℕ → ℕ → Type} [∀ a b, AddCommGroup (A a b)]

theorem altSign_zero {G : Type} [AddCommGroup G] (x : G) : altSign 0 x = x := by
  unfold altSign
  rw [if_pos (Nat.zero_mod 2)]

theorem altSign_succ {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign (a + 1) x = -altSign a x := by
  unfold altSign
  by_cases h : a % 2 = 0
  · rw [if_pos h, if_neg (show ¬ (a + 1) % 2 = 0 by omega)]
  · rw [if_neg h, if_pos (show (a + 1) % 2 = 0 by omega), neg_neg]

theorem altSign_add {G : Type} [AddCommGroup G] (a : ℕ) (x y : G) :
    altSign a (x + y) = altSign a x + altSign a y := by
  unfold altSign
  split_ifs <;> abel

theorem altSign_neg {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign a (-x) = -altSign a x := by
  unfold altSign
  split_ifs <;> abel

theorem altSign_zero_val {G : Type} [AddCommGroup G] (a : ℕ) : altSign a (0 : G) = 0 := by
  unfold altSign
  split_ifs <;> simp

theorem altSign_altSign {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign a (altSign a x) = x := by
  unfold altSign
  split_ifs <;> simp

theorem altSign_map {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (a : ℕ)
    (x : G) : f (altSign a x) = altSign a (f x) := by
  unfold altSign
  split_ifs <;> simp

theorem altSign_eq_zero_iff {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign a x = 0 ↔ x = 0 := by
  unfold altSign
  split_ifs <;> simp

variable {dh : ∀ a b, A a b →+ A (a + 1) b} {dv : ∀ a b, A a b →+ A a (b + 1)}

theorem dTot_apply (n : ℕ) (x : Tot A n) (a b : ℕ) (h : a + b = n + 1) :
    dTot A dh dv n x ⟨(a, b), h⟩ = dHorizAt A dh n x a b h + dVertAt A dv n x a b h := rfl

theorem dHorizAt_zero (n : ℕ) (x : Tot A n) (b : ℕ) (h : 0 + b = n + 1) :
    dHorizAt A dh n x 0 b h = 0 := rfl

theorem dHorizAt_succ (n : ℕ) (x : Tot A n) (a b : ℕ) (h : a + 1 + b = n + 1) :
    dHorizAt A dh n x (a + 1) b h = dh a b (x ⟨(a, b), by omega⟩) := rfl

theorem dVertAt_zero (n : ℕ) (x : Tot A n) (a : ℕ) (h : a + 0 = n + 1) :
    dVertAt A dv n x a 0 h = 0 := rfl

theorem dVertAt_succ (n : ℕ) (x : Tot A n) (a b : ℕ) (h : a + (b + 1) = n + 1) :
    dVertAt A dv n x a (b + 1) h = altSign a (dv a b (x ⟨(a, b), by omega⟩)) := rfl

theorem dTot_succ_zero {n : ℕ} (x : Tot A n) (a : ℕ) (h : a + 1 + 0 = n + 1) :
    dTot A dh dv n x ⟨(a + 1, 0), h⟩ = dh a 0 (x ⟨(a, 0), by omega⟩) := by
  rw [dTot_apply, dVertAt_zero, add_zero, dHorizAt_succ]

theorem dTot_succ_succ {n : ℕ} (x : Tot A n) (a b : ℕ) (h : a + 1 + (b + 1) = n + 1) :
    dTot A dh dv n x ⟨(a + 1, b + 1), h⟩ =
      dh a (b + 1) (x ⟨(a, b + 1), by omega⟩) +
        altSign (a + 1) (dv (a + 1) b (x ⟨(a + 1, b), by omega⟩)) := rfl

theorem mem_kf0 {p n : ℕ} {x : Tot A n} :
    x ∈ koszulFilt A p n ↔
      ∀ ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, ab.1.1 < p → x ab = 0 := Iff.rfl

theorem mem_kf {p n : ℕ} {x : Tot A n} :
    x ∈ koszulFilt A p n ↔ ∀ a b (h : a + b = n), a < p → x ⟨(a, b), h⟩ = 0 := by
  rw [mem_kf0]
  constructor
  · intro hx a b h hap
    exact hx ⟨(a, b), h⟩ hap
  · intro hx ab hab
    exact hx ab.1.1 ab.1.2 ab.2 hab

theorem kf_le (p n : ℕ) : koszulFilt A (p + 1) n ≤ koszulFilt A p n := by
  intro x hx
  rw [mem_kf] at hx ⊢
  intro a b h hap
  exact hx a b h (by omega)

theorem mem_kf_le {p n : ℕ} {x : Tot A n} (hx : x ∈ koszulFilt A (p + 1) n) :
    x ∈ koszulFilt A p n :=
  kf_le p n hx

theorem kf_zero (n : ℕ) : koszulFilt A 0 n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_kf]
  intro a b _ ha
  exact absurd ha (Nat.not_lt_zero a)

theorem kf_finite (n : ℕ) : koszulFilt A (n + 1) n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  funext ab
  obtain ⟨⟨a, b⟩, hab⟩ := ab
  exact mem_kf.1 hx a b hab (by omega)

theorem mem_kf_succ {p n : ℕ} {z : Tot A n} (hz : z ∈ koszulFilt A p n)
    (hcol : ∀ b (h : p + b = n), z ⟨(p, b), h⟩ = 0) : z ∈ koszulFilt A (p + 1) n := by
  rw [mem_kf] at hz ⊢
  intro a b h ha
  by_cases hap : a < p
  · exact hz a b h hap
  · obtain rfl : a = p := by omega
    exact hcol b h

theorem kf1_zero_iff (x : Tot A 0) (h : 0 + 0 = 0) :
    x ∈ koszulFilt A 1 0 ↔ x ⟨(0, 0), h⟩ = 0 := by
  rw [mem_kf]
  constructor
  · intro hx
    exact hx 0 0 h (by omega)
  · intro hx a b h' ha
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact hx

theorem dTot_mem {p n : ℕ} {x : Tot A n} (hx : x ∈ koszulFilt A p n) :
    dTot A dh dv n x ∈ koszulFilt A p (n + 1) := by
  rw [mem_kf] at hx ⊢
  intro a b h hap
  rw [dTot_apply]
  rcases a with _ | a
  · rw [dHorizAt_zero, zero_add]
    rcases b with _ | b
    · rfl
    · rw [dVertAt_succ, hx 0 b (by omega) hap, map_zero, altSign_zero_val]
  · rw [dHorizAt_succ, hx a b (by omega) (by omega), map_zero, zero_add]
    rcases b with _ | b
    · rfl
    · rw [dVertAt_succ, hx (a + 1) b (by omega) hap, map_zero, altSign_zero_val]

theorem kf_filtered (dh : ∀ a b, A a b →+ A (a + 1) b) (dv : ∀ a b, A a b →+ A a (b + 1)) :
    IsFilteredComplex (Tot A) (dTot A dh dv) (koszulFilt A) :=
  ⟨fun n => kf_zero n, fun p n => kf_le p n, fun _ _ _ hx => dTot_mem hx⟩

theorem dTot_dTot (hdh : ∀ a b (x : A a b), dh (a + 1) b (dh a b x) = 0)
    (hdv : ∀ a b (x : A a b), dv a (b + 1) (dv a b x) = 0)
    (hc : ∀ a b (x : A a b), dh a (b + 1) (dv a b x) = dv (a + 1) b (dh a b x))
    (n : ℕ) (x : Tot A n) : dTot A dh dv (n + 1) (dTot A dh dv n x) = 0 := by
  funext ab
  obtain ⟨⟨a, b⟩, h⟩ := ab
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp only [Pi.zero_apply, dTot_apply, dHorizAt_zero, dHorizAt_succ, dVertAt_zero,
      dVertAt_succ, map_add, map_zero, map_neg, altSign_add, altSign_zero_val, altSign_zero,
      altSign_succ, altSign_map, altSign_neg, hdh, hdv, hc, add_zero, zero_add, neg_zero,
      neg_neg, add_neg_cancel, neg_add_cancel] <;> abel

/-- The element of `Tot A n` supported in the single bidegree `(a, b)`. -/
def sgl (n a b : ℕ) (h : a + b = n) (v : A a b) : Tot A n :=
  Pi.single (M := fun ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n } => A ab.1.1 ab.1.2)
    (⟨(a, b), h⟩ : { ab : ℕ × ℕ // ab.1 + ab.2 = n }) v

theorem sgl_same {n a b : ℕ} {h : a + b = n} {v : A a b} {h' : a + b = n} :
    sgl n a b h v ⟨(a, b), h'⟩ = v := by
  unfold sgl
  exact Pi.single_eq_same _ _

theorem sgl_ne {n : ℕ} (a a' : ℕ) {b b' : ℕ} {h : a + b = n} {v : A a b}
    {h' : a' + b' = n} (hne : a' ≠ a) : sgl n a b h v ⟨(a', b'), h'⟩ = 0 := by
  unfold sgl
  apply Pi.single_eq_of_ne
  intro e
  exact hne (congrArg (fun z : { ab : ℕ × ℕ // ab.1 + ab.2 = n } => z.1.1) e)

theorem sgl_mem {n a b : ℕ} {h : a + b = n} {v : A a b} {p : ℕ} (hp : p ≤ a) :
    sgl n a b h v ∈ koszulFilt A p n := by
  rw [mem_kf]
  intro a' b' h' ha'
  exact sgl_ne a a' (by omega)

theorem dTot_col {n : ℕ} {x : Tot A n} {p : ℕ} (hx : x ∈ koszulFilt A p n) (q : ℕ)
    (h : p + (q + 1) = n + 1) :
    dTot A dh dv n x ⟨(p, q + 1), h⟩ = altSign p (dv p q (x ⟨(p, q), by omega⟩)) := by
  rw [dTot_apply, dVertAt_succ]
  rcases p with _ | p
  · rw [dHorizAt_zero, zero_add]
  · rw [dHorizAt_succ, mem_kf.1 hx p (q + 1) (by omega) (by omega), map_zero, zero_add]

theorem E1_cycle (p q n : ℕ) (hn : p + q = n) (x : Tot A n) :
    IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p n x ↔
      x ∈ koszulFilt A p n ∧ dv p q (x ⟨(p, q), hn⟩) = 0 := by
  constructor
  · rintro ⟨hx, hdx⟩
    refine ⟨hx, ?_⟩
    have h1 := mem_kf.1 hdx p (q + 1) (by omega) (by omega)
    rw [dTot_col hx q] at h1
    exact (altSign_eq_zero_iff p _).1 h1
  · rintro ⟨hx, hv⟩
    refine ⟨hx, mem_kf_succ (dTot_mem hx) ?_⟩
    intro b h
    obtain rfl : b = q + 1 := by omega
    rw [dTot_col hx q, hv, altSign_zero_val]

theorem E1_bound (p q n : ℕ) (hn : p + q = n) (x : Tot A n) (hx : x ∈ koszulFilt A p n) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 1 p n x ↔
      IsVertCoboundary A dv p q (x ⟨(p, q), hn⟩) := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    exact kf1_zero_iff x hn
  | succ m =>
    rw [bound_succ_iff (kf_filtered dh dv), show p + 1 - 1 = p by omega]
    cases q with
    | zero =>
      obtain rfl : p = m + 1 := by omega
      constructor
      · rintro ⟨y, hy, hxy⟩
        have h1 := mem_kf.1 hxy (m + 1) 0 hn (by omega)
        rw [Pi.sub_apply, dTot_succ_zero, mem_kf.1 hy m 0 (by omega) (by omega), map_zero,
          sub_zero] at h1
        exact h1
      · intro hu
        refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, sub_zero]
        refine mem_kf_succ hx ?_
        intro b h
        obtain rfl : b = 0 := by omega
        exact hu
    | succ q =>
      constructor
      · rintro ⟨y, hy, hxy⟩
        have h1 := mem_kf.1 hxy p (q + 1) hn (by omega)
        rw [Pi.sub_apply, dTot_col hy q, sub_eq_zero] at h1
        exact ⟨altSign p (y ⟨(p, q), by omega⟩), by rw [altSign_map, h1]⟩
      · rintro ⟨v, hv⟩
        have hm : p + q = m := by omega
        have hy : sgl m p q hm (altSign p v) ∈ koszulFilt A p m := sgl_mem le_rfl
        refine ⟨sgl m p q hm (altSign p v), hy, ?_⟩
        refine mem_kf_succ (sub_mem hx (dTot_mem hy)) ?_
        intro b h
        obtain rfl : b = q + 1 := by omega
        rw [Pi.sub_apply, dTot_col hy q, sgl_same, altSign_map, altSign_altSign, hv, sub_self]

theorem E2_lift (p q : ℕ) (u : A p q) (hu : dv p q u = 0)
    (hh : IsVertCoboundary A dv (p + 1) q (dh p q u)) :
    ∃ x : Tot A (p + q), IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ∧
      x ⟨(p, q), rfl⟩ = u := by
  cases q with
  | zero =>
    have hh' : dh p 0 u = 0 := hh
    have hmem : sgl (p + 0) p 0 rfl u ∈ koszulFilt A p (p + 0) := sgl_mem le_rfl
    refine ⟨sgl (p + 0) p 0 rfl u, ⟨hmem, ?_⟩, sgl_same⟩
    refine mem_kf_succ (mem_kf_succ (dTot_mem hmem) ?_) ?_
    · intro b h
      obtain rfl : b = 0 + 1 := by omega
      rw [dTot_col hmem 0, sgl_same, hu, altSign_zero_val]
    · intro b h
      obtain rfl : b = 0 := by omega
      rw [dTot_succ_zero, sgl_same, hh']
  | succ q =>
    obtain ⟨v, hv⟩ := hh
    have hm2 : p + 1 + q = p + (q + 1) := by omega
    have hmem : sgl (p + (q + 1)) p (q + 1) rfl u +
        sgl (p + (q + 1)) (p + 1) q hm2 (altSign p v) ∈ koszulFilt A p (p + (q + 1)) :=
      add_mem (sgl_mem le_rfl) (sgl_mem (Nat.le_succ p))
    refine ⟨sgl (p + (q + 1)) p (q + 1) rfl u + sgl (p + (q + 1)) (p + 1) q hm2 (altSign p v),
      ⟨hmem, ?_⟩, ?_⟩
    · refine mem_kf_succ (mem_kf_succ (dTot_mem hmem) ?_) ?_
      · intro b h
        obtain rfl : b = q + 1 + 1 := by omega
        rw [dTot_col hmem (q + 1), Pi.add_apply, sgl_same, sgl_ne (A := A) (p + 1) p (by omega),
          add_zero, hu, altSign_zero_val]
      · intro b h
        obtain rfl : b = q + 1 := by omega
        rw [dTot_succ_succ, Pi.add_apply, Pi.add_apply, sgl_same, sgl_same,
          sgl_ne (A := A) (p + 1) p (by omega), sgl_ne (A := A) p (p + 1) (by omega), add_zero,
          zero_add, altSign_map, altSign_succ, altSign_altSign, hv, add_neg_cancel]
    · rw [Pi.add_apply, sgl_same, sgl_ne (A := A) (p + 1) p (by omega), add_zero]

theorem E2_cycle_props (p q n : ℕ) (hn : p + q = n) (x : Tot A n)
    (hx : IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p n x) :
    dv p q (x ⟨(p, q), hn⟩) = 0 ∧
      IsVertCoboundary A dv (p + 1) q (dh p q (x ⟨(p, q), hn⟩)) := by
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · have h1 := mem_kf.1 hx2 p (q + 1) (by omega) (by omega)
    rw [dTot_col hx1 q] at h1
    exact (altSign_eq_zero_iff p _).1 h1
  · have h2 := mem_kf.1 hx2 (p + 1) q (by omega) (by omega)
    cases q with
    | zero =>
      rw [dTot_succ_zero] at h2
      exact h2
    | succ q =>
      rw [dTot_succ_succ, altSign_succ, add_neg_eq_zero] at h2
      exact ⟨altSign p (x ⟨(p + 1, q), by omega⟩), by rw [altSign_map, h2]⟩

theorem E2_bound (p q n : ℕ) (hn : p + q = n) (x : Tot A n) (hx : x ∈ koszulFilt A p n) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 p n x ↔
      IsE2Coboundary A dh dv p q (x ⟨(p, q), hn⟩) := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    exact kf1_zero_iff x hn
  | succ m =>
    rw [bound_succ_iff (kf_filtered dh dv)]
    cases p with
    | zero =>
      obtain rfl : q = m + 1 := by omega
      constructor
      · rintro ⟨y, -, hxy⟩
        have hy : y ∈ koszulFilt A 0 m := by
          rw [kf_zero]
          exact AddSubgroup.mem_top y
        have h1 := mem_kf.1 hxy 0 (m + 1) hn (by omega)
        rw [Pi.sub_apply, dTot_col hy m, sub_eq_zero, altSign_zero] at h1
        exact ⟨y ⟨(0, m), by omega⟩, h1.symm⟩
      · rintro ⟨v, hv⟩
        have hm : 0 + m = m := by omega
        have hy : sgl m 0 m hm v ∈ koszulFilt A 0 m := sgl_mem le_rfl
        refine ⟨sgl m 0 m hm v, mem_kf.2 (fun a b _ ha => absurd ha (by omega)), ?_⟩
        refine mem_kf_succ (sub_mem hx (dTot_mem hy)) ?_
        intro b h
        obtain rfl : b = m + 1 := by omega
        rw [Pi.sub_apply, dTot_col hy m, sgl_same, altSign_zero, hv, sub_self]
    | succ p =>
      rw [show p + 1 + 1 - 2 = p by omega]
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨y ⟨(p, q), by omega⟩, ?_, ?_⟩
        · have h1 := mem_kf.1 hxy p (q + 1) (by omega) (by omega)
          rw [Pi.sub_apply, mem_kf.1 hx p (q + 1) (by omega) (by omega), zero_sub, neg_eq_zero,
            dTot_col hy q] at h1
          exact (altSign_eq_zero_iff p _).1 h1
        · have h2 := mem_kf.1 hxy (p + 1) q hn (by omega)
          rw [Pi.sub_apply, sub_eq_zero] at h2
          cases q with
          | zero =>
            rw [dTot_succ_zero] at h2
            exact sub_eq_zero.2 h2
          | succ q =>
            rw [dTot_succ_succ] at h2
            refine ⟨altSign (p + 1) (y ⟨(p + 1, q), by omega⟩), ?_⟩
            rw [altSign_map, h2]
            abel
      · rintro ⟨w, hw, hcob⟩
        cases q with
        | zero =>
          have hcob' : x ⟨(p + 1, 0), hn⟩ - dh p 0 w = 0 := hcob
          have hm : p + 0 = m := by omega
          have hy : sgl m p 0 hm w ∈ koszulFilt A p m := sgl_mem le_rfl
          refine ⟨sgl m p 0 hm w, hy, ?_⟩
          refine mem_kf_succ (mem_kf_succ (sub_mem (mem_kf_le hx) (dTot_mem hy)) ?_) ?_
          · intro b h
            obtain rfl : b = 0 + 1 := by omega
            rw [Pi.sub_apply, mem_kf.1 hx p (0 + 1) h (by omega), dTot_col hy 0, sgl_same, hw,
              altSign_zero_val, sub_zero]
          · intro b h
            obtain rfl : b = 0 := by omega
            rw [Pi.sub_apply, dTot_succ_zero, sgl_same]
            exact hcob'
        | succ q =>
          obtain ⟨v, hv⟩ := hcob
          have hm1 : p + (q + 1) = m := by omega
          have hm2 : p + 1 + q = m := by omega
          have hy : sgl m p (q + 1) hm1 w + sgl m (p + 1) q hm2 (altSign (p + 1) v) ∈
              koszulFilt A p m :=
            add_mem (sgl_mem le_rfl) (sgl_mem (Nat.le_succ p))
          refine ⟨sgl m p (q + 1) hm1 w + sgl m (p + 1) q hm2 (altSign (p + 1) v), hy, ?_⟩
          refine mem_kf_succ (mem_kf_succ (sub_mem (mem_kf_le hx) (dTot_mem hy)) ?_) ?_
          · intro b h
            obtain rfl : b = q + 1 + 1 := by omega
            rw [Pi.sub_apply, mem_kf.1 hx p (q + 1 + 1) h (by omega), dTot_col hy (q + 1),
              Pi.add_apply, sgl_same, sgl_ne (A := A) (p + 1) p (by omega), add_zero, hw,
              altSign_zero_val, sub_zero]
          · intro b h
            obtain rfl : b = q + 1 := by omega
            rw [Pi.sub_apply, dTot_succ_succ, Pi.add_apply, Pi.add_apply, sgl_same, sgl_same,
              sgl_ne (A := A) (p + 1) p (by omega), sgl_ne (A := A) p (p + 1) (by omega),
              add_zero, zero_add, altSign_map, altSign_altSign, hv]
            abel

end Bi

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_513028.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv hdh hdv hc
    refine ⟨fun n x => Sol.dTot_dTot hdh hdv hc n x, Sol.kf_filtered dh dv,
      fun n => Sol.kf_finite n, ?_, ?_⟩
    · intro p q x
      exact ⟨Sol.E1_cycle p q (p + q) rfl x, fun hx => Sol.E1_bound p q (p + q) rfl x hx.1⟩
    · intro p q
      refine ⟨fun u hu hh => Sol.E2_lift p q u hu hh, fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := Sol.E2_cycle_props p q (p + q) rfl x hx
      exact ⟨h1, h2, Sol.E2_bound p q (p + q) rfl x hx.1⟩
  · intro A _ dh dv Φ hΦ
    have hb0 : ∀ p n (x : OMA.S_mo_513028.Tot A n),
        OMA.S_mo_513028.IsSSBound (OMA.S_mo_513028.Tot A) (OMA.S_mo_513028.dTot A dh dv)
          (OMA.S_mo_513028.koszulFilt A) 0 p n x ↔ x ∈ OMA.S_mo_513028.koszulFilt A (p + 1) n :=
      fun p n x => Sol.bound_r0 p n x
    refine ⟨fun p n x hx => ?_, fun p n => ⟨fun x hx hb => ?_, fun x' hx' => ⟨x', hx', ?_⟩⟩⟩
    · have h1 := add_mem (Sol.kf_le p n (hΦ p n x hx)) hx
      rwa [sub_add_cancel] at h1
    · rw [hb0] at hb ⊢
      have h1 := sub_mem hb (hΦ p n x hx.1)
      rwa [sub_sub_cancel] at h1
    · rw [hb0]
      have h1 := neg_mem (hΦ p n x' hx'.1)
      rwa [neg_sub] at h1
  · intro C _ d F C' _ d' G φ hC hC' hF hG hφ hφF
    refine ⟨fun r H s hs p n => Sol.iso_propagate hC hC' hF hG hφ hφF r H s hs p n, ?_⟩
    intro hFf hGf H2 n
    exact Sol.cohom_iso hC hC' hF hG hφ hFf hGf
      (fun s hs p n => Sol.iso_propagate hC hC' hF hG hφ hφF 2 H2 s hs p n) n
