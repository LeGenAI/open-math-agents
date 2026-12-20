import OMAStatements.S_mo_445894
import Mathlib

namespace Sol
open OMA.S_mo_445894

variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem mem_of_eq {U : ℤ → Submodule K A} {i j : ℤ} {x : A} (h : i = j) (hx : x ∈ U i) :
    x ∈ U j := h ▸ hx

theorem d_poly (F : Tower K A) (n : ℕ) {m : ℕ} (a : A) (b c : Fin m → A) :
    F.d (poly (F.u n) (F.v n) a b c) =
      poly (F.u n) (F.v n) (F.d a) (fun r => F.d (b r))
        (fun r => ((r.val : K) + 1) • b r - F.d (c r)) := by
  simp only [poly]
  rw [map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_add, F.de, F.do']
  simp only [O]
  rw [sub_eq_add_neg, mul_add]
  abel

theorem coeff_d (F : Tower K A) (n : ℕ) (q q' : ℤ) (hq : q' = q + 1) {m : ℕ}
    (b c : Fin m → A) (h : Coeff (F.T n) q b c) :
    Coeff (F.T n) q' (fun r => F.d (b r))
      (fun r => ((r.val : K) + 1) • b r - F.d (c r)) := by
  subst hq
  intro r
  obtain ⟨hb, hc⟩ := h r
  refine ⟨?_, ?_⟩
  · exact mem_of_eq (by ring) (F.diff n _ _ hb)
  · exact sub_mem (Submodule.smul_mem _ _ (mem_of_eq (by ring) hb))
      (mem_of_eq (by ring) (F.diff n _ _ hc))

theorem stepCocycle (F : Tower K A) (n : ℕ) (q : ℤ) (x : A) (hx : x ∈ F.T (n+1) q)
    (hd : F.d x = 0) :
    ∃ a y, a ∈ F.T n q ∧ F.d a = 0 ∧ y ∈ F.T (n+1) (q-1) ∧ x = a + F.d y := by
  obtain ⟨a, m, b, c, ha, hco, rfl⟩ := F.expand n q x hx
  rw [d_poly] at hd
  have hco' := coeff_d F n q (q+1) rfl b c hco
  obtain ⟨h1, -, h3⟩ := F.free n (q+1) (F.d a) _ _ (F.diff n q a ha) hco' hd
  refine ⟨a, ∑ r, E (F.u n) r.val ((((r.val : ℕ) : K) + 1)⁻¹ • c r), ha, h1, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun r _ => ?_
    apply F.evenMem
    exact Submodule.smul_mem _ _ (mem_of_eq (by ring) (hco r).2)
  · simp only [poly]
    rw [map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have hne : (((r.val : ℕ) : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero r.val
    have hdc : F.d (c r) = (((r.val : ℕ) : K) + 1) • b r := (sub_eq_zero.mp (h3 r)).symm
    rw [F.de, map_smul, hdc, inv_smul_smul₀ hne, smul_inv_smul₀ hne]

theorem stepBoundary (F : Tower K A) (n : ℕ) (q : ℤ) (a y : A) (ha : a ∈ F.T n q)
    (hy : y ∈ F.T (n+1) (q-1)) (hd : F.d y = a) :
    ∃ z, z ∈ F.T n (q-1) ∧ F.d z = a := by
  obtain ⟨a', m, b, c, ha', hco, rfl⟩ := F.expand n (q-1) y hy
  rw [d_poly] at hd
  have hco' := coeff_d F n (q-1) q (sub_add_cancel q 1).symm b c hco
  have hsplit : poly (F.u n) (F.v n) (F.d a' - a) (fun r => F.d (b r))
        (fun r => ((r.val : K) + 1) • b r - F.d (c r)) =
      poly (F.u n) (F.v n) (F.d a') (fun r => F.d (b r))
        (fun r => ((r.val : K) + 1) • b r - F.d (c r)) - a := by
    simp only [poly]
    abel
  have hzero : poly (F.u n) (F.v n) (F.d a' - a) (fun r => F.d (b r))
      (fun r => ((r.val : K) + 1) • b r - F.d (c r)) = 0 := by
    rw [hsplit, hd, sub_self]
  have hmem : F.d a' - a ∈ F.T n q :=
    sub_mem (mem_of_eq (sub_add_cancel q 1) (F.diff n (q-1) a' ha')) ha
  obtain ⟨h1, -, -⟩ := F.free n q _ _ _ hmem hco' hzero
  exact ⟨a', ha', sub_eq_zero.mp h1⟩

theorem cocycle_all (F : Tower K A) (q : ℤ) :
    ∀ n x, x ∈ F.T n q → F.d x = 0 →
      ∃ a y, a ∈ F.T 0 q ∧ F.d a = 0 ∧ y ∈ F.T n (q-1) ∧ x = a + F.d y := by
  intro n
  induction n with
  | zero =>
    intro x hx hd
    exact ⟨x, 0, hx, hd, Submodule.zero_mem _, by rw [map_zero, add_zero]⟩
  | succ n ih =>
    intro x hx hd
    obtain ⟨a1, y1, ha1, hda1, hy1, rfl⟩ := stepCocycle F n q x hx hd
    obtain ⟨a, y, ha, hda, hy, rfl⟩ := ih a1 ha1 hda1
    refine ⟨a, y + y1, ha, hda, Submodule.add_mem _ (F.nested n (q-1) hy) hy1, ?_⟩
    rw [map_add, add_assoc]

theorem mono (F : Tower K A) (q : ℤ) : ∀ n, F.T 0 q ≤ F.T n q := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (F.nested n q)

theorem boundary_all (F : Tower K A) (q : ℤ) :
    ∀ n a y, a ∈ F.T 0 q → y ∈ F.T n (q-1) → F.d y = a →
      ∃ z, z ∈ F.T 0 (q-1) ∧ F.d z = a := by
  intro n
  induction n with
  | zero =>
    intro a y _ hy hd
    exact ⟨y, hy, hd⟩
  | succ n ih =>
    intro a y ha hy hd
    obtain ⟨z1, hz1, hdz1⟩ := stepBoundary F n q a y (mono F q n ha) hy hd
    exact ih a z1 ha hz1 hdz1

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_445894.main := by
  intro K A _ _ _ _ F q
  constructor
  · rintro x ⟨n, hx⟩ hd
    obtain ⟨a, y, ha, hda, hy, rfl⟩ := Sol.cocycle_all F q n x hx hd
    exact ⟨a, y, ha, hda, ⟨n, hy⟩, rfl⟩
  · rintro a ha ⟨y, ⟨n, hy⟩, hdy⟩
    exact Sol.boundary_all F q n a y ha hy hdy
