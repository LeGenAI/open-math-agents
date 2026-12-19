import OMAStatements.S_mo_463542
import Mathlib

namespace Sol

open OMA.S_mo_463542


theorem hodgeSum_eq_sum {M : Type} [AddCommMonoid M] :
    ∀ (m : ℕ) (f : Fin m → M), hodgeSum m f = ∑ i, f i
  | 0, f => by simp [hodgeSum]
  | m + 1, f => by
      simp only [hodgeSum]
      rw [hodgeSum_eq_sum m]
      exact (Fin.sum_univ_castSucc f).symm

theorem decomp_sum {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} (hD : IsHodgeDecomp k n π) (z : V × V) :
    ∑ p, π p z = z :=
  (hodgeSum_eq_sum (n + 1) (fun p => π p z)).symm.trans (hD.2.2.1 z)

theorem B_sum_right {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hP : IsHodgePairing k n π B) (x : V × V) (f : Fin (n + 1) → V × V) :
    B x (∑ i, f i) = ∑ i, B x (f i) :=
  map_sum (AddMonoidHom.mk' (B x) (hP.2.1 x)) f Finset.univ

theorem B_sum_left {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hP : IsHodgePairing k n π B) (f : Fin (n + 1) → V × V) (w : V × V) :
    B (∑ i, f i) w = ∑ i, B (f i) w :=
  map_sum (AddMonoidHom.mk' (fun z => B z w) (fun a b => hP.1 a b w)) f Finset.univ

theorem B_proj_left {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B)
    (p q : Fin (n + 1)) (hpq : p.val + q.val = n) (x w : V × V) :
    B (π p x) w = B (π p x) (π q w) := by
  calc B (π p x) w = B (π p x) (∑ r, π r w) := by rw [decomp_sum hD w]
    _ = ∑ r, B (π p x) (π r w) := B_sum_right hP _ _
    _ = B (π p x) (π q w) := by
      apply Finset.sum_eq_single q
      · intro r _ hr
        apply hP.2.2.2.2.1
        intro h
        apply hr
        apply Fin.ext
        omega
      · intro h
        exact absurd (Finset.mem_univ q) h

theorem B_proj_right {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B)
    (p q : Fin (n + 1)) (hpq : p.val + q.val = n) (x w : V × V) :
    B x (π q w) = B (π p x) (π q w) := by
  calc B x (π q w) = B (∑ r, π r x) (π q w) := by rw [decomp_sum hD x]
    _ = ∑ r, B (π r x) (π q w) := B_sum_left hP _ _
    _ = B (π p x) (π q w) := by
      apply Finset.sum_eq_single p
      · intro r _ hr
        apply hP.2.2.2.2.1
        intro h
        apply hr
        apply Fin.ext
        omega
      · intro h
        exact absurd (Finset.mem_univ p) h

theorem proj_eq_zero_of_orth {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B)
    (p q : Fin (n + 1)) (hpq : p.val + q.val = n) (x : V × V)
    (h : ∀ w, B x (π q w) = 0) : π p x = 0 :=
  hP.2.2.2.2.2 _ (fun w =>
    (B_proj_left hD hP p q hpq x w).trans ((B_proj_right hD hP p q hpq x w).symm.trans (h w)))

theorem cConj_zero {V : Type} [AddCommGroup V] : cConj (0 : V × V) = 0 := by
  simp [cConj]

theorem cConj_real {V : Type} [AddCommGroup V] (v : V) : cConj ((v, 0) : V × V) = (v, 0) := by
  simp [cConj]

theorem proj_conj_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} (hD : IsHodgeDecomp k n π) (v : V)
    (p q : Fin (n + 1)) (hpq : p.val + q.val = n) (h : π p (v, 0) = 0) :
    π q (v, 0) = 0 := by
  have hrev : Fin.rev p = q := by
    apply Fin.ext
    rw [Fin.val_rev]
    omega
  have hc := hD.2.2.2 p (v, 0)
  rw [h, hrev, cConj_zero, cConj_real] at hc
  exact hc.symm

theorem coniveau_mono {V : Type} [AddCommGroup V] {n : ℕ}
    {π : Fin (n + 1) → (V × V) → (V × V)} {i j : ℕ} (hij : i ≤ j) {v : V}
    (h : HasConiveau π j v) : HasConiveau π i v := by
  unfold HasConiveau at h ⊢
  intro p hp
  exact h p (by omega)

theorem part1_core {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ} (hn : 1 ≤ n)
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B) (v : V)
    (h0 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (h1 : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) :
    HasConiveau π 2 v := by
  have a0 : π ⟨0, by omega⟩ (v, 0) = 0 :=
    proj_eq_zero_of_orth hD hP _ (Fin.last n) (by show 0 + n = n; omega) _ h0
  have a1 : π ⟨1, by omega⟩ (v, 0) = 0 :=
    proj_eq_zero_of_orth hD hP _ ⟨n - 1, by omega⟩ (by show 1 + (n - 1) = n; omega) _ h1
  have a2 : π ⟨n, by omega⟩ (v, 0) = 0 :=
    proj_conj_zero hD v ⟨0, by omega⟩ _ (by show 0 + n = n; omega) a0
  have a3 : π ⟨n - 1, by omega⟩ (v, 0) = 0 :=
    proj_conj_zero hD v ⟨1, by omega⟩ _ (by show 1 + (n - 1) = n; omega) a1
  unfold HasConiveau
  intro p hp
  have hlt := p.isLt
  rcases (show p.val = 0 ∨ p.val = 1 ∨ p.val = n - 1 ∨ p.val = n by omega) with e | e | e | e
  · rw [show p = ⟨0, by omega⟩ from Fin.ext e]
    exact a0
  · rw [show p = ⟨1, by omega⟩ from Fin.ext e]
    exact a1
  · rw [show p = ⟨n - 1, by omega⟩ from Fin.ext e]
    exact a3
  · rw [show p = ⟨n, by omega⟩ from Fin.ext e]
    exact a2

theorem part2_core {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ} (hn3 : n ≤ 3)
    {π : Fin (n + 1) → (V × V) → (V × V)} (hD : IsHodgeDecomp k n π) (v : V)
    (hv : HasConiveau π 2 v) : v = 0 := by
  unfold HasConiveau at hv
  have hall : ∀ p, π p (v, 0) = 0 := fun p => hv p (by have := p.isLt; omega)
  have e : ((v, 0) : V × V) = 0 :=
    (decomp_sum hD (v, 0)).symm.trans (Finset.sum_eq_zero (fun p _ => hall p))
  exact congrArg Prod.fst e

theorem part3_core {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ} (hn : 1 ≤ n)
    {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
    (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B)
    (v : V) (ω₀ : V × V) (ω₁ : V × V → V × V)
    (h0 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (hsurj : ∀ w, ∃ ξ, ω₁ ξ = π ⟨n - 1, by omega⟩ w)
    (hfam : ∀ ξ (t : k), B (v, 0) (ω₀ + t • ω₁ ξ) = 0) :
    B (v, 0) ω₀ = 0 ∧ (∀ ξ, B (v, 0) (ω₁ ξ) = 0) ∧ HasConiveau π 2 v := by
  have e0 : B (v, 0) ω₀ = 0 := by
    have := hfam 0 0
    rwa [zero_smul, add_zero] at this
  have e1 : ∀ ξ, B (v, 0) (ω₁ ξ) = 0 := by
    intro ξ
    have := hfam ξ 1
    rwa [one_smul, hP.2.1, e0, zero_add] at this
  refine ⟨e0, e1, part1_core hn hD hP v h0 ?_⟩
  intro w
  obtain ⟨ξ, hξ⟩ := hsurj w
  rw [← hξ]
  exact e1 ξ


theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨m + 3, hm⟩ => absurd hm (by omega)

theorem fin3_funext {M : Type} {f g : Fin 3 → M} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g :=
  funext (fin3_forall (P := fun j => f j = g j) h0 h1 h2)

theorem two_inv_add {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ h2]

theorem half_helper {k : Type} [Field k] {a b : k} (hh : (2 : k)⁻¹ + (2 : k)⁻¹ = 1)
    (h : a = b * ((2 : k)⁻¹ + (2 : k)⁻¹)) : a = b := by
  rw [h, hh, mul_one]

def ev {k : Type} [Field k] (i : Fin 3) : Fin 3 → k := fun j => if j = i then 1 else 0

section EvValues
variable {k : Type} [Field k]
theorem ev00 : ev (k := k) 0 0 = 1 := if_pos rfl
theorem ev01 : ev (k := k) 0 1 = 0 := if_neg (by decide)
theorem ev02 : ev (k := k) 0 2 = 0 := if_neg (by decide)
theorem ev10 : ev (k := k) 1 0 = 0 := if_neg (by decide)
theorem ev11 : ev (k := k) 1 1 = 1 := if_pos rfl
theorem ev12 : ev (k := k) 1 2 = 0 := if_neg (by decide)
theorem ev20 : ev (k := k) 2 0 = 0 := if_neg (by decide)
theorem ev21 : ev (k := k) 2 1 = 0 := if_neg (by decide)
theorem ev22 : ev (k := k) 2 2 = 1 := if_pos rfl
end EvValues

section K3Values
variable {k : Type} [Field k] (z : (Fin 3 → k) × (Fin 3 → k))
theorem p0a0 : (k3Proj 0 z).1 0 = (2 : k)⁻¹ * (z.1 0 - z.2 1) := rfl
theorem p0a1 : (k3Proj 0 z).1 1 = (2 : k)⁻¹ * (z.1 1 + z.2 0) := rfl
theorem p0a2 : (k3Proj 0 z).1 2 = 0 := rfl
theorem p0b0 : (k3Proj 0 z).2 0 = (2 : k)⁻¹ * (z.2 0 + z.1 1) := rfl
theorem p0b1 : (k3Proj 0 z).2 1 = (2 : k)⁻¹ * (z.2 1 - z.1 0) := rfl
theorem p0b2 : (k3Proj 0 z).2 2 = 0 := rfl
theorem p1a0 : (k3Proj 1 z).1 0 = 0 := rfl
theorem p1a1 : (k3Proj 1 z).1 1 = 0 := rfl
theorem p1a2 : (k3Proj 1 z).1 2 = z.1 2 := rfl
theorem p1b0 : (k3Proj 1 z).2 0 = 0 := rfl
theorem p1b1 : (k3Proj 1 z).2 1 = 0 := rfl
theorem p1b2 : (k3Proj 1 z).2 2 = z.2 2 := rfl
theorem p2a0 : (k3Proj 2 z).1 0 = (2 : k)⁻¹ * (z.1 0 + z.2 1) := rfl
theorem p2a1 : (k3Proj 2 z).1 1 = (2 : k)⁻¹ * (z.1 1 - z.2 0) := rfl
theorem p2a2 : (k3Proj 2 z).1 2 = 0 := rfl
theorem p2b0 : (k3Proj 2 z).2 0 = (2 : k)⁻¹ * (z.2 0 - z.1 1) := rfl
theorem p2b1 : (k3Proj 2 z).2 1 = (2 : k)⁻¹ * (z.2 1 + z.1 0) := rfl
theorem p2b2 : (k3Proj 2 z).2 2 = 0 := rfl
end K3Values

theorem k3_clinear {k : Type} [Field k] : ∀ p : Fin 3, IsCLinear k (@k3Proj k _ p) := by
  refine fin3_forall ?_ ?_ ?_ <;>
    refine ⟨fun z w => ?_, fun c z => ?_, fun z => ?_⟩ <;>
    refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_) <;>
    simp only [p0a0, p0a1, p0a2, p0b0, p0b1, p0b2, p1a0, p1a1, p1a2, p1b0, p1b1, p1b2,
      p2a0, p2a1, p2a2, p2b0, p2b1, p2b2, mulI, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] <;>
    ring1

theorem k3_projproj {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    ∀ p q : Fin 3, ∀ z : (Fin 3 → k) × (Fin 3 → k),
      k3Proj p (k3Proj q z) = if p = q then k3Proj p z else 0 := by
  have hh := two_inv_add h2
  refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;> intro z <;>
    first
      | rw [if_pos rfl]
      | (rw [if_neg]; rotate_left; decide)
  all_goals
    refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_) <;>
    simp only [p0a0, p0a1, p0a2, p0b0, p0b1, p0b2, p1a0, p1a1, p1a2, p1b0, p1b1, p1b2,
      p2a0, p2a1, p2a2, p2b0, p2b1, p2b2, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;>
    first
      | ring1
      | (refine half_helper hh ?_; ring1)

theorem k3_sum {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (z : (Fin 3 → k) × (Fin 3 → k)) :
    0 + k3Proj 0 z + k3Proj 1 z + k3Proj 2 z = z := by
  have hh := two_inv_add h2
  refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_) <;>
    simp only [p0a0, p0a1, p0a2, p0b0, p0b1, p0b2, p1a0, p1a1, p1a2, p1b0, p1b1, p1b2,
      p2a0, p2a1, p2a2, p2b0, p2b1, p2b2, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;>
    first
      | ring1
      | (refine half_helper hh ?_; ring1)

theorem k3_conj {k : Type} [Field k] (z : (Fin 3 → k) × (Fin 3 → k)) :
    cConj (k3Proj 0 z) = k3Proj 2 (cConj z) ∧ cConj (k3Proj 1 z) = k3Proj 1 (cConj z) ∧
      cConj (k3Proj 2 z) = k3Proj 0 (cConj z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_) <;>
    simp only [p0a0, p0a1, p0a2, p0b0, p0b1, p0b2, p1a0, p1a1, p1a2, p1b0, p1b1, p1b2,
      p2a0, p2a1, p2a2, p2b0, p2b1, p2b2, cConj, Pi.neg_apply] <;>
    ring1

theorem k3_decomp {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    IsHodgeDecomp k 2 (@k3Proj k _) := by
  unfold IsHodgeDecomp
  refine ⟨k3_clinear, k3_projproj h2, fun z => k3_sum h2 z, ?_⟩
  refine fin3_forall ?_ ?_ ?_ <;> intro z
  · exact (k3_conj z).1
  · exact (k3_conj z).2.1
  · exact (k3_conj z).2.2

theorem k3_pair_proj {k : Type} [Field k] :
    ∀ (p q : Fin 3) (z w : (Fin 3 → k) × (Fin 3 → k)), p.val + q.val ≠ 2 →
      k3Pair (k3Proj p z) (k3Proj q w) = 0 := by
  refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;> intro z w hpq
  all_goals first
    | exact absurd (by decide) hpq
    | (apply Prod.ext <;>
        simp only [k3Pair, p0a0, p0a1, p0a2, p0b0, p0b1, p0b2, p1a0, p1a1, p1a2, p1b0, p1b1,
          p1b2, p2a0, p2a1, p2a2, p2b0, p2b1, p2b2, Prod.fst_zero, Prod.snd_zero] <;>
        ring1)

theorem k3_nondeg {k : Type} [Field k] :
    ∀ z : (Fin 3 → k) × (Fin 3 → k), (∀ w, k3Pair z w = 0) → z = 0 := by
  intro z hz
  have hf : ∀ w, (k3Pair z w).1 = 0 := fun w => (congrArg Prod.fst (hz w)).trans Prod.fst_zero
  have hs : ∀ w, (k3Pair z w).2 = 0 := fun w => (congrArg Prod.snd (hz w)).trans Prod.snd_zero
  have c : ∀ i : Fin 3, (k3Pair z (ev i, 0)).1 = z.1 i ∧ (k3Pair z (ev i, 0)).2 = z.2 i := by
    refine fin3_forall ?_ ?_ ?_ <;> constructor <;>
      simp only [k3Pair, ev00, ev01, ev02, ev10, ev11, ev12, ev20, ev21, ev22,
        Pi.zero_apply] <;>
      ring1
  refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_)
  · exact (c 0).1.symm.trans (hf _)
  · exact (c 1).1.symm.trans (hf _)
  · exact (c 2).1.symm.trans (hf _)
  · exact (c 0).2.symm.trans (hs _)
  · exact (c 1).2.symm.trans (hs _)
  · exact (c 2).2.symm.trans (hs _)

theorem k3_pairing {k : Type} [Field k] : IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) := by
  unfold IsHodgePairing
  refine ⟨?_, ?_, ?_, ?_, k3_pair_proj, k3_nondeg⟩
  · intro z₁ z₂ w
    apply Prod.ext <;> simp only [k3Pair, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring1
  · intro z w₁ w₂
    apply Prod.ext <;> simp only [k3Pair, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring1
  · intro c z w
    constructor <;> apply Prod.ext <;>
      simp only [k3Pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> ring1
  · intro z w
    constructor <;> apply Prod.ext <;> simp only [k3Pair, mulI, Pi.neg_apply] <;> ring1

theorem k3_witness {k : Type} [Field k] :
    ev (k := k) 2 ≠ 0 ∧ HasConiveau (@k3Proj k _) 1 (ev 2) ∧
      ¬ HasConiveau (@k3Proj k _) 2 (ev 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact one_ne_zero ((ev22 (k := k)).symm.trans (congrFun h 2))
  · unfold HasConiveau
    refine fin3_forall ?_ ?_ ?_
    · intro _
      refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_) <;>
        simp only [p0a0, p0a1, p0a2, p0b0, p0b1, p0b2, ev20, ev21, ev22,
          Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;>
        ring1
    · intro hp
      exact absurd hp (by decide)
    · intro _
      refine Prod.ext (fin3_funext ?_ ?_ ?_) (fin3_funext ?_ ?_ ?_) <;>
        simp only [p2a0, p2a1, p2a2, p2b0, p2b1, p2b2, ev20, ev21, ev22,
          Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;>
        ring1
  · unfold HasConiveau
    intro hc
    have h1 := hc (1 : Fin 3) (by decide)
    have h4 := congrArg (fun x : (Fin 3 → k) × (Fin 3 → k) => x.1 2) h1
    have h3 : (k3Proj 1 ((ev 2, 0) : (Fin 3 → k) × (Fin 3 → k))).1 2 = 1 :=
      (p1a2 _).trans ev22
    exact zero_ne_one (h4.symm.trans h3)

theorem part4 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) :
    IsHodgeDecomp k 2 (@k3Proj k _) ∧ IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) ∧
      ∃ h : Fin 3 → k, h ≠ 0 ∧ HasConiveau (@k3Proj k _) 1 h ∧
        ¬ HasConiveau (@k3Proj k _) 2 h :=
  ⟨k3_decomp h2, k3_pairing, ev 2, k3_witness⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_463542.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _ n hn π B hD hP v h0 h1
    have hc := Sol.part1_core hn hD hP v h0 h1
    exact ⟨hc, ⟨fun _ => Sol.coniveau_mono (by omega) hc, fun _ => hc⟩⟩
  · intro k V _ _ _ n hn3 π hD v hv
    exact Sol.part2_core hn3 hD v hv
  · intro k V _ _ _ n hn π B hD hP v ω₀ ω₁ h0 hsurj hfam
    exact Sol.part3_core hn hD hP v ω₀ ω₁ h0 hsurj hfam
  · intro k _ h2
    exact Sol.part4 h2
