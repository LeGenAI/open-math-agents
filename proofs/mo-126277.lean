import OMAStatements.S_mo_126277
import Mathlib

namespace Sol

/-- Commutative ring structure on the carrier of a `Field` record. -/
abbrev CR (F : OMA.S_mo_126277.Field) : CommRing F.K :=
  @CommRing.ofMinimalAxioms F.K ⟨F.add⟩ ⟨F.mul⟩ ⟨F.neg⟩ ⟨F.zero⟩ ⟨F.one⟩
    F.add_assoc F.zero_add F.neg_add F.mul_assoc F.mul_comm F.one_mul F.left_distrib

/-- Generic version of `charSum` over a commutative ring. -/
def csum {K X : Type} [CommRing K] : (n : Nat) → (Fin n → K) → (Fin n → X → K) → X → K
  | 0, _, _, _ => 0
  | n + 1, c, g, a =>
      csum n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a +
      c ⟨n, Nat.lt_succ_self n⟩ * g ⟨n, Nat.lt_succ_self n⟩ a

theorem csum_succ {K X : Type} [CommRing K] (n : Nat) (c : Fin (n + 1) → K)
    (g : Fin (n + 1) → X → K) (a : X) :
    csum (n + 1) c g a =
      csum n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a +
      c ⟨n, Nat.lt_succ_self n⟩ * g ⟨n, Nat.lt_succ_self n⟩ a := rfl

theorem csum_zero_coeff {K X : Type} [CommRing K] :
    ∀ (n : Nat) (c : Fin n → K) (g : Fin n → X → K) (a : X), (∀ i, c i = 0) → csum n c g a = 0
  | 0, _, _, _, _ => rfl
  | n + 1, c, g, a, h => by
      have h1 := csum_zero_coeff n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a (fun i => h _)
      rw [csum_succ, h1, h ⟨n, Nat.lt_succ_self n⟩]
      ring

theorem csum_shift {K X : Type} [CommRing K] (mul : X → X → X) (k : K) (a : X) :
    ∀ (n : Nat) (c : Fin n → K) (g : Fin n → X → K),
      (∀ i y z, g i (mul y z) = g i y * g i z) →
      ∀ x, csum n (fun i => c i * (g i a - k)) g x = csum n c g (mul a x) - k * csum n c g x
  | 0, _, _, _, _ => by
      show (0 : K) = 0 - k * 0
      ring
  | n + 1, c, g, hg, x => by
      have ih := csum_shift mul k a n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i y z => hg _ y z) x
      simp only [csum_succ]
      rw [ih, hg]
      ring

/-- Dedekind independence of characters on a set with a binary operation. -/
theorem dedekind {K X : Type} [CommRing K] (hinv : ∀ d : K, d ≠ 0 → ∃ e : K, e * d = 1)
    (mul : X → X → X) (x0 : X) :
    ∀ (n : Nat) (c : Fin n → K) (g : Fin n → X → K),
      (∀ i y z, g i (mul y z) = g i y * g i z) →
      (∀ i y, g i y ≠ 0) →
      (∀ i j, i ≠ j → ∃ y, g i y ≠ g j y) →
      (∀ x, csum n c g x = 0) → ∀ i, c i = 0
  | 0, _, _, _, _, _, _, i => i.elim0
  | n + 1, c, g, hg, hne, hdist, h, i => by
      have cancel : ∀ u d : K, d ≠ 0 → u * d = 0 → u = 0 := by
        intro u d hd hud
        obtain ⟨e, he⟩ := hinv d hd
        calc u = u * (e * d) := by rw [he, mul_one]
          _ = e * (u * d) := by ring
          _ = 0 := by rw [hud, mul_zero]
      have hlast : ∀ x, csum n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x =
          -(c ⟨n, Nat.lt_succ_self n⟩ * g ⟨n, Nat.lt_succ_self n⟩ x) := by
        intro x
        have hx := h x
        rw [csum_succ] at hx
        exact eq_neg_of_add_eq_zero_left hx
      have hA : ∀ j : Fin n, c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = 0 := by
        intro j
        obtain ⟨a, ha⟩ := hdist ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨n, Nat.lt_succ_self n⟩
          (fun hj => Nat.ne_of_lt j.isLt (Fin.mk.inj hj))
        have hz := dedekind hinv mul x0 n
          (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ *
            (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ a - g ⟨n, Nat.lt_succ_self n⟩ a))
          (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i y z => hg _ y z) (fun i y => hne _ y)
          (fun i i' hii' => hdist ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ (fun he => hii' (Fin.ext (Fin.mk.inj he))))
          (by
            intro x
            rw [csum_shift mul (g ⟨n, Nat.lt_succ_self n⟩ a) a n
              (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
              (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i y z => hg _ y z) x,
              hlast, hlast, hg]
            ring)
          j
        exact cancel _ _ (sub_ne_zero.mpr ha) hz
      have hB : c ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        have hx := hlast x0
        rw [csum_zero_coeff n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x0 hA] at hx
        exact cancel _ _ (hne _ x0) (neg_eq_zero.mp hx.symm)
      by_cases hi : i.val < n
      · exact hA ⟨i.val, hi⟩
      · have hi' : i = ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.ext (by have := i.isLt; show i.val = n; omega)
        rw [hi']
        exact hB

theorem bridge (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) :
    ∀ (n : Nat) (c : Fin n → F.K) (χ : Fin n → OMA.S_mo_126277.Character M F) (a : M.M),
      OMA.S_mo_126277.charSum M F n c χ a = @csum F.K M.M (CR F) n c (fun i => (χ i).toFun) a
  | 0, _, _, _ => rfl
  | n + 1, c, χ, a => by
      have ih := bridge M F n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a
      exact congrArg (fun t => F.add t (F.mul (c ⟨n, Nat.lt_succ_self n⟩)
        ((χ ⟨n, Nat.lt_succ_self n⟩).toFun a))) ih

theorem part2 (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) (n : Nat)
    (c : Fin n → F.K) (χ : Fin n → OMA.S_mo_126277.Character M F)
    (hd : OMA.S_mo_126277.PairwiseDistinct χ)
    (h : ∀ a : M.M, OMA.S_mo_126277.charSum M F n c χ a = F.zero) :
    ∀ i : Fin n, c i = F.zero := by
  letI : CommRing F.K := CR F
  have hinv : ∀ d : F.K, d ≠ 0 → ∃ e : F.K, e * d = 1 :=
    fun d hd0 => ⟨F.inv d, F.inv_mul d hd0⟩
  exact dedekind hinv M.mul M.one n c (fun i => (χ i).toFun)
    (fun i y z => (χ i).map_mul y z) (fun i y => (χ i).map_ne_zero y) hd
    (fun x => (bridge M F n c χ x).symm.trans (h x))

theorem part3 (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) (m : Nat)
    (E : OMA.S_mo_126277.ConstantTermData M F m) :
    ∃ a : M.M, OMA.S_mo_126277.charSum M F (m + 1) E.coeff E.char a ≠ F.zero := by
  by_contra hcon
  have h : ∀ a : M.M, OMA.S_mo_126277.charSum M F (m + 1) E.coeff E.char a = F.zero := by
    intro a
    by_contra hne
    exact hcon ⟨a, hne⟩
  exact E.leading_ne_zero (part2 M F (m + 1) E.coeff E.char E.distinct h ⟨0, Nat.zero_lt_succ m⟩)

theorem psum_mono (f : Nat → Int) (hf : ∀ n, f n ≥ 0) :
    ∀ N, N ≥ 1 → OMA.S_mo_126277.partialSumNat f N ≥ f 0
  | 0, h => absurd h (by omega)
  | 1, _ => by
      show 0 + f 0 ≥ f 0
      omega
  | N + 2, _ => by
      have ih := psum_mono f hf (N + 1) (by omega)
      have := hf (N + 1)
      show OMA.S_mo_126277.partialSumNat f (N + 1) + f (N + 1) ≥ f 0
      omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf h0
    refine ⟨fun N hN => Sol.psum_mono f hf N hN, ?_⟩
    intro L hL
    have h1 := hL 1 (le_refl 1)
    have h2 := Sol.psum_mono f hf 1 (le_refl 1)
    omega
  · intro M F n c χ hd h
    exact Sol.part2 M F n c χ hd h
  · intro M F m E
    exact Sol.part3 M F m E
