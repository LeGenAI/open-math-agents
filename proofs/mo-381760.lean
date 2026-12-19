import OMAStatements.S_mo_381760
import Mathlib

namespace Sol

open OMA.S_mo_381760
open scoped BigOperators

def fstP {K : Type*} {k n : ℕ} (X : Fin (k + n) → K) : Fin k → K :=
  fun i => X ⟨i.val, by omega⟩

def sndP {K : Type*} {k n : ℕ} (X : Fin (k + n) → K) : Fin n → K :=
  fun j => X ⟨k + j.val, by omega⟩

section Basic

variable {K : Type*} [CommRing K] {m : ℕ}

theorem dt_comm (u v : Fin m → K) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dt_add_l (u v w : Fin m → K) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)

theorem dt_add_r (u v w : Fin m → K) : dot u (v + w) = dot u v + dot u w := by
  rw [dt_comm, dt_add_l, dt_comm v, dt_comm w]

theorem dt_sub_l (u v w : Fin m → K) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.sub_apply]; ring)

theorem dt_sub_r (u v w : Fin m → K) : dot u (v - w) = dot u v - dot u w := by
  rw [dt_comm, dt_sub_l, dt_comm v, dt_comm w]

theorem dt_neg_l (u w : Fin m → K) : dot (-u) w = -dot u w := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.neg_apply]; ring)

theorem dt_neg_r (u w : Fin m → K) : dot u (-w) = -dot u w := by
  rw [dt_comm, dt_neg_l, dt_comm]

theorem dt_smul_l (c : K) (u w : Fin m → K) : dot (c • u) w = c * dot u w := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem dt_smul_r (c : K) (u w : Fin m → K) : dot u (c • w) = c * dot u w := by
  rw [dt_comm, dt_smul_l, dt_comm]

theorem dt_zero_l (w : Fin m → K) : dot 0 w = 0 := by
  simp [dot]

theorem dt_zero_r (w : Fin m → K) : dot w 0 = 0 := by
  simp [dot]

theorem dt_std (v : Fin m → K) (i : Fin m) : dot v (stdBasis i) = v i := by
  simp [dot, stdBasis]

theorem sb_eq (i : Fin m) : (stdBasis i : Fin m → K) i = 1 := by
  simp [stdBasis]

theorem sb_ne {i j : Fin m} (h : j ≠ i) : (stdBasis i : Fin m → K) j = 0 := by
  simp [stdBasis, h]

theorem lm_add {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (X Y : Fin m → K) :
    L (X + Y) = L X + L Y := h.1 X Y

theorem lm_smul {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (c : K) (X : Fin m → K) :
    L (c • X) = c • L X := h.2 c X

theorem lm_sub {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (X Y : Fin m → K) :
    L (X - Y) = L X - L Y := by
  have h1 := h.1 (X - Y) Y
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

theorem lm_zero {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) : L 0 = 0 := by
  have h1 := lm_sub h 0 0
  rw [sub_self, sub_self] at h1
  exact h1

theorem lm_neg {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (X : Fin m → K) :
    L (-X) = -L X := by
  have h1 := lm_sub h 0 X
  rw [zero_sub, lm_zero h, zero_sub] at h1
  exact h1

section Bil

variable {B : (Fin m → K) → (Fin m → K) → (Fin m → K)}

theorem bl_add_l (h : isBilinearOp B) (X Y Z : Fin m → K) : B (X + Y) Z = B X Z + B Y Z :=
  (h.2 Z).1 X Y

theorem bl_add_r (h : isBilinearOp B) (X Y Z : Fin m → K) : B X (Y + Z) = B X Y + B X Z :=
  (h.1 X).1 Y Z

theorem bl_sub_l (h : isBilinearOp B) (X Y Z : Fin m → K) : B (X - Y) Z = B X Z - B Y Z :=
  lm_sub (h.2 Z) X Y

theorem bl_sub_r (h : isBilinearOp B) (X Y Z : Fin m → K) : B X (Y - Z) = B X Y - B X Z :=
  lm_sub (h.1 X) Y Z

theorem bl_neg_l (h : isBilinearOp B) (X Z : Fin m → K) : B (-X) Z = -B X Z :=
  lm_neg (h.2 Z) X

theorem bl_neg_r (h : isBilinearOp B) (X Y : Fin m → K) : B X (-Y) = -B X Y :=
  lm_neg (h.1 X) Y

theorem bl_smul_l (h : isBilinearOp B) (c : K) (X Z : Fin m → K) : B (c • X) Z = c • B X Z :=
  (h.2 Z).2 c X

theorem bl_smul_r (h : isBilinearOp B) (c : K) (X Y : Fin m → K) : B X (c • Y) = c • B X Y :=
  (h.1 X).2 c Y

theorem bl_anti (h : isBilinearOp B) (halt : ∀ X, B X X = 0) (X Y : Fin m → K) :
    B X Y + B Y X = 0 := by
  have h1 := halt (X + Y)
  rw [bl_add_l h, bl_add_r h, bl_add_r h, halt X, halt Y] at h1
  linear_combination (norm := abel) h1

end Bil

theorem phi_mod_zero {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hN : isNormalMod br φ) (X Y Z : Fin m → K) : φ (modBracket br φ X Y) Z = 0 := by
  simp only [modBracket, bl_sub_l hN.1, bl_add_l hN.1, hN.2.2.1, hN.2.2.2.1, add_zero, sub_zero]

theorem part1 (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (hbr : isLieAlgebra br) (hN : isNormalMod br φ) :
    isLieAlgebra (modBracket br φ) ∧ (∀ X Y Z, φ (modBracket br φ X Y) Z = 0) := by
  obtain ⟨hb, halt, hjac⟩ := hbr
  have hφ := hN.1
  refine ⟨⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩, phi_mod_zero hN⟩
  · show modBracket br φ X (Y + Z) = modBracket br φ X Y + modBracket br φ X Z
    unfold modBracket
    rw [bl_add_r hb, bl_add_r hφ, bl_add_l hφ]
    abel
  · show modBracket br φ X (c • Y) = c • modBracket br φ X Y
    unfold modBracket
    rw [bl_smul_r hb, bl_smul_r hφ, bl_smul_l hφ, smul_sub, smul_add]
  · show modBracket br φ (X + Z) Y = modBracket br φ X Y + modBracket br φ Z Y
    unfold modBracket
    rw [bl_add_l hb, bl_add_l hφ, bl_add_r hφ]
    abel
  · show modBracket br φ (c • X) Y = c • modBracket br φ X Y
    unfold modBracket
    rw [bl_smul_l hb, bl_smul_l hφ, bl_smul_r hφ, smul_sub, smul_add]
  · show modBracket br φ X X = 0
    unfold modBracket
    rw [halt X, zero_add, sub_self]
  · have e : ∀ A B C : Fin m → K, modBracket br φ (modBracket br φ A B) C =
        br (br A B) C + br (φ A B) C - br (φ B A) C - (br (φ C A) B + br A (φ C B))
          - φ C (φ A B) + φ C (φ B A) := by
      intro A B C
      have h0 := phi_mod_zero hN A B C
      unfold modBracket at h0 ⊢
      rw [h0, bl_sub_l hb, bl_add_l hb, bl_sub_r hφ, bl_add_r hφ, (hN.2.1 C).2]
      abel
    rw [e, e, e]
    linear_combination (norm := abel) hjac X Y Z - bl_anti hb halt (φ Y X) Z
      - bl_anti hb halt (φ Z Y) X - bl_anti hb halt (φ X Z) Y
      - hN.2.2.2.2 Z X Y - hN.2.2.2.2 Y Z X - hN.2.2.2.2 X Y Z

theorem lin_func_expand (g : (Fin m → K) → K) (hadd : ∀ U V, g (U + V) = g U + g V)
    (hsmul : ∀ (c : K) U, g (c • U) = c * g U) (W : Fin m → K) :
    g W = ∑ i, W i * g (stdBasis i) := by
  have hW : W = ∑ i, W i • stdBasis i := by
    funext j
    simp [Finset.sum_apply, stdBasis]
  have hsum := map_sum (AddMonoidHom.mk' g hadd) (fun i => W i • stdBasis i) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hsum
  calc g W = g (∑ i, W i • stdBasis i) := by rw [← hW]
    _ = ∑ i, g (W i • stdBasis i) := hsum
    _ = ∑ i, W i * g (stdBasis i) := Finset.sum_congr rfl (fun i _ => hsmul _ _)

end Basic

section SDP

variable {K : Type*} [CommRing K] {k n : ℕ}

theorem fstP_add (X Y : Fin (k + n) → K) : fstP (X + Y) = fstP X + fstP Y := rfl
theorem sndP_add (X Y : Fin (k + n) → K) : sndP (X + Y) = sndP X + sndP Y := rfl
theorem fstP_sub (X Y : Fin (k + n) → K) : fstP (X - Y) = fstP X - fstP Y := rfl
theorem sndP_sub (X Y : Fin (k + n) → K) : sndP (X - Y) = sndP X - sndP Y := rfl
theorem fstP_smul (c : K) (X : Fin (k + n) → K) : fstP (c • X) = c • fstP X := rfl
theorem sndP_smul (c : K) (X : Fin (k + n) → K) : sndP (c • X) = c • sndP X := rfl
theorem fstP_zero : fstP (0 : Fin (k + n) → K) = 0 := rfl
theorem sndP_zero : sndP (0 : Fin (k + n) → K) = 0 := rfl

theorem ext_P {X Y : Fin (k + n) → K} (h1 : fstP X = fstP Y) (h2 : sndP X = sndP Y) :
    X = Y := by
  funext r
  exact Fin.addCases (motive := fun r => X r = Y r) (fun i => congrFun h1 i)
    (fun j => congrFun h2 j) r

theorem dt_split (X Y : Fin (k + n) → K) :
    dot X Y = dot (fstP X) (fstP Y) + dot (sndP X) (sndP Y) := by
  unfold dot
  rw [Fin.sum_univ_add]
  rfl

theorem sdp_fst (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    fstP (sdpBracket brN D X Y) = 0 := by
  funext i
  simp [fstP, sdpBracket]

theorem sdp_snd (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    sndP (sdpBracket brN D X Y) =
      brN (sndP X) (sndP Y) + D (fstP X) (sndP Y) - D (fstP Y) (sndP X) := by
  funext j
  simp [fstP, sndP, sdpBracket]
  rfl

theorem mod_fst (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    fstP (sdpModMap Kact X Y) = 0 := by
  funext i
  simp [fstP, sdpModMap]

theorem mod_snd (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    sndP (sdpModMap Kact X Y) = -Kact (fstP X) (sndP Y) := by
  funext j
  simp [fstP, sndP, sdpModMap]
  rfl

theorem sdp_lie (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hN : isLieAlgebra brN)
    (hDadd : ∀ a b u, D (a + b) u = D a u + D b u)
    (hDsmul : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (hDder : ∀ a, isDerivation brN (D a))
    (hDcomm : ∀ a b u, D a (D b u) = D b (D a u)) :
    isLieAlgebra (sdpBracket brN D) := by
  obtain ⟨hb, halt, hjac⟩ := hN
  have hD0 : ∀ u, D 0 u = 0 := fun u => by
    have h := hDsmul 0 0 u
    rw [zero_smul, zero_smul] at h
    exact h
  have hDa : ∀ a u v, D a (u + v) = D a u + D a v := fun a => lm_add (hDder a).1
  have hDsub : ∀ a u v, D a (u - v) = D a u - D a v := fun a => lm_sub (hDder a).1
  have hDs : ∀ (c : K) a u, D a (c • u) = c • D a u := fun c a => lm_smul (hDder a).1 c
  have hDd : ∀ a u v, D a (brN u v) = brN (D a u) v + brN u (D a v) := fun a => (hDder a).2
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩
  · apply ext_P
    · simp only [fstP_add, sdp_fst, add_zero]
    · simp only [sndP_add, fstP_add, sdp_snd, bl_add_r hb, hDa, hDadd] <;> abel
  · apply ext_P
    · simp only [fstP_smul, sdp_fst, smul_zero]
    · simp only [sndP_smul, fstP_smul, sdp_snd, bl_smul_r hb, hDs, hDsmul, smul_add, smul_sub]
  · apply ext_P
    · simp only [fstP_add, sdp_fst, add_zero]
    · simp only [sndP_add, fstP_add, sdp_snd, bl_add_l hb, hDa, hDadd] <;> abel
  · apply ext_P
    · simp only [fstP_smul, sdp_fst, smul_zero]
    · simp only [sndP_smul, fstP_smul, sdp_snd, bl_smul_l hb, hDs, hDsmul, smul_add, smul_sub]
  · apply ext_P
    · simp only [sdp_fst, fstP_zero]
    · simp only [sdp_snd, sndP_zero, halt, zero_add, sub_self]
  · apply ext_P
    · simp only [fstP_add, sdp_fst, fstP_zero, add_zero]
    · simp only [sndP_add, sndP_zero, sdp_snd, sdp_fst, hD0, bl_add_l hb, bl_sub_l hb, hDa,
        hDsub, hDd]
      linear_combination (norm := abel) hjac (sndP X) (sndP Y) (sndP Z)
        - bl_anti hb halt (D (fstP Y) (sndP X)) (sndP Z)
        - bl_anti hb halt (D (fstP Z) (sndP Y)) (sndP X)
        - bl_anti hb halt (D (fstP X) (sndP Z)) (sndP Y)
        + hDcomm (fstP X) (fstP Z) (sndP Y) + hDcomm (fstP Z) (fstP Y) (sndP X)
        + hDcomm (fstP Y) (fstP X) (sndP Z)

theorem sdp_normal (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hN : isLieAlgebra brN)
    (hDsmul : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (hDder : ∀ a, isDerivation brN (D a))
    (hKadd : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (hKsmul : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (hKder : ∀ a, isDerivation brN (Kact a))
    (hKcomm : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
    (hDK : ∀ a b u, Kact a (D b u) = D b (Kact a u)) :
    isNormalMod (sdpBracket brN D) (sdpModMap Kact) := by
  obtain ⟨hb, halt, hjac⟩ := hN
  have hD0 : ∀ u, D 0 u = 0 := fun u => by
    have h := hDsmul 0 0 u
    rw [zero_smul, zero_smul] at h
    exact h
  have hK0 : ∀ u, Kact 0 u = 0 := fun u => by
    have h := hKsmul 0 0 u
    rw [zero_smul, zero_smul] at h
    exact h
  have hDneg : ∀ a u, D a (-u) = -D a u := fun a => lm_neg (hDder a).1
  have hKa : ∀ a u v, Kact a (u + v) = Kact a u + Kact a v := fun a => lm_add (hKder a).1
  have hKsub : ∀ a u v, Kact a (u - v) = Kact a u - Kact a v := fun a => lm_sub (hKder a).1
  have hKneg : ∀ a u, Kact a (-u) = -Kact a u := fun a => lm_neg (hKder a).1
  have hKs : ∀ (c : K) a u, Kact a (c • u) = c • Kact a u := fun c a => lm_smul (hKder a).1 c
  have hKd : ∀ a u v, Kact a (brN u v) = brN (Kact a u) v + brN u (Kact a v) :=
    fun a => (hKder a).2
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ⟨⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y Z => ?_⟩, fun X Y Z => ?_, fun X Y Z => ?_,
    fun X Y Z => ?_⟩
  · apply ext_P
    · simp only [mod_fst, fstP_add, add_zero]
    · simp only [mod_snd, sndP_add, hKa] <;> abel
  · apply ext_P
    · simp only [mod_fst, fstP_smul, smul_zero]
    · simp only [mod_snd, sndP_smul, hKs, smul_neg]
  · apply ext_P
    · simp only [mod_fst, fstP_add, add_zero]
    · simp only [mod_snd, sndP_add, fstP_add, hKadd] <;> abel
  · apply ext_P
    · simp only [mod_fst, fstP_smul, smul_zero]
    · simp only [mod_snd, sndP_smul, fstP_smul, hKsmul, smul_neg]
  · apply ext_P
    · simp only [mod_fst, fstP_add, add_zero]
    · simp only [mod_snd, sndP_add, hKa] <;> abel
  · apply ext_P
    · simp only [mod_fst, fstP_smul, smul_zero]
    · simp only [mod_snd, sndP_smul, hKs, smul_neg]
  · apply ext_P
    · simp only [mod_fst, fstP_add, sdp_fst, add_zero]
    · simp only [mod_snd, sndP_add, sdp_snd, mod_fst, sdp_fst, hD0, hKa, hKsub, hKd,
        bl_neg_l hb, bl_neg_r hb, hDneg]
      linear_combination (norm := abel) -hDK (fstP X) (fstP Y) (sndP Z)
        + hDK (fstP X) (fstP Z) (sndP Y)
  · apply ext_P
    · simp only [mod_fst, fstP_zero]
    · simp only [mod_snd, sdp_fst, hK0, neg_zero, sndP_zero]
  · apply ext_P
    · simp only [mod_fst, fstP_zero]
    · simp only [mod_snd, mod_fst, hK0, neg_zero, sndP_zero]
  · apply ext_P
    · simp only [mod_fst]
    · simp only [mod_snd, hKneg, neg_neg]
      exact hKcomm _ _ _

theorem sdp_skew (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hKskew : ∀ a, isSkewSymm (Kact a)) (X : Fin (k + n) → K) :
    isSkewSymm (sdpModMap Kact X) := by
  intro Y Z
  rw [dt_split, dt_split, mod_fst, mod_fst, mod_snd, mod_snd, dt_zero_l, dt_zero_r, dt_neg_l,
    dt_neg_r]
  linear_combination -hKskew (fstP X) (sndP Y) (sndP Z)

theorem sdp_mod_eq (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) :
    modBracket (sdpBracket brN (fun a u => S a u + Kact a u)) (sdpModMap Kact) =
      sdpBracket brN S := by
  funext X Y
  apply ext_P
  · simp only [modBracket, fstP_add, fstP_sub, sdp_fst, mod_fst, add_zero, sub_zero]
  · simp only [modBracket, sndP_add, sndP_sub, sdp_snd, mod_snd] <;> abel

end SDP

section Spiral

variable {K : Type*} [CommRing K]

def lcH (α : K) (X Y : Fin 3 → K) : Fin 3 → K :=
  fun r => if r.val = 0 then α * (X 1 * Y 1 + X 2 * Y 2)
    else if r.val = 1 then -(α * Y 0 * X 1) else -(α * Y 0 * X 2)

theorem ext3 {f g : Fin 3 → K} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  funext r
  match r with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨j + 3, hj⟩ => exact absurd hj (by omega)

theorem sh0 (α β : K) (X Y : Fin 3 → K) : spiralHeintzeBracket α β X Y 0 = 0 := by
  first
  | rfl
  | simp [spiralHeintzeBracket]

theorem sh1 (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 1 = X 0 * (α * Y 1 - β * Y 2) - Y 0 * (α * X 1 - β * X 2) := by
  first
  | rfl
  | simp [spiralHeintzeBracket]

theorem sh2 (α β : K) (X Y : Fin 3 → K) :
    spiralHeintzeBracket α β X Y 2 = X 0 * (β * Y 1 + α * Y 2) - Y 0 * (β * X 1 + α * X 2) := by
  first
  | rfl
  | simp [spiralHeintzeBracket]

theorem sm0 (β : K) (X Y : Fin 3 → K) : spiralModMap β X Y 0 = 0 := by
  first
  | rfl
  | simp [spiralModMap]

theorem sm1 (β : K) (X Y : Fin 3 → K) : spiralModMap β X Y 1 = X 0 * (β * Y 2) := by
  first
  | rfl
  | simp [spiralModMap]

theorem sm2 (β : K) (X Y : Fin 3 → K) : spiralModMap β X Y 2 = -(X 0 * (β * Y 1)) := by
  first
  | rfl
  | simp [spiralModMap]

theorem lh0 (α : K) (X Y : Fin 3 → K) : lcH α X Y 0 = α * (X 1 * Y 1 + X 2 * Y 2) := by
  first
  | rfl
  | simp [lcH]

theorem lh1 (α : K) (X Y : Fin 3 → K) : lcH α X Y 1 = -(α * Y 0 * X 1) := by
  first
  | rfl
  | simp [lcH]

theorem lh2 (α : K) (X Y : Fin 3 → K) : lcH α X Y 2 = -(α * Y 0 * X 2) := by
  first
  | rfl
  | simp [lcH]

theorem sb01 : (stdBasis 0 : Fin 3 → K) 1 = 0 := sb_ne (by decide)
theorem sb02 : (stdBasis 0 : Fin 3 → K) 2 = 0 := sb_ne (by decide)
theorem sb10 : (stdBasis 1 : Fin 3 → K) 0 = 0 := sb_ne (by decide)
theorem sb12 : (stdBasis 1 : Fin 3 → K) 2 = 0 := sb_ne (by decide)
theorem sb20 : (stdBasis 2 : Fin 3 → K) 0 = 0 := sb_ne (by decide)
theorem sb21 : (stdBasis 2 : Fin 3 → K) 1 = 0 := sb_ne (by decide)

theorem sh_lie (α β : K) : isLieAlgebra (spiralHeintzeBracket α β) := by
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩ <;>
    apply ext3 <;>
    simp only [sh0, sh1, sh2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    ring

theorem sh_normal (α β : K) : isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) := by
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ⟨⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y Z => ?_⟩, fun X Y Z => ?_, fun X Y Z => ?_,
    fun X Y Z => ?_⟩ <;>
    apply ext3 <;>
    simp only [sh0, sh1, sh2, sm0, sm1, sm2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] <;>
    ring

theorem sh_skew (β : K) (X : Fin 3 → K) : isSkewSymm (spiralModMap β X) := by
  intro Y Z
  simp only [dot, Fin.sum_univ_three, sm0, sm1, sm2]
  ring

theorem sh_mod_eq (α β : K) :
    modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 := by
  funext X Y
  apply ext3 <;>
    simp only [modBracket, Pi.add_apply, Pi.sub_apply, sh0, sh1, sh2, sm0, sm1, sm2] <;>
    ring

theorem sh0_eig (α : K) (X v : Fin 3 → K) (hv : v 0 = 0) :
    spiralHeintzeBracket α 0 X v = (α * X 0) • v := by
  apply ext3 <;> simp only [sh0, sh1, sh2, Pi.smul_apply, smul_eq_mul, hv] <;> ring

end Spiral

section Field

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

def kos (br : (Fin m → K) → (Fin m → K) → (Fin m → K)) (X Y W : Fin m → K) : K :=
  (1 / 2 : K) * (dot (br X Y) W - dot (br Y W) X + dot (br W X) Y)

theorem dt_lc {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp br)
    (X Y W : Fin m → K) : dot (leviCivita br X Y) W = kos br X Y W := by
  have h := lin_func_expand (kos br X Y)
    (fun U V => by
      unfold kos
      rw [dt_add_r, bl_add_r hb, dt_add_l, bl_add_l hb, dt_add_l]
      ring)
    (fun c U => by
      unfold kos
      rw [dt_smul_r, bl_smul_r hb, dt_smul_l, bl_smul_l hb, dt_smul_l]
      ring) W
  rw [h]
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem lc_mod (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (hs : ∀ X, isSkewSymm (φ X)) (X Y : Fin m → K) :
    leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y := by
  funext i
  have s1 := hs Y X (stdBasis i)
  have s2 := hs (stdBasis i) Y X
  have s3 := hs X Y (stdBasis i)
  have a := dt_std (φ X Y) i
  rw [dt_comm X] at s1
  rw [dt_comm Y] at s2 s3
  simp only [leviCivita, modBracket, Pi.add_apply, dt_sub_l, dt_add_l]
  linear_combination (-1 / 2 : K) * s1 + (1 / 2 : K) * s2 - (1 / 2 : K) * s3 + a

theorem lc_der {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    {D : (Fin m → K) → (Fin m → K)} (hb : isBilinearOp br) (hD : isDerivation br D) (hs : isSkewSymm D)
    (Y Z : Fin m → K) :
    D (leviCivita br Y Z) = leviCivita br (D Y) Z + leviCivita br Y (D Z) := by
  funext i
  have e0 : D (leviCivita br Y Z) i = -kos br Y Z (D (stdBasis i)) := by
    rw [← dt_std (D (leviCivita br Y Z)) i, ← dt_lc hb]
    linear_combination hs (leviCivita br Y Z) (stdBasis i)
  rw [e0]
  show -kos br Y Z (D (stdBasis i)) = kos br (D Y) Z (stdBasis i) + kos br Y (D Z) (stdBasis i)
  unfold kos
  have sk1 := hs (br Y Z) (stdBasis i)
  have sk2 := hs (br Z (stdBasis i)) Y
  have sk3 := hs (br (stdBasis i) Y) Z
  rw [hD.2, dt_add_l] at sk1 sk2 sk3
  linear_combination (-1 / 2 : K) * sk1 + (1 / 2 : K) * sk2 - (1 / 2 : K) * sk3

theorem lc_add_l {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp br)
    (X1 X2 Y : Fin m → K) :
    leviCivita br (X1 + X2) Y = leviCivita br X1 Y + leviCivita br X2 Y := by
  funext i
  simp only [leviCivita, Pi.add_apply, bl_add_l hb, bl_add_r hb, dt_add_l, dt_add_r]
  ring

theorem lc_sub_l {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp br)
    (X1 X2 Y : Fin m → K) :
    leviCivita br (X1 - X2) Y = leviCivita br X1 Y - leviCivita br X2 Y := by
  funext i
  simp only [leviCivita, Pi.sub_apply, bl_sub_l hb, bl_sub_r hb, dt_sub_l, dt_sub_r]
  ring

theorem lc_add_r {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp br)
    (X Y1 Y2 : Fin m → K) :
    leviCivita br X (Y1 + Y2) = leviCivita br X Y1 + leviCivita br X Y2 := by
  funext i
  simp only [leviCivita, Pi.add_apply, bl_add_l hb, bl_add_r hb, dt_add_l, dt_add_r]
  ring

theorem riem_mod {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hb : isBilinearOp br)
    (hN : isNormalMod br φ) (hs : ∀ X, isSkewSymm (φ X)) (X Y Z : Fin m → K) :
    riemannCurv (modBracket br φ) X Y Z = riemannCurv br X Y Z := by
  have h0 := phi_mod_zero hN X Y Z
  have hder' : ∀ A U V, φ A (leviCivita br U V) =
      leviCivita br (φ A U) V + leviCivita br U (φ A V) :=
    fun A U V => lc_der hb (hN.2.1 A) (hs A) U V
  unfold riemannCurv
  simp only [lc_mod br φ hs]
  rw [h0, add_zero]
  simp only [modBracket]
  simp only [lc_add_r hb, lc_add_l hb, lc_sub_l hb, bl_add_r hN.1, hder']
  linear_combination (norm := abel) hN.2.2.2.2 X Y Z

theorem part4a {k n : ℕ}
    (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hN : isLieAlgebra brN)
    (hSadd : ∀ a b u, S (a + b) u = S a u + S b u)
    (hSsmul : ∀ (c : K) a u, S (c • a) u = c • S a u)
    (hSder : ∀ a, isDerivation brN (S a))
    (hKadd : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (hKsmul : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (hKder : ∀ a, isDerivation brN (Kact a))
    (hKskew : ∀ a, isSkewSymm (Kact a))
    (hSS : ∀ a b u, S a (S b u) = S b (S a u))
    (hKK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
    (hSK : ∀ a b u, S a (Kact b u) = Kact b (S a u)) :
    let Dfull : (Fin k → K) → (Fin n → K) → (Fin n → K) := fun a u => S a u + Kact a u
    isLieAlgebra (sdpBracket brN Dfull) ∧
    isNormalMod (sdpBracket brN Dfull) (sdpModMap Kact) ∧
    (∀ X, isSkewSymm (sdpModMap Kact X)) ∧
    modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S ∧
    (∀ X Y Z, riemannCurv (sdpBracket brN S) X Y Z =
              riemannCurv (sdpBracket brN Dfull) X Y Z) := by
  intro Dfull
  have hb := hN.1
  have hDadd : ∀ a b u, Dfull (a + b) u = Dfull a u + Dfull b u := fun a b u => by
    show S (a + b) u + Kact (a + b) u = S a u + Kact a u + (S b u + Kact b u)
    rw [hSadd, hKadd]
    abel
  have hDsmul : ∀ (c : K) a u, Dfull (c • a) u = c • Dfull a u := fun c a u => by
    show S (c • a) u + Kact (c • a) u = c • (S a u + Kact a u)
    rw [hSsmul, hKsmul, smul_add]
  have hDder : ∀ a, isDerivation brN (Dfull a) := fun a => by
    refine ⟨⟨fun X Y => ?_, fun c X => ?_⟩, fun X Y => ?_⟩
    · show S a (X + Y) + Kact a (X + Y) = S a X + Kact a X + (S a Y + Kact a Y)
      rw [lm_add (hSder a).1, lm_add (hKder a).1]
      abel
    · show S a (c • X) + Kact a (c • X) = c • (S a X + Kact a X)
      rw [lm_smul (hSder a).1, lm_smul (hKder a).1, smul_add]
    · show S a (brN X Y) + Kact a (brN X Y) =
        brN (S a X + Kact a X) Y + brN X (S a Y + Kact a Y)
      rw [(hSder a).2, (hKder a).2, bl_add_l hb, bl_add_r hb]
      abel
  have hDcomm : ∀ a b u, Dfull a (Dfull b u) = Dfull b (Dfull a u) := fun a b u => by
    show S a (S b u + Kact b u) + Kact a (S b u + Kact b u) =
      S b (S a u + Kact a u) + Kact b (S a u + Kact a u)
    rw [lm_add (hSder a).1, lm_add (hKder a).1, lm_add (hSder b).1, lm_add (hKder b).1]
    linear_combination (norm := abel) hSS a b u + hSK a b u - hSK b a u + hKK a b u
  have hDK : ∀ a b u, Kact a (Dfull b u) = Dfull b (Kact a u) := fun a b u => by
    show Kact a (S b u + Kact b u) = S b (Kact a u) + Kact b (Kact a u)
    rw [lm_add (hKder a).1, hSK b a u, hKK a b u]
  have hL := sdp_lie brN Dfull hN hDadd hDsmul hDder hDcomm
  have hNm := sdp_normal brN Dfull Kact hN hDsmul hDder hKadd hKsmul hKder hKK hDK
  have hsk : ∀ X, isSkewSymm (sdpModMap Kact X) := sdp_skew Kact hKskew
  have heq : modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S :=
    sdp_mod_eq brN S Kact
  refine ⟨hL, hNm, hsk, heq, fun X Y Z => ?_⟩
  rw [← heq]
  exact riem_mod hL.1 hNm hsk X Y Z

theorem lc_sh0 (α : K) (X Y : Fin 3 → K) :
    leviCivita (spiralHeintzeBracket α 0) X Y = lcH α X Y := by
  apply ext3 <;>
    simp only [leviCivita, lh0, lh1, lh2, dot, Fin.sum_univ_three, sh0, sh1, sh2, sb_eq, sb01,
      sb02, sb10, sb12, sb20, sb21] <;>
    ring

theorem curv_sh0 (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  unfold riemannCurv
  simp only [lc_sh0]
  simp only [dot, Fin.sum_univ_three, Pi.sub_apply, lh0, lh1, lh2, sh0, sh1, sh2]
  ring

theorem curv_shb (α β : K) (X Y : Fin 3 → K) :
    dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  have h := riem_mod (sh_lie α β).1 (sh_normal α β) (sh_skew β) X Y Y
  rw [sh_mod_eq] at h
  rw [← h]
  exact curv_sh0 α X Y

end Field

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem gram_nonneg (X Y : Fin 3 → K) : 0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
  have h : dot X X * dot Y Y - dot X Y * dot X Y =
      (X 0 * Y 1 - X 1 * Y 0) ^ 2 + (X 0 * Y 2 - X 2 * Y 0) ^ 2 + (X 1 * Y 2 - X 2 * Y 1) ^ 2 := by
    simp only [dot, Fin.sum_univ_three]
    ring
  rw [h]
  positivity

theorem sh_eig (α β : K) (hβ : β ≠ 0) (lam : K) (v : Fin 3 → K) (hv0 : v 0 = 0)
    (hv : v 1 ≠ 0 ∨ v 2 ≠ 0) : spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v := by
  intro h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [sh1, sh2, Pi.smul_apply, smul_eq_mul, hv0, sb_eq, sb01, sb02] at h1 h2
  have key : β * (v 1 * v 1 + v 2 * v 2) = 0 := by
    linear_combination (-(v 2)) * h1 + v 1 * h2
  have hs : v 1 * v 1 + v 2 * v 2 = 0 := (mul_eq_zero.mp key).resolve_left hβ
  have h11 : v 1 * v 1 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  have h22 : v 2 * v 2 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
  rcases hv with hv | hv
  · exact hv (mul_self_eq_zero.mp h11)
  · exact hv (mul_self_eq_zero.mp h22)

theorem part4b (α β : K) :
    isLieAlgebra (spiralHeintzeBracket α β) ∧
      isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) ∧
      (∀ X, isSkewSymm (spiralModMap β X)) ∧
      modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 ∧
      (β ≠ 0 → ∀ (lam : K) (v : Fin 3 → K),
        v 0 = 0 → (v 1 ≠ 0 ∨ v 2 ≠ 0) →
        spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v) ∧
      (∀ (X v : Fin 3 → K), v 0 = 0 →
        spiralHeintzeBracket α 0 X v = (α * X 0) • v) ∧
      (∀ X Y,
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X ≤ 0) := by
  refine ⟨sh_lie α β, sh_normal α β, sh_skew β, sh_mod_eq α β,
    fun hβ lam v hv0 hv => sh_eig α β hβ lam v hv0 hv, fun X v hv => sh0_eig α X v hv,
    fun X Y => ⟨curv_shb α β X Y, curv_sh0 α X Y, ?_⟩⟩
  rw [curv_shb α β X Y, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_self_nonneg α) (gram_nonneg X Y))

end Ordered

theorem part3 {A N D : Type*} [AddCommGroup A] [Group N]
    (σ κ : A → N → N) (d : (A × N) → (A × N) → D)
    (hσ : isGroupActionByAut σ) (hκ : isGroupActionByAut κ)
    (hc : ∀ a b v, σ a (κ b v) = κ b (σ a v))
    (hd : ∀ p q r, d (sdpMul (fun a v => σ a (κ a v)) p q)
                  (sdpMul (fun a v => σ a (κ a v)) p r) = d q r)
    (hk : ∀ c q r, d (q.1, κ c q.2) (r.1, κ c r.2) = d q r) :
    isGroupActionByAut (fun a v => σ a (κ a v)) ∧
      (∀ p q r, sdpMul σ (sdpMul σ p q) r = sdpMul σ p (sdpMul σ q r)) ∧
      (∀ p, sdpMul σ (0, 1) p = p ∧ sdpMul σ p (0, 1) = p) ∧
      (∀ p, ∃ q, sdpMul σ p q = (0, 1) ∧ sdpMul σ q p = (0, 1)) ∧
      (∀ p q r, d (sdpMul σ p q) (sdpMul σ p r) = d q r) := by
  obtain ⟨hσ0, hσadd, hσmul⟩ := hσ
  obtain ⟨hκ0, hκadd, hκmul⟩ := hκ
  have hσ1 : ∀ a, σ a 1 = 1 := fun a => by
    have h := hσmul a 1 1
    rw [one_mul] at h
    exact mul_left_cancel (show σ a 1 * σ a 1 = σ a 1 * 1 by rw [mul_one]; exact h.symm)
  refine ⟨⟨fun v => ?_, fun a b v => ?_, fun a u v => ?_⟩, fun p q r => ?_, fun p => ⟨?_, ?_⟩,
    fun p => ⟨(-p.1, σ (-p.1) p.2⁻¹), ?_, ?_⟩, fun p q r => ?_⟩
  · show σ 0 (κ 0 v) = v
    rw [hκ0, hσ0]
  · show σ (a + b) (κ (a + b) v) = σ a (κ a (σ b (κ b v)))
    rw [hσadd, hκadd, hc b a]
  · show σ a (κ a (u * v)) = σ a (κ a u) * σ a (κ a v)
    rw [hκmul, hσmul]
  · simp only [sdpMul, hσadd, hσmul, mul_assoc, add_assoc]
  · simp only [sdpMul, zero_add, hσ0, one_mul, Prod.mk.eta]
  · simp only [sdpMul, add_zero, hσ1, mul_one, Prod.mk.eta]
  · simp only [sdpMul]
    rw [← hσadd, add_neg_cancel, hσ0, mul_inv_cancel]
  · simp only [sdpMul]
    rw [← hσmul, inv_mul_cancel, hσ1, neg_add_cancel]
  · have e : ∀ s : A × N, sdpMul σ p s =
        sdpMul (fun a v => σ a (κ a v)) p (s.1, κ (-p.1) s.2) := by
      intro s
      simp only [sdpMul]
      rw [← hκadd, add_neg_cancel, hκ0]
    rw [e q, e r, hd, hk]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m br φ hbr hN
    exact Sol.part1 br φ hbr hN
  · intro K _ _ _ m br φ hbr hN hs
    exact ⟨Sol.lc_mod br φ hs, Sol.riem_mod hbr.1 hN hs,
      fun X Y => by rw [Sol.riem_mod hbr.1 hN hs]⟩
  · intro A N D _ _ σ κ d hσ hκ hc hd hk
    exact Sol.part3 σ κ d hσ hκ hc hd hk
  · intro K _ _ _ k n brN S Kact hN hSadd hSsmul hSder hKadd hKsmul hKder hKskew hSS hKK hSK
    exact Sol.part4a brN S Kact hN hSadd hSsmul hSder hKadd hKsmul hKder hKskew hSS hKK hSK
  · intro K _ _ _ α β
    exact Sol.part4b α β
