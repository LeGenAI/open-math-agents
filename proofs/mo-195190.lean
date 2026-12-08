import OMAStatements.S_mo_195190

namespace SU2FusionSplitProof

open OMA.S_mo_195190

theorem zmod2_mk_zero : (Fin.mk 0 (by decide : 0 < 2) : ZMod 2) = 0 := by decide

theorem zmod2_mk_one : (Fin.mk 1 (by decide : 1 < 2) : ZMod 2) = 1 := by decide

theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

theorem zmod2_add_00 : (0 : ZMod 2) + 0 = 0 := by decide

theorem zmod2_add_01 : (0 : ZMod 2) + 1 = 1 := by decide

theorem zmod2_add_10 : (1 : ZMod 2) + 0 = 1 := by decide

theorem zmod2_add_11 : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 :=
  fun (z : Fin 2) => by
    cases z with
    | mk val hlt =>
      cases val with
      | zero => exact Or.inl zmod2_mk_zero
      | succ val' =>
        cases val' with
        | zero => exact Or.inr zmod2_mk_one
        | succ _ => exfalso; omega

def toParity (a : ℕ) : ZMod 2 :=
  if a % 2 = 0 then 0 else 1

def foldVal (k : ℕ) (a : ℕ) : ℕ :=
  if a % 2 = 0 then a else k - a

theorem foldVal_lt (k : ℕ) (a : Fin (k + 1)) : foldVal k a.val < k + 1 := by
  have ha := a.isLt
  unfold foldVal
  by_cases h : a.val % 2 = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem foldVal_even {k : ℕ} (hk : Odd k) (a : Fin (k + 1)) : Even (foldVal k a.val) := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := hk
  have ha := a.isLt
  unfold foldVal
  by_cases h : a.val % 2 = 0
  · rw [if_pos h]
    exact ⟨a.val / 2, by omega⟩
  · rw [if_neg h]
    exact ⟨m - a.val / 2, by omega⟩

def toFun {k : ℕ} (hk : Odd k) (a : Fin (k + 1)) :
    ZMod 2 × {x : Fin (k + 1) // Even (x : ℕ)} :=
  (toParity a.val, ⟨⟨foldVal k a.val, foldVal_lt k a⟩, foldVal_even hk a⟩)

def invFun (k : ℕ) (p : ZMod 2 × {x : Fin (k + 1) // Even (x : ℕ)}) :
    Fin (k + 1) :=
  if p.1 = 0 then p.2.1 else ⟨k - p.2.1.val, by omega⟩

theorem left_inv {k : ℕ} (hk : Odd k) (a : Fin (k + 1)) :
    invFun k (toFun hk a) = a := by
  have ha := a.isLt
  unfold invFun toFun toParity
  dsimp only
  by_cases h : a.val % 2 = 0
  · rw [if_pos h, if_pos (rfl : (0 : ZMod 2) = 0)]
    apply Fin.ext
    dsimp only
    unfold foldVal
    rw [if_pos h]
  · rw [if_neg h, if_neg zmod2_one_ne_zero]
    apply Fin.ext
    dsimp only
    unfold foldVal
    rw [if_neg h]
    omega

theorem right_inv {k : ℕ} (hk : Odd k) (p : ZMod 2 × {x : Fin (k + 1) // Even (x : ℕ)}) :
    toFun hk (invFun k p) = p := by
  rcases p with ⟨z, ⟨x, hx⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := hk
  obtain ⟨r, hr⟩ : ∃ r, x.val = r + r := id hx
  have hlt := x.isLt
  have hx2 : x.val % 2 = 0 := by omega
  have hkx2 : ¬(k - x.val) % 2 = 0 := by omega
  rcases zmod2_cases z with rfl | rfl
  · have hinv : invFun k (0, ⟨x, hx⟩) = x := by
      unfold invFun
      dsimp only
      rw [if_pos (rfl : (0 : ZMod 2) = 0)]
    rw [hinv]
    apply Prod.ext
    · unfold toFun toParity
      dsimp only
      rw [if_pos hx2]
    · apply Subtype.ext
      apply Fin.ext
      unfold toFun foldVal
      dsimp only
      rw [if_pos hx2]
  · have hinv : invFun k (1, ⟨x, hx⟩) = ⟨k - x.val, by omega⟩ := by
      unfold invFun
      dsimp only
      rw [if_neg zmod2_one_ne_zero]
    rw [hinv]
    apply Prod.ext
    · unfold toFun toParity
      dsimp only
      rw [if_neg hkx2]
    · apply Subtype.ext
      apply Fin.ext
      unfold toFun foldVal
      dsimp only
      rw [if_neg hkx2]
      omega

def fusionEquiv {k : ℕ} (hk : Odd k) :
    Fin (k + 1) ≃ ZMod 2 × {a : Fin (k + 1) // Even (a : ℕ)} where
  toFun := toFun hk
  invFun := invFun k
  left_inv := left_inv hk
  right_inv := right_inv hk

theorem fusionEquiv_fst {k : ℕ} (hk : Odd k) (a : Fin (k + 1)) :
    (fusionEquiv hk a).1 = toParity (a : ℕ) := rfl

theorem fusionEquiv_snd_val {k : ℕ} (hk : Odd k) (a : Fin (k + 1)) :
    ((fusionEquiv hk a).2.1 : ℕ) = foldVal k (a : ℕ) := rfl

theorem parity_eq_iff (a b c : ℕ) :
    (toParity a + toParity b = toParity c) ↔ (a + b + c) % 2 = 0 := by
  unfold toParity
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> by_cases hc : c % 2 = 0
  · rw [if_pos ha, if_pos hb, if_pos hc, zmod2_add_00]
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [if_pos ha, if_pos hb, if_neg hc, zmod2_add_00]
    exact ⟨fun h => False.elim (zmod2_one_ne_zero h.symm), fun h => False.elim (by omega)⟩
  · rw [if_pos ha, if_neg hb, if_pos hc, zmod2_add_01]
    exact ⟨fun h => False.elim (zmod2_one_ne_zero h), fun h => False.elim (by omega)⟩
  · rw [if_pos ha, if_neg hb, if_neg hc, zmod2_add_01]
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [if_neg ha, if_pos hb, if_pos hc, zmod2_add_10]
    exact ⟨fun h => False.elim (zmod2_one_ne_zero h), fun h => False.elim (by omega)⟩
  · rw [if_neg ha, if_pos hb, if_neg hc, zmod2_add_10]
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [if_neg ha, if_neg hb, if_pos hc, zmod2_add_11]
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rw [if_neg ha, if_neg hb, if_neg hc, zmod2_add_11]
    exact ⟨fun h => False.elim (zmod2_one_ne_zero h.symm), fun h => False.elim (by omega)⟩

theorem fusion_cond_iff {k : ℕ} (hk : Odd k) {a b c : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) (hpar : (a + b + c) % 2 = 0) :
    (a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k) ↔
    ((foldVal k a + foldVal k b + foldVal k c) % 2 = 0 ∧
      foldVal k a ≤ foldVal k b + foldVal k c ∧
      foldVal k b ≤ foldVal k a + foldVal k c ∧
      foldVal k c ≤ foldVal k a + foldVal k b ∧
      foldVal k a + foldVal k b + foldVal k c ≤ 2 * k) := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := hk
  unfold foldVal
  by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0 <;> by_cases hc2 : c % 2 = 0
  · rw [if_pos ha2, if_pos hb2, if_pos hc2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨_, h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  · exfalso; omega
  · exfalso; omega
  · rw [if_pos ha2, if_neg hb2, if_neg hc2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨_, h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  · exfalso; omega
  · rw [if_neg ha2, if_pos hb2, if_neg hc2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨_, h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [if_neg ha2, if_neg hb2, if_pos hc2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨_, h1, h2, h3, h4⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  · exfalso; omega

theorem fusion_rule {k : ℕ} (hk : Odd k) (a b c : Fin (k + 1)) :
    N k a b c =
      (if (fusionEquiv hk a).1 + (fusionEquiv hk b).1 = (fusionEquiv hk c).1 then 1 else 0) *
        N k (fusionEquiv hk a).2.1 (fusionEquiv hk b).2.1 (fusionEquiv hk c).2.1 := by
  unfold N
  rw [fusionEquiv_fst hk a, fusionEquiv_fst hk b, fusionEquiv_fst hk c]
  rw [fusionEquiv_snd_val hk a, fusionEquiv_snd_val hk b, fusionEquiv_snd_val hk c]
  by_cases hpar : ((a : ℕ) + b + c) % 2 = 0
  · have hz : toParity (a : ℕ) + toParity (b : ℕ) = toParity (c : ℕ) :=
      (parity_eq_iff (a : ℕ) (b : ℕ) (c : ℕ)).2 hpar
    rw [if_pos hz, Nat.one_mul]
    have ha : (a : ℕ) ≤ k := by have := a.isLt; omega
    have hb : (b : ℕ) ≤ k := by have := b.isLt; omega
    have hc : (c : ℕ) ≤ k := by have := c.isLt; omega
    have hiff := fusion_cond_iff hk ha hb hc hpar
    by_cases htri : (a : ℕ) ≤ b + c ∧ (b : ℕ) ≤ a + c ∧ (c : ℕ) ≤ a + b ∧
        (a : ℕ) + b + c ≤ 2 * k
    · rw [if_pos (And.intro hpar htri), if_pos (hiff.1 htri)]
    · have hlhs : ¬(((a : ℕ) + b + c) % 2 = 0 ∧ (a : ℕ) ≤ b + c ∧ (b : ℕ) ≤ a + c ∧
          (c : ℕ) ≤ a + b ∧ (a : ℕ) + b + c ≤ 2 * k) :=
        fun h => htri h.2
      have hrhs : ¬((foldVal k (a : ℕ) + foldVal k (b : ℕ) + foldVal k (c : ℕ)) % 2 = 0 ∧
          foldVal k (a : ℕ) ≤ foldVal k (b : ℕ) + foldVal k (c : ℕ) ∧
          foldVal k (b : ℕ) ≤ foldVal k (a : ℕ) + foldVal k (c : ℕ) ∧
          foldVal k (c : ℕ) ≤ foldVal k (a : ℕ) + foldVal k (b : ℕ) ∧
          foldVal k (a : ℕ) + foldVal k (b : ℕ) + foldVal k (c : ℕ) ≤ 2 * k) :=
        fun h => htri (hiff.2 h)
      rw [if_neg hlhs, if_neg hrhs]
  · have hz : ¬(toParity (a : ℕ) + toParity (b : ℕ) = toParity (c : ℕ)) :=
      fun h => hpar ((parity_eq_iff (a : ℕ) (b : ℕ) (c : ℕ)).1 h)
    have hlhs : ¬(((a : ℕ) + b + c) % 2 = 0 ∧ (a : ℕ) ≤ b + c ∧ (b : ℕ) ≤ a + c ∧
        (c : ℕ) ≤ a + b ∧ (a : ℕ) + b + c ≤ 2 * k) :=
      fun h => hpar h.1
    rw [if_neg hlhs, if_neg hz, Nat.zero_mul]

theorem main_proof : ∀ k : ℕ, Odd k →
    ∃ e : Fin (k + 1) ≃ ZMod 2 × {a : Fin (k + 1) // Even (a : ℕ)},
      ∀ a b c : Fin (k + 1),
        N k a b c = (if (e a).1 + (e b).1 = (e c).1 then 1 else 0) *
          N k (e a).2.1 (e b).2.1 (e c).2.1 :=
  fun _ hk => ⟨fusionEquiv hk, fun a b c => fusion_rule hk a b c⟩

end SU2FusionSplitProof

theorem OMA.solution : type_of% @OMA.S_mo_195190.main := SU2FusionSplitProof.main_proof
