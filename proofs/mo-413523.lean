import OMAStatements.S_mo_413523

namespace Sol

def emb (n : ℕ) (i j : Fin (n + 1)) (k : Fin (j.val - i.val - 1)) : Fin (n + 1) :=
  ⟨i.val + 1 + k.val, by have := k.isLt; have := j.isLt; omega⟩

theorem emb_val (n : ℕ) (i j : Fin (n + 1)) (k : Fin (j.val - i.val - 1)) :
    (emb n i j k).val = i.val + 1 + k.val := rfl

theorem emb_injective (n : ℕ) (i j : Fin (n + 1)) : Function.Injective (emb n i j) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [emb_val, emb_val] at h'
  exact Fin.ext (by omega)

def embE (n : ℕ) (i j : Fin (n + 1)) : Fin (j.val - i.val - 1) ↪ Fin (n + 1) :=
  ⟨emb n i j, emb_injective n i j⟩

def toFun (n : ℕ) (i j : Fin (n + 1)) (I : OMA.S_mo_413523.P n i j) :
    Fin (j.val - i.val - 1) → Bool :=
  fun k => decide (emb n i j k ∈ I.1)

def invSet (n : ℕ) (i j : Fin (n + 1)) (b : Fin (j.val - i.val - 1) → Bool) :
    Finset (Fin (n + 1)) :=
  insert i (insert j ((Finset.univ.filter (fun k => b k = true)).map (embE n i j)))

theorem mem_invSet (n : ℕ) (i j : Fin (n + 1)) (b : Fin (j.val - i.val - 1) → Bool)
    (x : Fin (n + 1)) :
    x ∈ invSet n i j b ↔ x = i ∨ x = j ∨ ∃ k, b k = true ∧ emb n i j k = x := by
  simp only [invSet, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, embE, Function.Embedding.coeFn_mk]

def invFun (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (b : Fin (j.val - i.val - 1) → Bool) :
    OMA.S_mo_413523.P n i j :=
  ⟨invSet n i j b, by
    refine ⟨(mem_invSet n i j b i).2 (Or.inl rfl),
      (mem_invSet n i j b j).2 (Or.inr (Or.inl rfl)), ?_⟩
    intro x hx
    rcases (mem_invSet n i j b x).1 hx with h | h | ⟨k, _, h⟩
    · rw [h]; exact ⟨le_rfl, hij⟩
    · rw [h]; exact ⟨hij, le_rfl⟩
    · rw [← h]
      have hk := k.isLt
      have hj := j.isLt
      constructor
      · show i.val ≤ i.val + 1 + k.val
        omega
      · show i.val + 1 + k.val ≤ j.val
        omega⟩

theorem toFun_mono (n : ℕ) (i j : Fin (n + 1)) : Monotone (toFun n i j) := by
  intro I J hIJ k
  have h : I.1 ⊆ J.1 := hIJ
  rw [Bool.le_iff_imp]
  intro hk
  simp only [toFun, decide_eq_true_eq] at hk ⊢
  exact h hk

theorem invFun_mono (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    Monotone (invFun n i j hij) := by
  intro b c hbc
  show invSet n i j b ⊆ invSet n i j c
  intro x hx
  rw [mem_invSet] at hx ⊢
  rcases hx with h | h | ⟨k, hk, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨k, Bool.le_iff_imp.1 (hbc k) hk, h⟩)

theorem left_inv (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (I : OMA.S_mo_413523.P n i j) :
    invFun n i j hij (toFun n i j I) = I := by
  apply Subtype.ext
  ext x
  show x ∈ invSet n i j (toFun n i j I) ↔ x ∈ I.1
  rw [mem_invSet]
  obtain ⟨hi, hj, hall⟩ := I.2
  constructor
  · rintro (h | h | ⟨k, hk, h⟩)
    · rw [h]; exact hi
    · rw [h]; exact hj
    · rw [← h]
      simp only [toFun, decide_eq_true_eq] at hk
      exact hk
  · intro hx
    obtain ⟨h1, h2⟩ := hall x hx
    have h1' : i.val ≤ x.val := h1
    have h2' : x.val ≤ j.val := h2
    by_cases hxi : x = i
    · exact Or.inl hxi
    by_cases hxj : x = j
    · exact Or.inr (Or.inl hxj)
    right; right
    have hxi' : x.val ≠ i.val := fun h => hxi (Fin.ext h)
    have hxj' : x.val ≠ j.val := fun h => hxj (Fin.ext h)
    obtain ⟨k, hk⟩ : ∃ k : Fin (j.val - i.val - 1), emb n i j k = x :=
      ⟨⟨x.val - i.val - 1, by omega⟩,
        Fin.ext (by show i.val + 1 + (x.val - i.val - 1) = x.val; omega)⟩
    refine ⟨k, ?_, hk⟩
    simp only [toFun, decide_eq_true_eq]
    rw [hk]
    exact hx

theorem right_inv (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j)
    (b : Fin (j.val - i.val - 1) → Bool) :
    toFun n i j (invFun n i j hij b) = b := by
  funext k
  have hkl := k.isLt
  have hki : emb n i j k ≠ i := by
    intro h
    have h' := congrArg Fin.val h
    rw [emb_val] at h'
    omega
  have hkj : emb n i j k ≠ j := by
    intro h
    have h' := congrArg Fin.val h
    rw [emb_val] at h'
    omega
  have key : emb n i j k ∈ invSet n i j b ↔ b k = true := by
    rw [mem_invSet]
    constructor
    · rintro (h | h | ⟨k', hk', h⟩)
      · exact absurd h hki
      · exact absurd h hkj
      · rw [emb_injective n i j h] at hk'
        exact hk'
    · intro h
      exact Or.inr (Or.inr ⟨k, h, rfl⟩)
  show decide (emb n i j k ∈ invSet n i j b) = b k
  cases hb : b k
  · rw [hb] at key
    exact decide_eq_false (fun hm => Bool.false_ne_true (key.1 hm))
  · rw [hb] at key
    exact decide_eq_true (key.2 rfl)

def iso (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    OMA.S_mo_413523.P n i j ≃o (Fin (j.val - i.val - 1) → Bool) :=
  Equiv.toOrderIso
    { toFun := toFun n i j
      invFun := invFun n i j hij
      left_inv := left_inv n i j hij
      right_inv := right_inv n i j hij }
    (fun _ _ h => toFun_mono n i j h) (fun _ _ h => invFun_mono n i j hij h)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_413523.main :=
  fun n i j hij => ⟨Sol.iso n i j hij⟩
