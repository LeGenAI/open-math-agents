import OMAStatements.S_mo_287325

namespace ThreeSATCountProof

open OMA.S_mo_287325

theorem main_proof : ∀ n : ℕ, 3 < n → outputs n (2^n - 1) = ∅ := by
  intro n hn
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcardall : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  have hf' : (models f).card = 2 ^ n - 1 := (Finset.mem_filter.mp hf).2
  -- some assignment is not a model
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ models f := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have huniv : models f = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, hcardall] at hf'
    omega
  -- it falsifies some clause
  have hx0s : ¬ ∀ c ∈ f, ∃ l ∈ c.val, x0 l.1 = l.2 := by
    intro h
    exact hx0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨c, hc, hcx⟩ : ∃ c ∈ f, ∀ l ∈ c.val, x0 l.1 ≠ l.2 := by
    by_contra h'
    apply hx0s
    intro c hc
    by_contra h''
    exact h' ⟨c, hc, fun l hl he => h'' ⟨l, hl, he⟩⟩
  -- the clause mentions at most three of the n > 3 variables
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ c.val.image Prod.fst := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hle := Finset.card_le_card (fun j _ => hall j : (Finset.univ : Finset (Fin n)) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have := (Finset.card_image_le (s := c.val) (f := Prod.fst)).trans c.property
    omega
  -- flipping that variable gives a second non-model
  obtain ⟨x1, hx1def⟩ : ∃ x1 : Fin n → Bool, x1 = Function.update x0 j (!x0 j) := ⟨_, rfl⟩
  have hx1 : x1 ∉ models f := by
    intro hm
    obtain ⟨l, hl, hxl⟩ := (Finset.mem_filter.mp hm).2 c hc
    have hlj : l.1 ≠ j := fun h => hj (Finset.mem_image.mpr ⟨l, hl, h⟩)
    rw [hx1def, Function.update_of_ne hlj] at hxl
    exact hcx l hl hxl
  have hne : x0 ≠ x1 := by
    intro h
    have hj' := congrFun h j
    rw [hx1def, Function.update_self] at hj'
    generalize x0 j = b at hj'
    cases b <;> exact absurd hj' (by decide)
  have hsub : models f ⊆ ({x0, x1} : Finset (Fin n → Bool))ᶜ := by
    intro x hx
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hx0 hx
    · exact hx1 hx
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_compl, Finset.card_pair hne, hf', hcardall] at h1
  omega

end ThreeSATCountProof

theorem OMA.solution : type_of% @OMA.S_mo_287325.main := ThreeSATCountProof.main_proof
