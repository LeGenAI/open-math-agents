import OMAStatements.S_mo_504530_c2

namespace OMA.S_mo_504530_c2

variable {m n k : ℕ}

-- A unique match has no earlier match in the enumeration of Fin m.
private lemma find_unique (p : Fin m → Prop) [DecidablePred p] (i : Fin m)
    (hi : p i) (hu : ∀ j, p j → j = i) :
    (List.finRange m).find? (fun j => decide (p j)) = some i := by
  rw [← List.ofFn_id]
  apply List.find?_ofFn_eq_some.mpr
  refine ⟨decide_eq_true hi, i, rfl, ?_⟩
  intro j hj hp
  exact ne_of_lt hj (hu j (of_decide_eq_true hp))

private lemma count_strict {p q : Fin m → Prop} [DecidablePred p] [DecidablePred q]
    (x : Fin m) (h : ∀ y, p y → q y) (hp : ¬ p x) (hq : q x) :
    (Finset.univ.filter p).card < (Finset.univ.filter q).card := by
  have hs : Finset.univ.filter p ⊆ Finset.univ.filter q := by
    intro y hy
    exact (Finset.mem_filter_univ y).mpr (h y ((Finset.mem_filter_univ y).mp hy))
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hs).mpr
  exact ⟨x, (Finset.mem_filter_univ x).mpr hq, fun hx => hp ((Finset.mem_filter_univ x).mp hx)⟩

private def rowRank (a : Fin m → Fin n) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => a j < a i).card

private lemma rowRank_lt (a : Fin m → Fin n) (i : Fin m) : rowRank a i < m := by
  have hi : i ∉ Finset.univ.filter (fun j => a j < a i) := by
    intro h
    exact lt_irrefl (a i) ((Finset.mem_filter_univ i).mp h)
  have h := Finset.card_lt_univ_of_notMem hi
  rw [Fintype.card_fin] at h
  exact h

private lemma rowRank_strict (a : Fin m → Fin n) {i j : Fin m} (h : a i < a j) :
    rowRank a i < rowRank a j := by
  unfold rowRank
  apply count_strict i
  · exact fun _ hx => lt_trans hx h
  · exact lt_irrefl _
  · exact h

private lemma rowRank_injective (a : Fin m → Fin n) (ha : Function.Injective a) :
    Function.Injective (rowRank a) := by
  intro i j he
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · exact (ne_of_lt (rowRank_strict a h) he).elim
  · exact ha h
  · exact (ne_of_lt (rowRank_strict a h) he.symm).elim

-- The ranks give an injective self-map of the finite set of positions.
private lemma rowRank_exists (a : Fin m → Fin n) (ha : Function.Injective a)
    {r : ℕ} (hr : r < m) : ∃ i, rowRank a i = r := by
  let f : Fin m → Fin m := fun i => ⟨rowRank a i, rowRank_lt a i⟩
  have hf : Function.Injective f := by
    intro i j h
    exact rowRank_injective a ha (Fin.val_eq_of_eq h)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf ⟨r, hr⟩
  exact ⟨i, Fin.val_eq_of_eq hi⟩

private lemma assistant_rank (a : Fin (k + 1) → Fin n) (ha : Function.Injective a) :
    rowRank a (assistant a) = (∑ j, (a j : ℕ)) % (k + 1) := by
  let r := (∑ j, (a j : ℕ)) % (k + 1)
  have hr : r < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
  obtain ⟨i, hi⟩ := rowRank_exists a ha hr
  have hf := find_unique (fun j => rowRank a j = r) i hi
    (fun j hj => rowRank_injective a ha (hj.trans hi.symm))
  have he : assistant a = i := by
    change ((List.finRange (k + 1)).find? (fun j => decide (rowRank a j = r))).getD 0 = i
    rw [hf, Option.getD_some]
  rw [he]
  exact hi

private def faceUp (a : Fin (k + 1) → Fin n) (i : Fin (k + 1)) (j : Fin k) : Fin n :=
  a (i.succAbove j)

private def unseenRank (v : Fin k → Fin n) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun d : Fin n => d < c ∧ ∀ j, v j ≠ d).card

private lemma unseenRank_strict (v : Fin k → Fin n) {c d : Fin n}
    (hc : ∀ j, v j ≠ c) (h : c < d) : unseenRank v c < unseenRank v d := by
  unfold unseenRank
  apply count_strict c
  · exact fun _ hx => ⟨lt_trans hx.1 h, hx.2⟩
  · exact fun hx => lt_irrefl c hx.1
  · exact ⟨h, hc⟩

private lemma magician_of_rank (v : Fin k → Fin n) (c : Fin n) (hc : ∀ j, v j ≠ c)
    (hr : unseenRank v c = (k + 1 - (∑ j, (v j : ℕ)) % (k + 1)) % (k + 1)) :
    magician v = some c := by
  let q := (k + 1 - (∑ j, (v j : ℕ)) % (k + 1)) % (k + 1)
  have hu : ∀ d, (∀ j, v j ≠ d) ∧ unseenRank v d = q → d = c := by
    rintro d ⟨hd, hr'⟩
    have he : unseenRank v d = unseenRank v c := hr'.trans hr.symm
    rcases lt_trichotomy d c with h | h | h
    · exact (ne_of_lt (unseenRank_strict v hd h) he).elim
    · exact h
    · exact (ne_of_lt (unseenRank_strict v hc h) he.symm).elim
  exact find_unique (fun d => (∀ j, v j ≠ d) ∧ unseenRank v d = q) c ⟨hc, hr⟩ hu

-- Split the cards below a i according to membership in the entire row.
private lemma smaller_in_row (a : Fin m → Fin n) (ha : Function.Injective a) (i : Fin m) :
    (Finset.Iio (a i) ∩ Finset.univ.image a).card = rowRank a i := by
  have he : Finset.Iio (a i) ∩ Finset.univ.image a =
      (Finset.univ.filter fun j => a j < a i).image a := by
    apply Finset.ext
    intro d
    simp only [Finset.mem_inter, Finset.mem_Iio, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hd, j, hj, rfl⟩
      exact ⟨j, ⟨hj, hd⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hd⟩, rfl⟩
      exact ⟨hd, j, hj, rfl⟩
  rw [he]
  exact Finset.card_image_of_injective _ ha

-- Below the hidden card, absence from view is equivalent to absence from the row.
private lemma smaller_outside_row (a : Fin (k + 1) → Fin n) (i : Fin (k + 1)) :
    (Finset.Iio (a i) \ Finset.univ.image a).card = unseenRank (faceUp a i) (a i) := by
  unfold unseenRank
  apply congrArg Finset.card
  apply Finset.ext
  intro d
  rw [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_filter_univ]
  constructor
  · rintro ⟨hd, hout⟩
    refine ⟨hd, ?_⟩
    intro j hj
    exact hout (Finset.mem_image.mpr ⟨i.succAbove j, Finset.mem_univ _, hj⟩)
  · rintro ⟨hd, hv⟩
    refine ⟨hd, ?_⟩
    intro hmem
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    have hxi : x ≠ i := by
      intro he
      subst x
      exact ne_of_lt hd hx.symm
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hxi
    exact hv j ((congrArg a hj).trans hx)

private lemma split_rank (a : Fin (k + 1) → Fin n) (ha : Function.Injective a)
    (i : Fin (k + 1)) : rowRank a i + unseenRank (faceUp a i) (a i) = (a i : ℕ) := by
  have h := Finset.card_inter_add_card_sdiff (Finset.Iio (a i)) (Finset.univ.image a)
  rw [smaller_in_row a ha i, smaller_outside_row a i, Fin.card_Iio] at h
  exact h

private lemma unseenRank_bound (a : Fin (k + 1) → Fin n) (ha : Function.Injective a)
    (i : Fin (k + 1)) : unseenRank (faceUp a i) (a i) ≤ n - (k + 1) := by
  have h := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (Finset.univ.image a)
    (Finset.subset_univ (Finset.Iio (a i))))
  rw [smaller_outside_row a i, Finset.card_univ_sdiff, Fintype.card_fin,
    Finset.card_image_of_injective _ ha, Finset.card_fin] at h
  exact h

-- The row rank r cancels from the total t = (r + u) + s modulo m.
private lemma recover_residue {r u c s t : ℕ} (hu : u < m)
    (hr : r = t % m) (hc : r + u = c) (ht : t = c + s) :
    u = (m - s % m) % m := by
  have hz : u + s ≡ 0 [MOD m] := by
    apply Nat.ModEq.add_left_cancel' r
    rw [← Nat.add_assoc, hc, ← ht, Nat.add_zero, hr]
    exact (Nat.mod_modEq t m).symm
  have hm : 0 < m := by omega
  have hq : m - s % m + s % m ≡ 0 [MOD m] := by
    rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt s hm))]
    exact Nat.modulus_modEq_zero
  have he : u ≡ m - s % m [MOD m] :=
    Nat.ModEq.add_right_cancel (Nat.mod_modEq s m).symm (hz.trans hq.symm)
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt hu] at he
  exact he

private lemma trick_works (n k : ℕ) (hn : n ≤ 2 * k + 1)
    (a : Fin (k + 1) → Fin n) (ha : Function.Injective a) :
    magician (fun j => a ((assistant a).succAbove j)) = some (a (assistant a)) := by
  let i := assistant a
  apply magician_of_rank (faceUp a i) (a i)
  · intro j h
    exact Fin.succAbove_ne i j (ha h)
  · have hb := unseenRank_bound a ha i
    have hu : unseenRank (faceUp a i) (a i) < k + 1 := by omega
    have ht : (∑ x, (a x : ℕ)) = (a i : ℕ) + ∑ j, (faceUp a i j : ℕ) :=
      Fin.sum_univ_succAbove (fun x => (a x : ℕ)) i
    exact recover_residue hu (assistant_rank a ha) (split_rank a ha i) ht

-- A row is determined by its hidden position, its visible tuple and its hidden value.
private lemma row_ext (a b : Fin (k + 1) ↪ Fin n) {i j : Fin (k + 1)}
    (hp : i = j) (hv : faceUp a i = faceUp b j) (hc : a i = b j) : a = b := by
  subst j
  apply Function.Embedding.ext
  intro x
  by_cases hx : x = i
  · subst x
    exact hc
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hx
    rw [← hl]
    exact congrFun hv l

private def observation (A : (Fin (k + 1) → Fin n) → Fin (k + 1))
    (a : Fin (k + 1) ↪ Fin n) : Fin (k + 1) × (Fin k ↪ Fin n) :=
  (A a, ⟨faceUp a (A a), by
    intro x y h
    exact Fin.succAbove_right_injective (p := A a) (a.injective h)⟩)

private lemma observation_injective (A : (Fin (k + 1) → Fin n) → Fin (k + 1))
    (M : Fin (k + 1) → (Fin k → Fin n) → Fin n)
    (hs : ∀ a : Fin (k + 1) → Fin n, Function.Injective a →
      M (A a) (fun j => a ((A a).succAbove j)) = a (A a)) :
    Function.Injective (observation A) := by
  intro a b h
  have hp : A a = A b := congrArg Prod.fst h
  have hv : faceUp a (A a) = faceUp b (A b) := by
    funext j
    exact congrArg (fun p : Fin (k + 1) × (Fin k ↪ Fin n) => p.2 j) h
  apply row_ext a b hp hv
  calc
    a (A a) = M (A a) (faceUp a (A a)) := (hs a a.injective).symm
    _ = M (A b) (faceUp b (A b)) := by rw [hv, hp]
    _ = b (A b) := hs b b.injective

private lemma too_many_rows (hn : 2 * k + 1 < n)
    (f : (Fin (k + 1) ↪ Fin n) → Fin (k + 1) × (Fin k ↪ Fin n))
    (hf : Function.Injective f) : False := by
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin] at h
  rw [Nat.descFactorial_succ] at h
  have hp : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  have hle : n - k ≤ k + 1 := Nat.le_of_mul_le_mul_right h hp
  omega

theorem main_proof :
    (∀ a : Fin 27 → Fin 52, Function.Injective a →
      magician (fun j : Fin 26 => a ((assistant a).succAbove j)) = some (a (assistant a))) ∧
    (∀ n k : ℕ, n ≤ 2 * k + 1 → ∀ a : Fin (k + 1) → Fin n, Function.Injective a →
      magician (fun j => a ((assistant a).succAbove j)) = some (a (assistant a))) ∧
    (∀ n k : ℕ, 2 * k + 1 < n →
      ¬ ∃ (A : (Fin (k + 1) → Fin n) → Fin (k + 1)) (M : Fin (k + 1) → (Fin k → Fin n) → Fin n),
        ∀ a : Fin (k + 1) → Fin n, Function.Injective a →
          M (A a) (fun j => a ((A a).succAbove j)) = a (A a)) := by
  refine ⟨trick_works 52 26 (by omega), trick_works, ?_⟩
  rintro n k hn ⟨A, M, hs⟩
  exact too_many_rows hn (observation A) (observation_injective A M hs)

end OMA.S_mo_504530_c2

theorem OMA.solution : type_of% @OMA.S_mo_504530_c2.main := OMA.S_mo_504530_c2.main_proof
