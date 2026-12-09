import OMAStatements.S_mo_219176

namespace ReflectionNormalizerProof

open Equiv
open OMA.S_mo_219176

private theorem displacement_apply {n : ℕ} (g : Perm (Fin n)) (i j : Fin n) :
    (g.permMatrix ℂ - 1) i j =
      (if g i = j then 1 else 0) - (if i = j then 1 else 0) := by
  simp only [Matrix.sub_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_some, Matrix.one_apply]

private theorem swap_rank_le_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((swap a b).permMatrix ℂ - 1).rank ≤ 1 := by
  let u : Fin n → ℂ := fun i => if i = a then 1 else if i = b then -1 else 0
  let v : Fin n → ℂ := fun i => if i = a then -1 else if i = b then 1 else 0
  have hmatrix : (swap a b).permMatrix ℂ - 1 = Matrix.vecMulVec u v := by
    apply Matrix.ext
    intro i j
    rw [displacement_apply, Matrix.vecMulVec_apply]
    by_cases hia : i = a
    · subst i
      rw [swap_apply_left]
      by_cases hja : j = a
      · subst j
        simp [u, v, hab.symm]
      · by_cases hjb : j = b
        · subst j
          simp [u, v, hab, hab.symm]
        · simp [u, v, hja, hjb, Ne.symm hja, Ne.symm hjb]
    · by_cases hib : i = b
      · subst i
        rw [swap_apply_right]
        by_cases hja : j = a
        · subst j
          simp [u, v, hab.symm]
        · by_cases hjb : j = b
          · subst j
            simp [u, v, hab, hab.symm]
          · simp [u, v, hab.symm, hja, hjb, Ne.symm hja, Ne.symm hjb]
      · rw [swap_apply_of_ne_of_ne hia hib]
        simp [u, hia, hib]
  rw [hmatrix]
  exact Matrix.rank_vecMulVec_le u v

private theorem swap_isRefl {n : ℕ} {a b : Fin n} (hab : a ≠ b) : IsRefl (swap a b) := by
  change ((swap a b).permMatrix ℂ - 1).rank = 1
  apply le_antisymm (swap_rank_le_one hab)
  have hmatrix : ((swap a b).permMatrix ℂ - 1).submatrix
      (fun _ : Unit => a) (fun _ : Unit => b) = (1 : Matrix Unit Unit ℂ) := by
    apply Matrix.ext
    intro i j
    cases i
    cases j
    simp only [Matrix.submatrix_apply, displacement_apply, swap_apply_left, if_pos rfl,
      if_neg hab, if_true, sub_zero, Matrix.one_apply_eq]
  have hle := Matrix.rank_submatrix_le ((swap a b).permMatrix ℂ - 1)
    (fun _ : Unit => a) (fun _ : Unit => b)
  rw [hmatrix, Matrix.rank_one, Fintype.card_unit] at hle
  exact hle

private theorem rank_ge_two_of_disjoint_images {n : ℕ} (g : Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) (ha : ¬ (g a = a ∨ g a = b)) (hb : ¬ (g b = a ∨ g b = b)) :
    2 ≤ (g.permMatrix ℂ - 1).rank := by
  let row : Bool → Fin n := fun
    | false => a
    | true => b
  have hrow : Function.Injective row := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl
  have hdisjoint (i j : Bool) : row i ≠ g (row j) := by
    cases i <;> cases j
    · exact fun h => ha (Or.inl h.symm)
    · exact fun h => hb (Or.inl h.symm)
    · exact fun h => ha (Or.inr h.symm)
    · exact fun h => hb (Or.inr h.symm)
  have hmatrix : (g.permMatrix ℂ - 1).submatrix row (fun j => g (row j)) =
      (1 : Matrix Bool Bool ℂ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.submatrix_apply, displacement_apply, Matrix.one_apply,
      if_neg (hdisjoint i j), sub_zero]
    by_cases hij : i = j
    · subst j
      simp only [if_pos rfl]
    · have hne : g (row i) ≠ g (row j) := fun h => hij (hrow (g.injective h))
      rw [if_neg hne, if_neg hij]
  have hle := Matrix.rank_submatrix_le (g.permMatrix ℂ - 1) row (fun j => g (row j))
  rw [hmatrix, Matrix.rank_one, Fintype.card_bool] at hle
  exact hle

private def pairStabilizer {α : Type*} (a b : α) : Subgroup (Perm α) where
  carrier := {g | ∀ x, (g x = a ∨ g x = b) ↔ (x = a ∨ x = b)}
  one_mem' := by
    intro x
    rfl
  mul_mem' {g h}
      (hg : ∀ x, (g x = a ∨ g x = b) ↔ (x = a ∨ x = b))
      (hh : ∀ x, (h x = a ∨ h x = b) ↔ (x = a ∨ x = b)) x :=
    (hg (h x)).trans (hh x)
  inv_mem' {g} (hg : ∀ x, (g x = a ∨ g x = b) ↔ (x = a ∨ x = b)) x := by
    change (g.symm x = a ∨ g.symm x = b) ↔ (x = a ∨ x = b)
    simpa only [Equiv.apply_symm_apply] using (hg (g.symm x)).symm

private theorem mem_pairStabilizer_iff {α : Type*} (a b : α) (g : Perm α) :
    g ∈ pairStabilizer a b ↔ ∀ x, (g x = a ∨ g x = b) ↔ (x = a ∨ x = b) :=
  Iff.rfl

private theorem mem_pairStabilizer_of_images {α : Type*} {a b : α} {g : Perm α}
    (hab : a ≠ b) (ha : g a = a ∨ g a = b) (hb : g b = a ∨ g b = b) :
    g ∈ pairStabilizer a b := by
  have hne : g a ≠ g b := fun h => hab (g.injective h)
  apply (mem_pairStabilizer_iff a b g).2
  intro x
  constructor
  · intro hx
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hne (ha.trans hb.symm)).elim
    · exact hx.imp (fun h => g.injective (h.trans ha.symm))
        (fun h => g.injective (h.trans hb.symm))
    · rcases hx with hx | hx
      · exact Or.inr (g.injective (hx.trans hb.symm))
      · exact Or.inl (g.injective (hx.trans ha.symm))
    · exact (hne (ha.trans hb.symm)).elim
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

private abbrev Points (m : ℕ) := Fin (m + 4)

private theorem point_zero_val (m : ℕ) : (0 : Points m).val = 0 := rfl

private theorem point_one_val (m : ℕ) : (1 : Points m).val = 1 := by
  change 1 % (m + 4) = 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem point_two_val (m : ℕ) : (2 : Points m).val = 2 := by
  change 2 % (m + 4) = 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem point_three_val (m : ℕ) : (3 : Points m).val = 3 := by
  change 3 % (m + 4) = 3
  exact Nat.mod_eq_of_lt (by omega)

private theorem zero_ne_one (m : ℕ) : (0 : Points m) ≠ 1 := by
  simp only [Ne, Fin.ext_iff, point_zero_val, point_one_val] <;> decide

private theorem zero_ne_two (m : ℕ) : (0 : Points m) ≠ 2 := by
  simp only [Ne, Fin.ext_iff, point_zero_val, point_two_val] <;> decide

private theorem zero_ne_three (m : ℕ) : (0 : Points m) ≠ 3 := by
  simp only [Ne, Fin.ext_iff, point_zero_val, point_three_val] <;> decide

private theorem one_ne_two (m : ℕ) : (1 : Points m) ≠ 2 := by
  simp only [Ne, Fin.ext_iff, point_one_val, point_two_val] <;> decide

private theorem one_ne_three (m : ℕ) : (1 : Points m) ≠ 3 := by
  simp only [Ne, Fin.ext_iff, point_one_val, point_three_val] <;> decide

private theorem two_ne_three (m : ℕ) : (2 : Points m) ≠ 3 := by
  simp only [Ne, Fin.ext_iff, point_two_val, point_three_val] <;> decide

private def generators (m : ℕ) : Set (Perm (Points m)) := {swap 0 1, swap 2 3}

private theorem mem_generators (m : ℕ) (g : Perm (Points m)) :
    g ∈ generators m ↔ g = swap 0 1 ∨ g = swap 2 3 := by
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem first_swap_mem (m : ℕ) : swap (0 : Points m) 1 ∈ H m := by
  change swap (0 : Points m) 1 ∈ Subgroup.closure (generators m)
  exact Subgroup.subset_closure ((mem_generators m _).2 (Or.inl rfl))

private theorem second_swap_mem (m : ℕ) : swap (2 : Points m) 3 ∈ H m := by
  change swap (2 : Points m) 3 ∈ Subgroup.closure (generators m)
  exact Subgroup.subset_closure ((mem_generators m _).2 (Or.inr rfl))

private theorem H_le_pairStabilizer (m : ℕ) : H m ≤ pairStabilizer (0 : Points m) 1 := by
  change Subgroup.closure (generators m) ≤ pairStabilizer (0 : Points m) 1
  refine (Subgroup.closure_le _).2 ?_
  intro g hg
  rcases (mem_generators m g).1 hg with rfl | rfl
  · exact mem_pairStabilizer_of_images (zero_ne_one m)
      (Or.inr (swap_apply_left _ _)) (Or.inl (swap_apply_right _ _))
  · exact mem_pairStabilizer_of_images (zero_ne_one m)
      (Or.inl (swap_apply_of_ne_of_ne (zero_ne_two m) (zero_ne_three m)))
      (Or.inr (swap_apply_of_ne_of_ne (one_ne_two m) (one_ne_three m)))

private def blockExchange (m : ℕ) : Perm (Points m) := swap 0 2 * swap 1 3

private theorem blockExchange_zero (m : ℕ) : blockExchange m 0 = 2 := by
  rw [blockExchange, Perm.mul_apply, swap_apply_of_ne_of_ne (zero_ne_one m) (zero_ne_three m),
    swap_apply_left]

private theorem blockExchange_one (m : ℕ) : blockExchange m 1 = 3 := by
  rw [blockExchange, Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne (zero_ne_three m).symm (two_ne_three m).symm]

private theorem blockExchange_two (m : ℕ) : blockExchange m 2 = 0 := by
  rw [blockExchange, Perm.mul_apply, swap_apply_of_ne_of_ne (one_ne_two m).symm (two_ne_three m),
    swap_apply_right]

private theorem blockExchange_three (m : ℕ) : blockExchange m 3 = 1 := by
  rw [blockExchange, Perm.mul_apply, swap_apply_right,
    swap_apply_of_ne_of_ne (zero_ne_one m).symm (one_ne_two m)]

private theorem blockExchange_mem_normalizer (m : ℕ) :
    blockExchange m ∈ Subgroup.normalizer (H m : Set (Perm (Points m))) := by
  have hfirst : MulAut.conj (blockExchange m) (swap 0 1) = swap 2 3 := by
    rw [MulAut.conj_apply, ← swap_apply_apply (blockExchange m) 0 1,
      blockExchange_zero, blockExchange_one]
  have hsecond : MulAut.conj (blockExchange m) (swap 2 3) = swap 0 1 := by
    rw [MulAut.conj_apply, ← swap_apply_apply (blockExchange m) 2 3,
      blockExchange_two, blockExchange_three]
  have hc : blockExchange m ∈ Subgroup.normalizer (generators m) := by
    apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
    rw [generators, Set.image_pair, hfirst, hsecond]
    exact Set.pair_comm _ _
  exact Subgroup.normalizer_le_normalizer_closure (generators m) hc

private theorem blockExchange_not_mem_pair (m : ℕ) :
    blockExchange m ∉ pairStabilizer (0 : Points m) 1 := by
  intro hc
  have h := ((mem_pairStabilizer_iff _ _ _).1 hc 0).2 (Or.inl rfl)
  rw [blockExchange_zero] at h
  exact h.elim (zero_ne_two m).symm (one_ne_two m).symm

private theorem normalizer_reflection_mem_pair (m : ℕ) {g : Perm (Points m)}
    (hg : g ∈ Subgroup.normalizer (H m : Set (Perm (Points m)))) (hr : IsRefl g) :
    g ∈ pairStabilizer (0 : Points m) 1 := by
  have hs : swap (g 0) (g 1) ∈ H m := by
    rw [swap_apply_apply g 0 1]
    exact ((Subgroup.mem_normalizer_iff (H := H m)).mp hg _).mp (first_swap_mem m)
  have hk := (mem_pairStabilizer_iff _ _ _).1 (H_le_pairStabilizer m hs) (g 0)
  rw [swap_apply_left] at hk
  by_cases hzero : g 0 = 0 ∨ g 0 = 1
  · exact mem_pairStabilizer_of_images (zero_ne_one m) hzero (hk.mpr hzero)
  · have hone : ¬ (g 1 = 0 ∨ g 1 = 1) := fun h => hzero (hk.mp h)
    have hrank := rank_ge_two_of_disjoint_images g (zero_ne_one m) hzero hone
    change (g.permMatrix ℂ - 1).rank = 1 at hr
    rw [hr] at hrank
    omega

private theorem full_group_generated (m : ℕ) :
    Subgroup.closure {g : Perm (Points m) | IsRefl g} = ⊤ := by
  apply le_antisymm le_top
  rw [← Equiv.Perm.closure_isSwap (α := Points m)]
  apply Subgroup.closure_mono
  intro g hg
  change g.IsSwap at hg
  change IsRefl g
  rcases hg with ⟨a, b, hab, rfl⟩
  exact swap_isRefl hab

private theorem H_generated (m : ℕ) :
    H m = Subgroup.closure {g | g ∈ H m ∧ IsRefl g} := by
  apply le_antisymm
  · change Subgroup.closure (generators m) ≤ _
    refine (Subgroup.closure_le _).2 ?_
    intro g hg
    rcases (mem_generators m g).1 hg with rfl | rfl
    · exact Subgroup.subset_closure ⟨first_swap_mem m, swap_isRefl (zero_ne_one m)⟩
    · exact Subgroup.subset_closure ⟨second_swap_mem m, swap_isRefl (two_ne_three m)⟩
  · exact (Subgroup.closure_le _).2 fun _ hg => hg.1

private theorem normalizer_not_generated (m : ℕ) :
    Subgroup.closure {g | g ∈ Subgroup.normalizer (H m : Set (Perm (Points m))) ∧ IsRefl g} ≠
      Subgroup.normalizer (H m : Set (Perm (Points m))) := by
  intro heq
  have hle :
      Subgroup.closure {g | g ∈ Subgroup.normalizer (H m : Set (Perm (Points m))) ∧ IsRefl g} ≤
        pairStabilizer (0 : Points m) 1 :=
    (Subgroup.closure_le _).2 fun _ hg => normalizer_reflection_mem_pair m hg.1 hg.2
  have hc := blockExchange_mem_normalizer m
  rw [← heq] at hc
  exact blockExchange_not_mem_pair m (hle hc)

theorem main_proof : ∀ m : ℕ,
    Subgroup.closure {g : Perm (Fin (m + 4)) | IsRefl g} = ⊤ ∧
    H m = Subgroup.closure {g | g ∈ H m ∧ IsRefl g} ∧
    Subgroup.closure {g | g ∈ Subgroup.normalizer (H m : Set (Perm (Fin (m + 4)))) ∧ IsRefl g} ≠ Subgroup.normalizer (H m : Set (Perm (Fin (m + 4)))) := by
  intro m
  exact ⟨full_group_generated m, H_generated m, normalizer_not_generated m⟩

end ReflectionNormalizerProof

theorem OMA.solution : type_of% @OMA.S_mo_219176.main := ReflectionNormalizerProof.main_proof
