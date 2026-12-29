import OMAStatements.S_mo_43201_c2

namespace OMA.S_mo_43201_c2

section Cochains

variable {G A : Type} {n : ℕ}

-- Fix the first argument, or insert a fixed argument in all positions with signs.
private def cut (f : (Fin (n + 1) → G) → A) (y : G) (t : Fin n → G) : A :=
  f (Fin.cons y t)

private lemma cut_apply (f : (Fin (n + 1) → G) → A) (y : G) (t : Fin n → G) :
    cut f y t = f (Fin.cons y t) := rfl

variable [AddCommGroup A]

private def ins (x : G) (f : (Fin (n + 1) → G) → A) (t : Fin n → G) : A :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • f (Fin.insertNth i x t)

private lemma ins_sub (x : G) (f g : (Fin (n + 1) → G) → A) (t : Fin n → G) :
    ins x (fun u => f u - g u) t = ins x f t - ins x g t := by
  simp only [ins, smul_sub, Finset.sum_sub_distrib]

private lemma ins_empty (x : G) (f : (Fin 1 → G) → A) (t : Fin 0 → G) :
    ins x f t = f (Fin.cons x t) := by
  rw [ins, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, Fin.insertNth_zero']

private lemma ins_cons (x : G) (f : (Fin (n + 2) → G) → A) (y : G) (t : Fin n → G) :
    ins x f (Fin.cons y t) =
      f (Fin.cons x (Fin.cons y t)) - ins x (cut f y) t := by
  unfold ins
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.insertNth_zero', Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, Fin.insertNth_succ_cons, Finset.sum_neg_distrib,
    sub_eq_add_neg, cut]

private lemma cut_ins (x : G) (f : (Fin (n + 2) → G) → A) (y : G) :
    cut (ins x f) y = fun t => cut (cut f x) y t - ins x (cut f y) t := by
  funext t
  exact ins_cons x f y t

variable [AddCommGroup G]

-- The part of the coboundary following the initial face, with its sign reversed.
private def bar (f : (Fin n → G) → A) (t : Fin (n + 1) → G) : A :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • f (Fin.contractNth j (· + ·) t)

private lemma cocycle_bar (f : (Fin n → G) → A) :
    IsCocycle f ↔ ∀ t : Fin (n + 1) → G, f (Fin.tail t) = bar f t := by
  simp only [IsCocycle, bar, Fin.tail, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
  exact Iff.rfl

private lemma bar_sub (f g : (Fin n → G) → A) (t : Fin (n + 1) → G) :
    bar (fun u => f u - g u) t = bar f t - bar g t := by
  simp only [bar, smul_sub, Finset.sum_sub_distrib]

private lemma bar_empty (f : (Fin 0 → G) → A) (y : G) (t : Fin 0 → G) :
    bar f (Fin.cons y t) = f t := by
  rw [bar, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

private lemma contract_first (y z : G) (t : Fin n → G) :
    Fin.contractNth (α := G) (0 : Fin (n + 2)) (· + ·) (Fin.cons y (Fin.cons z t)) =
      (Fin.cons (y + z) t : Fin (n + 1) → G) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [Fin.contractNth_apply_of_eq (0 : Fin (n + 2)) _ _ 0 rfl] <;>
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  | succ k =>
    rw [Fin.contractNth_apply_of_gt (0 : Fin (n + 2)) _ _ k.succ (Nat.succ_pos k.val)] <;>
      simp only [Fin.cons_succ]

private lemma contract_later (y : G) (u : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin.contractNth (α := G) j.succ (· + ·) (Fin.cons y u) =
      (Fin.cons y (Fin.contractNth j (· + ·) u) : Fin (n + 1) → G) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    rw [Fin.contractNth_apply_of_lt j.succ _ _ 0 (Nat.succ_pos j.val)] <;>
      simp only [Fin.castSucc_zero, Fin.cons_zero]
  | succ k =>
    rw [Fin.cons_succ]
    rcases lt_trichotomy k.val j.val with h | h | h
    · rw [Fin.contractNth_apply_of_lt j.succ _ _ k.succ (Nat.succ_lt_succ h),
          Fin.contractNth_apply_of_lt j _ _ k h, Fin.castSucc_succ, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_eq j.succ _ _ k.succ (congrArg Nat.succ h),
          Fin.contractNth_apply_of_eq j _ _ k h, Fin.castSucc_succ,
          Fin.cons_succ, Fin.cons_succ]
    · rw [Fin.contractNth_apply_of_gt j.succ _ _ k.succ (Nat.succ_lt_succ h),
          Fin.contractNth_apply_of_gt j _ _ k h, Fin.cons_succ]

private lemma bar_cons (f : (Fin (n + 1) → G) → A) (y z : G) (t : Fin n → G) :
    bar f (Fin.cons y (Fin.cons z t)) =
      f (Fin.cons (y + z) t) - bar (cut f y) (Fin.cons z t) := by
  unfold bar
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, contract_first, Fin.val_succ,
    pow_succ, mul_neg_one, neg_smul, contract_later, Finset.sum_neg_distrib,
    sub_eq_add_neg, cut]

private lemma cut_cut_bar (f : (Fin (n + 1) → G) → A) (y z : G) :
    cut (cut (bar f) y) z = fun t => cut f (y + z) t - cut (bar (cut f y)) z t := by
  funext t
  exact bar_cons f y z t

private lemma cancel_step (a b c d e r s : A) :
    a - (b - c) - (a - d - (e - r)) + (b - e - (c - s)) = d - r + s := by
  abel

-- The two contractions merging x and y agree by commutativity.
-- The remaining terms reduce the identity to the cochain with y fixed.
private lemma homotopy_step (x : G) (f : (Fin (n + 2) → G) → A) (y z : G)
    (t : Fin n → G) :
    ins x (bar f) (Fin.cons y (Fin.cons z t)) + bar (ins x f) (Fin.cons y (Fin.cons z t)) =
      ins x (bar (cut f y)) (Fin.cons z t) + bar (ins x (cut f y)) (Fin.cons z t) := by
  rw [ins_cons x (bar f) y, bar_cons f x y, bar_cons (cut f x) y z]
  rw [ins_cons x (cut (bar f) y) z, cut_apply (bar f) y, bar_cons f y x,
    cut_cut_bar f y z, ins_sub]
  rw [bar_cons (ins x f) y z, ins_cons x f (y + z), cut_ins x f y, bar_sub]
  rw [ins_cons x (bar (cut f y)) z, add_comm x y, cut_apply f x]
  exact cancel_step _ _ _ _ _ _ _

private lemma homotopy (x : G) (f : (Fin (n + 1) → G) → A) (u : Fin (n + 1) → G) :
    ins x (bar f) u + bar (ins x f) u = f u := by
  induction n with
  | zero =>
    obtain ⟨y, t, rfl⟩ := Fin.exists_cons u
    simp only [ins_cons, bar_cons, ins_empty, bar_empty, cut_apply]
    rw [add_comm x y]
    abel
  | succ n ih =>
    obtain ⟨y, v, rfl⟩ := Fin.exists_cons u
    obtain ⟨z, t, rfl⟩ := Fin.exists_cons v
    rw [homotopy_step, ih (cut f y) (Fin.cons z t), cut_apply]

private lemma ins_cocycle (x : G) (f : (Fin (n + 1) → G) → A) (hf : IsCocycle f) :
    IsCocycle (ins x f) := by
  have hb := (cocycle_bar f).mp hf
  apply (cocycle_bar _).mpr
  intro u
  obtain ⟨y, t, rfl⟩ := Fin.exists_cons u
  have hy : cut (bar f) y = f := by
    funext v
    rw [cut_apply, ← hb, Fin.tail_cons]
  have h := homotopy x f (Fin.cons y t)
  rw [ins_cons, hy, ← hb, Fin.tail_cons] at h
  rw [Fin.tail_cons]
  exact add_left_cancel ((sub_add_cancel (f (Fin.cons y t)) (ins x f t)).trans h.symm)

private lemma unary_add (f : (Fin 1 → G) → A) (hf : IsCocycle f) (a b : G) (t : Fin 0 → G) :
    f (Fin.cons (a + b) t) = f (Fin.cons a t) + f (Fin.cons b t) := by
  have h := (cocycle_bar f).mp hf (Fin.cons a (Fin.cons b t))
  rw [Fin.tail_cons, bar_cons, bar_empty, cut_apply] at h
  exact (eq_sub_iff_add_eq.mp h).symm.trans (add_comm _ _)

end Cochains

section Permutations

open Equiv

variable {G A : Type} [AddCommGroup A] {n : ℕ}

-- First permute the tail, then move the first entry to the prescribed position.
private def positionPerm (p : Fin (n + 1) × Perm (Fin n)) : Perm (Fin (n + 1)) :=
  Perm.decomposeFin.symm (0, p.2) * p.1.cycleRange

private lemma position_zero (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    positionPerm (i, σ) i = 0 := by
  change (Perm.decomposeFin.symm (0, σ) * i.cycleRange) i = 0
  rw [Perm.mul_apply, Fin.cycleRange_self, Perm.decomposeFin_symm_apply_zero]

private lemma position_injective :
    Function.Injective (positionPerm (n := n)) := by
  rintro ⟨i, σ⟩ ⟨j, τ⟩ h
  have hij : i = j := by
    apply (positionPerm (i, σ)).injective
    rw [position_zero, h, position_zero]
  subst j
  change Perm.decomposeFin.symm (0, σ) * i.cycleRange =
    Perm.decomposeFin.symm (0, τ) * i.cycleRange at h
  have he := (Perm.decomposeFin (n := n)).symm.injective (mul_right_cancel h)
  have hστ : σ = τ := congrArg Prod.snd he
  rw [hστ]

private lemma position_sum (u : Perm (Fin (n + 1)) → A) :
    (∑ ρ, u ρ) =
      ∑ σ : Perm (Fin n), ∑ i : Fin (n + 1), u (positionPerm (i, σ)) := by
  have hb : Function.Bijective (positionPerm (n := n)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨position_injective, Fintype.card_congr (Perm.decomposeFin (n := n)).symm⟩
  rw [← Function.Bijective.sum_comp hb u, Fintype.sum_prod_type_right]

private lemma position_sign (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    (Perm.sign (positionPerm (i, σ)) : ℤ) = (Perm.sign σ : ℤ) * (-1 : ℤ) ^ i.val := by
  change (Perm.sign (Perm.decomposeFin.symm (0, σ) * i.cycleRange) : ℤ) = _
  rw [Perm.sign_mul, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, Fin.sign_cycleRange,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_neg_one]

private lemma permute_tail (x : G) (t : Fin n → G) (σ : Perm (Fin n)) :
    (Fin.cons x t : Fin (n + 1) → G) ∘ Perm.decomposeFin.symm (0, σ) =
      Fin.cons x (t ∘ σ) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Function.comp_apply, Perm.decomposeFin_symm_apply_zero, Fin.cons_zero]
  | succ k =>
    simp only [Function.comp_apply, Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply, Fin.cons_succ]

private lemma position_tuple (x : G) (t : Fin n → G) (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    (Fin.cons x t : Fin (n + 1) → G) ∘ positionPerm (i, σ) =
      Fin.insertNth i x (t ∘ σ) := by
  change (Fin.cons x t : Fin (n + 1) → G) ∘
    (Perm.decomposeFin.symm (0, σ) * i.cycleRange) = _
  rw [Perm.coe_mul, ← Function.comp_assoc, permute_tail, Fin.cons_comp_cycleRange]

private lemma skew_cons (f : (Fin (n + 1) → G) → A) (x : G) (t : Fin n → G) :
    skew f (Fin.cons x t) = skew (ins x f) t := by
  unfold skew
  rw [position_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [ins, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [position_sign, position_tuple, mul_smul]

private lemma skew_one (f : (Fin 1 → G) → A) (g : Fin 1 → G) :
    skew f g = f g := by
  rw [skew, Fintype.sum_subsingleton _ (1 : Perm (Fin 1)), Perm.sign_one,
    Units.val_one, one_smul, Perm.coe_one, Function.comp_id]

private lemma skew_two (f : (Fin 2 → G) → A) (a b : G) :
    skew f ![a, b] = f ![a, b] - f ![b, a] := by
  simp only [Matrix.vecCons]
  rw [skew_cons, skew_one, ins_cons, ins_empty, cut_apply]

-- Keeping the sign on the left makes the iteration formula termwise.
private lemma skew_signed (f : (Fin n → G) → A) (g : Fin n → G) (σ : Perm (Fin n)) :
    (Perm.sign σ : ℤ) • skew f (g ∘ σ) = skew f g := by
  unfold skew
  rw [Finset.smul_sum]
  refine Fintype.sum_bijective _ (Group.mulLeft_bijective σ) _ _ ?_
  intro τ
  rw [Perm.sign_mul, Units.val_mul, mul_smul, Perm.coe_mul, Function.comp_assoc]

private lemma skew_iterate (f : (Fin n → G) → A) (g : Fin n → G) :
    skew (skew f) g = n.factorial • skew f g := by
  change (∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • skew f (g ∘ σ)) = _
  simp only [skew_signed, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

-- Pair distinct summands so that no cancellation of a factor of two is needed.
private lemma skew_repeated (f : (Fin n → G) → A) (g : Fin n → G) (i j : Fin n)
    (hij : i ≠ j) (h : g i = g j) : skew f g = 0 := by
  have hg : g ∘ Equiv.swap i j = g := funext (Equiv.apply_swap_eq_self h)
  unfold skew
  refine Finset.sum_ninvolution (fun σ => Equiv.swap i j * σ) ?_ ?_
    (fun _ => Finset.mem_univ _) (Equiv.swap_mul_self_mul i j)
  · intro σ
    rw [Perm.sign_mul, Perm.sign_swap hij, Units.val_mul, Units.coe_neg_one, neg_one_mul,
      neg_smul, Perm.coe_mul, ← Function.comp_assoc, hg, add_neg_cancel]
  · intro σ _ he
    exact hij (Equiv.swap_mul_eq_iff.mp he)

private lemma skew_update_swap (f : (Fin n → G) → A) (g : Fin n → G) (i j : Fin n) (a : G) :
    skew f (Function.update g i a) =
      (Perm.sign (Equiv.swap i j) : ℤ) •
        skew f (Function.update (g ∘ Equiv.swap i j) j a) := by
  rw [← skew_signed f (Function.update g i a) (Equiv.swap i j),
    Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]

end Permutations

section Additivity

variable {G A : Type} [AddCommGroup G] [AddCommGroup A] {n : ℕ}

private def SeparatelyAdditive (F : (Fin n → G) → A) : Prop :=
  ∀ (g : Fin n → G) (i : Fin n) (a b : G),
    F (Function.update g i (a + b)) = F (Function.update g i a) + F (Function.update g i b)

private lemma additive_one (f : (Fin 1 → G) → A) (hf : IsCocycle f) :
    SeparatelyAdditive (skew f) := by
  intro g i a b
  obtain ⟨y, t, rfl⟩ := Fin.exists_cons g
  rw [Fin.eq_zero i]
  simp only [Fin.update_cons_zero, skew_one]
  exact unary_add f hf a b t

private lemma additive_tail (f : (Fin (n + 2) → G) → A)
    (h : ∀ x : G, SeparatelyAdditive (skew (ins x f)))
    (g : Fin (n + 2) → G) (i : Fin (n + 1)) (a b : G) :
    skew f (Function.update g i.succ (a + b)) =
      skew f (Function.update g i.succ a) + skew f (Function.update g i.succ b) := by
  obtain ⟨y, t, rfl⟩ := Fin.exists_cons g
  simp only [← Fin.cons_update, skew_cons]
  exact h y t i a b

-- In degree at least two any desired coordinate can be put in the tail.
private lemma additive_step (f : (Fin (n + 2) → G) → A)
    (h : ∀ x : G, SeparatelyAdditive (skew (ins x f))) :
    SeparatelyAdditive (skew f) := by
  intro g i a b
  let j : Fin (n + 1) := 0
  rw [skew_update_swap f g i j.succ (a + b), skew_update_swap f g i j.succ a,
    skew_update_swap f g i j.succ b, additive_tail f h, smul_add]

private lemma additive_positive (f : (Fin (n + 1) → G) → A) (hf : IsCocycle f) :
    SeparatelyAdditive (skew f) := by
  induction n with
  | zero => exact additive_one f hf
  | succ n ih =>
    apply additive_step f
    intro x
    exact ih (ins x f) (ins_cocycle x f hf)

private lemma skew_additive (f : (Fin n → G) → A) (hf : IsCocycle f) :
    SeparatelyAdditive (skew f) := by
  cases n with
  | zero =>
    intro g i
    exact Fin.elim0 i
  | succ n => exact additive_positive f hf

end Additivity

theorem main_proof : ∀ (G A : Type) [AddCommGroup G] [AddCommGroup A],
    (∀ (f : (Fin 2 → G) → A) (a b : G), skew f ![a, b] = f ![a, b] - f ![b, a]) ∧
    ∀ (n : ℕ) (f : (Fin n → G) → A), IsCocycle f →
      (∀ (g : Fin n → G) (i : Fin n) (a b : G),
        skew f (Function.update g i (a + b)) =
          skew f (Function.update g i a) + skew f (Function.update g i b)) ∧
      (∀ (g : Fin n → G) (i j : Fin n), i ≠ j → g i = g j → skew f g = 0) ∧
      (∀ g : Fin n → G, skew (skew f) g = n.factorial • skew f g) := by
  intro G A instG instA
  refine ⟨skew_two, ?_⟩
  intro n f hf
  exact ⟨skew_additive f hf, skew_repeated f, skew_iterate f⟩

end OMA.S_mo_43201_c2

theorem OMA.solution : type_of% @OMA.S_mo_43201_c2.main := OMA.S_mo_43201_c2.main_proof
