import OMAStatements.S_mo_144020
import Mathlib

namespace Sol144
open OMA.S_mo_144020

theorem kd_def {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M] (x : Fin c → D)
    (ω : KoszulChain c M) : koszulDiff x ω = fun s => ∑ i, x i • koszulContr i ω s := rfl

theorem kL_def {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M] (θ : D)
    (A : Fin c → Fin c → D) (ω : KoszulChain c M) : koszulLieLift θ A ω =
      fun s => θ • ω s + ∑ j : Fin c, ∑ k : Fin c, A j k • koszulWedge k (koszulContr j ω) s := rfl

theorem kM_def {c : ℕ} {M N : Type*} (f : M → N) (ω : KoszulChain c M) :
    koszulMap f ω = fun s => f (ω s) := rfl

theorem kN_def {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M] (ξ : Fin c → D)
    (ω : KoszulChain c M) : koszulNullHomotopy ξ ω =
      fun s => ∑ k : Fin c, koszulWedge k (koszulMap (fun m => ξ k • m) ω) s := rfl

theorem sgn_sq {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i s * koszulSign i s = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem sgn_insert {c : ℕ} {j : Fin c} {s : Finset (Fin c)} (hj : j ∉ s) (i : Fin c) :
    koszulSign i (insert j s) = (if j < i then -1 else 1) * koszulSign i s := by
  unfold koszulSign
  rw [Finset.filter_insert]
  by_cases h : j < i
  · rw [if_pos h, if_pos h,
      Finset.card_insert_of_notMem (fun hm => hj (Finset.mem_filter.mp hm).1), pow_succ]
    ring
  · rw [if_neg h, if_neg h, one_mul]

theorem sgn_insert_self {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i (insert i s) = koszulSign i s := by
  unfold koszulSign
  rw [Finset.filter_insert, if_neg (lt_irrefl i)]

theorem sgn_erase_self {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i (s.erase i) = koszulSign i s := by
  unfold koszulSign
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  intro h
  exact lt_irrefl i (Finset.mem_filter.mp h).2

theorem sgn_erase {c : ℕ} {j : Fin c} {s : Finset (Fin c)} (hj : j ∈ s) (i : Fin c) :
    koszulSign i s = (if j < i then -1 else 1) * koszulSign i (s.erase j) := by
  conv_lhs => rw [← Finset.insert_erase hj]
  exact sgn_insert (Finset.notMem_erase j s) i

theorem sgn_min {c : ℕ} {i : Fin c} {s : Finset (Fin c)} (h : ∀ y ∈ s, ¬ y < i) :
    koszulSign i s = 1 := by
  unfold koszulSign
  rw [Finset.filter_false_of_mem h, Finset.card_empty, pow_zero]

theorem S3 {M : Type*} [AddCommMonoid M] {n : ℕ} (F : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ d, F a b d = ∑ b, ∑ d, ∑ a, F a b d := by
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

theorem anti_sum {M : Type*} [AddCommGroup M] {n : ℕ} (F : Fin n → Fin n → M)
    (h : ∀ i j, F i j + F j i = 0) (h0 : ∀ i, F i i = 0) : ∑ i, ∑ j, F i j = 0 := by
  have e : ∀ i j, F i j = (if i < j then F i j else 0) - (if j < i then F j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_pos hij, if_neg (lt_asymm hij), sub_zero]
    · subst hij
      rw [if_neg (lt_irrefl _), sub_zero, h0]
    · rw [if_neg (lt_asymm hij), if_pos hij, zero_sub, eq_neg_iff_add_eq_zero, h i j]
  calc ∑ i, ∑ j, F i j
      = ∑ i, ∑ j, ((if i < j then F i j else 0) - (if j < i then F j i else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e i j))
    _ = 0 := by
        simp only [Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr Finset.sum_comm

section Lin
variable {c : ℕ} {M : Type*} [AddCommGroup M]

theorem C_add (i : Fin c) (f g : KoszulChain c M) :
    koszulContr i (fun t => f t + g t) = fun t => koszulContr i f t + koszulContr i g t := by
  funext s
  simp only [koszulContr]
  split_ifs
  · simp
  · rw [smul_add]

theorem C_neg (i : Fin c) (f : KoszulChain c M) :
    koszulContr i (fun t => - f t) = fun t => - koszulContr i f t := by
  funext s
  simp only [koszulContr]
  split_ifs
  · simp
  · rw [smul_neg]

theorem C_sum {ι : Type*} (T : Finset ι) (i : Fin c) (F : ι → KoszulChain c M) :
    koszulContr i (fun t => ∑ j ∈ T, F j t) = fun t => ∑ j ∈ T, koszulContr i (F j) t := by
  funext s
  simp only [koszulContr]
  split_ifs
  · simp
  · rw [Finset.smul_sum]

theorem C_smul {D : Type*} [Ring D] [Module D M] (i : Fin c) (a : D) (f : KoszulChain c M) :
    koszulContr i (fun t => a • f t) = fun t => a • koszulContr i f t := by
  funext s
  simp only [koszulContr]
  split_ifs
  · simp
  · rw [smul_comm]

theorem C_smulr {R : Type*} [Ring R] [Module R M] (i : Fin c) (f : KoszulChain c R) (m : M) :
    koszulContr i (fun t => f t • m) = fun t => koszulContr i f t • m := by
  funext s
  simp only [koszulContr]
  split_ifs
  · simp
  · rw [smul_assoc]

theorem C_mul {R : Type*} [Ring R] (i : Fin c) (a b : R) (f : KoszulChain c R) :
    koszulContr i (fun t => a * f t * b) = fun t => a * koszulContr i f t * b := by
  funext s
  simp only [koszulContr]
  split_ifs
  · simp
  · rw [mul_smul_comm, smul_mul_assoc]

theorem W_add (k : Fin c) (f g : KoszulChain c M) :
    koszulWedge k (fun t => f t + g t) = fun t => koszulWedge k f t + koszulWedge k g t := by
  funext s
  simp only [koszulWedge]
  split_ifs
  · rw [smul_add]
  · simp

theorem W_neg (k : Fin c) (f : KoszulChain c M) :
    koszulWedge k (fun t => - f t) = fun t => - koszulWedge k f t := by
  funext s
  simp only [koszulWedge]
  split_ifs
  · rw [smul_neg]
  · simp

theorem W_sum {ι : Type*} (T : Finset ι) (k : Fin c) (F : ι → KoszulChain c M) :
    koszulWedge k (fun t => ∑ j ∈ T, F j t) = fun t => ∑ j ∈ T, koszulWedge k (F j) t := by
  funext s
  simp only [koszulWedge]
  split_ifs
  · rw [Finset.smul_sum]
  · simp

theorem W_smul {D : Type*} [Ring D] [Module D M] (k : Fin c) (a : D) (f : KoszulChain c M) :
    koszulWedge k (fun t => a • f t) = fun t => a • koszulWedge k f t := by
  funext s
  simp only [koszulWedge]
  split_ifs
  · rw [smul_comm]
  · simp

theorem CC (i j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr j ω) s = - koszulContr j (koszulContr i ω) s := by
  simp only [koszulContr]
  by_cases hi : i ∈ s
  · simp [hi]
  by_cases hj : j ∈ s
  · simp [hi, hj]
  by_cases hij : i = j
  · subst j
    simp
  have h1 : j ∉ insert i s := by
    rw [Finset.mem_insert]
    push_neg
    exact ⟨Ne.symm hij, hj⟩
  have h2 : i ∉ insert j s := by
    rw [Finset.mem_insert]
    push_neg
    exact ⟨hij, hi⟩
  rw [if_neg hi, if_neg hj, if_neg h1, if_neg h2, sgn_insert hi j, sgn_insert hj i,
    Finset.insert_comm j i s, smul_smul, smul_smul, ← neg_smul]
  congr 1
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg (lt_asymm h)]
    ring
  · have h' : j < i := h
    rw [if_neg (lt_asymm h'), if_pos h']
    ring

theorem CCself (i : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr i ω) s = 0 := by
  simp [koszulContr]

theorem CE (i k : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulWedge k ω) s + koszulWedge k (koszulContr i ω) s =
      if i = k then ω s else 0 := by
  simp only [koszulContr, koszulWedge]
  by_cases hik : i = k
  · subst k
    rw [if_pos rfl]
    by_cases hi : i ∈ s
    · rw [if_pos hi, if_pos hi, if_neg (Finset.notMem_erase i s), sgn_erase_self,
        Finset.insert_erase hi, smul_smul, sgn_sq, one_smul, zero_add]
    · rw [if_neg hi, if_neg hi, if_pos (Finset.mem_insert_self i s), sgn_insert_self,
        Finset.erase_insert hi, smul_smul, sgn_sq, one_smul, add_zero]
  · rw [if_neg hik]
    by_cases hi : i ∈ s
    · have h2 : i ∈ s.erase k := Finset.mem_erase.mpr ⟨hik, hi⟩
      simp [hi, h2]
    by_cases hk : k ∈ s
    · have h1 : k ∈ insert i s := Finset.mem_insert_of_mem hk
      have h2 : i ∉ s.erase k := fun h => hi (Finset.mem_of_mem_erase h)
      rw [if_neg hi, if_pos h1, if_pos hk, if_neg h2, sgn_insert hi k,
        Finset.erase_insert_of_ne hik, sgn_erase hk i, smul_smul, smul_smul, ← add_smul]
      have e : ((if k < i then -1 else 1) * koszulSign i (s.erase k)) *
          ((if i < k then -1 else 1) * koszulSign k s) +
          koszulSign k s * koszulSign i (s.erase k) = 0 := by
        rcases lt_or_gt_of_ne hik with h | h
        · rw [if_neg (lt_asymm h), if_pos h]
          ring
        · have h' : k < i := h
          rw [if_pos h', if_neg (lt_asymm h')]
          ring
      rw [e, zero_smul]
    · have h1 : k ∉ insert i s := by
        rw [Finset.mem_insert]
        push_neg
        exact ⟨Ne.symm hik, hk⟩
      simp [hi, hk, h1]

end Lin

section P1
variable {c : ℕ} {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]

theorem dd (x : Fin c → D) (hx : ∀ i j, x i * x j = x j * x i) (ω : KoszulChain c M) :
    koszulDiff x (koszulDiff x ω) = 0 := by
  funext s
  simp only [kd_def, C_sum, C_smul, Finset.smul_sum, smul_smul, Pi.zero_apply]
  refine anti_sum (fun i j => (x i * x j) • koszulContr i (koszulContr j ω) s) ?_ ?_
  · intro i j
    rw [hx j i, ← smul_add, CC i j ω s, neg_add_cancel, smul_zero]
  · intro i
    rw [CCself, smul_zero]

theorem d_homog (x : Fin c → D) (q : ℕ) (ω : KoszulChain c M) (h : IsHomog (q + 1) ω) :
    IsHomog q (koszulDiff x ω) := by
  intro s hs
  simp only [koszulDiff, koszulContr]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hi : i ∈ s
  · rw [if_pos hi, smul_zero]
  · rw [if_neg hi, h (insert i s) (by rw [Finset.card_insert_of_notMem hi]; omega),
      smul_zero, smul_zero]

theorem d_wedge (x : Fin c → D) (j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulWedge j ω) s + koszulWedge j (koszulDiff x ω) s = x j • ω s := by
  simp only [kd_def, W_sum, W_smul]
  rw [← Finset.sum_add_distrib]
  simp only [← smul_add, CE]
  simp

theorem L_homog (θ : D) (A : Fin c → Fin c → D) (q : ℕ) (ω : KoszulChain c M)
    (h : IsHomog q ω) : IsHomog q (koszulLieLift θ A ω) := by
  intro s hs
  simp only [koszulLieLift, koszulWedge, koszulContr]
  rw [h s hs, smul_zero, zero_add]
  refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    by_cases hj : j ∈ s.erase k
    · rw [if_pos hj, smul_zero, smul_zero]
    · have hc : (insert j (s.erase k)).card ≠ q := by
        rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk]
        have := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      rw [if_neg hj, h _ hc, smul_zero, smul_zero, smul_zero]
  · rw [if_neg hk, smul_zero]

theorem dL (x : Fin c → D) (θ : D) (A : Fin c → Fin c → D)
    (hθ : ∀ j, θ * x j - x j * θ = ∑ k, x k * A j k)
    (hA : ∀ i j k, x i * A j k = A j k * x i) (ω : KoszulChain c M) :
    koszulDiff x (koszulLieLift θ A ω) = koszulLieLift θ A (koszulDiff x ω) := by
  funext s
  have hU : ∀ i j k, koszulWedge k (koszulContr j (koszulContr i ω)) s =
      koszulContr i (koszulWedge k (koszulContr j ω)) s -
        (if i = k then koszulContr j ω s else 0) := by
    intro i j k
    have e1 : koszulContr j (koszulContr i ω) = fun t => - koszulContr i (koszulContr j ω) t := by
      funext t
      exact CC j i ω t
    simp only [e1, W_neg]
    rw [← CE i k (koszulContr j ω) s]
    abel
  have eP : ∑ i, (θ * x i) • koszulContr i ω s =
      ∑ i, (x i * θ) • koszulContr i ω s + ∑ i, ∑ k, (A i k * x k) • koszulContr i ω s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : θ * x i = x i * θ + ∑ k, A i k * x k := by
      rw [← sub_eq_iff_eq_add', hθ i]
      exact Finset.sum_congr rfl (fun k _ => hA k i k)
    rw [e, add_smul, Finset.sum_smul]
  have eQ : ∑ i, ∑ j, ∑ k, (x i * A j k) • koszulContr i (koszulWedge k (koszulContr j ω)) s =
      ∑ j, ∑ k, ∑ i, (A j k * x i) • koszulContr i (koszulWedge k (koszulContr j ω)) s := by
    refine (S3 _).trans ?_
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun i _ => ?_)))
    rw [hA]
  simp only [kd_def, kL_def, C_add, C_smul, C_sum, W_sum, W_smul, hU]
  simp only [smul_add, smul_sub, Finset.smul_sum, smul_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [eP, eQ]
  abel

theorem L_leib (θ : D) (A : Fin c → Fin c → D) (f : D) (ω : KoszulChain c M)
    (s : Finset (Fin c)) (hf : ∀ j k, A j k * f = f * A j k) :
    koszulLieLift θ A (koszulMap (fun m => f • m) ω) s =
      f • koszulLieLift θ A ω s + (θ * f - f * θ) • ω s := by
  simp only [kL_def, kM_def, C_smul, W_smul, smul_add, Finset.smul_sum, smul_smul,
    hf, sub_smul]
  abel

theorem L_scale (θ f : D) (A : Fin c → Fin c → D) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulLieLift (f * θ) (fun j k => f * A j k) ω s = f • koszulLieLift θ A ω s := by
  simp only [kL_def, smul_add, Finset.smul_sum, smul_smul]

theorem null_htpy (x ξ : Fin c → D) (B : Fin c → Fin c → D)
    (hB : ∀ j k, ξ k * x j - x j * ξ k = B j k) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulNullHomotopy ξ ω) s + koszulNullHomotopy ξ (koszulDiff x ω) s =
      koszulLieLift (∑ k, x k * ξ k) B ω s := by
  have hT : ∀ i k, koszulContr i (koszulWedge k ω) s =
      (if i = k then ω s else 0) - koszulWedge k (koszulContr i ω) s := by
    intro i k
    rw [← CE i k ω s]
    abel
  have eS : ∑ k, ∑ i, (ξ k * x i) • koszulWedge k (koszulContr i ω) s =
      ∑ i, ∑ k, (ξ k * x i) • koszulWedge k (koszulContr i ω) s := Finset.sum_comm
  simp only [kd_def, kN_def, kL_def, kM_def, C_sum, C_smul, W_sum,
    W_smul, hT, ← hB]
  simp only [smul_sub, sub_smul, Finset.smul_sum, Finset.sum_smul, smul_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [eS]
  abel

end P1

section PBW
variable {c : ℕ} {B : Type*} [AddCommGroup B]

theorem dP_eval (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ) :
    pbwKoszulDiff ω s β = ∑ i, if 0 < β i then
      (if i ∈ s then 0 else koszulSign i s • ω (insert i s) (Function.update β i (β i - 1)))
      else 0 := by
  simp only [pbwKoszulDiff, pbwShift, koszulContr]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

theorem dP_zero_beta (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) :
    pbwKoszulDiff ω s 0 = 0 := by
  simp [pbwKoszulDiff, pbwShift]

theorem H_of_zero (s : Finset (Fin c)) (β : Fin c → ℕ) :
    pbwHomotopy (0 : KoszulChain c ((Fin c → ℕ) → B)) s β = 0 := by
  simp only [pbwHomotopy]
  split_ifs <;> simp

theorem H_pos (ω : KoszulChain c ((Fin c → ℕ) → B)) (t : Finset (Fin c)) (β : Fin c → ℕ)
    (m : Fin c) (hm : m ∈ t) (hmin : ∀ y ∈ t, m ≤ y) (hβ : ∀ l, l < m → β l = 0) :
    pbwHomotopy ω t β = ω (t.erase m) (Function.update β m (β m + 1)) := by
  have ht : t.Nonempty := ⟨m, hm⟩
  have e : t.min' ht = m := le_antisymm (Finset.min'_le t m hm) (Finset.le_min' t ht m hmin)
  simp only [pbwHomotopy, dif_pos ht]
  rw [e, if_pos hβ]

theorem H_zero (ω : KoszulChain c ((Fin c → ℕ) → B)) (t : Finset (Fin c)) (β : Fin c → ℕ)
    (l : Fin c) (hl : β l ≠ 0) (hlt : ∀ y ∈ t, l < y) : pbwHomotopy ω t β = 0 := by
  simp only [pbwHomotopy]
  by_cases ht : t.Nonempty
  · rw [dif_pos ht, if_neg]
    intro h
    exact hl (h l ((Finset.lt_min'_iff t ht).mpr hlt))
  · rw [dif_neg ht]

theorem H_homog (ω : KoszulChain c ((Fin c → ℕ) → B)) (k : ℕ) (h : IsHomog k ω) :
    IsHomog (k + 1) (pbwHomotopy ω) := by
  intro s hs
  funext β
  simp only [pbwHomotopy, Pi.zero_apply]
  by_cases ht : s.Nonempty
  · rw [dif_pos ht]
    by_cases h2 : ∀ i, i < s.min' ht → β i = 0
    · have hc : (s.erase (s.min' ht)).card ≠ k := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem s ht)]
        have := Finset.card_pos.mpr ht
        omega
      rw [if_pos h2, h _ hc, Pi.zero_apply]
    · rw [if_neg h2]
  · rw [dif_neg ht]

theorem dP_homog0 (ω : KoszulChain c ((Fin c → ℕ) → B)) (h : IsHomog 0 ω) :
    pbwKoszulDiff ω = 0 := by
  funext s β
  have hz : ∀ i, ω (insert i s) = 0 := fun i =>
    h _ (Finset.card_pos.mpr (Finset.insert_nonempty i s)).ne'
  rw [dP_eval]
  simp [hz]

theorem pbw_main (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ)
    (hsb : s ≠ ∅ ∨ β ≠ 0) :
    pbwKoszulDiff (pbwHomotopy ω) s β + pbwHomotopy (pbwKoszulDiff ω) s β = ω s β := by
  by_cases hcase : ∃ m ∈ s, (∀ y ∈ s, m ≤ y) ∧ (∀ l, l < m → β l = 0)
  · obtain ⟨m, hm, hmin, hβ⟩ := hcase
    rw [H_pos (pbwKoszulDiff ω) s β m hm hmin hβ, dP_eval, dP_eval, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single m]
    · simp only [if_pos hm, ite_self, zero_add]
      rw [Function.update_self, if_pos (by omega : 0 < β m + 1),
        if_neg (Finset.notMem_erase m s), sgn_erase_self,
        sgn_min (fun y hy => not_lt.mpr (hmin y hy)), one_smul, Finset.insert_erase hm,
        Function.update_idem, Nat.add_sub_cancel, Function.update_eq_self]
    · intro i _ him
      by_cases his : i ∈ s
      · have his' : i ∈ s.erase m := Finset.mem_erase.mpr ⟨him, his⟩
        simp only [if_pos his, if_pos his', ite_self, add_zero]
      · by_cases hβi : 0 < β i
        · have hmi : m < i := lt_of_le_of_ne
            (not_lt.mp (fun h => (Nat.pos_iff_ne_zero.mp hβi) (hβ i h))) (Ne.symm him)
          have hmin' : ∀ y ∈ insert i s, m ≤ y := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact hmi.le
            · exact hmin y hy
          have hβ' : ∀ l, l < m → Function.update β i (β i - 1) l = 0 := by
            intro l hl
            rw [Function.update_of_ne (ne_of_lt (hl.trans hmi))]
            exact hβ l hl
          rw [if_pos hβi, if_neg his,
            H_pos ω (insert i s) _ m (Finset.mem_insert_of_mem hm) hmin' hβ',
            Function.update_of_ne (Ne.symm him), Function.update_of_ne him, if_pos hβi,
            if_neg (fun h => his (Finset.mem_of_mem_erase h)), Finset.erase_insert_of_ne him,
            Function.update_comm him, sgn_erase hm i, if_pos hmi, neg_one_mul, neg_smul,
            neg_add_cancel]
        · simp only [if_neg hβi, Function.update_of_ne him, add_zero]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have hβne : β ≠ 0 := by
      intro hb
      apply hcase
      have hs : s.Nonempty := by
        rcases hsb with h | h
        · exact Finset.nonempty_iff_ne_empty.mpr h
        · exact absurd hb h
      exact ⟨s.min' hs, Finset.min'_mem s hs, fun y hy => Finset.min'_le s y hy,
        fun l _ => by rw [hb]; rfl⟩
    have hF : (Finset.univ.filter (fun i => β i ≠ 0)).Nonempty := by
      by_contra hF
      apply hβne
      funext i
      by_contra hi
      exact hF ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨p, hpF, hpmin0⟩ : ∃ p ∈ Finset.univ.filter (fun i => β i ≠ 0),
        ∀ l ∈ Finset.univ.filter (fun i => β i ≠ 0), p ≤ l :=
      ⟨_, Finset.min'_mem _ hF, fun l hl => Finset.min'_le _ l hl⟩
    have hp : β p ≠ 0 := (Finset.mem_filter.mp hpF).2
    have hpmin : ∀ l, l < p → β l = 0 := by
      intro l hl
      by_contra h
      exact absurd (hpmin0 l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)) (not_le.mpr hl)
    have hps : ∀ y ∈ s, p < y := by
      intro y hy
      by_contra hyp
      apply hcase
      have hs : s.Nonempty := ⟨y, hy⟩
      refine ⟨s.min' hs, Finset.min'_mem s hs, fun z hz => Finset.min'_le s z hz,
        fun l hl => hpmin l ?_⟩
      exact lt_of_lt_of_le hl ((Finset.min'_le s y hy).trans (not_lt.mp hyp))
    rw [H_zero (pbwKoszulDiff ω) s β p hp hps, add_zero, dP_eval]
    rw [Finset.sum_eq_single p]
    · have hpS : p ∉ s := fun h => lt_irrefl p (hps p h)
      have hpos : 0 < β p := Nat.pos_of_ne_zero hp
      rw [if_pos hpos, if_neg hpS, sgn_min (fun y hy => lt_asymm (hps y hy)), one_smul,
        H_pos ω (insert p s) _ p (Finset.mem_insert_self p s) ?_ ?_, Finset.erase_insert hpS,
        Function.update_self, Function.update_idem, Nat.sub_add_cancel hpos,
        Function.update_eq_self]
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact le_rfl
        · exact (hps y hy).le
      · intro l hl
        rw [Function.update_of_ne (ne_of_lt hl)]
        exact hpmin l hl
    · intro i _ hip
      by_cases hβi : 0 < β i
      · by_cases his : i ∈ s
        · rw [if_pos hβi, if_pos his]
        · have hpi : p < i := lt_of_le_of_ne
            (not_lt.mp (fun h => (Nat.pos_iff_ne_zero.mp hβi) (hpmin i h))) (Ne.symm hip)
          rw [if_pos hβi, if_neg his, H_zero ω (insert i s) _ p ?_ ?_, smul_zero]
          · rw [Function.update_of_ne (ne_of_lt hpi)]
            exact hp
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact hpi
            · exact hps y hy
      · rw [if_neg hβi]
    · intro h
      exact absurd (Finset.mem_univ p) h

end PBW

theorem sign0 (t : Finset (Fin 1)) : koszulSign (0 : Fin 1) t = 1 :=
  sgn_min (fun y _ h => Nat.not_lt_zero y.val h)

noncomputable def w0 : KoszulChain 1 (Polynomial ℤ) := fun s => if s.card = 1 then 1 else 0

theorem part3 :
    ((∃ ω : KoszulChain 1 (Polynomial ℤ),
        IsHomog 1 ω ∧
        polyKoszulDiff (koszulMap polyEuler ω) ≠ koszulMap polyEuler (polyKoszulDiff ω)) ∧
     (∀ ω : KoszulChain 1 (Polynomial ℤ),
        polyKoszulDiff (polyEulerLift ω) = polyEulerLift (polyKoszulDiff ω)) ∧
     (∀ (ω : KoszulChain 1 (Polynomial ℤ)) (s : Finset (Fin 1)),
        polyKoszulDiff (koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative ω)) s +
          koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative (polyKoszulDiff ω)) s =
        polyEulerLift ω s)) := by
  refine ⟨⟨w0, ?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    simp [w0, hs]
  · intro h
    have L1 : polyKoszulDiff (koszulMap polyEuler w0) ∅ = 0 := by
      simp [polyKoszulDiff, koszulMap, koszulContr, polyEuler, sign0, w0]
    have R1 : koszulMap polyEuler (polyKoszulDiff w0) ∅ = Polynomial.X := by
      simp [polyKoszulDiff, koszulMap, koszulContr, polyEuler, sign0, w0]
    have := congrFun h ∅
    rw [L1, R1] at this
    exact Polynomial.X_ne_zero this.symm
  · intro ω
    funext s
    by_cases h : (0 : Fin 1) ∈ s
    · simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, polyEuler, sign0, h]
    · first
        | (simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, polyEuler, sign0, h,
            Finset.erase_eq_of_notMem h, Polynomial.derivative_mul]; done)
        | (simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, polyEuler, sign0, h,
            Finset.erase_eq_of_notMem h, Polynomial.derivative_mul]; ring)
  · intro ω s
    by_cases h : (0 : Fin 1) ∈ s
    · first
        | (simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, koszulMap, polyEuler,
            sign0, h, Polynomial.derivative_mul]; done)
        | (simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, koszulMap, polyEuler,
            sign0, h, Polynomial.derivative_mul]; ring)
    · first
        | (simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, koszulMap, polyEuler,
            sign0, h, Finset.erase_eq_of_notMem h, Polynomial.derivative_mul]; done)
        | (simp [polyKoszulDiff, polyEulerLift, koszulContr, koszulWedge, koszulMap, polyEuler,
            sign0, h, Finset.erase_eq_of_notMem h, Polynomial.derivative_mul]; ring)

end Sol144

theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  refine ⟨?_, ?_, ?_, Sol144.part3⟩
  · intro c D M _ _ _ x hx
    refine ⟨Sol144.dd x hx, fun q ω h => Sol144.d_homog x q ω h,
      fun j ω s => Sol144.d_wedge x j ω s, ?_, ?_⟩
    · intro θ A hθ hA
      exact ⟨fun q ω h => Sol144.L_homog θ A q ω h, Sol144.dL x θ A hθ hA,
        fun f ω s hf => Sol144.L_leib θ A f ω s hf, fun f ω s => Sol144.L_scale θ f A ω s⟩
    · intro ξ B hB ω s
      exact Sol144.null_htpy x ξ B hB ω s
  · intro c B _
    refine ⟨?_, ?_, ?_⟩
    · intro ω s β hsb
      refine Sol144.pbw_main ω s β ?_
      rcases hsb with h | h
      · exact Or.inl h
      · right
        intro h'
        apply h
        ext i
        simpa using congrFun h' i
    · intro q ω hω hd
      refine ⟨Sol144.H_homog ω (q + 1) hω, ?_⟩
      funext s β
      by_cases hsb : s ≠ ∅ ∨ β ≠ 0
      · have := Sol144.pbw_main ω s β hsb
        rw [hd, Sol144.H_of_zero, add_zero] at this
        exact this
      · push_neg at hsb
        obtain ⟨rfl, rfl⟩ := hsb
        rw [Sol144.dP_zero_beta, hω ∅ (by simp), Pi.zero_apply]
    · intro ω hω
      constructor
      · intro h0
        refine ⟨OMA.S_mo_144020.pbwHomotopy ω, Sol144.H_homog ω 0 hω, ?_⟩
        funext s β
        by_cases hsb : s ≠ ∅ ∨ β ≠ 0
        · have := Sol144.pbw_main ω s β hsb
          rw [Sol144.dP_homog0 ω hω, Sol144.H_of_zero, add_zero] at this
          exact this
        · push_neg at hsb
          obtain ⟨rfl, rfl⟩ := hsb
          rw [Sol144.dP_zero_beta, h0]
      · rintro ⟨τ, -, rfl⟩
        exact Sol144.dP_zero_beta τ ∅
  · intro c D_Y D_X M _ _ _ _ ι x hq
    refine ⟨fun q r ω s => ?_, fun q r ω m s => ⟨?_, ?_, ?_⟩⟩
    · simp only [Sol144.kd_def, Sol144.kM_def, Sol144.C_mul, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [← mul_assoc]
      rw [hq q i]
    · simp only [Sol144.kM_def, mul_smul]
    · simp only [Sol144.kM_def, mul_smul]
    · simp only [Sol144.kd_def, Sol144.kM_def, Sol144.C_smulr, smul_eq_mul, Finset.sum_smul,
        mul_smul]
