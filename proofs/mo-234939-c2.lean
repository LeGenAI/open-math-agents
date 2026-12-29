import OMAStatements.S_mo_234939_c2

namespace OMA.S_mo_234939_c2

open Polynomial
open scoped MatrixGroups

noncomputable section

section Matrices

variable {R : Type} [CommRing R]

lemma two_ext {A B : SL(2, R)}
    (h₀₀ : A 0 0 = B 0 0) (h₀₁ : A 0 1 = B 0 1)
    (h₁₀ : A 1 0 = B 1 0) (h₁₁ : A 1 1 = B 1 1) : A = B := by
  apply Matrix.SpecialLinearGroup.ext A B
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₁₀
  · exact h₁₁

lemma entry_mul (A B : SL(2, R)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j :=
  Fin.sum_univ_two (fun k => A i k * B k j)

lemma id₀₀ : (1 : SL(2, R)) 0 0 = 1 := rfl
lemma id₀₁ : (1 : SL(2, R)) 0 1 = 0 := rfl
lemma id₁₀ : (1 : SL(2, R)) 1 0 = 0 := rfl
lemma id₁₁ : (1 : SL(2, R)) 1 1 = 1 := rfl

/-- The shear fixing the column with coordinates a and 1. -/
def shear (a t : R) : SL(2, R) :=
  ⟨!![1 + a * t, -(a ^ 2 * t); t, 1 - a * t], by
    rw [Matrix.det_fin_two_of]
    ring⟩

lemma shear₀₀ (a t : R) : shear a t 0 0 = 1 + a * t := rfl
lemma shear₀₁ (a t : R) : shear a t 0 1 = -(a ^ 2 * t) := rfl
lemma shear₁₀ (a t : R) : shear a t 1 0 = t := rfl
lemma shear₁₁ (a t : R) : shear a t 1 1 = 1 - a * t := rfl

lemma shear_zero (a : R) : shear a 0 = 1 := by
  apply two_ext
  · rw [shear₀₀, id₀₀]
    ring
  · rw [shear₀₁, id₀₁]
    ring
  · rw [shear₁₀, id₁₀]
  · rw [shear₁₁, id₁₁]
    ring

set_option maxHeartbeats 400000 in
lemma shear_mul (a t u : R) : shear a t * shear a u = shear a (t + u) := by
  apply two_ext <;> rw [entry_mul] <;>
    simp only [shear₀₀, shear₀₁, shear₁₀, shear₁₁] <;> ring

lemma shear_inv (a t : R) : (shear a t)⁻¹ = shear a (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [shear_mul, add_neg_cancel, shear_zero]

end Matrices

section Degrees

variable {K : Type} [Field K]

/-- Difference of the top entry and a multiple of the bottom entry of column zero. -/
def gap (a : K) (M : SL(2, K[X])) : K[X] :=
  M 0 0 - C a * M 1 0

lemma gap_one (a : K) : gap a 1 = 1 := by
  rw [gap, id₀₀, id₁₀, mul_zero, sub_zero]

lemma gap_shear (a : K) (t : K[X]) (M : SL(2, K[X])) :
    gap a (shear (C a) t * M) = gap a M := by
  unfold gap
  simp only [entry_mul, shear₀₀, shear₀₁, shear₁₀, shear₁₁]
  ring

lemma bottom_shear (a c : K) (M : SL(2, K[X])) :
    (shear (C a) (C c * X) * M) 1 0 = M 1 0 + C c * (X * gap a M) := by
  rw [entry_mul, shear₁₀, shear₁₁, gap]
  ring

/-- The leading term of the first column points in direction (a, 1). -/
def Leads (a : K) (n : ℕ) (M : SL(2, K[X])) : Prop :=
  (gap a M).natDegree < (M 1 0).natDegree ∧ (M 1 0).natDegree ≤ n

lemma ne_zero_of_degree_lt {P Q : K[X]} (h : P.natDegree < Q.natDegree) : Q ≠ 0 := by
  intro hz
  rw [hz, natDegree_zero] at h
  omega

lemma gap_degree {a b : K} {n : ℕ} {M : SL(2, K[X])}
    (hab : a ≠ b) (h : Leads b n M) :
    (gap a M).natDegree = (M 1 0).natDegree := by
  have hd : gap a M = gap b M + C (b - a) * M 1 0 := by
    unfold gap
    rw [C_sub]
    ring
  have he : (C (b - a) * M 1 0).natDegree = (M 1 0).natDegree :=
    natDegree_C_mul (sub_ne_zero.mpr hab.symm)
  have ht : (gap b M).natDegree < (C (b - a) * M 1 0).natDegree := by
    rw [he]
    exact h.1
  rw [hd, natDegree_add_eq_right_of_natDegree_lt ht, he]

lemma step_degree {c : K} (hc : c ≠ 0) {P Q : K[X]} (hq : Q ≠ 0)
    (hp : P.natDegree ≤ Q.natDegree) :
    (P + C c * (X * Q)).natDegree = Q.natDegree + 1 := by
  have he : (C c * (X * Q)).natDegree = Q.natDegree + 1 := by
    rw [natDegree_C_mul hc, natDegree_X_mul hq]
  have ht : P.natDegree < (C c * (X * Q)).natDegree := by omega
  rw [natDegree_add_eq_right_of_natDegree_lt ht, he]

lemma shear_leads {a c : K} {n : ℕ} {M : SL(2, K[X])}
    (hc : c ≠ 0) (hd : gap a M ≠ 0) (hl : (M 1 0).natDegree ≤ (gap a M).natDegree)
    (hu : (gap a M).natDegree < n) :
    Leads a n (shear (C a) (C c * X) * M) := by
  rw [Leads, gap_shear, bottom_shear, step_degree hc hd hl]
  constructor <;> omega

lemma first_leads (a : K) {c : K} {n : ℕ} (hc : c ≠ 0) (hn : 0 < n) :
    Leads a n (shear (C a) (C c * X) * 1) := by
  apply shear_leads hc
  · rw [gap_one]
    exact one_ne_zero
  · rw [id₁₀, gap_one, natDegree_zero, natDegree_one] <;> omega
  · rw [gap_one, natDegree_one]
    exact hn

lemma next_leads {a b c : K} {m n : ℕ} {M : SL(2, K[X])}
    (hc : c ≠ 0) (hab : a ≠ b) (h : Leads b m M) (hmn : m < n) :
    Leads a n (shear (C a) (C c * X) * M) := by
  have he := gap_degree hab h
  apply shear_leads hc
  · apply ne_zero_of_degree_lt (P := gap b M)
    rw [he]
    exact h.1
  · rw [he] <;> omega
  · rw [he]
    have := h.2
    omega

end Degrees

section Words

variable {α K : Type} [Field K]

def signedCoeff (ε : Bool) (c : K) : K := cond ε c (-c)

lemma signedCoeff_ne {c : K} (ε : Bool) (hc : c ≠ 0) : signedCoeff ε c ≠ 0 := by
  cases ε
  · exact neg_ne_zero.mpr hc
  · exact hc

lemma signedCoeff_add (ε : Bool) (c d : K) :
    signedCoeff ε (c + d) = signedCoeff ε c + signedCoeff ε d := by
  cases ε
  · change -(c + d) = -c + -d
    ring
  · rfl

def runMatrix (a : K) (ε : Bool) (k : ℕ) : SL(2, K[X]) :=
  shear (C a) (C (signedCoeff ε (k : K)) * X)

lemma run_succ (a : K) (ε : Bool) (k : ℕ) :
    runMatrix a ε k * runMatrix a ε 1 = runMatrix a ε (k + 1) := by
  unfold runMatrix
  rw [shear_mul, Nat.cast_add, signedCoeff_add, C_add, add_mul]

lemma run_one (a : K) (ε : Bool) :
    runMatrix a ε 1 = cond ε (shear (C a) X) (shear (C a) X)⁻¹ := by
  unfold runMatrix
  rw [Nat.cast_one]
  cases ε
  · change shear (C a) (C (-1 : K) * X) = (shear (C a) X)⁻¹
    rw [C_neg, C_1, neg_one_mul, shear_inv]
  · change shear (C a) (C (1 : K) * X) = shear (C a) X
    rw [C_1, one_mul]

def wordHom (f : α → K) : FreeGroup α →* SL(2, K[X]) :=
  FreeGroup.lift (fun i => shear (C (f i)) X)

lemma word_cons (f : α → K) (x : α × Bool) (l : List (α × Bool)) :
    wordHom f (FreeGroup.mk (x :: l)) =
      runMatrix (f x.1) x.2 1 * wordHom f (FreeGroup.mk l) := by
  simp only [wordHom, FreeGroup.lift_mk, List.map_cons, List.prod_cons, run_one]

set_option maxHeartbeats 400000 in
/-- The counter k includes the current letter. It grows only when the next
letter has the same generator and hence, by reducedness, the same sign. -/
lemma run_leads (f : α → K) (s : Finset α)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j)
    (N : ℕ) (hcast : ∀ k : ℕ, 0 < k → k < N → (k : K) ≠ 0)
    (l : List (α × Bool)) :
    ∀ (x : α × Bool) (k : ℕ), 0 < k → k + l.length < N →
      FreeGroup.IsReduced (x :: l) → (∀ z ∈ x :: l, z.1 ∈ s) →
      Leads (f x.1) (k + l.length)
        (runMatrix (f x.1) x.2 k * wordHom f (FreeGroup.mk l)) := by
  induction l with
  | nil =>
    intro x k hk hN _ _
    change k < N at hN
    rw [← FreeGroup.one_eq_mk, _root_.map_one]
    exact first_leads (f x.1) (signedCoeff_ne x.2 (hcast k hk hN)) hk
  | cons y l ih =>
    intro x k hk hN hr hs
    have hr' := FreeGroup.isReduced_cons_cons.mp hr
    have hs' : ∀ z ∈ y :: l, z.1 ∈ s :=
      fun z hz => hs z (List.mem_cons_of_mem x hz)
    rw [word_cons]
    rw [List.length_cons] at hN ⊢
    by_cases hxy : f x.1 = f y.1
    · have he : x.1 = y.1 :=
        hinj _ (hs x List.mem_cons_self) _ (hs' y List.mem_cons_self) hxy
      have hb : x.2 = y.2 := hr'.1 he
      rw [hxy, hb, ← mul_assoc, run_succ,
        show k + (l.length + 1) = k + 1 + l.length by omega]
      exact ih y (k + 1) (by omega) (by omega) hr'.2 hs'
    · have hy := ih y 1 (by omega) (by omega) hr'.2 hs'
      have hc := signedCoeff_ne x.2 (hcast k hk (by omega))
      exact next_leads (n := k + (l.length + 1)) hc hxy hy (by omega)

lemma list_entry (f : α → K) (s : Finset α)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j)
    (N : ℕ) (hcast : ∀ k : ℕ, 0 < k → k < N → (k : K) ≠ 0)
    (l : List (α × Bool)) (hn : l ≠ []) (hl : l.length < N)
    (hr : FreeGroup.IsReduced l) (hs : ∀ z ∈ l, z.1 ∈ s) :
    wordHom f (FreeGroup.mk l) 1 0 ≠ 0 ∧
      (wordHom f (FreeGroup.mk l) 1 0).natDegree ≤ l.length := by
  cases l with
  | nil => exact (hn rfl).elim
  | cons x l =>
    rw [List.length_cons] at hl
    have h := run_leads f s hinj N hcast l x 1 (by omega) (by omega) hr hs
    rw [word_cons, List.length_cons]
    refine ⟨ne_zero_of_degree_lt h.1, ?_⟩
    have := h.2
    omega

end Words

section Alphabet

variable {α : Type} [DecidableEq α]

def alphabet (A : Finset (FreeGroup α)) : Finset α :=
  A.biUnion fun w => (w.toWord.map Prod.fst).toFinset

lemma alphabet_size (A : Finset (FreeGroup α)) :
    (alphabet A).card ≤ ∑ w ∈ A, w.norm := by
  unfold alphabet
  refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum ?_)
  intro w _
  have h := List.toFinset_card_le (w.toWord.map Prod.fst)
  rw [List.length_map] at h
  exact h

lemma in_alphabet {A : Finset (FreeGroup α)} {w : FreeGroup α} (hw : w ∈ A)
    (x : α × Bool) (hx : x ∈ w.toWord) : x.1 ∈ alphabet A := by
  unfold alphabet
  refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

lemma label_alphabet (K : Type) [Zero K] [Fintype K] (s : Finset α)
    (hs : s.card ≤ Fintype.card K) :
    ∃ f : α → K, ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
  have hc : Fintype.card s ≤ Fintype.card K := by
    rw [Fintype.card_coe]
    exact hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => if h : i ∈ s then e ⟨i, h⟩ else 0, ?_⟩
  intro i hi j hj he
  simp only [dif_pos hi, dif_pos hj] at he
  exact congrArg Subtype.val (e.injective he)

lemma norm_le_total {A : Finset (FreeGroup α)} {w : FreeGroup α} (hw : w ∈ A) :
    w.norm ≤ ∑ v ∈ A, v.norm :=
  Finset.single_le_sum (f := fun v : FreeGroup α => v.norm) (fun _ _ => Nat.zero_le _) hw

lemma total_ne_zero {A : Finset (FreeGroup α)} (ha : A.Nonempty) (h1 : 1 ∉ A) :
    (∑ w ∈ A, w.norm) ≠ 0 := by
  obtain ⟨w, hw⟩ := ha
  have hn : w.norm ≠ 0 := by
    intro he
    rw [FreeGroup.norm_eq_zero.mp he] at hw
    exact h1 hw
  have := norm_le_total hw
  omega

lemma word_entry {K : Type} [Field K] (A : Finset (FreeGroup α)) (h1 : 1 ∉ A)
    (f : α → K) (hf : ∀ i ∈ alphabet A, ∀ j ∈ alphabet A, f i = f j → i = j)
    (N : ℕ) (hcast : ∀ k : ℕ, 0 < k → k < N → (k : K) ≠ 0)
    (hN : (∑ v ∈ A, v.norm) < N) (w : FreeGroup α) (hw : w ∈ A) :
    wordHom f w 1 0 ≠ 0 ∧ (wordHom f w 1 0).natDegree ≤ w.norm := by
  have hn : w.toWord ≠ [] := by
    intro he
    rw [FreeGroup.toWord_eq_nil_iff.mp he] at hw
    exact h1 hw
  have hl : w.toWord.length < N := lt_of_le_of_lt (norm_le_total hw) hN
  have h := list_entry f (alphabet A) hf N hcast w.toWord hn hl
    FreeGroup.isReduced_toWord (in_alphabet hw)
  rw [FreeGroup.mk_toWord] at h
  exact h

end Alphabet

section Evaluation

variable {K : Type} [Field K]

/-- One value avoids the roots of all the factors. -/
lemma simultaneous_eval [Fintype K] {ι : Type} (A : Finset ι) (P : ι → K[X])
    (hne : ∀ i ∈ A, P i ≠ 0)
    (hd : (∑ i ∈ A, (P i).natDegree) < Fintype.card K) :
    ∃ z : K, ∀ i ∈ A, (P i).eval z ≠ 0 := by
  have hp : (∏ i ∈ A, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hl := lt_of_le_of_lt (natDegree_prod_le A P) hd
  by_contra h
  apply hp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : K => x)
    (fun _ _ he => he) ?_ hl
  intro z
  by_contra hz
  rw [eval_prod] at hz
  exact h ⟨z, Finset.prod_ne_zero_iff.mp hz⟩

lemma detects (z : K) (M : SL(2, K[X])) (hz : (M 1 0).eval z ≠ 0) :
    Matrix.SpecialLinearGroup.map (n := Fin 2) (evalRingHom z) M ≠ 1 := by
  intro he
  apply hz
  change Matrix.SpecialLinearGroup.map (n := Fin 2) (evalRingHom z) M 1 0 = 0
  rw [he, id₁₀]

lemma separating_hom (F : Type) [Field F] [Fintype F]
    {α : Type} [DecidableEq α] (A : Finset (FreeGroup α)) (h1 : 1 ∉ A)
    (hcast : ∀ k : ℕ, 0 < k → k < Fintype.card F → (k : F) ≠ 0)
    (hsize : (∑ w ∈ A, w.norm) < Fintype.card F) :
    ∃ φ : FreeGroup α →* SL(2, F), ∀ w ∈ A, φ w ≠ 1 := by
  have hs := alphabet_size A
  obtain ⟨f, hf⟩ := label_alphabet F (alphabet A) (by omega)
  let P : FreeGroup α → F[X] := fun w => wordHom f w 1 0
  have he : ∀ w ∈ A, P w ≠ 0 ∧ (P w).natDegree ≤ w.norm :=
    word_entry A h1 f hf (Fintype.card F) hcast hsize
  have hd : (∑ w ∈ A, (P w).natDegree) ≤ ∑ w ∈ A, w.norm :=
    Finset.sum_le_sum fun w hw => (he w hw).2
  obtain ⟨z, hz⟩ := simultaneous_eval A P (fun w hw => (he w hw).1)
    (lt_of_le_of_lt hd hsize)
  refine ⟨(Matrix.SpecialLinearGroup.map (n := Fin 2) (evalRingHom z)).comp (wordHom f), ?_⟩
  intro w hw
  rw [MonoidHom.comp_apply]
  exact detects z (wordHom f w) (hz w hw)

end Evaluation

section Counting

variable {K : Type} [Field K]

lemma det_relation (A : SL(2, K)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
  (Matrix.det_fin_two A.val).symm.trans A.property

lemma bottom_ne_of_top_zero (A : SL(2, K)) (ha : A 0 0 = 0) : A 1 0 ≠ 0 := by
  intro hc
  have h := det_relation A
  rw [ha, hc, zero_mul, mul_zero, sub_zero] at h
  exact zero_ne_one h

/-- Record column zero and one entry from the other column. -/
def encodeSL [DecidableEq K] (A : SL(2, K)) : K × K × K :=
  (A 0 0, A 1 0, if A 0 0 = 0 then A 1 1 else A 0 1)

lemma encodeSL_injective [DecidableEq K] :
    Function.Injective (encodeSL : SL(2, K) → K × K × K) := by
  intro A B h
  unfold encodeSL at h
  obtain ⟨ha, h'⟩ := Prod.mk_inj.mp h
  obtain ⟨hc, he⟩ := Prod.mk_inj.mp h'
  have hd := (det_relation A).trans (det_relation B).symm
  rw [← ha, ← hc] at hd
  rw [← ha] at he
  by_cases hz : A 0 0 = 0
  · simp only [if_pos hz] at he
    rw [← he] at hd
    have hb : A 0 1 = B 0 1 :=
      mul_right_cancel₀ (bottom_ne_of_top_zero A hz) (sub_right_inj.mp hd)
    exact two_ext ha hb hc he
  · simp only [if_neg hz] at he
    rw [← he] at hd
    have hd' : A 1 1 = B 1 1 := mul_left_cancel₀ hz (sub_left_inj.mp hd)
    exact two_ext ha he hc hd'

lemma sl_size (F : Type) [Field F] [DecidableEq F] [Fintype F] :
    Nat.card (SL(2, F)) ≤ (Fintype.card F) ^ 3 := by
  calc
    Nat.card (SL(2, F)) ≤ Nat.card (F × F × F) :=
      Nat.card_le_card_of_injective (encodeSL (K := F)) encodeSL_injective
    _ = (Fintype.card F) ^ 3 := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card]
      ring

lemma kernel_bound [DecidableEq K] [Fintype K] {G : Type} [Group G]
    (φ : G →* SL(2, K)) : φ.ker.index ≤ (Fintype.card K) ^ 3 := by
  rw [Subgroup.index_ker]
  exact le_trans (Subgroup.card_le_card_group φ.range) (sl_size K)

end Counting

lemma small_cast_ne (p k : ℕ) (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have hv := ZMod.val_natCast_of_lt hlt
  rw [h, ZMod.val_zero] at hv
  omega

lemma cube_bound {p L : ℕ} (h : p ≤ 2 * L) : p ^ 3 ≤ 8 * L ^ 3 := by
  calc
    p ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (Nat.zero_le p) h 3
    _ = 8 * L ^ 3 := by ring

theorem main_proof :
    ∀ (α : Type) [DecidableEq α] (A : Finset (FreeGroup α)), A.Nonempty → (1 : FreeGroup α) ∉ A →
      ∃ H : Subgroup (FreeGroup α), H.Normal ∧ (∀ w ∈ A, w ∉ H) ∧ H.FiniteIndex ∧
        H.index ≤ 8 * (∑ w ∈ A, w.norm) ^ 3 := by
  intro α _ A ha h1
  obtain ⟨p, hp, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (total_ne_zero ha h1)
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨by omega⟩
  have hcast : ∀ k : ℕ, 0 < k → k < Fintype.card (ZMod p) → (k : ZMod p) ≠ 0 := by
    intro k hk hlt
    rw [ZMod.card] at hlt
    exact small_cast_ne p k hk hlt
  have hsize : (∑ w ∈ A, w.norm) < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact hlo
  obtain ⟨φ, hφ⟩ := separating_hom (ZMod p) A h1 hcast hsize
  refine ⟨φ.ker, MonoidHom.normal_ker φ, ?_, Subgroup.finiteIndex_ker φ, ?_⟩
  · intro w hw hm
    exact hφ w hw (MonoidHom.mem_ker.mp hm)
  · have hi := kernel_bound φ
    rw [ZMod.card] at hi
    exact le_trans hi (cube_bound hhi)

end

end OMA.S_mo_234939_c2

theorem OMA.solution : type_of% @OMA.S_mo_234939_c2.main := OMA.S_mo_234939_c2.main_proof
