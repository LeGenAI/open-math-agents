import OMAStatements.S_mo_408126
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Sol

open OMA.S_mo_408126

universe u v w

-- Alternating signs and finite sums

section Signs

variable {M : Type*} {iM : AddCommGroup M}

theorem altSign_zero (x : M) : altSign 0 x = x := by
  unfold altSign; exact if_pos rfl

theorem altSign_one (x : M) : altSign 1 x = -x := by
  unfold altSign; exact if_neg (by decide)

theorem altSign_two (x : M) : altSign 2 x = x := by
  unfold altSign; exact if_pos rfl

theorem altSign_succ (k : Nat) (x : M) : altSign (k + 1) x = -altSign k x := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [if_neg (show ¬ (k + 1) % 2 = 0 by omega), if_pos h]
  · rw [if_pos (show (k + 1) % 2 = 0 by omega), if_neg h, neg_neg]

theorem altSign_altSign (j i : Nat) (x : M) : altSign j (altSign i x) = altSign (j + i) x := by
  unfold altSign
  by_cases hj : j % 2 = 0 <;> by_cases hi : i % 2 = 0
  · rw [if_pos hj, if_pos hi, if_pos (show (j + i) % 2 = 0 by omega)]
  · rw [if_pos hj, if_neg hi, if_neg (show ¬ (j + i) % 2 = 0 by omega)]
  · rw [if_neg hj, if_pos hi, if_neg (show ¬ (j + i) % 2 = 0 by omega)]
  · rw [if_neg hj, if_neg hi, if_pos (show (j + i) % 2 = 0 by omega), neg_neg]

theorem altSign_neg_cancel (k : Nat) (x y : M) (h : x = y) :
    altSign (k + 1) x + altSign k y = 0 := by
  rw [altSign_succ, h, neg_add_cancel]

theorem altSign_neg_cancel' (k : Nat) (x y : M) (h : x = y) :
    altSign k x + altSign (k + 1) y = 0 := by
  rw [altSign_succ, h, add_neg_cancel]

theorem altSign_pair (k : Nat) (x : M) : altSign k x + altSign (k + 1) x = 0 :=
  altSign_neg_cancel' k x x rfl

theorem altSign_congr (k : Nat) {x y : M} (h : x = y) : altSign k x = altSign k y := by
  rw [h]

theorem map_altSign {N : Type*} {iN : AddCommGroup N} (φ : M →+ N) (k : Nat) (x : M) :
    φ (altSign k x) = altSign k (φ x) := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, map_neg]

def altHom (k : Nat) : M →+ M where
  toFun := altSign k
  map_zero' := by
    show altSign k (0 : M) = 0
    unfold altSign
    by_cases h : k % 2 = 0
    · rw [if_pos h]
    · rw [if_neg h, neg_zero]
  map_add' x y := by
    show altSign k (x + y) = altSign k x + altSign k y
    unfold altSign
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg h, neg_add]

theorem altSign_sum {ι : Type*} (s : Finset ι) (k : Nat) (f : ι → M) :
    altSign k (∑ i ∈ s, f i) = ∑ i ∈ s, altSign k (f i) :=
  map_sum (altHom (iM := iM) k) f s

theorem hom_sum {N : Type*} {iN : AddCommGroup N} (φ : M →+ N) {n : Nat} (s : Fin n → Nat)
    (X : Fin n → M) : φ (∑ l, altSign (s l) (X l)) = ∑ l, altSign (s l) (φ (X l)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun l _ => map_altSign φ (s l) (X l))

theorem alt01 (x y : M) : 0 + altSign 0 x + altSign 1 y = x - y := by
  rw [zero_add, altSign_zero, altSign_one, sub_eq_add_neg]

theorem my_sum_congr {ι : Type*} [Fintype ι] {f g : ι → M} (h : ∀ i, f i = g i) :
    ∑ i, f i = ∑ i, g i :=
  Finset.sum_congr rfl (fun i _ => h i)

theorem my_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → M) :
    ∑ i, ∑ j, f i j = ∑ j, ∑ i, f i j :=
  Finset.sum_comm

theorem my_sub_eq_zero {x y : M} : x - y = 0 ↔ x = y := sub_eq_zero

theorem my_sub_self (x : M) : x - x = 0 := sub_self x

theorem my_sub_add (x y z : M) : x - y + z = x + z - y := sub_add_eq_add_sub x y z

theorem my_sub_congr {x x' : M} (y : M) (h : x = x') : x - y = x' - y := by rw [h]

theorem sumFin_eq : ∀ (n : Nat) (f : Fin n → M), sumFin n f = ∑ i, f i := by
  intro n
  induction n with
  | zero => intro f; simp [sumFin]
  | succ n ih =>
    intro f
    show sumFin n (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [ih, Fin.sum_univ_castSucc]

end Signs

-- The double alternating sum

def invol (n : Nat) (x : Fin (n + 2) × Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  if h : x.2.val < x.1.val then (⟨x.2.val, by omega⟩, ⟨x.1.val - 1, by omega⟩)
  else (⟨x.2.val + 1, by omega⟩, ⟨x.1.val, by omega⟩)

theorem invol_lt (n : Nat) (k : Fin (n + 2)) (l : Fin (n + 1)) (h : l.val < k.val) :
    invol n (k, l) = (⟨l.val, by omega⟩, ⟨k.val - 1, by omega⟩) := dif_pos h

theorem invol_ge (n : Nat) (k : Fin (n + 2)) (l : Fin (n + 1)) (h : ¬ l.val < k.val) :
    invol n (k, l) = (⟨l.val + 1, by omega⟩, ⟨k.val, by omega⟩) := dif_neg h

theorem dsum_zero {M : Type*} {iM : AddCommGroup M} (n : Nat)
    (T : Fin (n + 2) → Fin (n + 1) → M)
    (hT : ∀ (k : Fin (n + 2)) (l : Fin (n + 1)) (k' : Fin (n + 2)) (l' : Fin (n + 1)),
      l.val < k.val → k'.val = l.val → l'.val + 1 = k.val → T k l = T k' l') :
    ∑ k : Fin (n + 2), ∑ l : Fin (n + 1), altSign (k.val + l.val) (T k l) = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution (invol n) ?_ ?_ ?_ ?_
  · rintro ⟨k, l⟩
    by_cases h : l.val < k.val
    · rw [invol_lt n k l h]
      show altSign (k.val + l.val) (T k l) +
        altSign (l.val + (k.val - 1)) (T ⟨l.val, by omega⟩ ⟨k.val - 1, by omega⟩) = 0
      rw [show k.val + l.val = (l.val + (k.val - 1)) + 1 by omega]
      exact altSign_neg_cancel _ _ _
        (hT k l ⟨l.val, by omega⟩ ⟨k.val - 1, by omega⟩ h rfl (by show k.val - 1 + 1 = k.val; omega))
    · rw [invol_ge n k l h]
      show altSign (k.val + l.val) (T k l) +
        altSign ((l.val + 1) + k.val) (T ⟨l.val + 1, by omega⟩ ⟨k.val, by omega⟩) = 0
      rw [show (l.val + 1) + k.val = (k.val + l.val) + 1 by omega]
      exact altSign_neg_cancel' _ _ _
        (hT ⟨l.val + 1, by omega⟩ ⟨k.val, by omega⟩ k l (by show k.val < l.val + 1; omega) rfl rfl).symm
  · rintro ⟨k, l⟩ _
    by_cases h : l.val < k.val
    · rw [invol_lt n k l h]
      intro e
      have e2 := congrArg (fun x : Fin (n + 2) × Fin (n + 1) => x.1.val) e
      dsimp only at e2
      omega
    · rw [invol_ge n k l h]
      intro e
      have e2 := congrArg (fun x : Fin (n + 2) × Fin (n + 1) => x.1.val) e
      dsimp only at e2
      omega
  · intro x; simp
  · rintro ⟨k, l⟩
    by_cases h : l.val < k.val
    · rw [invol_lt n k l h, invol_ge n ⟨l.val, by omega⟩ ⟨k.val - 1, by omega⟩
        (show ¬ (k.val - 1) < l.val by omega)]
      exact Prod.ext (Fin.ext (by show k.val - 1 + 1 = k.val; omega)) (Fin.ext rfl)
    · rw [invol_ge n k l h, invol_lt n ⟨l.val + 1, by omega⟩ ⟨k.val, by omega⟩
        (show k.val < l.val + 1 by omega)]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by show l.val + 1 - 1 = l.val; omega))

-- Tuple identities

section Tuples

variable {A : Type*} {iA : Ring A}

theorem ent {n : Nat} {X : Type*} (a : Fin n → X) {x y : Fin n} (h : x.val = y.val) : a x = a y :=
  congrArg a (Fin.ext h)

theorem ent2 {n : Nat} (a : Fin n → A) {x y z w : Fin n} (h1 : x.val = z.val)
    (h2 : y.val = w.val) : a x * a y = a z * a w := by
  rw [ent a h1, ent a h2]

theorem mulFace_lt {n : Nat} (a : Fin (n + 1) → A) (i j : Fin n) (h : j.val < i.val) :
    mulFace a i j = a j.castSucc := by
  simp only [mulFace]; rw [if_pos h]

theorem mulFace_eq {n : Nat} (a : Fin (n + 1) → A) (i j : Fin n) (h : j.val = i.val) :
    mulFace a i j = a i.castSucc * a i.succ := by
  simp only [mulFace]; rw [if_neg (show ¬ j.val < i.val by omega), if_pos h]

theorem mulFace_gt {n : Nat} (a : Fin (n + 1) → A) (i j : Fin n) (h : i.val < j.val) :
    mulFace a i j = a j.succ := by
  simp only [mulFace]
  rw [if_neg (show ¬ j.val < i.val by omega), if_neg (show ¬ j.val = i.val by omega)]

theorem tail_mulFace {n : Nat} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (i' : Fin n)
    (h : i.val = i'.val + 1) : tailTuple (mulFace a i) = mulFace (tailTuple a) i' := by
  funext t
  show mulFace a i t.succ = mulFace (tailTuple a) i' t
  rcases Nat.lt_trichotomy t.val i'.val with h1 | h1 | h1
  · rw [mulFace_lt a i t.succ (show t.val + 1 < i.val by omega), mulFace_lt (tailTuple a) i' t h1]
      <;> rfl
  · rw [mulFace_eq a i t.succ (show t.val + 1 = i.val by omega), mulFace_eq (tailTuple a) i' t h1]
    exact ent2 a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
      (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
  · rw [mulFace_gt a i t.succ (show i.val < t.val + 1 by omega), mulFace_gt (tailTuple a) i' t h1]
      <;> rfl

theorem tail_mulFace_zero {n : Nat} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (h : i.val = 0) :
    tailTuple (mulFace a i) = tailTuple (tailTuple a) := by
  funext t
  show mulFace a i t.succ = a t.succ.succ
  rw [mulFace_gt a i t.succ (show i.val < t.val + 1 by omega)]

theorem mulFace_val_zero {n : Nat} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (h : i.val = 0) :
    mulFace a i ⟨0, by omega⟩ = a ⟨0, by omega⟩ * a ⟨1, by omega⟩ := by
  rw [mulFace_eq a i ⟨0, by omega⟩ (show 0 = i.val by omega)]
  exact ent2 a (by simp only [Fin.val_castSucc, Fin.val_mk] <;> omega)
    (by simp only [Fin.val_succ, Fin.val_mk] <;> omega)

theorem mulFace_val_zero_pos {n : Nat} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (h : 0 < i.val) :
    mulFace a i ⟨0, by omega⟩ = a ⟨0, by omega⟩ :=
  mulFace_lt a i ⟨0, by omega⟩ h

theorem init_mulFace {n : Nat} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (i' : Fin n)
    (h : i.val = i'.val) : initTuple (mulFace a i) = mulFace (initTuple a) i' := by
  funext t
  show mulFace a i t.castSucc = mulFace (initTuple a) i' t
  rcases Nat.lt_trichotomy t.val i'.val with h1 | h1 | h1
  · rw [mulFace_lt a i t.castSucc (show t.val < i.val by omega), mulFace_lt (initTuple a) i' t h1]
      <;> rfl
  · rw [mulFace_eq a i t.castSucc (show t.val = i.val by omega), mulFace_eq (initTuple a) i' t h1]
    exact ent2 a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
      (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
  · rw [mulFace_gt a i t.castSucc (show i.val < t.val by omega), mulFace_gt (initTuple a) i' t h1]
      <;> rfl

theorem mulFace_last_of_lt {n : Nat} (a : Fin (n + 2) → A) (i : Fin (n + 1)) (h : i.val < n) :
    mulFace a i (Fin.last n) = a (Fin.last (n + 1)) :=
  mulFace_gt a i (Fin.last n) h

theorem init_mulFace_last {n : Nat} (a : Fin (n + 2) → A) :
    initTuple (mulFace a (Fin.last n)) = initTuple (initTuple a) := by
  funext t
  show mulFace a (Fin.last n) t.castSucc = a t.castSucc.castSucc
  rw [mulFace_lt a (Fin.last n) t.castSucc (show t.val < n by omega)]

theorem mulFace_last_last {n : Nat} (a : Fin (n + 2) → A) :
    mulFace a (Fin.last n) (Fin.last n) = a (Fin.last n).castSucc * a (Fin.last (n + 1)) :=
  mulFace_eq a (Fin.last n) (Fin.last n) rfl

theorem mulFace_mulFace {n : Nat} (a : Fin (n + 2) → A) (K : Fin (n + 1)) (L : Fin n)
    (L' : Fin (n + 1)) (K' : Fin n) (hLK : L.val < K.val) (hL : L'.val = L.val)
    (hK : K'.val + 1 = K.val) :
    mulFace (mulFace a K) L = mulFace (mulFace a L') K' := by
  funext t
  rcases Nat.lt_trichotomy t.val L.val with h1 | h1 | h1
  · rw [mulFace_lt (mulFace a K) L t h1, mulFace_lt a K t.castSucc (show t.val < K.val by omega),
      mulFace_lt (mulFace a L') K' t (show t.val < K'.val by omega),
      mulFace_lt a L' t.castSucc (show t.val < L'.val by omega)]
  · rw [mulFace_eq (mulFace a K) L t h1,
      mulFace_lt a K L.castSucc (show L.val < K.val by omega)]
    rcases Nat.lt_or_ge (L.val + 1) K.val with h2 | h2
    · rw [mulFace_lt a K L.succ (show L.val + 1 < K.val by omega),
        mulFace_lt (mulFace a L') K' t (show t.val < K'.val by omega),
        mulFace_eq a L' t.castSucc (show t.val = L'.val by omega)]
      exact ent2 a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
        (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
    · rw [mulFace_eq a K L.succ (show L.val + 1 = K.val by omega),
        mulFace_eq (mulFace a L') K' t (show t.val = K'.val by omega),
        mulFace_eq a L' K'.castSucc (show K'.val = L'.val by omega),
        mulFace_gt a L' K'.succ (show L'.val < K'.val + 1 by omega), ← mul_assoc]
      exact congrArg₂ (· * ·)
        (ent2 a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
          (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega))
        (ent a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega))
  · rw [mulFace_gt (mulFace a K) L t h1]
    rcases Nat.lt_trichotomy (t.val + 1) K.val with h2 | h2 | h2
    · rw [mulFace_lt a K t.succ (show t.val + 1 < K.val by omega),
        mulFace_lt (mulFace a L') K' t (show t.val < K'.val by omega),
        mulFace_gt a L' t.castSucc (show L'.val < t.val by omega)]
        <;> exact ent a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
    · rw [mulFace_eq a K t.succ (show t.val + 1 = K.val by omega),
        mulFace_eq (mulFace a L') K' t (show t.val = K'.val by omega),
        mulFace_gt a L' K'.castSucc (show L'.val < K'.val by omega),
        mulFace_gt a L' K'.succ (show L'.val < K'.val + 1 by omega)]
      exact ent2 a (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
        (by simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)
    · rw [mulFace_gt a K t.succ (show K.val < t.val + 1 by omega),
        mulFace_gt (mulFace a L') K' t (show K'.val < t.val by omega),
        mulFace_gt a L' t.succ (show L'.val < t.val + 1 by omega)]

theorem mulFace_map {B : Type*} {iB : Ring B} (φ : A → B) (hφ : ∀ x y, φ (x * y) = φ x * φ y)
    {n : Nat} (a : Fin (n + 1) → A) (i : Fin n) :
    mulFace (fun j => φ (a j)) i = fun j => φ (mulFace a i j) := by
  funext j
  simp only [mulFace]
  split_ifs <;> first | rfl | exact (hφ _ _).symm

end Tuples

-- Hochschild faces

section Hoch

variable {A : Type*} {iA : Ring A} {M : Type*} {iM : AddCommGroup M}

def hface (B : Bimodule A M) {q : Nat} (i : Fin (q + 2)) (f : ((Fin q → A) → M)) :
    ((Fin (q + 1) → A) → M) :=
  fun a =>
    if h0 : i.val = 0 then B.lsmul (a ⟨0, Nat.succ_pos q⟩) (f (tailTuple a))
    else if h1 : i.val = q + 1 then B.rsmul (f (initTuple a)) (a (Fin.last q))
    else f (mulFace a ⟨i.val - 1, by omega⟩)

theorem hface_zero (B : Bimodule A M) {q : Nat} (i : Fin (q + 2)) (h : i.val = 0)
    (f : ((Fin q → A) → M)) (a : Fin (q + 1) → A) :
    hface B i f a = B.lsmul (a ⟨0, Nat.succ_pos q⟩) (f (tailTuple a)) := by
  dsimp only [hface]; rw [dif_pos h]

theorem hface_last (B : Bimodule A M) {q : Nat} (i : Fin (q + 2)) (h : i.val = q + 1)
    (f : ((Fin q → A) → M)) (a : Fin (q + 1) → A) :
    hface B i f a = B.rsmul (f (initTuple a)) (a (Fin.last q)) := by
  dsimp only [hface]; rw [dif_neg (show ¬ i.val = 0 by omega), dif_pos h]

theorem hface_mid (B : Bimodule A M) {q : Nat} (i : Fin (q + 2)) (j : Fin q)
    (h : i.val = j.val + 1) (f : ((Fin q → A) → M)) (a : Fin (q + 1) → A) :
    hface B i f a = f (mulFace a j) := by
  dsimp only [hface]
  rw [dif_neg (show ¬ i.val = 0 by omega), dif_neg (show ¬ i.val = q + 1 by omega)]
  exact congrArg (fun t => f (mulFace a t)) (Fin.ext (show i.val - 1 = j.val by omega))

def lsmulHom (B : Bimodule A M) (x : A) : M →+ M :=
  AddMonoidHom.mk' (B.lsmul x) (B.lsmul_add x)

def rsmulHom (B : Bimodule A M) (x : A) : M →+ M :=
  AddMonoidHom.mk' (fun m => B.rsmul m x) (fun m₁ m₂ => B.rsmul_add m₁ m₂ x)

theorem hochschildDiff_eq (B : Bimodule A M) {q : Nat} (f : ((Fin q → A) → M))
    (a : Fin (q + 1) → A) :
    hochschildDiff B f a = ∑ i : Fin (q + 2), altSign i.val (hface B i f a) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have e1 : ∀ i : Fin q, altSign (i.val + 1) (f (mulFace a i)) =
      altSign i.castSucc.succ.val (hface B i.castSucc.succ f a) := fun i => by
    rw [hface_mid B i.castSucc.succ i rfl] <;> rfl
  have e2 : altSign (q + 1) (B.rsmul (f (initTuple a)) (a (Fin.last q))) =
      altSign (Fin.last q).succ.val (hface B (Fin.last q).succ f a) := by
    rw [hface_last B (Fin.last q).succ rfl] <;> rfl
  have e0 : B.lsmul (a ⟨0, Nat.succ_pos q⟩) (f (tailTuple a)) =
      altSign (0 : Fin (q + 1 + 1)).val (hface B 0 f a) := by
    rw [hface_zero B (q := q) (0 : Fin (q + 1 + 1)) rfl] <;> rfl
  show B.lsmul (a ⟨0, Nat.succ_pos q⟩) (f (tailTuple a)) +
      sumFin q (fun i => altSign (i.val + 1) (f (mulFace a i))) +
      altSign (q + 1) (B.rsmul (f (initTuple a)) (a (Fin.last q))) = _
  rw [sumFin_eq, Finset.sum_congr rfl (fun i _ => e1 i), e2, e0, add_assoc]

theorem hface_sum (B : Bimodule A M) {q : Nat} (i : Fin (q + 2)) {n : Nat}
    (G : Fin n → (Fin q → A) → M) (s : Fin n → Nat) (a : Fin (q + 1) → A) :
    hface B i (fun b => ∑ k, altSign (s k) (G k b)) a =
      ∑ k, altSign (s k) (hface B i (G k) a) := by
  by_cases h0 : i.val = 0
  · rw [hface_zero B i h0]
    refine (hom_sum (lsmulHom B (a ⟨0, Nat.succ_pos q⟩)) s (fun k => G k (tailTuple a))).trans ?_
    exact Finset.sum_congr rfl (fun k _ => by rw [hface_zero B i h0] <;> rfl)
  · by_cases h1 : i.val = q + 1
    · rw [hface_last B i h1]
      refine (hom_sum (rsmulHom B (a (Fin.last q))) s (fun k => G k (initTuple a))).trans ?_
      exact Finset.sum_congr rfl (fun k _ => by rw [hface_last B i h1] <;> rfl)
    · have hj : i.val - 1 < q := by omega
      rw [hface_mid B i ⟨i.val - 1, hj⟩ (by show i.val = i.val - 1 + 1; omega)]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [hface_mid B i ⟨i.val - 1, hj⟩ (by show i.val = i.val - 1 + 1; omega)])

theorem cosimp (B : Bimodule A M) {q : Nat} (f : ((Fin q → A) → M)) (a : Fin (q + 2) → A) :
    ∀ (k : Fin (q + 1 + 2)) (l : Fin (q + 2)) (k' : Fin (q + 1 + 2)) (l' : Fin (q + 2)),
      l.val < k.val → k'.val = l.val → l'.val + 1 = k.val →
      hface B k (hface B l f) a = hface B k' (hface B l' f) a := by
  intro k l k' l' hlk hk' hl'
  have hk := k.isLt
  have hl := l.isLt
  rcases Nat.eq_zero_or_pos l.val with h0 | hpos
  · rw [hface_zero B k' (by omega) (hface B l' f) a]
    by_cases hkL : k.val = q + 2
    · rw [hface_last B k (by omega), hface_zero B l h0, hface_last B l' (by omega)]
      exact (B.bimod_assoc _ _ _).symm
    · rw [hface_mid B k ⟨k.val - 1, by omega⟩ (by show k.val = k.val - 1 + 1; omega),
        hface_zero B l h0]
      by_cases hk1 : k.val = 1
      · rw [hface_zero B l' (by omega), ← B.mul_lsmul,
          mulFace_val_zero a ⟨k.val - 1, by omega⟩ (by show k.val - 1 = 0; omega),
          tail_mulFace_zero a ⟨k.val - 1, by omega⟩ (by show k.val - 1 = 0; omega)] <;> rfl
      · rw [hface_mid B l' ⟨k.val - 2, by omega⟩ (by show l'.val = k.val - 2 + 1; omega),
          mulFace_val_zero_pos a ⟨k.val - 1, by omega⟩ (by show 0 < k.val - 1; omega),
          tail_mulFace a ⟨k.val - 1, by omega⟩ ⟨k.val - 2, by omega⟩
            (by show k.val - 1 = k.val - 2 + 1; omega)] <;> rfl
  · by_cases hlL : l.val = q + 1
    · rw [hface_last B k (by omega), hface_last B l (by omega),
        hface_mid B k' (Fin.last q) (by show k'.val = q + 1; omega), hface_last B l' (by omega),
        ← B.mul_rsmul, init_mulFace_last a, mulFace_last_last a] <;> rfl
    · rw [hface_mid B k' ⟨l.val - 1, by omega⟩ (by show k'.val = l.val - 1 + 1; omega)]
      by_cases hkL : k.val = q + 2
      · rw [hface_last B k (by omega),
          hface_mid B l ⟨l.val - 1, by omega⟩ (by show l.val = l.val - 1 + 1; omega),
          hface_last B l' (by omega),
          init_mulFace a ⟨l.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ rfl,
          mulFace_last_of_lt a ⟨l.val - 1, by omega⟩ (by show l.val - 1 < q; omega)] <;> rfl
      · rw [hface_mid B k ⟨k.val - 1, by omega⟩ (by show k.val = k.val - 1 + 1; omega),
          hface_mid B l ⟨l.val - 1, by omega⟩ (by show l.val = l.val - 1 + 1; omega),
          hface_mid B l' ⟨k.val - 2, by omega⟩ (by show l'.val = k.val - 2 + 1; omega),
          mulFace_mulFace a ⟨k.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
            ⟨k.val - 2, by omega⟩ (by show l.val - 1 < k.val - 1; omega) rfl
            (by show k.val - 2 + 1 = k.val - 1; omega)]

theorem hoch_sq (B : Bimodule A M) (q : Nat) (f : ((Fin q → A) → M)) (a : Fin (q + 2) → A) :
    hochschildDiff B (hochschildDiff B f) a = 0 := by
  rw [hochschildDiff_eq B (hochschildDiff B f) a]
  rw [show hochschildDiff B f = fun b => ∑ i : Fin (q + 2), altSign i.val (hface B i f b) from
    funext fun b => hochschildDiff_eq B f b]
  have step : ∀ j : Fin (q + 1 + 2),
      altSign j.val (hface B j (fun b => ∑ i : Fin (q + 2), altSign i.val (hface B i f b)) a) =
        ∑ i : Fin (q + 2), altSign (j.val + i.val) (hface B j (hface B i f) a) := by
    intro j
    rw [hface_sum, altSign_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact altSign_altSign _ _ _
  rw [Finset.sum_congr rfl (fun j _ => step j)]
  exact dsum_zero (q + 1) (fun j i => hface B j (hface B i f) a) (cosimp B f a)

theorem hoch0 (B : Bimodule A M) (f : ((Fin 0 → A) → M)) (a : Fin 1 → A) :
    hochschildDiff B f a =
      B.lsmul (a ⟨0, by omega⟩) (f Fin.elim0) - B.rsmul (f Fin.elim0) (a ⟨0, by omega⟩) := by
  have e1 : tailTuple a = Fin.elim0 := funext fun j => j.elim0
  have e2 : initTuple a = Fin.elim0 := funext fun j => j.elim0
  show B.lsmul (a ⟨0, by omega⟩) (f (tailTuple a)) + 0 +
    altSign 1 (B.rsmul (f (initTuple a)) (a ⟨0, by omega⟩)) = _
  rw [e1, e2, altSign_one, add_zero, ← sub_eq_add_neg]

theorem hoch1 (B : Bimodule A M) (f : ((Fin 1 → A) → M)) (a : Fin 2 → A) :
    hochschildDiff B f a =
      B.lsmul (a ⟨0, by omega⟩) (f (fun _ => a ⟨1, by omega⟩)) -
        f (fun _ => a ⟨0, by omega⟩ * a ⟨1, by omega⟩) +
        B.rsmul (f (fun _ => a ⟨0, by omega⟩)) (a ⟨1, by omega⟩) := by
  have e1 : tailTuple a = fun _ => a ⟨1, by omega⟩ :=
    funext fun j => congrArg a (Fin.ext (by have := j.isLt; show j.val + 1 = 1; omega))
  have e2 : initTuple a = fun _ => a ⟨0, by omega⟩ :=
    funext fun j => congrArg a (Fin.ext (by have := j.isLt; show j.val = 0; omega))
  have e3 : mulFace a ⟨0, by omega⟩ = fun _ => a ⟨0, by omega⟩ * a ⟨1, by omega⟩ :=
    funext fun j => mulFace_eq a ⟨0, by omega⟩ j (by have := j.isLt; show j.val = 0; omega)
  show B.lsmul (a ⟨0, by omega⟩) (f (tailTuple a)) +
      (0 + altSign 1 (f (mulFace a ⟨0, by omega⟩))) +
      altSign 2 (B.rsmul (f (initTuple a)) (a ⟨1, by omega⟩)) = _
  rw [e1, e2, e3, altSign_one, altSign_two, zero_add, ← sub_eq_add_neg]

theorem env_one (B : Bimodule A M) (m : M) : envAct B 1 1 m = m := by
  unfold envAct; rw [B.rsmul_one, B.one_lsmul]

theorem env_mul (B : Bimodule A M) (a₁ a₂ b₁ b₂ : A) (m : M) :
    envAct B (a₁ * a₂) (b₂ * b₁) m = envAct B a₁ b₁ (envAct B a₂ b₂ m) := by
  unfold envAct; rw [B.mul_lsmul, B.mul_rsmul, B.bimod_assoc a₂ (B.rsmul m b₂) b₁]

theorem env_add_left (B : Bimodule A M) (a₁ a₂ b : A) (m : M) :
    envAct B (a₁ + a₂) b m = envAct B a₁ b m + envAct B a₂ b m := by
  unfold envAct; rw [B.add_lsmul]

theorem env_add_right (B : Bimodule A M) (a b₁ b₂ : A) (m : M) :
    envAct B a (b₁ + b₂) m = envAct B a b₁ m + envAct B a b₂ m := by
  unfold envAct; rw [B.add_rsmul, B.lsmul_add]

theorem env_add_m (B : Bimodule A M) (a b : A) (m₁ m₂ : M) :
    envAct B a b (m₁ + m₂) = envAct B a b m₁ + envAct B a b m₂ := by
  unfold envAct; rw [B.rsmul_add, B.lsmul_add]

end Hoch

theorem part1 : ∀ {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] (B : Bimodule A M),
      (∀ (q : Nat) (f : Cochain A M q) (a : Fin (q + 2) → A),
        hochschildDiff B (hochschildDiff B f) a = 0) ∧
      (∀ (f : Cochain A M 0),
        (∀ a : Fin 1 → A, hochschildDiff B f a = 0) ↔
          ∀ x : A, B.lsmul x (f Fin.elim0) = B.rsmul (f Fin.elim0) x) ∧
      (∀ (f : Cochain A M 1),
        (∀ a : Fin 2 → A, hochschildDiff B f a = 0) ↔
          ∀ x y : A,
            f (fun _ => x * y) =
              B.lsmul x (f (fun _ => y)) + B.rsmul (f (fun _ => x)) y) := by
  intro A _ M _ B
  refine ⟨fun q f a => hoch_sq B q f a, fun f => ⟨fun h x => ?_, fun h a => ?_⟩,
    fun f => ⟨fun h x y => ?_, fun h a => ?_⟩⟩
  · have := h (fun _ => x)
    rw [hoch0 B f] at this
    exact sub_eq_zero.mp this
  · rw [hoch0 B f a, h, sub_self]
  · have := h (fun i => if i.val = 0 then x else y)
    rw [hoch1 B f, sub_add_eq_add_sub, sub_eq_zero] at this
    exact this.symm
  · rw [hoch1 B f a, h, sub_add_eq_add_sub, sub_self]

-- Small group lemmas with unification-friendly instance binders

section Extra

variable {M : Type*} {iM : AddCommGroup M}

theorem my_add_congr {x x' y y' : M} (h1 : x = x') (h2 : y = y') : x + y = x' + y' := by
  rw [h1, h2]

theorem my_sub_congr2 {x x' y y' : M} (h1 : x = x') (h2 : y = y') : x - y = x' - y' := by
  rw [h1, h2]

theorem my_sum_two (g : Fin 2 → M) : ∑ i, g i = g 0 + g 1 := Fin.sum_univ_two g

theorem alt_two (x y : M) : altSign 0 x + altSign 1 y = x - y := by
  rw [altSign_zero, altSign_one, sub_eq_add_neg]

end Extra

def capp {A : Type*} {M : Type*} {q : Nat} (g : Cochain A M q) (b : Fin q → A) : M := g b

-- Chains

section Chains

variable {P : Type*} {O : Poset P}

theorem chain_ext {n : Nat} (d d' : Chain O n) (h : ∀ j, d.obj j = d'.obj j) : d = d' := by
  obtain ⟨o1, a1⟩ := d
  obtain ⟨o2, a2⟩ := d'
  have e : o1 = o2 := funext h
  subst e
  rfl

theorem last_le {n : Nat} (c : Chain O n) (i : Fin (n + 1)) : O.le (chainLast c) (c.obj i) :=
  c.antitone i (Fin.last n) (Nat.le_of_lt_succ i.isLt)

theorem le_head {n : Nat} (c : Chain O n) (i : Fin (n + 1)) : O.le (c.obj i) (chainHead c) :=
  c.antitone ⟨0, Nat.succ_pos n⟩ i (Nat.zero_le _)

theorem del_last_le {p : Nat} (c : Chain O (p + 1)) (k : Fin (p + 2)) :
    O.le (chainLast c) (chainLast (delChain c k)) :=
  last_le c (skipIdx k (Fin.last p))

theorem del_head_le {p : Nat} (c : Chain O (p + 1)) (k : Fin (p + 2)) :
    O.le (chainHead (delChain c k)) (chainHead c) :=
  le_head c (skipIdx k ⟨0, Nat.succ_pos p⟩)

theorem skipIdx_val {p : Nat} (k : Fin (p + 2)) (j : Fin (p + 1)) :
    (skipIdx k j).val = if j.val < k.val then j.val else j.val + 1 := by
  unfold skipIdx
  by_cases h : j.val < k.val
  · rw [if_pos h, if_pos h, Fin.val_castSucc]
  · rw [if_neg h, if_neg h, Fin.val_succ]

theorem skip_skip {p : Nat} (k : Fin (p + 1 + 2)) (l : Fin (p + 1 + 1)) (k' : Fin (p + 1 + 2))
    (l' : Fin (p + 1 + 1)) (j : Fin (p + 1)) (h1 : l.val < k.val) (h2 : k'.val = l.val)
    (h3 : l'.val + 1 = k.val) :
    skipIdx k (skipIdx l j) = skipIdx k' (skipIdx l' j) := by
  apply Fin.ext
  simp only [skipIdx_val]
  split_ifs <;> omega

end Chains

-- Gerstenhaber--Schack bicomplex

section GS

variable {P : Type*} {O : Poset P} (F : PresheafAlgBimod O)

def Tv {p q : Nat} (f : GSCochain F p q) {n : Nat} (c : Chain O n) (e : Chain O p)
    (h1 : O.le (chainLast c) (chainLast e)) (h2 : O.le (chainHead e) (chainHead c))
    (a : Fin q → F.alg (chainHead c)) : F.mod (chainLast c) :=
  F.resMod h1 (capp (f e) (fun j => F.resAlg h2 (a j)))

theorem Tv_congr {p q : Nat} (f : GSCochain F p q) {n : Nat} (c : Chain O n) (e e' : Chain O p)
    (he : e = e')
    (h1 : O.le (chainLast c) (chainLast e)) (h2 : O.le (chainHead e) (chainHead c))
    (h1' : O.le (chainLast c) (chainLast e')) (h2' : O.le (chainHead e') (chainHead c))
    (a : Fin q → F.alg (chainHead c)) : Tv F f c e h1 h2 a = Tv F f c e' h1' h2' a := by
  subst he
  rfl

theorem Tv_comp {p q : Nat} (f : GSCochain F p q) {n m : Nat} (c : Chain O n) (d : Chain O m)
    (e : Chain O p)
    (h1 : O.le (chainLast c) (chainLast d)) (h2 : O.le (chainHead d) (chainHead c))
    (h1' : O.le (chainLast d) (chainLast e)) (h2' : O.le (chainHead e) (chainHead d))
    (a : Fin q → F.alg (chainHead c)) :
    F.resMod h1 (Tv F f d e h1' h2' (fun j => F.resAlg h2 (a j))) =
      Tv F f c e (O.le_trans h1 h1') (O.le_trans h2' h2) a := by
  simp only [Tv, F.resMod_comp, F.resAlg_comp]

def resModHom {U V : P} (h : O.le V U) :
    letI := F.modGroup U; letI := F.modGroup V; F.mod U →+ F.mod V :=
  letI := F.modGroup U; letI := F.modGroup V
  AddMonoidHom.mk' (F.resMod h) (F.resMod_add h)

theorem resMod_sum {U V : P} (h : O.le V U) {n : Nat} (s : Fin n → Nat) (X : Fin n → F.mod U) :
    letI := F.modGroup U; letI := F.modGroup V
    F.resMod h (∑ l, altSign (s l) (X l)) = ∑ l, altSign (s l) (F.resMod h (X l)) :=
  hom_sum (resModHom F h) s X

theorem restrict_lsmul {U V : P} (h : O.le V U) (x : F.alg U) (m : F.mod V) :
    letI := F.algRing U; letI := F.algRing V; letI := F.modGroup V
    (restrictBimod F h).lsmul x m = (F.bimod V).lsmul (F.resAlg h x) m := rfl

theorem restrict_rsmul {U V : P} (h : O.le V U) (m : F.mod V) (x : F.alg U) :
    letI := F.algRing U; letI := F.algRing V; letI := F.modGroup V
    (restrictBimod F h).rsmul m x = (F.bimod V).rsmul m (F.resAlg h x) := rfl

theorem env_restrict {U V : P} (h : O.le V U) (a b : F.alg U) (m : F.mod U) :
    letI := F.algRing U; letI := F.algRing V; letI := F.modGroup U; letI := F.modGroup V
    F.resMod h (envAct (F.bimod U) a b m) =
      envAct (F.bimod V) (F.resAlg h a) (F.resAlg h b) (F.resMod h m) :=
  letI := F.algRing U; letI := F.algRing V; letI := F.modGroup U; letI := F.modGroup V
  (F.resMod_lsmul h a ((F.bimod U).rsmul m b)).trans
    (congrArg ((F.bimod V).lsmul (F.resAlg h a)) (F.resMod_rsmul h m b))

theorem gsSimpDiff_eq {p q : Nat} (f : GSCochain F p q) (c : Chain O (p + 1))
    (a : Fin q → F.alg (chainHead c)) :
    letI := F.modGroup (chainLast c)
    gsSimpDiff F f c a = ∑ k : Fin (p + 2), altSign k.val
      (Tv F f c (delChain c k) (del_last_le c k) (del_head_le c k) a) :=
  sumFin_eq _ _

theorem Tv_simp {p q : Nat} (f : GSCochain F p q) {n : Nat} (c : Chain O n) (d : Chain O (p + 1))
    (h1 : O.le (chainLast c) (chainLast d)) (h2 : O.le (chainHead d) (chainHead c))
    (a : Fin q → F.alg (chainHead c)) :
    letI := F.modGroup (chainLast c)
    Tv F (gsSimpDiff F f) c d h1 h2 a =
      ∑ l : Fin (p + 2), altSign l.val (Tv F f c (delChain d l)
        (O.le_trans h1 (del_last_le d l)) (O.le_trans (del_head_le d l) h2) a) := by
  have e := gsSimpDiff_eq F f d (fun j => F.resAlg h2 (a j))
  exact (congrArg (F.resMod h1) e).trans ((resMod_sum F h1 (fun l => l.val) _).trans
    (my_sum_congr fun l => altSign_congr _
      (Tv_comp F f c d (delChain d l) h1 h2 (del_last_le d l) (del_head_le d l) a)))

theorem simp_sq {p q : Nat} (f : GSCochain F p q) (c : Chain O (p + 2))
    (a : Fin q → F.alg (chainHead c)) :
    letI := F.modGroup (chainLast c)
    gsSimpDiff F (gsSimpDiff F f) c a = 0 := by
  refine (gsSimpDiff_eq F (gsSimpDiff F f) c a).trans ?_
  refine (my_sum_congr fun k => ?_).trans (dsum_zero (p + 1)
    (fun k l => Tv F f c (delChain (delChain c k) l)
      (O.le_trans (del_last_le c k) (del_last_le (delChain c k) l))
      (O.le_trans (del_head_le (delChain c k) l) (del_head_le c k)) a) ?_)
  · exact (altSign_congr _ (Tv_simp F f c (delChain c k) (del_last_le c k) (del_head_le c k) a)).trans
      ((altSign_sum _ _ _).trans (my_sum_congr fun l => altSign_altSign _ _ _))
  · intro k l k' l' h1 h2 h3
    exact Tv_congr F f c (delChain (delChain c k) l) (delChain (delChain c k') l')
      (chain_ext _ _ fun j => congrArg c.obj (skip_skip k l k' l' j h1 h2 h3)) _ _ _ _ a

theorem face_hface {p q : Nat} (f : GSCochain F p q) {n : Nat} (c : Chain O n) (d : Chain O p)
    (H1 : O.le (chainLast c) (chainLast d)) (H2 : O.le (chainHead d) (chainHead c))
    (Hd : O.le (chainLast d) (chainHead d)) (Hc : O.le (chainLast c) (chainHead c))
    (i : Fin (q + 2)) (a : Fin (q + 1) → F.alg (chainHead c)) :
    F.resMod H1 (hface (restrictBimod F Hd) i (capp (f d)) (fun j => F.resAlg H2 (a j))) =
      hface (restrictBimod F Hc) i (Tv F f c d H1 H2) a := by
  by_cases h0 : i.val = 0
  · rw [hface_zero (restrictBimod F Hd) i h0 (capp (f d)) _,
      hface_zero (restrictBimod F Hc) i h0 (Tv F f c d H1 H2) a,
      restrict_lsmul F Hd, restrict_lsmul F Hc, F.resMod_lsmul, F.resAlg_comp, F.resAlg_comp] <;> rfl
  · by_cases h1 : i.val = q + 1
    · rw [hface_last (restrictBimod F Hd) i h1 (capp (f d)) _,
        hface_last (restrictBimod F Hc) i h1 (Tv F f c d H1 H2) a,
        restrict_rsmul F Hd, restrict_rsmul F Hc, F.resMod_rsmul, F.resAlg_comp, F.resAlg_comp] <;> rfl
    · have hj : i.val - 1 < q := by omega
      rw [hface_mid (restrictBimod F Hd) i ⟨i.val - 1, hj⟩ (by show i.val = i.val - 1 + 1; omega)
          (capp (f d)) _,
        hface_mid (restrictBimod F Hc) i ⟨i.val - 1, hj⟩ (by show i.val = i.val - 1 + 1; omega)
          (Tv F f c d H1 H2) a,
        mulFace_map (F.resAlg H2) (F.resAlg_mul H2) a ⟨i.val - 1, hj⟩] <;> rfl

theorem Tv_hoch {p q : Nat} (f : GSCochain F p q) {n : Nat} (c : Chain O n) (d : Chain O p)
    (H1 : O.le (chainLast c) (chainLast d)) (H2 : O.le (chainHead d) (chainHead c))
    (Hc : O.le (chainLast c) (chainHead c)) (a : Fin (q + 1) → F.alg (chainHead c)) :
    letI := F.modGroup (chainLast c)
    Tv F (gsHochDiff F f) c d H1 H2 a =
      ∑ i : Fin (q + 2), altSign i.val (hface (restrictBimod F Hc) i (Tv F f c d H1 H2) a) := by
  have Hd : O.le (chainLast d) (chainHead d) :=
    d.antitone ⟨0, Nat.succ_pos p⟩ (Fin.last p) (Nat.zero_le _)
  have e := hochschildDiff_eq (restrictBimod F Hd) (capp (f d)) (fun j => F.resAlg H2 (a j))
  exact (congrArg (F.resMod H1) e).trans ((resMod_sum F H1 (fun i => i.val) _).trans
    (my_sum_congr fun i => altSign_congr _ (face_hface F f c d H1 H2 Hd Hc i a)))

theorem simp_hoch_comm {p q : Nat} (f : GSCochain F p q) (c : Chain O (p + 1))
    (a : Fin (q + 1) → F.alg (chainHead c)) :
    gsSimpDiff F (gsHochDiff F f) c a = gsHochDiff F (gsSimpDiff F f) c a := by
  have Hc : O.le (chainLast c) (chainHead c) :=
    c.antitone ⟨0, Nat.succ_pos (p + 1)⟩ (Fin.last (p + 1)) (Nat.zero_le _)
  have eL : letI := F.modGroup (chainLast c)
      gsSimpDiff F (gsHochDiff F f) c a = ∑ k : Fin (p + 2), ∑ i : Fin (q + 2),
        altSign (k.val + i.val) (hface (restrictBimod F Hc) i
          (Tv F f c (delChain c k) (del_last_le c k) (del_head_le c k)) a) :=
    (gsSimpDiff_eq F (gsHochDiff F f) c a).trans (my_sum_congr fun k =>
      (altSign_congr _ (Tv_hoch F f c (delChain c k) (del_last_le c k) (del_head_le c k) Hc a)).trans
        ((altSign_sum _ _ _).trans (my_sum_congr fun i => altSign_altSign _ _ _)))
  have eR : letI := F.modGroup (chainLast c)
      gsHochDiff F (gsSimpDiff F f) c a = ∑ i : Fin (q + 2), ∑ k : Fin (p + 2),
        altSign (i.val + k.val) (hface (restrictBimod F Hc) i
          (Tv F f c (delChain c k) (del_last_le c k) (del_head_le c k)) a) := by
    have e1 := hochschildDiff_eq (restrictBimod F Hc) (capp (gsSimpDiff F f c)) a
    have e2 : letI := F.modGroup (chainLast c)
        capp (gsSimpDiff F f c) = fun b => ∑ k : Fin (p + 2), altSign k.val
          (Tv F f c (delChain c k) (del_last_le c k) (del_head_le c k) b) :=
      funext fun b => gsSimpDiff_eq F f c b
    refine e1.trans (my_sum_congr fun i => ?_)
    rw [e2, hface_sum, altSign_sum]
    exact my_sum_congr fun k => altSign_altSign _ _ _
  rw [eL, eR, my_sum_comm]
  exact my_sum_congr fun i => my_sum_congr fun k => by rw [Nat.add_comm k.val i.val]

theorem hoch_gs_sq {p q : Nat} (f : GSCochain F p q) (c : Chain O p)
    (a : Fin (q + 2) → F.alg (chainHead c)) :
    letI := F.modGroup (chainLast c)
    gsHochDiff F (gsHochDiff F f) c a = 0 :=
  hoch_sq (restrictBimod F (c.antitone ⟨0, Nat.succ_pos p⟩ (Fin.last p) (Nat.zero_le _))) q
    (capp (f c)) a

theorem anticomm {p q : Nat} (f : GSCochain F p q) (c : Chain O (p + 1))
    (a : Fin (q + 1) → F.alg (chainHead c)) :
    letI := F.modGroup (chainLast c)
    altSign p (gsSimpDiff F (gsHochDiff F f) c a) +
      altSign (p + 1) (gsHochDiff F (gsSimpDiff F f) c a) = 0 :=
  (my_add_congr (altSign_congr p (simp_hoch_comm F f c a)) rfl).trans (altSign_pair p _)

theorem simp_edge {U V : P} {q : Nat} (f : GSCochain F 0 q) (h : O.le V U) (a : Fin q → F.alg U) :
    letI := F.modGroup V
    gsSimpDiff F f (edgeChain O h) a =
      f (singletonChain O V) (fun j => F.resAlg h (a j)) - F.resMod h (f (singletonChain O U) a) := by
  have e0 : Tv F f (edgeChain O h) (delChain (edgeChain O h) ⟨0, by omega⟩)
      (del_last_le _ _) (del_head_le _ _) a = f (singletonChain O V) (fun j => F.resAlg h (a j)) :=
    (Tv_congr F f (edgeChain O h) _ (singletonChain O V)
      (chain_ext _ _ fun j => by
        obtain ⟨j, hj⟩ := j
        obtain rfl : j = 0 := by omega
        rfl) _ _ (O.le_refl V) h a).trans (F.resMod_refl V _)
  have e1 : Tv F f (edgeChain O h) (delChain (edgeChain O h) ⟨1, by omega⟩)
      (del_last_le _ _) (del_head_le _ _) a = F.resMod h (f (singletonChain O U) a) :=
    (Tv_congr F f (edgeChain O h) _ (singletonChain O U)
      (chain_ext _ _ fun j => by
        obtain ⟨j, hj⟩ := j
        obtain rfl : j = 0 := by omega
        rfl) _ _ h (O.le_refl U) a).trans
      (congrArg (F.resMod h) (congrArg (capp (f (singletonChain O U)))
        (funext fun j => F.resAlg_refl U (a j))))
  exact (gsSimpDiff_eq F f (edgeChain O h) a).trans ((my_sum_two _).trans
    ((my_add_congr (altSign_congr _ e0) (altSign_congr _ e1)).trans (alt_two _ _)))

theorem hoch_single0 (m : GSCochain F 0 0) (U : P) (a : Fin 1 → F.alg U) :
    letI := F.algRing U; letI := F.modGroup U
    gsHochDiff F m (singletonChain O U) a =
      (F.bimod U).lsmul (a ⟨0, by omega⟩) (m (singletonChain O U) Fin.elim0) -
        (F.bimod U).rsmul (m (singletonChain O U) Fin.elim0) (a ⟨0, by omega⟩) := by
  refine (hoch0 (restrictBimod F (O.le_refl U)) (capp (m (singletonChain O U))) a).trans ?_
  rw [restrict_lsmul, restrict_rsmul, F.resAlg_refl] <;> rfl

theorem hoch_edge0 {U V : P} (c₁ : GSCochain F 1 0) (h : O.le V U) (a : Fin 1 → F.alg U) :
    letI := F.algRing U; letI := F.algRing V; letI := F.modGroup V
    gsHochDiff F c₁ (edgeChain O h) a =
      (F.bimod V).lsmul (F.resAlg h (a ⟨0, by omega⟩)) (c₁ (edgeChain O h) Fin.elim0) -
        (F.bimod V).rsmul (c₁ (edgeChain O h) Fin.elim0) (F.resAlg h (a ⟨0, by omega⟩)) :=
  hoch0 (restrictBimod F h) (capp (c₁ (edgeChain O h))) a

theorem hoch_single1 (d₁ : GSCochain F 0 1) (U : P) (a : Fin 2 → F.alg U) :
    letI := F.algRing U; letI := F.modGroup U
    gsHochDiff F d₁ (singletonChain O U) a =
      (F.bimod U).lsmul (a ⟨0, by omega⟩) (d₁ (singletonChain O U) (fun _ => a ⟨1, by omega⟩)) -
        d₁ (singletonChain O U) (fun _ => a ⟨0, by omega⟩ * a ⟨1, by omega⟩) +
        (F.bimod U).rsmul (d₁ (singletonChain O U) (fun _ => a ⟨0, by omega⟩)) (a ⟨1, by omega⟩) := by
  refine (hoch1 (restrictBimod F (O.le_refl U)) (capp (d₁ (singletonChain O U))) a).trans ?_
  rw [restrict_lsmul, restrict_rsmul, F.resAlg_refl, F.resAlg_refl] <;> rfl

theorem Z0_iff (m : GSCochain F 0 0) :
    ((∀ (c : Chain O 1) (a : Fin 0 → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c); gsSimpDiff F m c a = 0) ∧
      (∀ (c : Chain O 0) (a : Fin 1 → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c); gsHochDiff F m c a = 0)) ↔
    ((∀ {U V : P} (h : O.le V U),
        F.resMod h (m (singletonChain O U) Fin.elim0) = m (singletonChain O V) Fin.elim0) ∧
      (∀ (U : P) (x : F.alg U),
        letI := F.algRing U; letI := F.modGroup U
        (F.bimod U).lsmul x (m (singletonChain O U) Fin.elim0) =
          (F.bimod U).rsmul (m (singletonChain O U) Fin.elim0) x)) := by
  constructor
  · rintro ⟨hS, hH⟩
    refine ⟨fun {U V} h => ?_, fun U x => ?_⟩
    · have e := my_sub_eq_zero.mp ((simp_edge F m h Fin.elim0).symm.trans (hS (edgeChain O h) Fin.elim0))
      have e3 : capp (m (singletonChain O V)) (fun j => F.resAlg h ((Fin.elim0 : Fin 0 → F.alg U) j)) =
          capp (m (singletonChain O V)) Fin.elim0 :=
        congrArg (capp (m (singletonChain O V))) (funext fun j => j.elim0)
      exact (e.symm.trans e3)
    · exact my_sub_eq_zero.mp ((hoch_single0 F m U (fun _ => x)).symm.trans
        (hH (singletonChain O U) (fun _ => x)))
  · rintro ⟨hC, hZ⟩
    refine ⟨fun c a => ?_, fun c a => ?_⟩
    · obtain ⟨obj, anti⟩ := c
      obtain ⟨U, V, rfl⟩ : ∃ U V, obj = fun i => if i.val = 0 then U else V :=
        ⟨obj ⟨0, by omega⟩, obj ⟨1, by omega⟩, funext fun i => by
          obtain ⟨i, hi⟩ := i
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | n + 2, hi => exact absurd hi (by omega)⟩
      have h : O.le V U := anti ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
      obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
      have e1 : capp (m (singletonChain O V)) (fun j => F.resAlg h ((Fin.elim0 : Fin 0 → F.alg U) j)) =
          F.resMod h (m (singletonChain O U) Fin.elim0) :=
        (congrArg (capp (m (singletonChain O V))) (funext fun j => j.elim0)).trans (hC h).symm
      exact (simp_edge F m h Fin.elim0).trans (my_sub_eq_zero.mpr e1)
    · obtain ⟨obj, anti⟩ := c
      obtain ⟨U, rfl⟩ : ∃ U, obj = fun _ => U :=
        ⟨obj ⟨0, by omega⟩, funext fun i =>
          congrArg obj (Fin.ext (by have := i.isLt; show i.val = 0; omega))⟩
      exact (hoch_single0 F m U a).trans (my_sub_eq_zero.mpr (hZ U (a ⟨0, by omega⟩)))

theorem Z1_iff (c₁ : GSCochain F 1 0) (d₁ : GSCochain F 0 1) :
    ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
      (∀ (c : Chain O 1) (a : Fin 1 → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        gsSimpDiff F d₁ c a - gsHochDiff F c₁ c a = 0) ∧
      (∀ (c : Chain O 0) (a : Fin 2 → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c); gsHochDiff F d₁ c a = 0)) ↔
    ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
      (∀ {U V : P} (h : O.le V U) (x : F.alg U),
        letI := F.algRing V; letI := F.modGroup V
        d₁ (singletonChain O V) (fun _ => F.resAlg h x) -
          F.resMod h (d₁ (singletonChain O U) (fun _ => x)) =
          (F.bimod V).lsmul (F.resAlg h x) (c₁ (edgeChain O h) Fin.elim0) -
          (F.bimod V).rsmul (c₁ (edgeChain O h) Fin.elim0) (F.resAlg h x)) ∧
      (∀ (U : P) (x y : F.alg U),
        letI := F.algRing U; letI := F.modGroup U
        d₁ (singletonChain O U) (fun _ => x * y) =
          (F.bimod U).lsmul x (d₁ (singletonChain O U) (fun _ => y)) +
          (F.bimod U).rsmul (d₁ (singletonChain O U) (fun _ => x)) y)) := by
  constructor
  · rintro ⟨hS, hM, hH⟩
    refine ⟨hS, fun {U V} h x => ?_, fun U x y => ?_⟩
    · exact my_sub_eq_zero.mp ((my_sub_congr2 (simp_edge F d₁ h (fun _ => x))
        (hoch_edge0 F c₁ h (fun _ => x))).symm.trans (hM (edgeChain O h) (fun _ => x)))
    · have e := (hoch_single1 F d₁ U (fun i => if i.val = 0 then x else y)).symm.trans
        (hH (singletonChain O U) (fun i => if i.val = 0 then x else y))
      exact (my_sub_eq_zero.mp ((my_sub_add _ _ _).symm.trans e)).symm
  · rintro ⟨hS, hM, hD⟩
    refine ⟨hS, fun c a => ?_, fun c a => ?_⟩
    · obtain ⟨obj, anti⟩ := c
      obtain ⟨U, V, rfl⟩ : ∃ U V, obj = fun i => if i.val = 0 then U else V :=
        ⟨obj ⟨0, by omega⟩, obj ⟨1, by omega⟩, funext fun i => by
          obtain ⟨i, hi⟩ := i
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | n + 2, hi => exact absurd hi (by omega)⟩
      have h : O.le V U := anti ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
      obtain ⟨x, rfl⟩ : ∃ x, a = fun _ => x :=
        ⟨a ⟨0, by omega⟩, funext fun j =>
          congrArg a (Fin.ext (by have := j.isLt; show j.val = 0; omega))⟩
      exact (my_sub_congr2 (simp_edge F d₁ h (fun _ => x)) (hoch_edge0 F c₁ h (fun _ => x))).trans
        (my_sub_eq_zero.mpr (hM h x))
    · obtain ⟨obj, anti⟩ := c
      obtain ⟨U, rfl⟩ : ∃ U, obj = fun _ => U :=
        ⟨obj ⟨0, by omega⟩, funext fun i =>
          congrArg obj (Fin.ext (by have := i.isLt; show i.val = 0; omega))⟩
      exact (hoch_single1 F d₁ U a).trans ((my_sub_add _ _ _).trans
        (my_sub_eq_zero.mpr (hD U _ _).symm))

end GS

-- The concrete witness

def oneMod : (b : Bool) → t2Presheaf.mod b
  | true => (⟨1, 0, 1⟩ : T2Z)
  | false => (1 : Int)

def mOne : GSCochain t2Presheaf 0 0 := fun c _ => oneMod (chainLast c)

def gval : (b : Bool) → t2Presheaf.mod b
  | true => (⟨0, 0, 1⟩ : T2Z)
  | false => (1 : Int)

def gT : GSCochain t2Presheaf 0 0 := fun c _ => gval (chainLast c)

theorem part2 :
    (∀ {P : Type w} (O : Poset P) (F : PresheafAlgBimod O),
      (∀ (U : P),
        letI := F.algRing U
        letI := F.modGroup U
        let B := F.bimod U
        (∀ m : F.mod U, envAct B 1 1 m = m) ∧
        (∀ (a₁ a₂ b₁ b₂ : F.alg U) (m : F.mod U),
          envAct B (a₁ * a₂) (b₂ * b₁) m = envAct B a₁ b₁ (envAct B a₂ b₂ m)) ∧
        (∀ (a₁ a₂ b : F.alg U) (m : F.mod U),
          envAct B (a₁ + a₂) b m = envAct B a₁ b m + envAct B a₂ b m) ∧
        (∀ (a b₁ b₂ : F.alg U) (m : F.mod U),
          envAct B a (b₁ + b₂) m = envAct B a b₁ m + envAct B a b₂ m) ∧
        (∀ (a b : F.alg U) (m₁ m₂ : F.mod U),
          envAct B a b (m₁ + m₂) = envAct B a b m₁ + envAct B a b m₂)) ∧
      (∀ {U V : P} (h : O.le V U) (a b : F.alg U) (m : F.mod U),
        letI := F.algRing U; letI := F.algRing V
        letI := F.modGroup U; letI := F.modGroup V
        F.resMod h (envAct (F.bimod U) a b m) =
          envAct (F.bimod V) (F.resAlg h a) (F.resAlg h b) (F.resMod h m))) := by
  intro P O F
  refine ⟨fun U => ⟨env_one _, env_mul _, env_add_left _, env_add_right _, env_add_m _⟩, ?_⟩
  intro U V h a b m
  exact env_restrict F h a b m

theorem part3 :
    (∀ {P : Type w} (O : Poset P) (F : PresheafAlgBimod O),
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 2))
          (a : Fin q → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        gsSimpDiff F (gsSimpDiff F f) c a = 0) ∧
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O p)
          (a : Fin (q + 2) → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        gsHochDiff F (gsHochDiff F f) c a = 0) ∧
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
          (a : Fin (q + 1) → F.alg (chainHead c)),
        gsSimpDiff F (gsHochDiff F f) c a = gsHochDiff F (gsSimpDiff F f) c a) ∧
      (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
          (a : Fin (q + 1) → F.alg (chainHead c)),
        letI := F.modGroup (chainLast c)
        altSign p (gsSimpDiff F (gsHochDiff F f) c a) +
          altSign (p + 1) (gsHochDiff F (gsSimpDiff F f) c a) = 0) ∧
      (∀ (m : GSCochain F 0 0),
        ((∀ (c : Chain O 1) (a : Fin 0 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsSimpDiff F m c a = 0) ∧
          (∀ (c : Chain O 0) (a : Fin 1 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsHochDiff F m c a = 0)) ↔
        ((∀ {U V : P} (h : O.le V U),
            F.resMod h (m (singletonChain O U) Fin.elim0) =
              m (singletonChain O V) Fin.elim0) ∧
          (∀ (U : P) (x : F.alg U),
            letI := F.algRing U; letI := F.modGroup U
            (F.bimod U).lsmul x (m (singletonChain O U) Fin.elim0) =
              (F.bimod U).rsmul (m (singletonChain O U) Fin.elim0) x))) ∧
      (∀ (c₁ : GSCochain F 1 0) (d₁ : GSCochain F 0 1),
        ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
          (∀ (c : Chain O 1) (a : Fin 1 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c)
            gsSimpDiff F d₁ c a - gsHochDiff F c₁ c a = 0) ∧
          (∀ (c : Chain O 0) (a : Fin 2 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsHochDiff F d₁ c a = 0)) ↔
        ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
            letI := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
          (∀ {U V : P} (h : O.le V U) (x : F.alg U),
            letI := F.algRing V; letI := F.modGroup V
            d₁ (singletonChain O V) (fun _ => F.resAlg h x) -
              F.resMod h (d₁ (singletonChain O U) (fun _ => x)) =
              (F.bimod V).lsmul (F.resAlg h x) (c₁ (edgeChain O h) Fin.elim0) -
              (F.bimod V).rsmul (c₁ (edgeChain O h) Fin.elim0) (F.resAlg h x)) ∧
          (∀ (U : P) (x y : F.alg U),
            letI := F.algRing U; letI := F.modGroup U
            d₁ (singletonChain O U) (fun _ => x * y) =
              (F.bimod U).lsmul x (d₁ (singletonChain O U) (fun _ => y)) +
              (F.bimod U).rsmul (d₁ (singletonChain O U) (fun _ => x)) y)))) := by
  intro P O F
  exact ⟨fun p q f c a => simp_sq F f c a, fun p q f c a => hoch_gs_sq F f c a,
    fun p q f c a => simp_hoch_comm F f c a, fun p q f c a => anticomm F f c a,
    fun m => Z0_iff F m, fun c₁ d₁ => Z1_iff F c₁ d₁⟩

theorem part4 :
    ((⟨1, 0, 0⟩ : T2Z) * ⟨0, 1, 0⟩ ≠ (⟨0, 1, 0⟩ : T2Z) * ⟨1, 0, 0⟩ ∧
      (∃ m : GSCochain t2Presheaf 0 0,
        m (singletonChain sierpPoset true) Fin.elim0 = (⟨1, 0, 1⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 1) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf m c a = 0) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf m c a = 0)) ∧
      (¬ ∃ m : GSCochain t2Presheaf 0 0,
        m (singletonChain sierpPoset true) Fin.elim0 = (⟨1, 0, 0⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf m c a = 0)) ∧
      (∃ (c₁ : GSCochain t2Presheaf 1 0) (d₁ : GSCochain t2Presheaf 0 1),
        c₁ (edgeChain sierpPoset (Or.inl rfl : sierpPoset.le false true)) Fin.elim0 = (1 : Int) ∧
        d₁ (singletonChain sierpPoset true) (fun _ => (⟨0, 1, 0⟩ : T2Z)) = (⟨0, 1, 0⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 2) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf c₁ c a = 0) ∧
        (∀ (c : Chain sierpPoset 1) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c)
          gsSimpDiff t2Presheaf d₁ c a - gsHochDiff t2Presheaf c₁ c a = 0) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 2 → t2Presheaf.alg (chainHead c)),
          letI := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf d₁ c a = 0))) := by
  refine ⟨?_, ⟨mOne, rfl, (Z0_iff t2Presheaf mOne).mpr ⟨?_, ?_⟩⟩, ?_,
    ⟨gsSimpDiff t2Presheaf gT, gsHochDiff t2Presheaf gT, rfl, rfl,
      fun c a => simp_sq t2Presheaf gT c a,
      fun c a => (my_sub_congr _ (simp_hoch_comm t2Presheaf gT c a)).trans (my_sub_self _),
      fun c a => hoch_gs_sq t2Presheaf gT c a⟩⟩
  · intro h
    exact absurd (congrArg T2Z.b h) (by decide)
  · intro U V h
    cases U <;> cases V
    · rfl
    · rcases h with h | h <;> cases h
    · rfl
    · rfl
  · intro U x
    cases U
    · exact (@mul_one Int _ x).trans (@one_mul Int _ x).symm
    · exact (@mul_one T2Z _ x).trans (@one_mul T2Z _ x).symm
  · rintro ⟨m, hm, hH⟩
    have e := my_sub_eq_zero.mp ((hoch_single0 t2Presheaf m true
      (fun _ => (⟨0, 1, 0⟩ : T2Z))).symm.trans
      (hH (singletonChain sierpPoset true) (fun _ => (⟨0, 1, 0⟩ : T2Z))))
    rw [hm] at e
    exact absurd (congrArg T2Z.b e) (by decide)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_408126.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4⟩
