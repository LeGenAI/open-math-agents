import OMAStatements.S_mo_373040
import Mathlib

namespace Sol

open OMA.S_mo_373040
open Finset

/- Conversions of the custom sums -/

theorem finSumEq : ∀ (n : Nat) (f : Fin n → Int), finSum n f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, finSumEq n, Fin.sum_univ_castSucc]

theorem maskSnocEq {k : Nat} (s : Fin k → Bool) (b : Bool) :
    maskSnoc s b = Fin.snoc (α := fun _ => Bool) s b := by
  funext i
  unfold maskSnoc Fin.snoc
  by_cases h : i.val < k
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

theorem maskSumEq : ∀ (k : Nat) (f : (Fin k → Bool) → Int), maskSum k f = ∑ s, f s
  | 0, f => by
    rw [maskSum, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | k + 1, f => by
    rw [maskSum, maskSumEq k, maskSumEq k]
    have e := Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (k + 1) => Bool)
      (fun p => f (Fin.snoc (α := fun _ => Bool) p.2 p.1)) f (fun p => rfl)
    rw [← e, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [maskSnocEq]
    exact add_comm _ _

theorem maskEqIff : ∀ {k : Nat} (s t : Fin k → Bool), maskEq s t = true ↔ s = t
  | 0, s, t => by
    simp only [maskEq, true_iff]
    funext i
    exact i.elim0
  | k + 1, s, t => by
    rw [maskEq, Bool.and_eq_true, beq_iff_eq,
      maskEqIff (fun i => s i.castSucc) (fun i => t i.castSucc)]
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact congrFun h2 j
      · exact h1
    · rintro rfl
      exact ⟨rfl, rfl⟩

theorem iteCongrProp {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : Int) :
    (if p then a else b) = if q then a else b := by
  by_cases hq : q
  · rw [if_pos (h.2 hq), if_pos hq]
  · rw [if_neg (fun hp => hq (h.1 hp)), if_neg hq]

theorem iteMulIte {p q : Prop} [Decidable p] [Decidable q] (a b : Int) :
    (if p then a else 0) * (if q then b else 0) = if p ∧ q then a * b else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem basisApply {k : Nat} (s t : Fin k → Bool) :
    basis s t = if s = t then 1 else 0 := by
  unfold basis
  exact iteCongrProp (maskEqIff s t) 1 0

theorem sumBasisMul {k : Nat} (s : Fin k → Bool) (F : (Fin k → Bool) → Int) :
    ∑ x, basis s x * F x = F s := by
  simp only [basisApply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/- Koszul signs -/

theorem ksDef (n : Int) : koszulSign n = if n % 2 = 0 then 1 else -1 := by
  unfold koszulSign
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (by simp [h])]
  · rw [if_neg h, if_neg (by simpa using h)]

theorem ksAdd (a b : Int) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  rw [ksDef, ksDef, ksDef]
  split_ifs <;> omega

theorem ksSucc (a : Int) : koszulSign (a + 1) = -koszulSign a := by
  rw [ksDef, ksDef]
  split_ifs <;> omega

theorem ksCongr {a b : Int} (h : (a - b) % 2 = 0) : koszulSign a = koszulSign b := by
  rw [ksDef, ksDef]
  split_ifs <;> omega

theorem ksCongr2 (a b c : Int) (h : a = b + 2 * c) : koszulSign a = koszulSign b :=
  ksCongr (by subst h; omega)

theorem ksZero : koszulSign 0 = 1 := by decide

theorem ksEven (n : Nat) : koszulSign ((2 * n : Nat) : Int) = 1 := by
  rw [ksDef, if_pos (by omega)]

/- Mask lemmas -/

theorem eraseApply {k : Nat} (s : Fin k → Bool) (i l : Fin k) :
    maskErase s i l = if l = i then false else s l := by
  unfold maskErase
  by_cases h : l = i
  · simp [h]
  · simp [h]

theorem eraseSelf {k : Nat} (s : Fin k → Bool) (i : Fin k) : maskErase s i i = false := by
  simp [eraseApply]

theorem eraseNe {k : Nat} (s : Fin k → Bool) {i l : Fin k} (h : l ≠ i) :
    maskErase s i l = s l := by
  simp [eraseApply, h]

theorem eraseSub {k : Nat} (s : Fin k → Bool) (i l : Fin k) (h : maskErase s i l = true) :
    s l = true := by
  by_cases hl : l = i
  · rw [hl, eraseSelf] at h; exact absurd h (by simp)
  · rwa [eraseNe s hl] at h

theorem eraseComm {k : Nat} (s : Fin k → Bool) (i j : Fin k) :
    maskErase (maskErase s i) j = maskErase (maskErase s j) i := by
  funext l
  simp only [eraseApply]
  split_ifs <;> simp_all

theorem eraseOfFalse {k : Nat} (s : Fin k → Bool) (i : Fin k) (h : s i = false) :
    maskErase s i = s := by
  funext l
  rw [eraseApply]
  split_ifs with hl
  · rw [hl, h]
  · rfl

theorem unionComm {k : Nat} (s t : Fin k → Bool) : maskUnion s t = maskUnion t s := by
  funext l
  simp [maskUnion, Bool.or_comm]

theorem unionAssoc {k : Nat} (s t w : Fin k → Bool) :
    maskUnion (maskUnion s t) w = maskUnion s (maskUnion t w) := by
  funext l
  simp [maskUnion, Bool.or_assoc]

theorem unionEmptyLeft {k : Nat} (t : Fin k → Bool) : maskUnion (fun _ => false) t = t := by
  funext l
  simp [maskUnion]

theorem unionEmptyRight {k : Nat} (s : Fin k → Bool) : maskUnion s (fun _ => false) = s := by
  funext l
  simp [maskUnion]

theorem unionEraseLeft {k : Nat} (s t : Fin k → Bool) (i : Fin k) (ht : t i = false) :
    maskErase (maskUnion s t) i = maskUnion (maskErase s i) t := by
  funext l
  simp only [eraseApply, maskUnion]
  split_ifs with hl
  · rw [hl, ht]; rfl
  · rfl

theorem unionEraseRight {k : Nat} (s t : Fin k → Bool) (i : Fin k) (hs : s i = false) :
    maskErase (maskUnion s t) i = maskUnion s (maskErase t i) := by
  funext l
  simp only [eraseApply, maskUnion]
  split_ifs with hl
  · rw [hl, hs]; rfl
  · rfl

/- Counting functions as integer sums -/

theorem cardEq {k : Nat} (s : Fin k → Bool) :
    (maskCard s : Int) = ∑ i, if s i = true then (1 : Int) else 0 := by
  unfold maskCard
  rw [finSumEq, Int.toNat_of_nonneg (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))]

theorem posEq {k : Nat} (s : Fin k → Bool) (i : Fin k) :
    (maskPos s i : Int) = ∑ j, if s j = true ∧ j < i then (1 : Int) else 0 := by
  unfold maskPos
  rw [finSumEq, Int.toNat_of_nonneg (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))]
  refine Finset.sum_congr rfl (fun j _ => iteCongrProp ?_ 1 0)
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

theorem invEq {k : Nat} (s t : Fin k → Bool) :
    (maskInv s t : Int) = ∑ a, ∑ b, if s a = true ∧ t b = true ∧ b < a then (1 : Int) else 0 := by
  unfold maskInv
  simp only [finSumEq]
  rw [Int.toNat_of_nonneg (Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)))]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => iteCongrProp ?_ 1 0))
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact Iff.rfl

def above {k : Nat} (s : Fin k → Bool) (i : Fin k) : Int :=
  ∑ l, if s l = true ∧ i < l then (1 : Int) else 0

def Disj {k : Nat} (s t : Fin k → Bool) : Prop := ∀ l, s l = true → t l = false

theorem sumUpdate {k : Nat} (f g : Fin k → Int) (i : Fin k) (h : ∀ l, l ≠ i → f l = g l) :
    ∑ l, f l = ∑ l, g l - g i + f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    Finset.sum_congr rfl (fun l hl => h l (Finset.ne_of_mem_erase hl))]
  ring

theorem cardErase {k : Nat} (s : Fin k → Bool) (i : Fin k) (hi : s i = true) :
    (maskCard (maskErase s i) : Int) = maskCard s - 1 := by
  rw [cardEq, cardEq, sumUpdate (fun l => if maskErase s i l = true then (1 : Int) else 0)
    (fun l => if s l = true then (1 : Int) else 0) i (fun l hl => by simp only [eraseNe s hl])]
  simp [eraseSelf, hi]

theorem posErase {k : Nat} (s : Fin k → Bool) (i j : Fin k) :
    (maskPos (maskErase s i) j : Int) = maskPos s j - if s i = true ∧ i < j then 1 else 0 := by
  rw [posEq, posEq, sumUpdate (fun l => if maskErase s i l = true ∧ l < j then (1 : Int) else 0)
    (fun l => if s l = true ∧ l < j then (1 : Int) else 0) i (fun l hl => by simp only [eraseNe s hl])]
  simp [eraseSelf]

theorem posUnion {k : Nat} {s t : Fin k → Bool} (hd : Disj s t) (i : Fin k) :
    (maskPos (maskUnion s t) i : Int) = maskPos s i + maskPos t i := by
  rw [posEq, posEq, posEq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have := hd l
  simp only [maskUnion]
  rcases Bool.eq_false_or_eq_true (s l) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (t l) with h2 | h2 <;> simp_all

theorem invUnionLeft {k : Nat} {s t : Fin k → Bool} (hd : Disj s t) (w : Fin k → Bool) :
    (maskInv (maskUnion s t) w : Int) = maskInv s w + maskInv t w := by
  rw [invEq, invEq, invEq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have := hd a
  simp only [maskUnion]
  rcases Bool.eq_false_or_eq_true (s a) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (t a) with h2 | h2 <;> simp_all

theorem invUnionRight {k : Nat} (s : Fin k → Bool) {t w : Fin k → Bool} (hd : Disj t w) :
    (maskInv s (maskUnion t w) : Int) = maskInv s t + maskInv s w := by
  rw [invEq, invEq, invEq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have := hd b
  simp only [maskUnion]
  rcases Bool.eq_false_or_eq_true (t b) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (w b) with h2 | h2 <;> simp_all

theorem invAddInv {k : Nat} {s t : Fin k → Bool} (hd : Disj s t) :
    (maskInv s t : Int) + maskInv t s = (maskCard s : Int) * maskCard t := by
  rw [invEq, invEq, cardEq, cardEq, Finset.sum_mul_sum]
  have e : (∑ a, ∑ b, if t a = true ∧ s b = true ∧ b < a then (1 : Int) else 0) =
      ∑ a, ∑ b, if t b = true ∧ s a = true ∧ a < b then (1 : Int) else 0 := Finset.sum_comm
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hda := hd a
  rcases lt_trichotomy a b with h | h | h
  · rcases Bool.eq_false_or_eq_true (s a) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (t b) with h2 | h2 <;> simp [h, lt_asymm h, h1, h2]
  · subst h
    rcases Bool.eq_false_or_eq_true (s a) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (t a) with h2 | h2 <;> simp_all
  · rcases Bool.eq_false_or_eq_true (s a) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (t b) with h2 | h2 <;> simp [h, lt_asymm h, h1, h2]

theorem cardSplit {k : Nat} (s : Fin k → Bool) (i : Fin k) (hi : s i = false) :
    (maskCard s : Int) = maskPos s i + above s i := by
  rw [cardEq, posEq, above, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases lt_trichotomy l i with h | h | h
  · simp [h, lt_asymm h]
  · subst h
    simp [hi]
  · simp [h, lt_asymm h]

theorem invEraseLeft {k : Nat} (s : Fin k → Bool) (i : Fin k) (hi : s i = true)
    (t : Fin k → Bool) :
    (maskInv (maskErase s i) t : Int) = maskInv s t - maskPos t i := by
  rw [invEq, invEq, posEq,
    sumUpdate (fun a => ∑ b, if maskErase s i a = true ∧ t b = true ∧ b < a then (1 : Int) else 0)
      (fun a => ∑ b, if s a = true ∧ t b = true ∧ b < a then (1 : Int) else 0) i
      (fun l hl => by simp only [eraseNe s hl])]
  simp [eraseSelf, hi]

theorem invEraseRight {k : Nat} (s t : Fin k → Bool) (i : Fin k) (hi : t i = true) :
    (maskInv s (maskErase t i) : Int) = maskInv s t - above s i := by
  rw [invEq, invEq, above, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sumUpdate (fun b => if s a = true ∧ maskErase t i b = true ∧ b < a then (1 : Int) else 0)
      (fun b => if s a = true ∧ t b = true ∧ b < a then (1 : Int) else 0) i
      (fun l hl => by simp only [eraseNe t hl])]
  simp [eraseSelf, hi]

theorem invEmptyLeft {k : Nat} (t : Fin k → Bool) :
    (maskInv (fun _ : Fin k => false) t : Int) = 0 := by
  rw [invEq]; simp

theorem invEmptyRight {k : Nat} (s : Fin k → Bool) :
    (maskInv s (fun _ : Fin k => false) : Int) = 0 := by
  rw [invEq]; simp

/- Joins in a subspace lattice -/

theorem joinOfZero (L : SubspaceLattice) (A : Fin 0 → L.Elem) (s : Fin 0 → Bool) :
    joinOf L A s = L.bot := rfl

theorem joinOfSucc (L : SubspaceLattice) {k : Nat} (A : Fin (k + 1) → L.Elem)
    (s : Fin (k + 1) → Bool) :
    joinOf L A s = if s (Fin.last k) = true then
      L.join (joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc)) (A (Fin.last k))
    else joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc) := rfl

theorem joinLeIff (L : SubspaceLattice) (x y z : L.Elem) :
    L.le (L.join x y) z ↔ L.le x z ∧ L.le y z :=
  ⟨fun h => ⟨L.le_trans _ _ _ (L.le_join_left x y) h, L.le_trans _ _ _ (L.le_join_right x y) h⟩,
    fun h => L.join_le _ _ _ h.1 h.2⟩

theorem joinOfLeIff (L : SubspaceLattice) : ∀ {k : Nat} (A : Fin k → L.Elem)
    (s : Fin k → Bool) (z : L.Elem),
    L.le (joinOf L A s) z ↔ ∀ i, s i = true → L.le (A i) z
  | 0, A, s, z => ⟨fun _ i => i.elim0, fun _ => L.bot_le z⟩
  | k + 1, A, s, z => by
    have ih : L.le (joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc)) z ↔
        ∀ i : Fin k, s i.castSucc = true → L.le (A i.castSucc) z :=
      joinOfLeIff L (fun i => A i.castSucc) (fun i => s i.castSucc) z
    rw [joinOfSucc, Fin.forall_fin_succ']
    by_cases h : s (Fin.last k) = true
    · rw [if_pos h, joinLeIff, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h⟩
    · rw [if_neg h, ih]
      constructor
      · intro h1; exact ⟨h1, fun h' => absurd h' h⟩
      · rintro ⟨h1, _⟩; exact h1

theorem leJoinOf (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool)
    (i : Fin k) (hi : s i = true) : L.le (A i) (joinOf L A s) :=
  (joinOfLeIff L A s _).1 (L.le_refl _) i hi

theorem joinOfMono (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool)
    (h : ∀ i, s i = true → t i = true) : L.le (joinOf L A s) (joinOf L A t) :=
  (joinOfLeIff L A s _).2 (fun i hi => leJoinOf L A t i (h i hi))

theorem joinOfUnion (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool) :
    joinOf L A (maskUnion s t) = L.join (joinOf L A s) (joinOf L A t) := by
  apply L.le_antisymm
  · rw [joinOfLeIff]
    intro i hi
    simp only [maskUnion, Bool.or_eq_true] at hi
    rcases hi with h | h
    · exact L.le_trans _ _ _ (leJoinOf L A s i h) (L.le_join_left _ _)
    · exact L.le_trans _ _ _ (leJoinOf L A t i h) (L.le_join_right _ _)
  · exact L.join_le _ _ _ (joinOfMono L A _ _ (fun i h => by simp [maskUnion, h]))
      (joinOfMono L A _ _ (fun i h => by simp [maskUnion, h]))

theorem joinOfEmpty (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) :
    joinOf L A (fun _ => false) = L.bot :=
  L.le_antisymm _ _ ((joinOfLeIff L A _ _).2 (fun i h => absurd h (by simp))) (L.bot_le _)

theorem joinOfEraseLe (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool)
    (i : Fin k) : L.le (joinOf L A (maskErase s i)) (joinOf L A s) :=
  joinOfMono L A _ _ (fun l h => eraseSub s i l h)

theorem cdimJoinLe (L : SubspaceLattice) (x y : L.Elem) :
    L.cdim (L.join x y) ≤ L.cdim x + L.cdim y := by
  have := L.cdim_submod x y
  omega

theorem eqOfLeCdim (L : SubspaceLattice) {x y : L.Elem} (hle : L.le x y)
    (hc : L.cdim y ≤ L.cdim x) : x = y := by
  by_contra hne
  have := L.cdim_strict_mono x y hle hne
  omega

theorem cdimJoinOfLe (L : SubspaceLattice) : ∀ {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool),
    (L.cdim (joinOf L A s) : Int) ≤ ∑ i, if s i = true then (L.cdim (A i) : Int) else 0
  | 0, A, s => by rw [joinOfZero, L.cdim_bot]; simp
  | k + 1, A, s => by
    have ih : (L.cdim (joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc)) : Int) ≤
        ∑ i : Fin k, if s i.castSucc = true then (L.cdim (A i.castSucc) : Int) else 0 :=
      cdimJoinOfLe L (fun i => A i.castSucc) (fun i => s i.castSucc)
    rw [joinOfSucc, Fin.sum_univ_castSucc]
    by_cases h : s (Fin.last k) = true
    · rw [if_pos h, if_pos h]
      have := cdimJoinLe L (joinOf L (fun i => A i.castSucc) (fun i => s i.castSucc))
        (A (Fin.last k))
      omega
    · rw [if_neg h, if_neg h]
      omega

/- Transversality and the coefficient normal forms -/

abbrev Tr (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool) : Prop :=
  L.cdim (joinOf L A s) + L.cdim (joinOf L A t) = L.cdim (joinOf L A (maskUnion s t))

def mw (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool) : Int :=
  if Tr L A s t then koszulSign (maskInv s t : Int) else 0

def dw (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool) (i : Fin k) :
    Int :=
  if s i = true ∧ L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = true then
    koszulSign (maskPos s i : Int) else 0

theorem dcoef (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool) :
    diffBasisCoeff L A s t = ∑ i, if maskErase s i = t then dw L A s i else 0 := by
  unfold diffBasisCoeff dw
  rw [finSumEq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : ((s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s) &&
      maskEq (maskErase s i) t) = true) ↔
      ((s i = true ∧ L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = true) ∧
        maskErase s i = t) := by
    rw [Bool.and_eq_true, Bool.and_eq_true, maskEqIff]
  rw [iteCongrProp e]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem mcoef (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t u : Fin k → Bool) :
    mulBasisCoeff L A s t u = if maskUnion s t = u then mw L A s t else 0 := by
  unfold mulBasisCoeff mw
  have e : ((L.cdim (joinOf L A s) + L.cdim (joinOf L A t) ==
      L.cdim (joinOf L A (maskUnion s t))) && maskEq (maskUnion s t) u) = true ↔
      (Tr L A s t ∧ maskUnion s t = u) := by
    rw [Bool.and_eq_true, beq_iff_eq, maskEqIff]
  rw [iteCongrProp e]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem sumDMul (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (r : Fin k → Bool)
    (F : (Fin k → Bool) → Int) :
    ∑ x, diffBasisCoeff L A r x * F x = ∑ i, dw L A r i * F (maskErase r i) := by
  simp only [dcoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem sumMMul (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool)
    (F : (Fin k → Bool) → Int) :
    ∑ v, mulBasisCoeff L A s t v * F v = mw L A s t * F (maskUnion s t) := by
  simp only [mcoef, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem diffApply (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f : Cochain k)
    (v : Fin k → Bool) : atomicDiff L A f v = ∑ u, f u * diffBasisCoeff L A u v := by
  simp only [atomicDiff, maskSumEq]

theorem mulApply (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f g : Cochain k)
    (u : Fin k → Bool) :
    atomicMul L A f g u = ∑ a, ∑ b, f a * g b * mulBasisCoeff L A a b u := by
  simp only [atomicMul, maskSumEq]

theorem diffBasis (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s v : Fin k → Bool) :
    atomicDiff L A (basis s) v = diffBasisCoeff L A s v := by
  rw [diffApply]
  exact sumBasisMul s (fun u => diffBasisCoeff L A u v)

theorem mulBasisLeft (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool)
    (g : Cochain k) (v : Fin k → Bool) :
    atomicMul L A (basis s) g v = ∑ b, g b * mulBasisCoeff L A s b v := by
  rw [mulApply]
  calc ∑ a, ∑ b, basis s a * g b * mulBasisCoeff L A a b v
      = ∑ a, basis s a * ∑ b, g b * mulBasisCoeff L A a b v := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
    _ = ∑ b, g b * mulBasisCoeff L A s b v :=
        sumBasisMul s (fun a => ∑ b, g b * mulBasisCoeff L A a b v)

theorem mulBasisRight (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f : Cochain k)
    (t v : Fin k → Bool) :
    atomicMul L A f (basis t) v = ∑ a, f a * mulBasisCoeff L A a t v := by
  rw [mulApply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  calc ∑ b, f a * basis t b * mulBasisCoeff L A a b v
      = ∑ b, basis t b * (f a * mulBasisCoeff L A a b v) :=
        Finset.sum_congr rfl (fun b _ => by ring)
    _ = f a * mulBasisCoeff L A a t v := sumBasisMul t (fun b => f a * mulBasisCoeff L A a b v)

theorem mulBB (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t u : Fin k → Bool) :
    atomicMul L A (basis s) (basis t) u = mulBasisCoeff L A s t u := by
  rw [mulBasisLeft]
  exact sumBasisMul t (fun b => mulBasisCoeff L A s b u)

/- The square of the differential -/

theorem ddPair (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (r : Fin k → Bool)
    (i j : Fin k) (hij : i ≠ j) :
    dw L A r i * dw L A (maskErase r i) j = -(dw L A r j * dw L A (maskErase r j) i) := by
  classical
  have key : ∀ i j : Fin k, i ≠ j →
      (((r i = true ∧ L.beq (joinOf L A (maskErase r i)) (joinOf L A r) = true) ∧
        (maskErase r i j = true ∧ L.beq (joinOf L A (maskErase (maskErase r i) j))
          (joinOf L A (maskErase r i)) = true)) ↔
      (r i = true ∧ r j = true ∧ joinOf L A (maskErase (maskErase r i) j) = joinOf L A r)) := by
    intro i j hij
    rw [L.beq_iff, L.beq_iff, eraseNe r (Ne.symm hij)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h3, h4.trans h2⟩
    · rintro ⟨h1, h2, h3⟩
      have l1 := joinOfEraseLe L A (maskErase r i) j
      have l2 := joinOfEraseLe L A r i
      have e1 : joinOf L A (maskErase r i) = joinOf L A r :=
        L.le_antisymm _ _ l2 (by rw [← h3]; exact l1)
      exact ⟨⟨h1, e1⟩, h2, h3.trans e1.symm⟩
  unfold dw
  rw [iteMulIte, iteMulIte, iteCongrProp (key i j hij), iteCongrProp (key j i (Ne.symm hij)),
    eraseComm r j i]
  by_cases h : r i = true ∧ r j = true ∧
      joinOf L A (maskErase (maskErase r i) j) = joinOf L A r
  · rw [if_pos h, if_pos (And.intro h.2.1 (And.intro h.1 h.2.2)), ← ksAdd, ← ksAdd, ← ksSucc]
    apply ksCongr
    rw [posErase, posErase]
    rcases lt_or_gt_of_ne hij with hl | hl
    · rw [if_pos (And.intro h.1 hl),
        if_neg (show ¬ (r j = true ∧ j < i) from fun h' => absurd h'.2 (lt_asymm hl))]
      omega
    · rw [if_neg (show ¬ (r i = true ∧ i < j) from fun h' => absurd h'.2 (lt_asymm hl)),
        if_pos (And.intro h.2.1 hl)]
      omega
  · rw [if_neg h, if_neg (show ¬ (r j = true ∧ r i = true ∧
      joinOf L A (maskErase (maskErase r i) j) = joinOf L A r) from
        fun h' => h (And.intro h'.2.1 (And.intro h'.1 h'.2.2))), neg_zero]

theorem antisymSum {ι : Type} [Fintype ι] (T : ι → ι → Int) (h : ∀ i j, T i j = -T j i) :
    ∑ i, ∑ j, T i j = 0 := by
  have h2 : ∑ i, ∑ j, T i j = -∑ i, ∑ j, T i j := by
    calc ∑ i, ∑ j, T i j = ∑ i, ∑ j, -T j i :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h i j))
      _ = ∑ j, ∑ i, -T j i := Finset.sum_comm
      _ = -∑ i, ∑ j, T i j := by simp only [Finset.sum_neg_distrib]
  linarith

theorem ddZero (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (r t : Fin k → Bool) :
    ∑ x, diffBasisCoeff L A r x * diffBasisCoeff L A x t = 0 := by
  rw [sumDMul]
  simp only [dcoef, Finset.mul_sum, mul_ite, mul_zero]
  refine antisymSum _ (fun i j => ?_)
  beta_reduce
  by_cases hij : i = j
  · subst hij
    have : dw L A (maskErase r i) i = 0 := by simp [dw, eraseSelf]
    simp [this]
  · rw [eraseComm r i j, ddPair L A r i j hij]
    split_ifs <;> simp

theorem ddMain (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f : Cochain k) :
    atomicDiff L A (atomicDiff L A f) = cochainZero k := by
  funext t
  simp only [diffApply, Finset.sum_mul, cochainZero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  rw [show (∑ x, f r * diffBasisCoeff L A r x * diffBasisCoeff L A x t) =
      f r * ∑ x, diffBasisCoeff L A r x * diffBasisCoeff L A x t by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)]
  rw [ddZero, mul_zero]

/- Grading, unit, and the two forms of the Orlik-Solomon specialization -/

theorem grading (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s t : Fin k → Bool)
    (h : diffBasisCoeff L A s t ≠ 0) :
    joinOf L A t = joinOf L A s ∧ atomicDeg L A t = atomicDeg L A s + 1 := by
  rw [dcoef] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases he : maskErase s i = t
  · rw [if_pos he] at hi
    subst he
    unfold dw at hi
    by_cases hc : s i = true ∧ L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = true
    · have hJ := (L.beq_iff _ _).1 hc.2
      refine ⟨hJ, ?_⟩
      unfold atomicDeg
      rw [hJ, cardErase s i hc.1]
      ring
    · exact absurd (if_neg hc) hi
  · exact absurd (if_neg he) hi

theorem mwEmptyLeft (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (t : Fin k → Bool) :
    mw L A (fun _ => false) t = 1 := by
  have hT : Tr L A (fun _ => false) t := by
    unfold Tr; rw [unionEmptyLeft, joinOfEmpty, L.cdim_bot, Nat.zero_add]
  unfold mw
  rw [if_pos hT, invEmptyLeft, ksZero]

theorem mwEmptyRight (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool) :
    mw L A s (fun _ => false) = 1 := by
  have hT : Tr L A s (fun _ => false) := by
    unfold Tr; rw [unionEmptyRight, joinOfEmpty, L.cdim_bot, Nat.add_zero]
  unfold mw
  rw [if_pos hT, invEmptyRight, ksZero]

theorem unitLeft (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f : Cochain k) :
    atomicMul L A (unitCochain k) f = f := by
  funext u
  rw [unitCochain, mulBasisLeft]
  simp only [mcoef, unionEmptyLeft, mwEmptyLeft, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem unitRight (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (f : Cochain k) :
    atomicMul L A f (unitCochain k) = f := by
  funext u
  rw [unitCochain, mulBasisRight]
  simp only [mcoef, unionEmptyRight, mwEmptyRight, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem osIndep (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool)
    (h1 : ∀ i, L.cdim (A i) = 1) (h2 : L.cdim (joinOf L A s) = maskCard s) :
    atomicDiff L A (basis s) = cochainZero k := by
  funext t
  rw [diffBasis, dcoef]
  simp only [cochainZero]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hz : dw L A s i = 0 := by
    unfold dw
    rw [if_neg]
    rintro ⟨hs, hb⟩
    have hJ := (L.beq_iff _ _).1 hb
    have h3 : (L.cdim (joinOf L A (maskErase s i)) : Int) ≤ maskCard (maskErase s i) := by
      rw [cardEq]
      refine (cdimJoinOfLe L A _).trans (le_of_eq (Finset.sum_congr rfl (fun l _ => ?_)))
      simp [h1 l]
    rw [hJ, h2, cardErase s i hs] at h3
    omega
  simp [hz]

theorem osCircuit (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool)
    (h : ∀ i, s i = true → joinOf L A (maskErase s i) = joinOf L A s) :
    atomicDiff L A (basis s) = osBoundary s := by
  funext t
  rw [diffBasis]
  unfold diffBasisCoeff osBoundary
  congr 1
  funext i
  rcases Bool.eq_false_or_eq_true (s i) with hs | hs
  · simp [hs, (L.beq_iff _ _).2 (h i hs)]
  · simp [hs]

/- Products: transversality bookkeeping -/

theorem trDisj (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (hA : ∀ i, 0 < L.cdim (A i))
    {s t : Fin k → Bool} (hT : Tr L A s t) : Disj s t := by
  intro l hs
  by_contra ht
  have ht' : t l = true := by simpa using ht
  have h1 : L.le (A l) (L.meet (joinOf L A s) (joinOf L A t)) :=
    L.le_meet _ _ _ (leJoinOf L A s l hs) (leJoinOf L A t l ht')
  have h2 := L.cdim_mono _ _ h1
  have h3 := L.cdim_submod (joinOf L A s) (joinOf L A t)
  have h4 := hA l
  have h5 : Tr L A s t := hT
  unfold Tr at h5
  rw [joinOfUnion] at h5
  omega

theorem trCongr (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) {s s' t t' : Fin k → Bool}
    (h1 : joinOf L A s' = joinOf L A s) (h2 : joinOf L A t' = joinOf L A t) :
    Tr L A s' t' ↔ Tr L A s t := by
  unfold Tr
  rw [joinOfUnion, joinOfUnion, h1, h2]

theorem tr3Left (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (a b c : Fin k → Bool) :
    (Tr L A a b ∧ Tr L A (maskUnion a b) c) ↔
      L.cdim (joinOf L A a) + L.cdim (joinOf L A b) + L.cdim (joinOf L A c) =
        L.cdim (joinOf L A (maskUnion (maskUnion a b) c)) := by
  have h1 := cdimJoinLe L (joinOf L A a) (joinOf L A b)
  have h2 := cdimJoinLe L (joinOf L A (maskUnion a b)) (joinOf L A c)
  rw [← joinOfUnion] at h1 h2
  unfold Tr
  constructor
  · rintro ⟨h3, h4⟩; omega
  · intro h3; exact ⟨by omega, by omega⟩

theorem tr3Right (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (a b c : Fin k → Bool) :
    (Tr L A b c ∧ Tr L A a (maskUnion b c)) ↔
      L.cdim (joinOf L A a) + L.cdim (joinOf L A b) + L.cdim (joinOf L A c) =
        L.cdim (joinOf L A (maskUnion a (maskUnion b c))) := by
  have h1 := cdimJoinLe L (joinOf L A b) (joinOf L A c)
  have h2 := cdimJoinLe L (joinOf L A a) (joinOf L A (maskUnion b c))
  rw [← joinOfUnion] at h1 h2
  unfold Tr
  constructor
  · rintro ⟨h3, h4⟩; omega
  · intro h3; exact ⟨by omega, by omega⟩

theorem mwAssoc (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (hA : ∀ i, 0 < L.cdim (A i))
    (a b c : Fin k → Bool) :
    mw L A a b * mw L A (maskUnion a b) c = mw L A b c * mw L A a (maskUnion b c) := by
  unfold mw
  rw [iteMulIte, iteMulIte]
  by_cases h : Tr L A a b ∧ Tr L A (maskUnion a b) c
  · have h' : Tr L A b c ∧ Tr L A a (maskUnion b c) := by
      rw [tr3Right, ← unionAssoc]; exact (tr3Left L A a b c).1 h
    rw [if_pos h, if_pos h', ← ksAdd, ← ksAdd, invUnionLeft (trDisj L A hA h.1),
      invUnionRight a (trDisj L A hA h'.1)]
    congr 1
    ring
  · have h' : ¬ (Tr L A b c ∧ Tr L A a (maskUnion b c)) := by
      rw [tr3Right, ← unionAssoc, ← tr3Left]; exact h
    rw [if_neg h, if_neg h']

theorem mwComm (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (hA : ∀ i, 0 < L.cdim (A i))
    (s t : Fin k → Bool) :
    mw L A s t = koszulSign (atomicDeg L A s * atomicDeg L A t) * mw L A t s := by
  have hiff : Tr L A s t ↔ Tr L A t s := by
    unfold Tr; rw [unionComm t s, Nat.add_comm (L.cdim (joinOf L A t))]
  unfold mw
  by_cases hT : Tr L A s t
  · rw [if_pos hT, if_pos (hiff.1 hT), ← ksAdd]
    have hinv := invAddInv (trDisj L A hA hT)
    apply ksCongr2 _ _ (-(maskInv t s : Int) - 2 * (L.cdim (joinOf L A s) : Int) *
      (L.cdim (joinOf L A t) : Int) + (L.cdim (joinOf L A s) : Int) * (maskCard t : Int) +
      (L.cdim (joinOf L A t) : Int) * (maskCard s : Int))
    unfold atomicDeg
    linear_combination hinv
  · rw [if_neg hT, if_neg (fun h => hT (hiff.2 h)), mul_zero]

theorem gcomm (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (hA : ∀ i, 0 < L.cdim (A i))
    (s t : Fin k → Bool) :
    atomicMul L A (basis s) (basis t) =
      cochainSmul (koszulSign (atomicDeg L A s * atomicDeg L A t))
        (atomicMul L A (basis t) (basis s)) := by
  funext u
  simp only [cochainSmul, mulBB, mcoef, unionComm t s]
  rw [mul_ite, mul_zero]
  split_ifs
  · exact mwComm L A hA s t
  · rfl

/- Associativity -/

theorem sum4Reorder {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → Int) :
    ∑ x, ∑ c, ∑ a, ∑ b, F x c a b = ∑ a, ∑ b, ∑ c, ∑ x, F x c a b := by
  calc ∑ x, ∑ c, ∑ a, ∑ b, F x c a b = ∑ x, ∑ a, ∑ c, ∑ b, F x c a b :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x, ∑ a, ∑ b, ∑ c, F x c a b :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ a, ∑ x, ∑ b, ∑ c, F x c a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ c, F x c a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ b, ∑ c, ∑ x, F x c a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))

theorem sum3Reorder {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → Int) :
    ∑ x, ∑ y, ∑ z, F x y z = ∑ y, ∑ z, ∑ x, F x y z := by
  calc ∑ x, ∑ y, ∑ z, F x y z = ∑ y, ∑ x, ∑ z, F x y z := Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, F x y z := Finset.sum_congr rfl (fun y _ => Finset.sum_comm)

theorem assocMain (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem)
    (hA : ∀ i, 0 < L.cdim (A i)) (f g h : Cochain k) :
    atomicMul L A (atomicMul L A f g) h = atomicMul L A f (atomicMul L A g h) := by
  funext u
  simp only [mulApply, Finset.sum_mul, Finset.mul_sum]
  rw [sum4Reorder]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum3Reorder (fun y b c => f a * (g b * h c * mulBasisCoeff L A b c y) *
    mulBasisCoeff L A a y u)]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  calc ∑ x, f a * g b * mulBasisCoeff L A a b x * h c * mulBasisCoeff L A x c u
      = f a * g b * h c * ∑ x, mulBasisCoeff L A a b x * mulBasisCoeff L A x c u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = f a * g b * h c * (mw L A a b * mulBasisCoeff L A (maskUnion a b) c u) := by
        rw [sumMMul]
    _ = f a * g b * h c * (mw L A b c * mulBasisCoeff L A a (maskUnion b c) u) := by
        rw [mcoef, mcoef, unionAssoc]
        split_ifs
        · rw [mwAssoc L A hA]
        · simp
    _ = f a * g b * h c * ∑ y, mulBasisCoeff L A b c y * mulBasisCoeff L A a y u := by
        rw [sumMMul]
    _ = ∑ y, f a * (g b * h c * mulBasisCoeff L A b c y) * mulBasisCoeff L A a y u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun y _ => by ring)

/- The Leibniz rule -/

theorem jjLeft (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) {s t : Fin k → Bool}
    (hT : Tr L A s t) (i : Fin k) (ht : t i = false) :
    joinOf L A (maskErase (maskUnion s t) i) = joinOf L A (maskUnion s t) ↔
      joinOf L A (maskErase s i) = joinOf L A s := by
  rw [unionEraseLeft s t i ht, joinOfUnion, joinOfUnion]
  constructor
  · intro h
    apply eqOfLeCdim L (joinOfEraseLe L A s i)
    have h1 := cdimJoinLe L (joinOf L A (maskErase s i)) (joinOf L A t)
    have h2 : Tr L A s t := hT
    unfold Tr at h2
    rw [joinOfUnion] at h2
    rw [h] at h1
    omega
  · intro h; rw [h]

theorem jjRight (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) {s t : Fin k → Bool}
    (hT : Tr L A s t) (i : Fin k) (hs : s i = false) :
    joinOf L A (maskErase (maskUnion s t) i) = joinOf L A (maskUnion s t) ↔
      joinOf L A (maskErase t i) = joinOf L A t := by
  rw [unionEraseRight s t i hs, joinOfUnion, joinOfUnion]
  constructor
  · intro h
    apply eqOfLeCdim L (joinOfEraseLe L A t i)
    have h1 := cdimJoinLe L (joinOf L A s) (joinOf L A (maskErase t i))
    have h2 : Tr L A s t := hT
    unfold Tr at h2
    rw [joinOfUnion] at h2
    rw [h] at h1
    omega
  · intro h; rw [h]

theorem dwOfFalse (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) (s : Fin k → Bool)
    (i : Fin k) (h : s i = false) : dw L A s i = 0 := by
  simp [dw, h]

theorem mwOfNot (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem) {s t : Fin k → Bool}
    (h : ¬ Tr L A s t) : mw L A s t = 0 := by
  unfold mw; exact if_neg h

theorem leibTerm (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem)
    (hA : ∀ i, 0 < L.cdim (A i)) (s t v : Fin k → Bool) (i : Fin k) :
    mw L A s t * (if maskErase (maskUnion s t) i = v then dw L A (maskUnion s t) i else 0) =
      dw L A s i * (if maskUnion (maskErase s i) t = v then mw L A (maskErase s i) t else 0) +
      koszulSign (atomicDeg L A s) *
        (dw L A t i * (if maskUnion s (maskErase t i) = v then mw L A s (maskErase t i) else 0)) := by
  by_cases hT : Tr L A s t
  · have hd := trDisj L A hA hT
    rcases Bool.eq_false_or_eq_true (s i) with hsi | hsi
    · have hti : t i = false := hd i hsi
      have key : mw L A s t * dw L A (maskUnion s t) i =
          dw L A s i * mw L A (maskErase s i) t := by
        unfold mw dw
        rw [if_pos hT]
        by_cases hJ : joinOf L A (maskErase s i) = joinOf L A s
        · have hJ' := (jjLeft L A hT i hti).2 hJ
          have hT' : Tr L A (maskErase s i) t := (trCongr L A hJ rfl).2 hT
          have hu : maskUnion s t i = true := by simp [maskUnion, hsi]
          rw [if_pos (And.intro hu ((L.beq_iff _ _).2 hJ')),
            if_pos (And.intro hsi ((L.beq_iff _ _).2 hJ)), if_pos hT', ← ksAdd, ← ksAdd]
          apply ksCongr
          rw [posUnion hd, invEraseLeft s i hsi]
          omega
        · have n1 : ¬ (maskUnion s t i = true ∧ L.beq (joinOf L A (maskErase (maskUnion s t) i))
              (joinOf L A (maskUnion s t)) = true) :=
            fun h => hJ ((jjLeft L A hT i hti).1 ((L.beq_iff _ _).1 h.2))
          have n2 : ¬ (s i = true ∧ L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = true) :=
            fun h => hJ ((L.beq_iff _ _).1 h.2)
          rw [if_neg n1, if_neg n2, mul_zero, zero_mul]
      rw [dwOfFalse L A t i hti, unionEraseLeft s t i hti]
      simp only [zero_mul, mul_zero, add_zero, mul_ite, key, ite_self]
    · rcases Bool.eq_false_or_eq_true (t i) with hti | hti
      · have key : mw L A s t * dw L A (maskUnion s t) i =
            koszulSign (atomicDeg L A s) * (dw L A t i * mw L A s (maskErase t i)) := by
          unfold mw dw
          rw [if_pos hT]
          by_cases hJ : joinOf L A (maskErase t i) = joinOf L A t
          · have hJ' := (jjRight L A hT i hsi).2 hJ
            have hT' : Tr L A s (maskErase t i) := (trCongr L A rfl hJ).2 hT
            have hu : maskUnion s t i = true := by simp [maskUnion, hti]
            rw [if_pos (And.intro hu ((L.beq_iff _ _).2 hJ')),
              if_pos (And.intro hti ((L.beq_iff _ _).2 hJ)), if_pos hT', ← ksAdd, ← ksAdd,
              ← ksAdd]
            apply ksCongr
            rw [posUnion hd, invEraseRight s t i hti]
            unfold atomicDeg
            rw [cardSplit s i hsi]
            omega
          · have n1 : ¬ (maskUnion s t i = true ∧ L.beq (joinOf L A (maskErase (maskUnion s t) i))
                (joinOf L A (maskUnion s t)) = true) :=
              fun h => hJ ((jjRight L A hT i hsi).1 ((L.beq_iff _ _).1 h.2))
            have n2 : ¬ (t i = true ∧ L.beq (joinOf L A (maskErase t i)) (joinOf L A t) = true) :=
              fun h => hJ ((L.beq_iff _ _).1 h.2)
            rw [if_neg n1, if_neg n2, mul_zero, zero_mul, mul_zero]
        rw [dwOfFalse L A s i hsi, unionEraseRight s t i hsi]
        simp only [zero_mul, zero_add, mul_ite, mul_zero, key, ite_self]
      · have hu : maskUnion s t i = false := by simp [maskUnion, hsi, hti]
        rw [dwOfFalse L A s i hsi, dwOfFalse L A t i hti, dwOfFalse L A _ i hu]
        simp
  · rw [mwOfNot L A hT, zero_mul]
    have e1 : dw L A s i * mw L A (maskErase s i) t = 0 := by
      unfold dw
      by_cases h1 : s i = true ∧ L.beq (joinOf L A (maskErase s i)) (joinOf L A s) = true
      · rw [mwOfNot L A (s := maskErase s i) (t := t)
          (fun h2 => hT ((trCongr L A ((L.beq_iff _ _).1 h1.2) rfl).1 h2)), mul_zero]
      · rw [if_neg h1, zero_mul]
    have e2 : dw L A t i * mw L A s (maskErase t i) = 0 := by
      unfold dw
      by_cases h1 : t i = true ∧ L.beq (joinOf L A (maskErase t i)) (joinOf L A t) = true
      · rw [mwOfNot L A (s := s) (t := maskErase t i)
          (fun h2 => hT ((trCongr L A rfl ((L.beq_iff _ _).1 h1.2)).1 h2)), mul_zero]
      · rw [if_neg h1, zero_mul]
    simp only [mul_ite, e1, e2, mul_zero, ite_self, add_zero]

theorem leibniz (L : SubspaceLattice) {k : Nat} (A : Fin k → L.Elem)
    (hA : ∀ i, 0 < L.cdim (A i)) (s t : Fin k → Bool) :
    atomicDiff L A (atomicMul L A (basis s) (basis t)) =
      cochainAdd (atomicMul L A (atomicDiff L A (basis s)) (basis t))
        (cochainSmul (koszulSign (atomicDeg L A s))
          (atomicMul L A (basis s) (atomicDiff L A (basis t)))) := by
  funext v
  simp only [cochainAdd, cochainSmul]
  rw [diffApply, mulBasisRight, mulBasisLeft]
  simp only [mulBB, diffBasis]
  rw [sumMMul, sumDMul, sumDMul, dcoef, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mcoef, mcoef]
  exact leibTerm L A hA s t v i

theorem partII (L : SubspaceLattice) (k : Nat) (A : Fin k → L.Elem)
    (hA : ∀ i, 0 < L.cdim (A i)) :
    (∀ f : Cochain k, atomicDiff L A (atomicDiff L A f) = cochainZero k) ∧
      (∀ s t : Fin k → Bool,
        diffBasisCoeff L A s t ≠ 0 →
        joinOf L A t = joinOf L A s ∧ atomicDeg L A t = atomicDeg L A s + 1) ∧
      (∀ f : Cochain k,
        atomicMul L A (unitCochain k) f = f ∧ atomicMul L A f (unitCochain k) = f) ∧
      (∀ f g h : Cochain k,
        atomicMul L A (atomicMul L A f g) h = atomicMul L A f (atomicMul L A g h)) ∧
      (∀ s t : Fin k → Bool,
        atomicMul L A (basis s) (basis t) =
          cochainSmul (koszulSign (atomicDeg L A s * atomicDeg L A t))
            (atomicMul L A (basis t) (basis s))) ∧
      (∀ s t : Fin k → Bool,
        atomicDiff L A (atomicMul L A (basis s) (basis t)) =
          cochainAdd
            (atomicMul L A (atomicDiff L A (basis s)) (basis t))
            (cochainSmul (koszulSign (atomicDeg L A s))
              (atomicMul L A (basis s) (atomicDiff L A (basis t))))) ∧
      (∀ s : Fin k → Bool,
        (∀ i, L.cdim (A i) = 1) →
        L.cdim (joinOf L A s) = maskCard s →
        atomicDiff L A (basis s) = cochainZero k) ∧
      (∀ s : Fin k → Bool,
        (∀ i, s i = true → joinOf L A (maskErase s i) = joinOf L A s) →
        atomicDiff L A (basis s) = osBoundary s) :=
  ⟨ddMain L A, grading L A, fun f => ⟨unitLeft L A f, unitRight L A f⟩, assocMain L A hA,
    gcomm L A hA, leibniz L A hA, osIndep L A, osCircuit L A⟩

/- Part I: Hall's theorem and the Euler characteristic -/

theorem allInIff : ∀ (n : Nat) (p : Fin n → Bool),
    isOpenChain.allIn n p = true ↔ ∀ i, p i = true
  | 0, p => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n + 1, p => by
    rw [isOpenChain.allIn, Bool.and_eq_true, allInIff n, Fin.forall_fin_succ']
    exact and_comm

theorem sltIff {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) :
    strictLt le a b = true ↔ le a b = true ∧ a ≠ b := by
  unfold strictLt
  simp

theorem chainIff {m : Nat} (le : Fin m → Fin m → Bool) (a b : Fin m) (s : Fin m → Bool) :
    isOpenChain le a b s = true ↔
      (∀ x, s x = true → strictLt le a x = true ∧ strictLt le x b = true) ∧
      (∀ x y, s x = true → s y = true → (le x y = true ∨ le y x = true)) := by
  unfold isOpenChain
  rw [Bool.and_eq_true, allInIff, allInIff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
    · simpa [hx] using h1 x
    · simpa [hx, hy] using (allInIff _ _).1 (h2 x) y
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x => (allInIff _ _).2 (fun y => ?_)⟩
    · rcases Bool.eq_false_or_eq_true (s x) with hx | hx
      · simp [hx, (h1 x hx).1, (h1 x hx).2]
      · simp [hx]
    · rcases Bool.eq_false_or_eq_true (s x) with hx | hx
      · rcases Bool.eq_false_or_eq_true (s y) with hy | hy
        · rcases h2 x y hx hy with h | h <;> simp [hx, hy, h]
        · simp [hx, hy]
      · simp [hx]

theorem sltTrans {m : Nat} (P : FinPoset m) {x y z : Fin m} (h1 : strictLt P.le x y = true)
    (h2 : strictLt P.le y z = true) : strictLt P.le x z = true := by
  rw [sltIff] at h1 h2 ⊢
  refine ⟨P.le_trans _ _ _ h1.1 h2.1, fun e => ?_⟩
  rw [e] at h1
  exact h1.2 (P.le_antisymm _ _ h1.1 h2.1)

theorem sltIrrefl {m : Nat} (P : FinPoset m) (x : Fin m) : ¬ strictLt P.le x x = true := by
  rw [sltIff]
  exact fun h => h.2 rfl

theorem sltAsymm {m : Nat} (P : FinPoset m) {x y : Fin m} (h1 : strictLt P.le x y = true)
    (h2 : strictLt P.le y x = true) : False := by
  rw [sltIff] at h1 h2
  exact h1.2 (P.le_antisymm _ _ h1.1 h2.1)

def prk {m : Nat} (P : FinPoset m) (x : Fin m) : Nat :=
  (Finset.univ.filter (fun y => P.le y x = true)).card

theorem prkLt {m : Nat} (P : FinPoset m) {x y : Fin m} (h : strictLt P.le x y = true) :
    prk P x < prk P y := by
  rw [sltIff] at h
  unfold prk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨y, by simp [P.le_refl], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h'
    exact h.2 (P.le_antisymm _ _ h.1 h')
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact P.le_trans _ _ _ hz h.1

def tog {m : Nat} (x : Fin m) (s : Fin m → Bool) : Fin m → Bool :=
  fun y => if y = x then !s x else s y

theorem togInvol {m : Nat} (x : Fin m) : Function.Involutive (tog x) := by
  intro s
  funext y
  by_cases h : y = x
  · rw [h]; simp [tog]
  · simp [tog, h]

theorem stepA {m : Nat} (P : FinPoset m) (a x : Fin m) (s : Fin m → Bool) :
    (if isOpenChain P.le a x (tog x s) = true then koszulSign ((maskCard (tog x s) : Int) + 1)
      else 0) =
    (if s x = true ∧ isOpenChain P.le a x (maskErase s x) = true then
      -koszulSign ((maskCard s : Int) + 1) else 0) := by
  rcases Bool.eq_false_or_eq_true (s x) with hsx | hsx
  · have ht : tog x s = maskErase s x := by
      funext y
      by_cases h : y = x
      · rw [h]; simp [tog, eraseApply, hsx]
      · simp [tog, eraseApply, h]
    rw [ht, cardErase s x hsx, sub_add_cancel, ksSucc, neg_neg]
    exact iteCongrProp (by simp [hsx]) _ _
  · have hn : ¬ isOpenChain P.le a x (tog x s) = true := by
      rw [chainIff]
      intro h
      exact sltIrrefl P x (h.1 x (by simp [tog, hsx])).2
    rw [if_neg hn, if_neg (show ¬ (s x = true ∧ isOpenChain P.le a x (maskErase s x) = true) by
      simp [hsx])]

theorem chiEqSumG {m : Nat} (P : FinPoset m) (a x : Fin m) :
    orderComplexChi P.le a x = ∑ s, if s x = true ∧ isOpenChain P.le a x (maskErase s x) = true
      then -koszulSign ((maskCard s : Int) + 1) else 0 := by
  unfold orderComplexChi
  rw [maskSumEq]
  have e := Fintype.sum_bijective (tog x) (togInvol x).bijective
    (fun s => if isOpenChain P.le a x (tog x s) = true then
      koszulSign ((maskCard (tog x s) : Int) + 1) else 0)
    (fun s => if isOpenChain P.le a x s = true then koszulSign ((maskCard s : Int) + 1) else 0)
    (fun s => rfl)
  rw [← e]
  exact Finset.sum_congr rfl (fun s _ => stepA P a x s)

theorem maxExists {m : Nat} (P : FinPoset m) (s : Fin m → Bool) (h0 : s ≠ fun _ => false)
    (hcmp : ∀ x y, s x = true → s y = true → (P.le x y = true ∨ P.le y x = true)) :
    ∃ x, s x = true ∧ ∀ y, s y = true → y ≠ x → strictLt P.le y x = true := by
  have hne : (Finset.univ.filter (fun y => s y = true)).Nonempty := by
    by_contra hn
    apply h0
    funext y
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
    simpa using hn (Finset.mem_univ y)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (prk P) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmax
  refine ⟨x, hx, fun y hy hyx => ?_⟩
  rw [sltIff]
  rcases hcmp x y hx hy with h | h
  · exfalso
    have h1 := prkLt P ((sltIff _ _ _).2 ⟨h, fun e => hyx e.symm⟩)
    have h2 := hmax y hy
    omega
  · exact ⟨h, hyx⟩

theorem perS {m : Nat} (P : FinPoset m) (a b : Fin m) (s : Fin m → Bool) :
    (if isOpenChain P.le a b s = true then koszulSign ((maskCard s : Int) + 1) else 0) =
      (if s = (fun _ => false) then -1 else 0) +
      ∑ x, if strictLt P.le a x = true ∧ strictLt P.le x b = true ∧ s x = true ∧
          isOpenChain P.le a x (maskErase s x) = true
        then koszulSign ((maskCard s : Int) + 1) else 0 := by
  by_cases h0 : s = fun _ => false
  · have hsx : ∀ x, s x = false := fun x => by rw [h0]
    have hc : isOpenChain P.le a b s = true := by
      rw [chainIff]
      exact ⟨fun x h => absurd h (by simp [hsx]), fun x y h => absurd h (by simp [hsx])⟩
    have hz : (∑ x, if strictLt P.le a x = true ∧ strictLt P.le x b = true ∧ s x = true ∧
          isOpenChain P.le a x (maskErase s x) = true
        then koszulSign ((maskCard s : Int) + 1) else 0) = 0 :=
      Finset.sum_eq_zero (fun x _ => if_neg (fun h => absurd h.2.2.1 (by simp [hsx])))
    have hcard : (maskCard s : Int) = 0 := by rw [cardEq]; simp [hsx]
    rw [if_pos hc, if_pos h0, hz, hcard]
    decide
  · rw [if_neg h0, zero_add]
    by_cases hc : isOpenChain P.le a b s = true
    · rw [if_pos hc]
      have hc' := (chainIff _ _ _ _).1 hc
      obtain ⟨x, hx, hmax⟩ := maxExists P s h0 hc'.2
      have hxc : isOpenChain P.le a x (maskErase s x) = true := by
        rw [chainIff]
        refine ⟨fun y hy => ?_,
          fun y z hy hz => hc'.2 y z (eraseSub s x y hy) (eraseSub s x z hz)⟩
        have hyx : y ≠ x := by
          intro e
          rw [e, eraseSelf] at hy
          exact absurd hy (by simp)
        exact ⟨(hc'.1 y (eraseSub s x y hy)).1, hmax y (eraseSub s x y hy) hyx⟩
      rw [Finset.sum_eq_single x]
      · rw [if_pos (And.intro (hc'.1 x hx).1 (And.intro (hc'.1 x hx).2 (And.intro hx hxc)))]
      · intro y _ hyx
        rw [if_neg]
        rintro ⟨_, _, hy, hyc⟩
        have h1 := ((chainIff _ _ _ _).1 hyc).1 x (by rw [eraseNe s (Ne.symm hyx)]; exact hx)
        exact sltAsymm P h1.2 (hmax y hy hyx)
      · intro h
        exact absurd (Finset.mem_univ x) h
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨hax, hxb, hx, hxc⟩
      apply hc
      have hxc' := (chainIff _ _ _ _).1 hxc
      rw [chainIff]
      refine ⟨fun y hy => ?_, fun y z hy hz => ?_⟩
      · by_cases hyx : y = x
        · rw [hyx]; exact ⟨hax, hxb⟩
        · have := hxc'.1 y (by rw [eraseNe s hyx]; exact hy)
          exact ⟨this.1, sltTrans P this.2 hxb⟩
      · by_cases hyx : y = x
        · by_cases hzx : z = x
          · rw [hyx, hzx]; left; exact P.le_refl _
          · rw [hyx]; right
            exact ((sltIff _ _ _).1 (hxc'.1 z (by rw [eraseNe s hzx]; exact hz)).2).1
        · by_cases hzx : z = x
          · rw [hzx]; left
            exact ((sltIff _ _ _).1 (hxc'.1 y (by rw [eraseNe s hyx]; exact hy)).2).1
          · exact hxc'.2 y z (by rw [eraseNe s hyx]; exact hy) (by rw [eraseNe s hzx]; exact hz)

theorem chiRec {m : Nat} (P : FinPoset m) (a b : Fin m) :
    orderComplexChi P.le a b = -1 - ∑ x, if strictLt P.le a x = true ∧ strictLt P.le x b = true
      then orderComplexChi P.le a x else 0 := by
  have e1 : orderComplexChi P.le a b = ∑ s : Fin m → Bool,
      ((if s = (fun _ => false) then (-1 : Int) else 0) +
      ∑ x, if strictLt P.le a x = true ∧ strictLt P.le x b = true ∧ s x = true ∧
          isOpenChain P.le a x (maskErase s x) = true
        then koszulSign ((maskCard s : Int) + 1) else 0) := by
    unfold orderComplexChi
    rw [maskSumEq]
    exact Finset.sum_congr rfl (fun s _ => perS P a b s)
  rw [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    Finset.sum_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [chiEqSumG]
  by_cases hx : strictLt P.le a x = true ∧ strictLt P.le x b = true
  · rw [if_pos hx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hs : s x = true ∧ isOpenChain P.le a x (maskErase s x) = true
    · rw [if_pos (And.intro hx.1 (And.intro hx.2 (And.intro hs.1 hs.2))), if_pos hs, neg_neg]
    · rw [if_neg (show ¬ (strictLt P.le a x = true ∧ strictLt P.le x b = true ∧ s x = true ∧
          isOpenChain P.le a x (maskErase s x) = true) from fun h => hs ⟨h.2.2.1, h.2.2.2⟩),
        if_neg hs, neg_zero]
  · rw [if_neg hx, neg_zero]
    exact Finset.sum_eq_zero (fun s _ => if_neg (fun h => hx ⟨h.1, h.2.1⟩))

theorem mobiusRec {m : Nat} (P : FinPoset m) (mu : Fin m → Fin m → Int) (hM : IsMobius P mu)
    (a b : Fin m) (hab : strictLt P.le a b = true) :
    mu a b = -1 - ∑ x, if strictLt P.le a x = true ∧ strictLt P.le x b = true
      then mu a x else 0 := by
  have h := hM.2.1 a b hab
  rw [finSumEq] at h
  have hab' := (sltIff _ _ _).1 hab
  have e : ∀ x, (if (P.le a x && P.le x b) = true then mu a x else 0) =
      (if x = a then mu a x else 0) + (if x = b then mu a x else 0) +
      (if strictLt P.le a x = true ∧ strictLt P.le x b = true then mu a x else 0) := by
    intro x
    by_cases hxa : x = a
    · rw [hxa, if_pos (show (P.le a a && P.le a b) = true by simp [P.le_refl, hab'.1]),
        if_pos rfl, if_neg hab'.2,
        if_neg (show ¬ (strictLt P.le a a = true ∧ strictLt P.le a b = true) from
          fun h => sltIrrefl P a h.1)]
      ring
    · by_cases hxb : x = b
      · rw [hxb, if_pos (show (P.le a b && P.le b b) = true by simp [P.le_refl, hab'.1]),
          if_neg (Ne.symm hab'.2), if_pos rfl,
          if_neg (show ¬ (strictLt P.le a b = true ∧ strictLt P.le b b = true) from
            fun h => sltIrrefl P b h.2)]
        ring
      · rw [if_neg hxa, if_neg hxb, zero_add, zero_add]
        apply iteCongrProp
        rw [sltIff, sltIff, Bool.and_eq_true]
        exact ⟨fun h => ⟨⟨h.1, fun e => hxa e.symm⟩, ⟨h.2, hxb⟩⟩, fun h => ⟨h.1.1, h.2.1⟩⟩
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), hM.1 a] at h
  linarith

theorem hall {m : Nat} (P : FinPoset m) (mu : Fin m → Fin m → Int) (hM : IsMobius P mu) :
    ∀ (n : Nat) (a b : Fin m), prk P b = n → strictLt P.le a b = true →
      mu a b = orderComplexChi P.le a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab
    rw [mobiusRec P mu hM a b hab, chiRec P a b]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : strictLt P.le a x = true ∧ strictLt P.le x b = true
    · rw [if_pos hx, if_pos hx]
      exact ih (prk P x) (by rw [← hn]; exact prkLt P hx.2) a x rfl hx.1
    · rw [if_neg hx, if_neg hx]

theorem partIb {m : Nat} (P : FinPoset m) (mu : Fin m → Fin m → Int) (hM : IsMobius P mu)
    (cdim : Fin m → Nat) (bot top : Fin m) (hb : ∀ x, P.le bot x = true)
    (ht : ∀ x, P.le x top = true) (hbt : strictLt P.le bot top = true) :
    gmEulerChar (fun x => 2 * cdim x) mu bot = 0 := by
  have h := hM.2.1 bot top hbt
  unfold gmEulerChar
  rw [finSumEq] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hb x, ht x, ksEven]
  simp

theorem partI : ∀ (m : Nat) (P : FinPoset m) (mu : Fin m → Fin m → Int), IsMobius P mu →
    (∀ a b, strictLt P.le a b = true → mu a b = orderComplexChi P.le a b) ∧
    (∀ (cdim : Fin m → Nat) (bot top : Fin m),
      (∀ x, P.le bot x = true) → (∀ x, P.le x top = true) → strictLt P.le bot top = true →
      gmEulerChar (fun x => 2 * cdim x) mu bot = 0) :=
  fun _ P mu hM => ⟨fun a b hab => hall P mu hM _ a b rfl hab,
    fun cdim bot top hb ht hbt => partIb P mu hM cdim bot top hb ht hbt⟩

/- Part III: the concrete arrangement -/

set_option maxRecDepth 8000 in
theorem mixLeRefl : ∀ x : Fin 5, mixLe x x = true := by decide

set_option maxRecDepth 8000 in
theorem mixLeTrans : ∀ x y z : Fin 5, mixLe x y = true → mixLe y z = true → mixLe x z = true := by
  decide

set_option maxRecDepth 8000 in
theorem mixLeAntisymm : ∀ x y : Fin 5, mixLe x y = true → mixLe y x = true → x = y := by decide

set_option maxRecDepth 8000 in
theorem mixBotLe : ∀ x : Fin 5, mixLe 0 x = true := by decide

set_option maxRecDepth 8000 in
theorem mixLeJoinLeft : ∀ x y : Fin 5, mixLe x (mixJoin x y) = true := by decide

set_option maxRecDepth 8000 in
theorem mixLeJoinRight : ∀ x y : Fin 5, mixLe y (mixJoin x y) = true := by decide

set_option maxRecDepth 8000 in
theorem mixJoinLe : ∀ x y z : Fin 5, mixLe x z = true → mixLe y z = true →
    mixLe (mixJoin x y) z = true := by decide

set_option maxRecDepth 8000 in
theorem mixMeetLeLeft : ∀ x y : Fin 5, mixLe (mixMeet x y) x = true := by decide

set_option maxRecDepth 8000 in
theorem mixMeetLeRight : ∀ x y : Fin 5, mixLe (mixMeet x y) y = true := by decide

set_option maxRecDepth 8000 in
theorem mixLeMeet : ∀ x y z : Fin 5, mixLe z x = true → mixLe z y = true →
    mixLe z (mixMeet x y) = true := by decide

theorem mixCdimBot : mixCdim 0 = 0 := by decide

set_option maxRecDepth 8000 in
theorem mixCdimMono : ∀ x y : Fin 5, mixLe x y = true → mixCdim x ≤ mixCdim y := by decide

set_option maxRecDepth 8000 in
theorem mixCdimStrict : ∀ x y : Fin 5, mixLe x y = true → x ≠ y → mixCdim x < mixCdim y := by
  decide

set_option maxRecDepth 8000 in
theorem mixCdimSubmod : ∀ x y : Fin 5,
    mixCdim (mixJoin x y) + mixCdim (mixMeet x y) ≤ mixCdim x + mixCdim y := by decide

abbrev mixL : SubspaceLattice where
  Elem := Fin 5
  beq := fun x y => x == y
  beq_iff := fun _ _ => beq_iff_eq
  le := fun x y => mixLe x y = true
  join := mixJoin
  meet := mixMeet
  bot := 0
  cdim := mixCdim
  le_refl := mixLeRefl
  le_trans := mixLeTrans
  le_antisymm := mixLeAntisymm
  bot_le := mixBotLe
  le_join_left := mixLeJoinLeft
  le_join_right := mixLeJoinRight
  join_le := mixJoinLe
  meet_le_left := mixMeetLeLeft
  meet_le_right := mixMeetLeRight
  le_meet := mixLeMeet
  cdim_bot := mixCdimBot
  cdim_mono := mixCdimMono
  cdim_strict_mono := mixCdimStrict
  cdim_submod := mixCdimSubmod

abbrev mixP : FinPoset 5 := ⟨mixLe, mixLeRefl, mixLeTrans, mixLeAntisymm⟩

def mixMu (a b : Fin 5) : Int :=
  if a = b then 1 else if a = 0 then (if b = 4 then 2 else -1) else if b = 4 then -1 else 0

theorem cochainExt3 (f g : Cochain 3)
    (h : ∀ b0 b1 b2 : Bool, f (mask3 b0 b1 b2) = g (mask3 b0 b1 b2)) : f = g := by
  funext s
  have hs : s = mask3 (s 0) (s 1) (s 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hs]
  exact h _ _ _

set_option maxRecDepth 8000 in
theorem mixMobius : IsMobius mixP mixMu := by
  unfold IsMobius
  refine ⟨by decide, by decide, by decide⟩

set_option maxRecDepth 8000 in
theorem mixValues : mixMu 0 0 = 1 ∧ mixMu 0 1 = -1 ∧ mixMu 0 2 = -1 ∧ mixMu 0 3 = -1 ∧
    mixMu 0 4 = 2 ∧ gmEulerChar (fun x => 2 * mixCdim x) mixMu 0 = 0 := by
  decide

end Sol

set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_373040.main := by
  refine ⟨Sol.partI, fun L k A hA => Sol.partII L k A hA, ?_⟩
  refine ⟨Sol.mixL, Sol.mixP, Sol.mixMu, ⟨rfl, ?_⟩, rfl, Sol.mixMobius, Sol.mixValues⟩
  dsimp only
  refine ⟨fun x => rfl, fun x y => rfl, fun x y => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | exact Sol.cochainExt3 _ _ (by decide)
