import OMAStatements.S_mo_218028
import Mathlib

namespace Sol

open OMA.S_mo_218028

/-! Cell counts. -/

instance instDecContains (S : Rect) (x y : ℕ) : Decidable (S.contains x y) :=
  inferInstanceAs (Decidable (S.x0 ≤ x ∧ x < S.x1 ∧ S.y0 ≤ y ∧ y < S.y1))

theorem contains_iff {S : Rect} {x y : ℕ} :
    S.contains x y ↔ (S.x0 ≤ x ∧ x < S.x1 ∧ S.y0 ≤ y ∧ y < S.y1) := Iff.rfl

def cnt (Rs : List Rect) (x y : ℕ) : ℕ := Rs.countP (fun S => decide (S.contains x y))

def cntBox (a b c d x y : ℕ) : ℕ := if a ≤ x ∧ x < b ∧ c ≤ y ∧ y < d then 1 else 0

theorem cnt_append (A B : List Rect) (x y : ℕ) : cnt (A ++ B) x y = cnt A x y + cnt B x y := by
  unfold cnt
  exact List.countP_append

theorem cnt_cons (S : Rect) (A : List Rect) (x y : ℕ) :
    cnt (S :: A) x y = cnt [S] x y + cnt A x y :=
  cnt_append [S] A x y

theorem cnt_perm {A B : List Rect} (h : A.Perm B) (x y : ℕ) : cnt A x y = cnt B x y := by
  unfold cnt
  exact h.countP_eq _

theorem cnt_single (S : Rect) (x y : ℕ) : cnt [S] x y = cntBox S.x0 S.x1 S.y0 S.y1 x y := by
  unfold cnt cntBox
  rw [List.countP_singleton]
  by_cases h : S.x0 ≤ x ∧ x < S.x1 ∧ S.y0 ≤ y ∧ y < S.y1
  · rw [if_pos h, if_pos]
    exact decide_eq_true h
  · rw [if_neg h, if_neg]
    intro h'
    exact h (of_decide_eq_true h')

theorem cnt_single_pos {S : Rect} {x y : ℕ} (h : S.contains x y) : cnt [S] x y = 1 := by
  rw [cnt_single]
  unfold cntBox
  exact if_pos h

theorem cnt_single_neg {S : Rect} {x y : ℕ} (h : ¬ S.contains x y) : cnt [S] x y = 0 := by
  rw [cnt_single]
  unfold cntBox
  exact if_neg h

theorem cnt_pos_iff (L : List Rect) (x y : ℕ) : 0 < cnt L x y ↔ ∃ S ∈ L, S.contains x y := by
  unfold cnt
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, of_decide_eq_true h⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, decide_eq_true h⟩

theorem cnt_zero_iff (L : List Rect) (x y : ℕ) : cnt L x y = 0 ↔ ∀ S ∈ L, ¬ S.contains x y := by
  unfold cnt
  rw [List.countP_eq_zero]
  constructor
  · intro h S hS hc
    exact h S hS (decide_eq_true hc)
  · intro h S hS hc
    exact h S hS (of_decide_eq_true hc)

theorem countP_one_iff {α : Type} (P : α → Prop) [DecidablePred P] (l : List α) :
    l.countP (fun a => decide (P a)) = 1 ↔
      ∃ i : Fin l.length, P (l.get i) ∧ ∀ j : Fin l.length, P (l.get j) → j = i := by
  induction l with
  | nil =>
    constructor
    · intro h
      simp at h
    · rintro ⟨i, _⟩
      exact i.elim0
  | cons a l ih =>
    by_cases ha : P a
    · rw [List.countP_cons_of_pos (p := fun a => decide (P a)) (decide_eq_true ha)]
      constructor
      · intro h
        have h0 : l.countP (fun a => decide (P a)) = 0 := by omega
        rw [List.countP_eq_zero] at h0
        refine ⟨⟨0, by simp⟩, ha, ?_⟩
        rintro ⟨j, hj⟩ hPj
        cases j with
        | zero => rfl
        | succ k =>
          exfalso
          have hk : k < l.length := by simp only [List.length_cons] at hj; omega
          exact h0 (l.get ⟨k, hk⟩) (List.get_mem l ⟨k, hk⟩) (decide_eq_true hPj)
      · rintro ⟨i, _, hu⟩
        have h0 : l.countP (fun a => decide (P a)) = 0 := by
          rw [List.countP_eq_zero]
          intro b hb hPb
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
          have e1 := hu ⟨k + 1, by simp only [List.length_cons]; omega⟩ (of_decide_eq_true hPb)
          have e2 := hu ⟨0, by simp⟩ ha
          have e3 := congrArg Fin.val (e1.trans e2.symm)
          simp at e3
        omega
    · rw [List.countP_cons_of_neg (p := fun a => decide (P a)) (fun h => ha (of_decide_eq_true h)), ih]
      constructor
      · rintro ⟨⟨i, hi⟩, hPi, hu⟩
        refine ⟨⟨i + 1, by simp only [List.length_cons]; omega⟩, hPi, ?_⟩
        rintro ⟨j, hj⟩ hPj
        cases j with
        | zero => exact absurd hPj ha
        | succ k =>
          have := hu ⟨k, by simp only [List.length_cons] at hj; omega⟩ hPj
          simp only [Fin.mk.injEq] at this ⊢
          omega
      · rintro ⟨⟨i, hi⟩, hPi, hu⟩
        cases i with
        | zero => exact absurd hPi ha
        | succ k =>
          refine ⟨⟨k, by simp only [List.length_cons] at hi; omega⟩, hPi, ?_⟩
          rintro ⟨j, hj⟩ hPj
          have := hu ⟨j + 1, by simp only [List.length_cons]; omega⟩ hPj
          simp only [Fin.mk.injEq] at this ⊢
          omega

theorem diss_iff (R : Rect) (Rs : List Rect) :
    IsDissection R Rs ↔ ∀ x y, cnt Rs x y = cnt [R] x y := by
  constructor
  · rintro ⟨hsub, huniq⟩ x y
    by_cases hR : R.contains x y
    · have h1 : cnt Rs x y = 1 :=
        (countP_one_iff (fun S : Rect => S.contains x y) Rs).2 (huniq x y hR)
      rw [h1, cnt_single_pos hR]
    · have h1 : cnt Rs x y = 0 := by
        rw [cnt_zero_iff]
        intro S hS hSc
        exact hR (hsub S hS x y hSc)
      rw [h1, cnt_single_neg hR]
  · intro h
    refine ⟨?_, ?_⟩
    · intro S hS x y hSc
      have hpos : 0 < cnt Rs x y := (cnt_pos_iff Rs x y).2 ⟨S, hS, hSc⟩
      rw [h x y, cnt_pos_iff] at hpos
      obtain ⟨T, hT, hTc⟩ := hpos
      rw [List.mem_singleton] at hT
      subst hT
      exact hTc
    · intro x y hR
      have h2 : cnt Rs x y = 1 := (h x y).trans (cnt_single_pos hR)
      exact (countP_one_iff (fun S : Rect => S.contains x y) Rs).1 h2

theorem diss_perm {R : Rect} {A B : List Rect} (hd : IsDissection R A) (hp : A.Perm B) :
    IsDissection R B := by
  rw [diss_iff] at hd ⊢
  intro x y
  rw [← cnt_perm hp]
  exact hd x y

theorem sub_bounds {R : Rect} {Rs : List Rect} (hd : IsDissection R Rs) {S : Rect} (hS : S ∈ Rs) :
    R.x0 ≤ S.x0 ∧ S.x1 ≤ R.x1 ∧ R.y0 ≤ S.y0 ∧ S.y1 ≤ R.y1 := by
  have hx := S.hx
  have hy := S.hy
  have h1 := contains_iff.1 (hd.1 S hS S.x0 S.y0 (contains_iff.2 ⟨le_refl _, hx, le_refl _, hy⟩))
  have h2 := contains_iff.1 (hd.1 S hS (S.x1 - 1) (S.y1 - 1)
    (contains_iff.2 ⟨by omega, by omega, by omega, by omega⟩))
  omega

theorem diss_of_cells (R : Rect) (Rs : List Rect) (B : ℕ) (hR : R.x1 ≤ B ∧ R.y1 ≤ B)
    (hRs : ∀ S ∈ Rs, S.x1 ≤ B ∧ S.y1 ≤ B)
    (h : ∀ x < B, ∀ y < B, cnt Rs x y = cnt [R] x y) : IsDissection R Rs := by
  rw [diss_iff]
  intro x y
  by_cases hx : x < B
  · by_cases hy : y < B
    · exact h x hx y hy
    · have h1 : cnt Rs x y = 0 := by
        rw [cnt_zero_iff]
        intro S hS hc
        have := hRs S hS
        have := contains_iff.1 hc
        omega
      have h2 : cnt [R] x y = 0 := cnt_single_neg (fun hc => by have := contains_iff.1 hc; omega)
      omega
  · have h1 : cnt Rs x y = 0 := by
      rw [cnt_zero_iff]
      intro S hS hc
      have := hRs S hS
      have := contains_iff.1 hc
      omega
    have h2 : cnt [R] x y = 0 := cnt_single_neg (fun hc => by have := contains_iff.1 hc; omega)
    omega

theorem diss_dec (R : Rect) (Rs : List Rect) (B : ℕ)
    (h : (R.x1 ≤ B ∧ R.y1 ≤ B) ∧ (∀ S ∈ Rs, S.x1 ≤ B ∧ S.y1 ≤ B) ∧
      ∀ x < B, ∀ y < B, cnt Rs x y = cnt [R] x y) : IsDissection R Rs :=
  diss_of_cells R Rs B h.1 h.2.1 h.2.2

/-! Part 1: operad laws. -/

theorem diss_subst (R : Rect) (Rs Ts : List Rect) (i : ℕ) (hi : i < Rs.length)
    (h1 : IsDissection R Rs) (h2 : IsDissection (Rs.get ⟨i, hi⟩) Ts) :
    IsDissection R (substAt Rs i Ts) := by
  rw [diss_iff] at h1 h2 ⊢
  intro x y
  have e : Rs.take i ++ (Rs.get ⟨i, hi⟩ :: Rs.drop (i + 1)) = Rs := by
    have := List.getElem_cons_drop hi
    rw [show Rs.get ⟨i, hi⟩ = Rs[i] from rfl, this, List.take_append_drop]
  have h3 : cnt Rs x y =
      cnt (Rs.take i) x y + (cnt [Rs.get ⟨i, hi⟩] x y + cnt (Rs.drop (i + 1)) x y) := by
    rw [← cnt_cons, ← cnt_append, e]
  unfold substAt
  rw [cnt_append, cnt_append, h2 x y, ← h1 x y, h3]
  omega

theorem T1 {α : Type} (A B : List α) (m k n : ℕ) (hA : A.length = m) (hn : n = m + k) :
    (A ++ B).take n = A ++ B.take k := by
  subst hA hn
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem D1 {α : Type} (A B : List α) (m k n : ℕ) (hA : A.length = m) (hn : n = m + k) :
    (A ++ B).drop n = B.drop k := by
  subst hA hn
  rw [List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.nil_append]

theorem assoc_seq (Rs Ts Us : List Rect) (i j : ℕ) (hi : i < Rs.length) (hj : j < Ts.length) :
    substAt (substAt Rs i Ts) (i + j) Us = substAt Rs i (substAt Ts j Us) := by
  unfold substAt
  have hA : (Rs.take i).length = i := by rw [List.length_take]; omega
  rw [List.append_assoc (Rs.take i) Ts,
    T1 _ (Ts ++ Rs.drop (i + 1)) i j (i + j) hA rfl,
    D1 _ (Ts ++ Rs.drop (i + 1)) i (j + 1) (i + j + 1) hA (by omega),
    List.take_append_of_le_length (l₁ := Ts) (l₂ := Rs.drop (i + 1)) (i := j) (by omega),
    List.drop_append_of_le_length (l₁ := Ts) (l₂ := Rs.drop (i + 1)) (i := j + 1) (by omega)]
  simp only [List.append_assoc]

theorem assoc_par (Rs Ts Us : List Rect) (i j : ℕ) (hij : i < j) (hj : j < Rs.length) :
    substAt (substAt Rs i Ts) (j - 1 + Ts.length) Us =
      substAt (substAt Rs j Us) i Ts := by
  unfold substAt
  have hA : (Rs.take i ++ Ts).length = i + Ts.length := by
    rw [List.length_append, List.length_take]; omega
  have hX : (Rs.take j).length = j := by rw [List.length_take]; omega
  rw [T1 _ (Rs.drop (i + 1)) (i + Ts.length) (j - 1 - i) (j - 1 + Ts.length) hA (by omega),
    D1 _ (Rs.drop (i + 1)) (i + Ts.length) (j - i) (j - 1 + Ts.length + 1) hA (by omega),
    List.drop_drop, show i + 1 + (j - i) = j + 1 by omega]
  rw [List.take_append_of_le_length (l₁ := Rs.take j ++ Us) (l₂ := Rs.drop (j + 1)) (i := i)
      (by rw [List.length_append]; omega),
    List.take_append_of_le_length (l₁ := Rs.take j) (l₂ := Us) (i := i) (by omega),
    List.take_take, Nat.min_eq_left (Nat.le_of_lt hij),
    List.drop_append_of_le_length (l₁ := Rs.take j ++ Us) (l₂ := Rs.drop (j + 1)) (i := i + 1)
      (by rw [List.length_append]; omega),
    List.drop_append_of_le_length (l₁ := Rs.take j) (l₂ := Us) (i := i + 1) (by omega),
    List.drop_take, show j - 1 - i = j - (i + 1) by omega]
  simp only [List.append_assoc]

/-! Part 2: coarsening. -/

theorem coarsen_iff (R : Rect) (Rs : List Rect) :
    IsDecomposable R Rs ↔ HasProperCoarsening R Rs := by
  constructor
  · rintro ⟨Ps, Ts, i, hi, hP, hT, hdP, hdT, hperm⟩
    refine ⟨Ps.get ⟨i, hi⟩, Ts, Ps.take i ++ Ps.drop (i + 1), hT, ?_, ?_, hdT, ?_⟩
    · rw [List.length_append, List.length_take, List.length_drop]
      omega
    · unfold substAt at hperm
      rw [← List.append_assoc]
      exact (List.perm_append_comm.append_right _).trans hperm
    · apply diss_perm hdP
      have e : Ps.take i ++ (Ps.get ⟨i, hi⟩ :: Ps.drop (i + 1)) = Ps := by
        have := List.getElem_cons_drop hi
        rw [show Ps.get ⟨i, hi⟩ = Ps[i] from rfl, this, List.take_append_drop]
      have := List.perm_middle (a := Ps.get ⟨i, hi⟩) (l₁ := Ps.take i) (l₂ := Ps.drop (i + 1))
      rw [e] at this
      exact this
  · rintro ⟨S, Ts, Us, hT, hU, hperm, hdT, hdS⟩
    refine ⟨S :: Us, Ts, 0, Nat.succ_pos _, by simp only [List.length_cons]; omega, hT, hdS, hdT, ?_⟩
    unfold substAt
    simpa using hperm

/-! Part 3: strips and the Stasheff differential. -/

theorem strips_cnt (y0 h : ℕ) (hh : 0 < h) : ∀ (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) (x0 x y : ℕ),
    cnt (horizStrips x0 y0 h hh ws hw) x y = cntBox x0 (x0 + natSum ws) y0 (y0 + h) x y
  | [], hw, x0, x, y => by
    simp only [horizStrips, natSum, cnt, List.countP_nil]
    unfold cntBox
    split_ifs <;> omega
  | w :: ws, hw, x0, x, y => by
    simp only [horizStrips, natSum]
    rw [cnt_cons, strips_cnt y0 h hh ws _ (x0 + w) x y, cnt_single]
    simp only [mkStrip]
    unfold cntBox
    split_ifs <;> omega

theorem strips_diss (x0 y0 h : ℕ) (hh : 0 < h) (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w)
    (hpos : 0 < natSum ws) :
    IsDissection (mkStrip x0 y0 (natSum ws) h hpos hh) (horizStrips x0 y0 h hh ws hw) := by
  rw [diss_iff]
  intro x y
  rw [strips_cnt, cnt_single]
  rfl

theorem intSum_eq (l : List ℤ) : intSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [intSum, ih, List.sum_cons]

theorem sum_pq (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (P Q I : ℕ) (v : ℤ) :
    ∀ (k : ℕ) (hk : k ≤ p), ((enumW2ForPQ p q hp hq k hk).map
      (fun t => if t.p = P ∧ t.q = Q ∧ t.i = I then v else 0)).sum =
      if p = P ∧ q = Q ∧ I < k then v else 0
  | 0, _ => by
    simp only [enumW2ForPQ, List.map_nil, List.sum_nil]
    split_ifs <;> omega
  | k + 1, hk => by
    simp only [enumW2ForPQ, List.map_cons, List.sum_cons]
    rw [sum_pq p q hp hq P Q I v k]
    split_ifs <;> omega

theorem sum_aux (n P Q I : ℕ) (v : ℤ) : ∀ k : ℕ,
    ((enumW2Aux n k).map (fun t => if t.p = P ∧ t.q = Q ∧ t.i = I then v else 0)).sum =
      if 2 ≤ P ∧ P < k + 2 ∧ P + 2 ≤ n + 1 ∧ Q = n + 1 - P ∧ I < P then v else 0
  | 0 => by
    simp only [enumW2Aux, List.map_nil, List.sum_nil]
    split_ifs <;> omega
  | k + 1 => by
    simp only [enumW2Aux]
    by_cases hk : k + 2 + 2 ≤ n + 1
    · rw [dif_pos hk, List.map_append, List.sum_append, sum_pq, sum_aux n P Q I v k]
      split_ifs <;> omega
    · rw [dif_neg hk, sum_aux n P Q I v k]
      split_ifs <;> omega

theorem sum_all (n P Q I : ℕ) (v : ℤ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hI : I < P) :
    ((allW2Trees n).map (fun t => if t.p = P ∧ t.q = Q ∧ t.i = I then v else 0)).sum =
      if P + Q = n + 1 then v else 0 := by
  unfold allW2Trees
  rw [sum_aux]
  split_ifs <;> omega

theorem ind_mul (n : ℕ) (t : W2Tree) (P Q I : ℕ) (c : ℤ) :
    dMu n t * (if t.p = P ∧ t.q = Q ∧ t.i = I then c else 0) =
      if t.p = P ∧ t.q = Q ∧ t.i = I then
        (if P + Q = n + 1 then stasheffSign P Q I else 0) * c else 0 := by
  by_cases h : t.p = P ∧ t.q = Q ∧ t.i = I
  · rw [if_pos h, if_pos h]
    obtain ⟨h1, h2, h3⟩ := h
    unfold dMu
    rw [h1, h2, h3]
  · rw [if_neg h, if_neg h, mul_zero]

theorem pm (x y : ℕ) : (x % 2 = 0 ∧ (x * y) % 2 = 0) ∨ (x % 2 = 1 ∧ (x * y) % 2 = y % 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · left
    refine ⟨h, ?_⟩
    rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
  · right
    refine ⟨h, ?_⟩
    rw [Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]

theorem seq_sign (r s t a b : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    stasheffSign (r + s - 1) t (a + b) * stasheffSign r s a +
      stasheffSign r (s + t - 1) a * ((if (r - 2) % 2 = 0 then 1 else -1) * stasheffSign s t b)
        = 0 := by
  have h1 := pm (a + b) (t - 1)
  have h2 := pm a (s - 1)
  have h3 := pm a (s + t - 1 - 1)
  have h4 := pm b (t - 1)
  have key : ((a + b) * (t - 1) + (r + s - 1) + (a * (s - 1) + r) + (a * (s + t - 1 - 1) + r)
      + (r - 2) + (b * (t - 1) + s)) % 2 = 1 := by omega
  clear h1 h2 h3 h4
  unfold stasheffSign
  split_ifs <;> omega

theorem par_sign (r s t a b : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    stasheffSign (r + s - 1) t (b + s - 1) * stasheffSign r s a +
      stasheffSign (r + t - 1) s a *
        ((if ((s - 2) * (t - 2)) % 2 = 0 then 1 else -1) * stasheffSign r t b) = 0 := by
  have h1 := pm (b + s - 1) (t - 1)
  have h2 := pm a (s - 1)
  have h3 := pm (s - 2) (t - 2)
  have h4 := pm b (t - 1)
  have key : ((b + s - 1) * (t - 1) + (r + s - 1) + (a * (s - 1) + r) + (a * (s - 1) + (r + t - 1))
      + (s - 2) * (t - 2) + (b * (t - 1) + r)) % 2 = 1 := by omega
  clear h1 h2 h3 h4
  unfold stasheffSign
  split_ifs <;> omega

theorem d2_seq (n r s t a b : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) (ha : a < r) (hb : b < s) :
    dSquaredCoeff n (W3Tree.seq r s t a b hr hs ht ha hb) = 0 := by
  unfold dSquaredCoeff
  rw [intSum_eq]
  have hf : (fun u : W2Tree => dMu n u * dW2 u (W3Tree.seq r s t a b hr hs ht ha hb)) =
      fun u => (if u.p = r + s - 1 ∧ u.q = t ∧ u.i = a + b then
          (if r + s - 1 + t = n + 1 then stasheffSign (r + s - 1) t (a + b) else 0) *
            stasheffSign r s a else 0) +
        (if u.p = r ∧ u.q = s + t - 1 ∧ u.i = a then
          (if r + (s + t - 1) = n + 1 then stasheffSign r (s + t - 1) a else 0) *
            ((if (r - 2) % 2 = 0 then 1 else -1) * stasheffSign s t b) else 0) := by
    funext u
    rw [← ind_mul, ← ind_mul, ← mul_add]
    rfl
  rw [hf, List.sum_map_add, sum_all n (r + s - 1) t (a + b) _ (by omega) ht (by omega),
    sum_all n r (s + t - 1) a _ hr (by omega) ha]
  by_cases hn : r + s - 1 + t = n + 1
  · have hn' : r + (s + t - 1) = n + 1 := by omega
    rw [if_pos hn, if_pos hn, if_pos hn', if_pos hn']
    exact seq_sign r s t a b hr hs ht
  · have hn' : ¬ r + (s + t - 1) = n + 1 := by omega
    rw [if_neg hn, if_neg hn', add_zero]

theorem d2_par (n r s t a b : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) (ha : a < b) (hb : b < r) :
    dSquaredCoeff n (W3Tree.par r s t a b hr hs ht ha hb) = 0 := by
  unfold dSquaredCoeff
  rw [intSum_eq]
  have hf : (fun u : W2Tree => dMu n u * dW2 u (W3Tree.par r s t a b hr hs ht ha hb)) =
      fun u => (if u.p = r + s - 1 ∧ u.q = t ∧ u.i = b + s - 1 then
          (if r + s - 1 + t = n + 1 then stasheffSign (r + s - 1) t (b + s - 1) else 0) *
            stasheffSign r s a else 0) +
        (if u.p = r + t - 1 ∧ u.q = s ∧ u.i = a then
          (if r + t - 1 + s = n + 1 then stasheffSign (r + t - 1) s a else 0) *
            ((if ((s - 2) * (t - 2)) % 2 = 0 then 1 else -1) * stasheffSign r t b) else 0) := by
    funext u
    rw [← ind_mul, ← ind_mul, ← mul_add]
    rfl
  rw [hf, List.sum_map_add, sum_all n (r + s - 1) t (b + s - 1) _ (by omega) ht (by omega),
    sum_all n (r + t - 1) s a _ (by omega) hs (by omega)]
  by_cases hn : r + s - 1 + t = n + 1
  · have hn' : r + t - 1 + s = n + 1 := by omega
    rw [if_pos hn, if_pos hn, if_pos hn', if_pos hn']
    exact par_sign r s t a b hr hs ht
  · have hn' : ¬ r + t - 1 + s = n + 1 := by omega
    rw [if_neg hn, if_neg hn', add_zero]

theorem d2_zero (n : ℕ) (u : W3Tree) : dSquaredCoeff n u = 0 := by
  cases u with
  | seq r s t a b hr hs ht ha hb => exact d2_seq n r s t a b hr hs ht ha hb
  | par r s t a b hr hs ht ha hb => exact d2_par n r s t a b hr hs ht ha hb

/-! Part 4: the pinwheel. -/

theorem pin_bounds : ∀ S ∈ pinwheel5, S.x1 ≤ 3 ∧ S.y1 ≤ 3 := by decide

theorem pinwheel_cells : ∀ x < 3, ∀ y < 3, cnt pinwheel5 x y = cnt [square3x3] x y := by
  decide +kernel

theorem pinwheel_diss : IsDissection square3x3 pinwheel5 :=
  diss_of_cells square3x3 pinwheel5 3 (by decide) pin_bounds pinwheel_cells

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem pinwheel_nosub : ∀ T ∈ pinwheel5.sublists, 2 ≤ T.length → T.length ≤ 4 →
    ∀ a < 3, ∀ b < 4, ∀ c < 3, ∀ d < 4,
      ¬ (∀ x < 3, ∀ y < 3, cnt T x y = cntBox a b c d x y) := by
  decide +kernel

theorem nosub (S : Rect) (T : List Rect) (hsub : T.Subperm pinwheel5) (h2 : 2 ≤ T.length)
    (h4 : T.length ≤ 4) : ¬ IsDissection S T := by
  intro hd
  obtain ⟨T', hperm, hsl⟩ := hsub
  have hd' : IsDissection S T' := diss_perm hd hperm.symm
  have hmem : T' ∈ pinwheel5.sublists := List.mem_sublists.2 hsl
  have hlen : T'.length = T.length := hperm.length_eq
  have hcell := (diss_iff S T').1 hd'
  have hSx := S.hx
  have hSy := S.hy
  have hc : S.contains (S.x1 - 1) (S.y1 - 1) := contains_iff.2 ⟨by omega, by omega, by omega, by omega⟩
  have hpos : 0 < cnt T' (S.x1 - 1) (S.y1 - 1) := by
    rw [hcell, cnt_single_pos hc]
    omega
  obtain ⟨U, hU, hUc⟩ := (cnt_pos_iff _ _ _).1 hpos
  have hUb := pin_bounds U (hsl.subset hU)
  have hUc' := contains_iff.1 hUc
  apply pinwheel_nosub T' hmem (by omega) (by omega) S.x0 (by omega) S.x1 (by omega)
    S.y0 (by omega) S.y1 (by omega)
  intro x _ y _
  rw [hcell x y, cnt_single]

theorem pin_indec : ¬ IsDecomposable square3x3 pinwheel5 := by
  rintro ⟨Ps, Ts, i, hi, hP, hT, hdP, hdT, hperm⟩
  have hlen := hperm.length_eq
  unfold substAt at hperm hlen
  simp only [List.length_append, List.length_take, List.length_drop] at hlen
  have hpl : pinwheel5.length = 5 := rfl
  have hsub : Ts.Sublist (Ps.take i ++ Ts ++ Ps.drop (i + 1)) :=
    (List.sublist_append_right (Ps.take i) Ts).trans (List.sublist_append_left _ _)
  exact nosub _ Ts (hsub.subperm.trans hperm.subperm) hT (by omega) hdT

abbrev PT (c : Rect) (L : List Rect) : Prop :=
  (∀ x y, cnt L x y = cnt [c] x y) ∧ 1 ≤ L.length ∧ (L.length = 1 → L = [c])

abbrev PL (cs : List Rect) (L : List Rect) : Prop :=
  (∀ x y, cnt L x y = cnt cs x y) ∧ cs.length ≤ L.length ∧ (L.length = cs.length → L = cs) ∧
  (L.length ≠ cs.length → ∃ (c : Rect) (L' : List Rect), L'.Sublist L ∧ 2 ≤ L'.length ∧
    L'.length + cs.length ≤ L.length + 1 ∧ ∀ x y, cnt L' x y = cnt [c] x y)

mutual
theorem treeP {Gen : Rect → List Rect → Type} (hGen : ∀ c cs, Gen c cs → IsDissection c cs) :
    {c : Rect} → (t : OpTree Gen c) → PT c t.leaves
  | c, OpTree.leaf _ => by
    show PT c [c]
    exact ⟨fun _ _ => rfl, by simp, fun _ => rfl⟩
  | c, @OpTree.node _ _ cs g hge ch => by
    obtain ⟨h1, h2, _, _⟩ := listP hGen ch
    have hd := (diss_iff c cs).1 (hGen c cs g)
    show PT c (OpTreeList.leaves ch)
    exact ⟨fun x y => (h1 x y).trans (hd x y), by omega, fun h => absurd h (by omega)⟩
theorem listP {Gen : Rect → List Rect → Type} (hGen : ∀ c cs, Gen c cs → IsDissection c cs) :
    {cs : List Rect} → (ts : OpTreeList Gen cs) → PL cs ts.leaves
  | _, OpTreeList.nil => by
    show PL [] []
    exact ⟨fun _ _ => rfl, le_refl _, fun _ => rfl, fun h => absurd rfl h⟩
  | _, @OpTreeList.cons _ c cs t ts => by
    obtain ⟨a1, a2, a3⟩ := treeP hGen t
    obtain ⟨b1, b2, b3, b4⟩ := listP hGen ts
    show PL (c :: cs) (OpTree.leaves t ++ OpTreeList.leaves ts)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      rw [cnt_append, a1, b1, cnt_cons c cs]
    · simp only [List.length_append, List.length_cons]
      omega
    · intro h
      simp only [List.length_append, List.length_cons] at h
      have e1 : (OpTree.leaves t).length = 1 := by omega
      rw [a3 e1, b3 (by omega), List.singleton_append]
    · intro h
      simp only [List.length_append, List.length_cons] at h
      by_cases e1 : (OpTree.leaves t).length = 1
      · obtain ⟨c', L', hs, hl, hlen, hcell⟩ := b4 (by omega)
        exact ⟨c', L', hs.trans (List.sublist_append_right _ _), hl,
          by simp only [List.length_append, List.length_cons]; omega, hcell⟩
      · exact ⟨c, OpTree.leaves t, List.sublist_append_left _ _, by omega,
          by simp only [List.length_append, List.length_cons]; omega, a1⟩
end

theorem gen_part (Gen : Rect → List Rect → Type) (hGen : ∀ c cs, Gen c cs → IsDissection c cs)
    (hcov : ∀ c Rs, IsDissection c Rs → ∃ t : OpTree Gen c, List.Perm t.leaves Rs) :
    ∃ cs : List Rect, cs.length = 5 ∧ List.Perm cs pinwheel5 ∧ Nonempty (Gen square3x3 cs) := by
  obtain ⟨t, ht⟩ := hcov square3x3 pinwheel5 pinwheel_diss
  match t, ht with
  | OpTree.leaf _, ht => exact absurd ht.length_eq (by show ¬ (1 = 5); decide)
  | @OpTree.node _ _ cs g hge ch, ht =>
    have ht' : (OpTreeList.leaves ch).Perm pinwheel5 := ht
    obtain ⟨h1, h2, h3, h4⟩ := listP hGen ch
    have hlen : (OpTreeList.leaves ch).length = 5 := ht'.length_eq
    by_cases e : (OpTreeList.leaves ch).length = cs.length
    · have e2 := h3 e
      refine ⟨cs, by omega, ?_, ⟨g⟩⟩
      rw [← e2]
      exact ht'
    · obtain ⟨c', L', hs, hl, hlen', hcell⟩ := h4 e
      exfalso
      exact nosub c' L' (hs.subperm.trans ht'.subperm) hl (by omega) ((diss_iff c' L').2 hcell)

/-! Part 5: the 2 x 2 grid. -/

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem factA : ∀ a < 2, ∀ b < 3, ∀ c < 2, ∀ d < 3, ∀ e < 2, ∀ f < 3, ∀ g < 2, ∀ h < 3,
    (∀ x < 2, ∀ y < 2, cntBox a b c d x y + cntBox e f g h x y = cntBox 0 2 0 2 x y) →
    ¬ (b = a + 1 ∧ d = c + 1) := by
  decide +kernel

def innerB (a b c d : ℕ) : Prop :=
  ∀ a' < 2, ∀ b' < 3, ∀ c' < 2, ∀ d' < 3, ∀ e' < 2, ∀ f' < 3, ∀ g' < 2, ∀ h' < 3,
    a' < b' → c' < d' → e' < f' → g' < h' →
    (∀ x < 2, ∀ y < 2, cntBox a' b' c' d' x y + cntBox e' f' g' h' x y = cntBox a b c d x y) →
    b' = a' + 1 ∧ d' = c' + 1

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance instDecInnerB (a b c d : ℕ) : Decidable (innerB a b c d) :=
  inferInstanceAs (Decidable (∀ a' < 2, ∀ b' < 3, ∀ c' < 2, ∀ d' < 3, ∀ e' < 2, ∀ f' < 3, ∀ g' < 2, ∀ h' < 3,
    a' < b' → c' < d' → e' < f' → g' < h' →
    (∀ x < 2, ∀ y < 2, cntBox a' b' c' d' x y + cntBox e' f' g' h' x y = cntBox a b c d x y) →
    b' = a' + 1 ∧ d' = c' + 1))

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem factB : ∀ a < 2, ∀ b < 3, ∀ c < 2, ∀ d < 3, ∀ e < 2, ∀ f < 3, ∀ g < 2, ∀ h < 3,
    a < b → c < d → e < f → g < h →
    (∀ x < 2, ∀ y < 2, cntBox a b c d x y + cntBox e f g h x y = cntBox 0 2 0 2 x y) →
    innerB a b c d := by
  decide +kernel

theorem reflect2 {R p q : Rect} (hd : IsDissection R [p, q]) :
    (R.x0 ≤ p.x0 ∧ p.x1 ≤ R.x1 ∧ R.y0 ≤ p.y0 ∧ p.y1 ≤ R.y1) ∧
    (R.x0 ≤ q.x0 ∧ q.x1 ≤ R.x1 ∧ R.y0 ≤ q.y0 ∧ q.y1 ≤ R.y1) ∧
    ∀ x y, cntBox p.x0 p.x1 p.y0 p.y1 x y + cntBox q.x0 q.x1 q.y0 q.y1 x y =
      cntBox R.x0 R.x1 R.y0 R.y1 x y := by
  refine ⟨sub_bounds hd (by simp), sub_bounds hd (by simp), ?_⟩
  intro x y
  have := (diss_iff R [p, q]).1 hd x y
  rw [cnt_cons, cnt_single, cnt_single, cnt_single] at this
  exact this

theorem notUnitPart {p q : Rect} (hd : IsDissection square2x2 [p, q]) :
    ¬ (p.x1 = p.x0 + 1 ∧ p.y1 = p.y0 + 1) := by
  obtain ⟨hp, hq, hc⟩ := reflect2 hd
  have hR : square2x2.x0 = 0 ∧ square2x2.x1 = 2 ∧ square2x2.y0 = 0 ∧ square2x2.y1 = 2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have := p.hx
  have := p.hy
  have := q.hx
  have := q.hy
  exact factA p.x0 (by omega) p.x1 (by omega) p.y0 (by omega) p.y1 (by omega)
    q.x0 (by omega) q.x1 (by omega) q.y0 (by omega) q.y1 (by omega) (fun x _ y _ => hc x y)

theorem unitPart {c1 c2 a b : Rect} (hd : IsDissection square2x2 [c1, c2])
    (hd1 : IsDissection c1 [a, b]) : a.x1 = a.x0 + 1 ∧ a.y1 = a.y0 + 1 := by
  obtain ⟨h1, h2, hc⟩ := reflect2 hd
  obtain ⟨h3, h4, hc'⟩ := reflect2 hd1
  have hR : square2x2.x0 = 0 ∧ square2x2.x1 = 2 ∧ square2x2.y0 = 0 ∧ square2x2.y1 = 2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have := c1.hx
  have := c1.hy
  have := c2.hx
  have := c2.hy
  have := a.hx
  have := a.hy
  have := b.hx
  have := b.hy
  exact factB c1.x0 (by omega) c1.x1 (by omega) c1.y0 (by omega) c1.y1 (by omega)
    c2.x0 (by omega) c2.x1 (by omega) c2.y0 (by omega) c2.y1 (by omega)
    c1.hx c1.hy c2.hx c2.hy (fun x _ y _ => hc x y)
    a.x0 (by omega) a.x1 (by omega) a.y0 (by omega) a.y1 (by omega)
    b.x0 (by omega) b.x1 (by omega) b.y0 (by omega) b.y1 (by omega)
    a.hx a.hy b.hx b.hy (fun x _ y _ => hc' x y)

theorem absurdL {c1 c2 a b e : Rect} (hd : IsDissection square2x2 [c1, c2])
    (hd1 : IsDissection c1 [a, b]) (hd' : IsDissection square2x2 [a, e]) : False :=
  notUnitPart hd' (unitPart hd hd1)

theorem swap2 (a b : Rect) : [a, b].Perm [b, a] := List.Perm.swap b a []

def sq2Inv : {c : Rect} → BinTree c → Prop
  | _, BinTree.leaf _ => False
  | _, @BinTree.bin _ c1 c2 _ _ _ => c1.x1 = c1.x0 + 2 ∨ c2.x1 = c2.x0 + 2

theorem step_inv : {t t' : BinTree square2x2} → QuadStep t t' → sq2Inv t → sq2Inv t'
  | _, _, QuadStep.swap _ _, hi => Or.symm hi
  | _, _, @QuadStep.assocL _ _ _ _ _ _ hd hd1 hd' _ _ _ _, _ => (absurdL hd hd1 hd').elim
  | _, _, @QuadStep.assocR _ c1 c2 b d c1' hd hd2 hd' _ _ _ _, _ =>
    (absurdL (diss_perm hd (swap2 c1 c2)) (diss_perm hd2 (swap2 b d))
      (diss_perm hd' (swap2 c1' d))).elim
  | _, _, QuadStep.congrL _ _, hi => hi
  | _, _, QuadStep.congrR _ _, hi => hi

theorem equiv_inv : {t t' : BinTree square2x2} → QuadEquiv t t' → sq2Inv t → sq2Inv t'
  | _, _, QuadEquiv.refl _, hi => hi
  | _, _, QuadEquiv.step hs he, hi => equiv_inv he (step_inv hs hi)

def rBL : Rect := ⟨0, 1, 0, 1, by omega, by omega⟩
def rTL : Rect := ⟨0, 1, 1, 2, by omega, by omega⟩
def rBR : Rect := ⟨1, 2, 0, 1, by omega, by omega⟩
def rTR : Rect := ⟨1, 2, 1, 2, by omega, by omega⟩
def rBot : Rect := ⟨0, 2, 0, 1, by omega, by omega⟩
def rTop : Rect := ⟨0, 2, 1, 2, by omega, by omega⟩
def rLeft : Rect := ⟨0, 1, 0, 2, by omega, by omega⟩
def rRight : Rect := ⟨1, 2, 0, 2, by omega, by omega⟩

def tHV : BinTree square2x2 :=
  @BinTree.bin square2x2 rBot rTop (diss_dec _ _ 2 (by decide))
    (@BinTree.bin rBot rBL rBR (diss_dec _ _ 2 (by decide)) (BinTree.leaf _) (BinTree.leaf _))
    (@BinTree.bin rTop rTL rTR (diss_dec _ _ 2 (by decide)) (BinTree.leaf _) (BinTree.leaf _))

def tVH : BinTree square2x2 :=
  @BinTree.bin square2x2 rLeft rRight (diss_dec _ _ 2 (by decide))
    (@BinTree.bin rLeft rBL rTL (diss_dec _ _ 2 (by decide)) (BinTree.leaf _) (BinTree.leaf _))
    (@BinTree.bin rRight rBR rTR (diss_dec _ _ 2 (by decide)) (BinTree.leaf _) (BinTree.leaf _))

theorem tHV_inv : sq2Inv tHV := Or.inl rfl

theorem tVH_not : ¬ sq2Inv tVH := by
  intro h
  change rLeft.x1 = rLeft.x0 + 2 ∨ rRight.x1 = rRight.x0 + 2 at h
  rcases h with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem tHV_leaves : List.Perm tHV.leaves grid4 := by decide

theorem tVH_leaves : List.Perm tVH.leaves grid4 := by decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_218028.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    exact (Sol.diss_iff R [R]).2 (fun _ _ => rfl)
  · intro R Rs Ts i hi h1 h2
    exact Sol.diss_subst R Rs Ts i hi h1 h2
  · intro Rs Ts Us i j hi hj
    exact Sol.assoc_seq Rs Ts Us i j hi hj
  · intro Rs Ts Us i j hij hj
    exact Sol.assoc_par Rs Ts Us i j hij hj
  · intro R Rs Rs' h hp
    exact Sol.diss_perm h hp
  · intro R Rs _
    exact Sol.coarsen_iff R Rs
  · intro x0 y0 h hh ws hw _
    exact Sol.strips_diss x0 y0 h hh ws hw _
  · intro n u _
    exact Sol.d2_zero n u
  · exact ⟨by decide, by decide⟩
  · exact Sol.pinwheel_diss
  · exact Sol.pin_indec
  · intro Gen hGen hcov
    exact Sol.gen_part Gen hGen hcov
  · exact ⟨Sol.tHV, Sol.tVH, Sol.tHV_leaves, Sol.tVH_leaves,
      fun h => Sol.tVH_not (Sol.equiv_inv h Sol.tHV_inv)⟩
