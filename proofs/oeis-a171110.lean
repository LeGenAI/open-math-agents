import OMAStatements.S_oeis_a171110

/-!
Kernel evaluation of the relative and irreducible counts.

The relative counts are evaluated level by level through one constant per level.
Before a count at the level below is requested, the state is rebuilt from its
evaluated entries in continuation passing style. Equal states then give identical
terms, and the kernel reduces each of them only once. The successor lists are those
of the statement, with the free contact vectors read from a shared table and the
factor for new free contacts skipping the zero entries. The irreducible counts are
stored in rows indexed by the number of points, with a fallback to the original
definition, and all long sums are evaluated as balanced trees.
-/

namespace Sol

open OMA.S_oeis_a171110

/-! Generic list helpers -/

def nthG {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthG xs n

def mkL {α : Type} (g : ℕ → α) : ℕ → ℕ → List α
  | _, 0 => []
  | k, n + 1 => g k :: mkL g (k + 1) n

theorem nthG_mkL {α : Type} (g : ℕ → α) :
    ∀ (n k d : ℕ) (v : α), nthG (mkL g k n) d = some v → v = g (k + d)
  | 0, _, _, _, h => by simp [mkL, nthG] at h
  | n + 1, k, 0, v, h => by
    simp only [mkL, nthG, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, k, d + 1, v, h => by
    simp only [mkL, nthG] at h
    rw [nthG_mkL g n (k + 1) d v h, show k + 1 + d = k + (d + 1) by omega]

def pairSum : List ℕ → List ℕ
  | a :: b :: rest => (a + b) :: pairSum rest
  | [a] => [a]
  | [] => []

theorem pairSum_sum : ∀ l : List ℕ, (pairSum l).sum = l.sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairSum, List.sum_cons, pairSum_sum rest, Nat.add_assoc]

/-- A sum evaluated as a balanced tree of additions. -/
def psum : ℕ → List ℕ → ℕ
  | 0, l => l.sum
  | _ + 1, [] => 0
  | _ + 1, [a] => a
  | f + 1, a :: b :: rest => psum f (pairSum (a :: b :: rest))

theorem psum_eq : ∀ (f : ℕ) (l : List ℕ), psum f l = l.sum
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [a] => by simp [psum]
  | f + 1, a :: b :: rest => by rw [psum, psum_eq f, pairSum_sum]

/-! Successor lists -/

def termsWith (FC : ℕ → ℕ → List Contacts) (FF : ℕ → Contacts → Contacts → ℕ)
    (s : RelativeInput) : List (ℕ × RelativeInput) :=
  let ⟨d, a, b⟩ := s
  let fixedTerms := (List.range d).filterMap fun i =>
    if b[i]?.getD 0 = 0 then none
    else
      let (a', b') := fixContact a b i
      some (i + 1, ⟨d, a', b'⟩)
  let w := contactWeight 1 b
  let lineTerms :=
    if d ≤ w then []
    else
      let oldFree := b.take (d - 1)
      (fixedChoices (a.take (d - 1))).flatMap fun (a', c) =>
        let used := contactWeight 1 a' + w
        if d ≤ used then []
        else
          (FC (d - 1) (d - 1 - used)).map fun extra =>
            (c * FF 1 oldFree extra,
              ⟨d - 1, a', List.zipWith (· + ·) oldFree extra⟩)
  fixedTerms ++ lineTerms

theorem termsWith_orig (s : RelativeInput) :
    termsWith (fun n w => freeChoices n 1 w) freeFactor s = relativeTerms s := by
  first
    | rfl
    | (unfold termsWith relativeTerms; rfl)

def fcTab : List (List (List Contacts)) :=
  mkL (fun n => mkL (fun w => freeChoices n 1 w) 0 10) 0 10

def fcLook (n w : ℕ) : List Contacts :=
  match nthG fcTab n with
  | some row =>
    match nthG row w with
    | some l => l
    | none => freeChoices n 1 w
  | none => freeChoices n 1 w

theorem fcLook_eq (n w : ℕ) : fcLook n w = freeChoices n 1 w := by
  unfold fcLook
  split
  · next row h1 =>
    split
    · next l h2 =>
      have e1 : row = mkL (fun w => freeChoices n 1 w) 0 10 := by
        have := nthG_mkL (fun n => mkL (fun w => freeChoices n 1 w) 0 10) 10 0 n row h1
        simpa only [Nat.zero_add] using this
      subst e1
      have e2 := nthG_mkL (fun w => freeChoices n 1 w) 10 0 w l h2
      simpa only [Nat.zero_add] using e2
    · rfl
  · rfl

/-- The factor for new free contacts, skipping the slots without new contacts. -/
def ffast (k : ℕ) : Contacts → Contacts → ℕ
  | b :: bs, g :: gs =>
    match g with
    | 0 => ffast (k + 1) bs gs
    | g' + 1 => Nat.mul (Nat.mul (Nat.pow k (g' + 1)) (choose (b + (g' + 1)) b))
        (ffast (k + 1) bs gs)
  | [], _ => 1
  | _ :: _, [] => 1

theorem choose_self (b : ℕ) : choose b b = 1 := by
  unfold choose
  rw [Nat.descFactorial_self]
  exact Nat.div_self (Nat.factorial_pos b)

theorem ffast_eq : ∀ (l g : Contacts) (k : ℕ), ffast k l g = freeFactor k l g
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: bs, 0 :: gs, k => by
    rw [freeFactor, ← ffast_eq bs gs (k + 1), Nat.add_zero, choose_self, pow_zero]
    simp only [ffast, Nat.one_mul]
  | b :: bs, (g + 1) :: gs, k => by
    rw [freeFactor, ← ffast_eq bs gs (k + 1)]
    rfl

def termsFast (s : RelativeInput) : List (ℕ × RelativeInput) := termsWith fcLook ffast s

theorem termsFast_eq (s : RelativeInput) : termsFast s = relativeTerms s := by
  have h1 : fcLook = fun n w => freeChoices n 1 w := by
    funext n w
    exact fcLook_eq n w
  have h2 : ffast = freeFactor := by
    funext k l g
    exact ffast_eq l g k
  unfold termsFast
  rw [h1, h2, termsWith_orig]

/-! Rebuilding a state from its evaluated entries -/

def canonN {β : Sort _} (x : ℕ) (f : ℕ → β) : β :=
  match x with
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

theorem canonN_eq {β : Sort _} (x : ℕ) (f : ℕ → β) : canonN x f = f x := by
  cases x <;> rfl

def normL {β : Sort _} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | x :: xs, k => canonN x (fun x' => normL xs (fun xs' => k (x' :: xs')))

theorem normL_eq {β : Sort _} : ∀ (l : List ℕ) (k : List ℕ → β), normL l k = k l
  | [], _ => rfl
  | x :: xs, k => by
    rw [normL, canonN_eq, normL_eq xs]

def normS {β : Sort _} (s : RelativeInput) (k : RelativeInput → β) : β :=
  canonN s.degree fun d => normL s.fixed fun a => normL s.free fun b => k ⟨d, a, b⟩

theorem normS_eq {β : Sort _} (s : RelativeInput) (k : RelativeInput → β) :
    normS s k = k s := by
  unfold normS
  rw [canonN_eq, normL_eq, normL_eq]

/-- Evaluate `f` at the rebuilt state, in argument position of an addition. -/
def memoCall (f : RelativeInput → ℕ) (s : RelativeInput) : ℕ :=
  normS s fun t => Nat.add (f t) 0

theorem memoCall_eq (f : RelativeInput → ℕ) : memoCall f = f := by
  funext s
  unfold memoCall
  rw [normS_eq]
  rfl

/-! The relative counts, one constant per level -/

def stepN (r : ℕ) (f : RelativeInput → ℕ) (s : RelativeInput) : ℕ :=
  if rangeOK (r + 1) s then
    psum 8 ((termsFast s).map fun (m, s') => m * memoCall f s')
  else 0

theorem stepN_good (r : ℕ) (f : RelativeInput → ℕ) (hf : f = relative r) :
    stepN r f = relative (r + 1) := by
  funext s
  unfold stepN
  rw [memoCall_eq, hf, psum_eq, termsFast_eq, relative]
  all_goals rfl

def L0 : RelativeInput → ℕ := relative 0
theorem L0_eq : L0 = relative 0 := rfl

def L1 : RelativeInput → ℕ := stepN 0 L0
theorem L1_eq : L1 = relative 1 := stepN_good 0 L0 L0_eq

def L2 : RelativeInput → ℕ := stepN 1 L1
theorem L2_eq : L2 = relative 2 := stepN_good 1 L1 L1_eq

def L3 : RelativeInput → ℕ := stepN 2 L2
theorem L3_eq : L3 = relative 3 := stepN_good 2 L2 L2_eq

def L4 : RelativeInput → ℕ := stepN 3 L3
theorem L4_eq : L4 = relative 4 := stepN_good 3 L3 L3_eq

def L5 : RelativeInput → ℕ := stepN 4 L4
theorem L5_eq : L5 = relative 5 := stepN_good 4 L4 L4_eq

def L6 : RelativeInput → ℕ := stepN 5 L5
theorem L6_eq : L6 = relative 6 := stepN_good 5 L5 L5_eq

def L7 : RelativeInput → ℕ := stepN 6 L6
theorem L7_eq : L7 = relative 7 := stepN_good 6 L6 L6_eq

def L8 : RelativeInput → ℕ := stepN 7 L7
theorem L8_eq : L8 = relative 8 := stepN_good 7 L7 L7_eq

def L9 : RelativeInput → ℕ := stepN 8 L8
theorem L9_eq : L9 = relative 9 := stepN_good 8 L8 L8_eq

def L10 : RelativeInput → ℕ := stepN 9 L9
theorem L10_eq : L10 = relative 10 := stepN_good 9 L9 L9_eq

def L11 : RelativeInput → ℕ := stepN 10 L10
theorem L11_eq : L11 = relative 11 := stepN_good 10 L10 L10_eq

def L12 : RelativeInput → ℕ := stepN 11 L11
theorem L12_eq : L12 = relative 12 := stepN_good 11 L11 L11_eq

def L13 : RelativeInput → ℕ := stepN 12 L12
theorem L13_eq : L13 = relative 13 := stepN_good 12 L12 L12_eq

def L14 : RelativeInput → ℕ := stepN 13 L13
theorem L14_eq : L14 = relative 14 := stepN_good 13 L13 L13_eq

def L15 : RelativeInput → ℕ := stepN 14 L14
theorem L15_eq : L15 = relative 15 := stepN_good 14 L14 L14_eq

def L16 : RelativeInput → ℕ := stepN 15 L15
theorem L16_eq : L16 = relative 16 := stepN_good 15 L15 L15_eq

def L17 : RelativeInput → ℕ := stepN 16 L16
theorem L17_eq : L17 = relative 17 := stepN_good 16 L16 L16_eq

def L18 : RelativeInput → ℕ := stepN 17 L17
theorem L18_eq : L18 = relative 18 := stepN_good 17 L17 L17_eq

def L19 : RelativeInput → ℕ := stepN 18 L18
theorem L19_eq : L19 = relative 19 := stepN_good 18 L18 L18_eq

def L20 : RelativeInput → ℕ := stepN 19 L19
theorem L20_eq : L20 = relative 20 := stepN_good 19 L19 L19_eq

def L21 : RelativeInput → ℕ := stepN 20 L20
theorem L21_eq : L21 = relative 21 := stepN_good 20 L20 L20_eq

def L22 : RelativeInput → ℕ := stepN 21 L21
theorem L22_eq : L22 = relative 22 := stepN_good 21 L21 L21_eq

def L23 : RelativeInput → ℕ := stepN 22 L22
theorem L23_eq : L23 = relative 23 := stepN_good 22 L22 L22_eq

def L24 : RelativeInput → ℕ := stepN 23 L23
theorem L24_eq : L24 = relative 24 := stepN_good 23 L23 L23_eq

def L25 : RelativeInput → ℕ := stepN 24 L24
theorem L25_eq : L25 = relative 25 := stepN_good 24 L24 L24_eq

def L26 : RelativeInput → ℕ := stepN 25 L25
theorem L26_eq : L26 = relative 26 := stepN_good 25 L25 L25_eq

def L27 : RelativeInput → ℕ := stepN 26 L26
theorem L27_eq : L27 = relative 27 := stepN_good 26 L26 L26_eq

def L28 : RelativeInput → ℕ := stepN 27 L27
theorem L28_eq : L28 = relative 28 := stepN_good 27 L27 L27_eq

def L29 : RelativeInput → ℕ := stepN 28 L28
theorem L29_eq : L29 = relative 29 := stepN_good 28 L28 L28_eq

def L30 : RelativeInput → ℕ := stepN 29 L29
theorem L30_eq : L30 = relative 30 := stepN_good 29 L29 L29_eq

def L31 : RelativeInput → ℕ := stepN 30 L30
theorem L31_eq : L31 = relative 31 := stepN_good 30 L30 L30_eq


def LF (r : ℕ) : RelativeInput → ℕ :=
  match r with
  | 0 => L0
  | 1 => L1
  | 2 => L2
  | 3 => L3
  | 4 => L4
  | 5 => L5
  | 6 => L6
  | 7 => L7
  | 8 => L8
  | 9 => L9
  | 10 => L10
  | 11 => L11
  | 12 => L12
  | 13 => L13
  | 14 => L14
  | 15 => L15
  | 16 => L16
  | 17 => L17
  | 18 => L18
  | 19 => L19
  | 20 => L20
  | 21 => L21
  | 22 => L22
  | 23 => L23
  | 24 => L24
  | 25 => L25
  | 26 => L26
  | 27 => L27
  | 28 => L28
  | 29 => L29
  | 30 => L30
  | 31 => L31
  | r => relative r

theorem LF_eq (r : ℕ) : LF r = relative r := by
  unfold LF
  split
  all_goals first | exact L0_eq | exact L1_eq | exact L2_eq | exact L3_eq | exact L4_eq | exact L5_eq | exact L6_eq | exact L7_eq | exact L8_eq | exact L9_eq | exact L10_eq | exact L11_eq | exact L12_eq | exact L13_eq | exact L14_eq | exact L15_eq | exact L16_eq | exact L17_eq | exact L18_eq | exact L19_eq | exact L20_eq | exact L21_eq | exact L22_eq | exact L23_eq | exact L24_eq | exact L25_eq | exact L26_eq | exact L27_eq | exact L28_eq | exact L29_eq | exact L30_eq | exact L31_eq | rfl

/-- The total count, through the level constants. -/
def totalL (d r : ℕ) : ℕ := canonN r fun r' => memoCall (LF r') (absoluteInput d)

theorem totalL_eq : totalL = total := by
  funext d r
  unfold totalL total
  rw [canonN_eq, memoCall_eq, LF_eq]

/-! Memoised irreducible counts -/

def irrWith (T I : ℕ → ℕ → ℕ) (d r : ℕ) : ℕ :=
  if r = 0 then 0
  else
    T d r - psum 12 ((properSplits d r).map fun (i, j) =>
      let other := T (d - (i.val + 1)) (r - (j.val + 1))
      if other = 0 then 0
      else choose (r - 1) j.val * I (i.val + 1) (j.val + 1) * other)

theorem irr_eq (d r : ℕ) : irreducible d r = irrWith total irreducible d r := by
  rw [irreducible]
  unfold irrWith
  rw [psum_eq]
  all_goals rfl

def lkI (d r : ℕ) : List (ℕ × List ℕ) → Option ℕ
  | [] => none
  | x :: rest => bif Nat.beq r x.1 then nthG x.2 d else lkI d r rest

def getI (tab : List (ℕ × List ℕ)) (d r : ℕ) : ℕ :=
  match lkI d r tab with
  | some v => v
  | none => irreducible d r

def GoodI : List (ℕ × List ℕ) → Prop
  | [] => True
  | x :: rest => (∀ d v, nthG x.2 d = some v → v = irreducible d x.1) ∧ GoodI rest

theorem lkI_sound (d r : ℕ) : ∀ (tab : List (ℕ × List ℕ)) (v : ℕ), GoodI tab →
    lkI d r tab = some v → v = irreducible d r
  | [], _, _, h => by simp [lkI] at h
  | x :: rest, v, hg, h => by
    have hg' : (∀ d v, nthG x.2 d = some v → v = irreducible d x.1) ∧ GoodI rest := hg
    cases hb : Nat.beq r x.1 with
    | false =>
      have h' : lkI d r rest = some v := by simpa [lkI, hb] using h
      exact lkI_sound d r rest v hg'.2 h'
    | true =>
      have h' : nthG x.2 d = some v := by simpa [lkI, hb] using h
      rw [Nat.eq_of_beq_eq_true hb]
      exact hg'.1 d v h'

theorem getI_eq (tab : List (ℕ × List ℕ)) (hg : GoodI tab) : getI tab = irreducible := by
  funext d r
  unfold getI
  cases hl : lkI d r tab with
  | none => rfl
  | some v => exact lkI_sound d r tab v hg hl

def irrRows : ℕ → List (ℕ × List ℕ)
  | 0 => []
  | n + 1 =>
    let tab := irrRows n
    (n, mkL (fun d => irrWith totalL (getI tab) d n) 0 11) :: tab

theorem irrRows_good : ∀ n, GoodI (irrRows n)
  | 0 => trivial
  | n + 1 => by
    have ih := irrRows_good n
    show (∀ d v, nthG (mkL (fun d => irrWith totalL (getI (irrRows n)) d n) 0 11) d = some v →
        v = irreducible d n) ∧ GoodI (irrRows n)
    refine ⟨fun d v h => ?_, ih⟩
    have h1 := nthG_mkL _ 11 0 d v h
    rw [h1]
    show irrWith totalL (getI (irrRows n)) (0 + d) n = irreducible d n
    rw [Nat.zero_add, totalL_eq, getI_eq _ ih, ← irr_eq]

def irrTab : List (ℕ × List ℕ) := irrRows 32

theorem irrTab_good : GoodI irrTab := irrRows_good 32

theorem a171110_eq (d : ℕ) : a171110 d = getI irrTab d (3 * d + 1) := by
  rw [getI_eq irrTab irrTab_good]
  rfl

set_option maxHeartbeats 4000000 in
theorem vals_ok :
    getI irrTab 8 (3 * 8 + 1) = 346860150644700 ∧
    getI irrTab 9 (3 * 9 + 1) = 1301798459308709880 ∧
    getI irrTab 10 (3 * 10 + 1) = 6383405726993645784000 := by
  decide +kernel

end Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a171110.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Sol.a171110_eq]; exact Sol.vals_ok.1
  · rw [Sol.a171110_eq]; exact Sol.vals_ok.2.1
  · rw [Sol.a171110_eq]; exact Sol.vals_ok.2.2
