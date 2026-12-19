import OMAStatements.S_mo_10972

namespace Sol

open OMA.S_mo_10972

/-! Equations for `Code.run` and `runLoop` -/

theorem run_seq {q r a b c : Ty} {σ : Type} (o : Oracle q r σ) (f : Code q r a b)
    (g : Code q r b c) (x : a.Val) (s : σ) :
    Code.run o (Code.seq f g) x s = Code.run o g (Code.run o f x s).1 (Code.run o f x s).2 :=
  rfl

theorem run_pair {q r a b c : Ty} {σ : Type} (o : Oracle q r σ) (f : Code q r a b)
    (g : Code q r a c) (x : a.Val) (s : σ) :
    Code.run o (Code.pair f g) x s =
      (((Code.run o f x s).1, (Code.run o g x (Code.run o f x s).2).1),
        (Code.run o g x (Code.run o f x s).2).2) :=
  rfl

theorem run_branch {q r a b : Ty} {σ : Type} (o : Oracle q r σ) (t : Code q r a .bit)
    (y n : Code q r a b) (x : a.Val) (s : σ) :
    Code.run o (Code.branch t y n) x s =
      if (Code.run o t x s).1 = true then Code.run o y x (Code.run o t x s).2
      else Code.run o n x (Code.run o t x s).2 :=
  rfl

theorem run_loop {q r a b : Ty} {σ : Type} (o : Oracle q r σ) (cnt wd : Code q r a .word)
    (init : Code q r a b) (step : Code q r (.prod a b) b) (x : a.Val) (s : σ) :
    Code.run o (Code.loop cnt wd init step) x s =
      runLoop (fun i => Code.run o step (x, i))
        (b.clip (Code.run o wd x (Code.run o cnt x s).2).1.length)
        (b.clip (Code.run o wd x (Code.run o cnt x s).2).1.length
          (Code.run o init x (Code.run o wd x (Code.run o cnt x s).2).2).1)
        (Code.run o init x (Code.run o wd x (Code.run o cnt x s).2).2).2
        (Code.run o cnt x s).1.length :=
  rfl

theorem runLoop_succ {β σ : Type} (step : β → σ → β × σ) (clip : β → β) (z : β) (s : σ)
    (n : ℕ) :
    runLoop step clip z s (n + 1) =
      (clip (step (runLoop step clip z s n).1 (runLoop step clip z s n).2).1,
        (step (runLoop step clip z s n).1 (runLoop step clip z s n).2).2) :=
  rfl

/-! Outputs depend only on the first components of the oracle answers -/

theorem runLoop_fst_congr {β σ₁ σ₂ : Type} (step₁ : β → σ₁ → β × σ₁)
    (step₂ : β → σ₂ → β × σ₂) (clip : β → β) (z : β)
    (h : ∀ v t₁ t₂, (step₁ v t₁).1 = (step₂ v t₂).1) :
    ∀ (n : ℕ) (s₁ : σ₁) (s₂ : σ₂),
      (runLoop step₁ clip z s₁ n).1 = (runLoop step₂ clip z s₂ n).1 := by
  intro n
  induction n with
  | zero => intro s₁ s₂; rfl
  | succ n ih =>
    intro s₁ s₂
    show clip (step₁ (runLoop step₁ clip z s₁ n).1 (runLoop step₁ clip z s₁ n).2).1 =
      clip (step₂ (runLoop step₂ clip z s₂ n).1 (runLoop step₂ clip z s₂ n).2).1
    rw [ih s₁ s₂]
    exact congrArg clip (h _ _ _)

theorem runLoop_snd_of {β σ : Type} (step : β → σ → β × σ) (clip : β → β) (z : β)
    (h : ∀ v t, (step v t).2 = t) : ∀ (n : ℕ) (s : σ), (runLoop step clip z s n).2 = s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show (step (runLoop step clip z s n).1 (runLoop step clip z s n).2).2 = s
    rw [h, ih]

theorem run_fst_congr {q r : Ty} {σ₁ σ₂ : Type} (o₁ : Oracle q r σ₁) (o₂ : Oracle q r σ₂)
    (h : ∀ y t₁ t₂, (o₁ y t₁).1 = (o₂ y t₂).1) {a b : Ty} (c : Code q r a b) :
    ∀ (x : a.Val) (s₁ : σ₁) (s₂ : σ₂), (Code.run o₁ c x s₁).1 = (Code.run o₂ c x s₂).1 := by
  induction c with
  | ident => intro x s₁ s₂; rfl
  | const v => intro x s₁ s₂; rfl
  | prim p => intro x s₁ s₂; rfl
  | fst => intro x s₁ s₂; rfl
  | snd => intro x s₁ s₂; rfl
  | seq f g ihf ihg =>
    intro x s₁ s₂
    rw [run_seq, run_seq, ihf x s₁ s₂]
    exact ihg _ _ _
  | pair f g ihf ihg =>
    intro x s₁ s₂
    rw [run_pair, run_pair]
    exact Prod.ext (ihf x s₁ s₂) (ihg x _ _)
  | branch t y n iht ihy ihn =>
    intro x s₁ s₂
    rw [run_branch, run_branch, iht x s₁ s₂]
    split_ifs
    · exact ihy _ _ _
    · exact ihn _ _ _
  | loop cnt wd init step ihc ihw ihi ihs =>
    intro x s₁ s₂
    rw [run_loop, run_loop, ihc x s₁ s₂,
      ihw x (Code.run o₁ cnt x s₁).2 (Code.run o₂ cnt x s₂).2,
      ihi x (Code.run o₁ wd x (Code.run o₁ cnt x s₁).2).2
        (Code.run o₂ wd x (Code.run o₂ cnt x s₂).2).2]
    exact runLoop_fst_congr _ _ _ _ (fun v t₁ t₂ => ihs (x, v) t₁ t₂) _ _ _
  | ask => intro x s₁ s₂; exact h x s₁ s₂

theorem run_snd_of {q r : Ty} {σ : Type} (o : Oracle q r σ) (h : ∀ y t, (o y t).2 = t)
    {a b : Ty} (c : Code q r a b) : ∀ (x : a.Val) (s : σ), (Code.run o c x s).2 = s := by
  induction c with
  | ident => intro x s; rfl
  | const v => intro x s; rfl
  | prim p => intro x s; rfl
  | fst => intro x s; rfl
  | snd => intro x s; rfl
  | seq f g ihf ihg => intro x s; rw [run_seq, ihg, ihf]
  | pair f g ihf ihg =>
    intro x s
    show (Code.run o g x (Code.run o f x s).2).2 = s
    rw [ihg, ihf]
  | branch t y n iht ihy ihn =>
    intro x s
    rw [run_branch]
    split_ifs
    · rw [ihy, iht]
    · rw [ihn, iht]
  | loop cnt wd init step ihc ihw ihi ihs =>
    intro x s
    rw [run_loop, runLoop_snd_of (fun i => Code.run o step (x, i)) _ _ (fun v t => ihs (x, v) t),
      ihi, ihw, ihc]
  | ask => intro x s; exact h x s

/-! Substituting a subroutine for the oracle call -/

def substC {q r q' r' : Ty} (sub : Code q' r' q r) : {a b : Ty} → Code q r a b → Code q' r' a b
  | _, _, .ident => .ident
  | _, _, .const v => .const v
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f g => .seq (substC sub f) (substC sub g)
  | _, _, .pair f g => .pair (substC sub f) (substC sub g)
  | _, _, .branch t y n => .branch (substC sub t) (substC sub y) (substC sub n)
  | _, _, .loop cnt wd init step =>
      .loop (substC sub cnt) (substC sub wd) (substC sub init) (substC sub step)
  | _, _, .ask => sub

theorem run_subst {q r q' r' : Ty} {σ : Type} (sub : Code q' r' q r) (o : Oracle q' r' σ)
    {a b : Ty} (c : Code q r a b) :
    Code.run o (substC sub c) = Code.run (Code.run o sub) c := by
  induction c with
  | ident => funext x s; rfl
  | const v => funext x s; rfl
  | prim p => funext x s; rfl
  | fst => funext x s; rfl
  | snd => funext x s; rfl
  | seq f g ihf ihg =>
    funext x s
    show Code.run o (Code.seq (substC sub f) (substC sub g)) x s = _
    rw [run_seq, run_seq, ihf, ihg]
  | pair f g ihf ihg =>
    funext x s
    show Code.run o (Code.pair (substC sub f) (substC sub g)) x s = _
    rw [run_pair, run_pair, ihf, ihg]
  | branch t y n iht ihy ihn =>
    funext x s
    show Code.run o (Code.branch (substC sub t) (substC sub y) (substC sub n)) x s = _
    rw [run_branch, run_branch, iht, ihy, ihn]
  | loop cnt wd init step ihc ihw ihi ihs =>
    funext x s
    show Code.run o (Code.loop (substC sub cnt) (substC sub wd) (substC sub init)
      (substC sub step)) x s = _
    rw [run_loop, run_loop, ihc, ihw, ihi, ihs]
  | ask => funext x s; rfl

/-! Pure code inside oracle code -/

def uo : Oracle .unit .unit Unit := fun _ s => ((), s)

def liftP {q r a b : Ty} (c : OMA.S_mo_10972.Pure a b) : Code q r a b :=
  substC (Code.const () : Code q r .unit .unit) c

theorem run_lift {q r a b : Ty} {σ : Type} (o : Oracle q r σ) (c : OMA.S_mo_10972.Pure a b)
    (x : a.Val) (s : σ) : Code.run o (liftP c) x s = (Pure.eval c x, s) := by
  unfold liftP
  rw [run_subst]
  refine Prod.ext ?_ ?_
  · exact run_fst_congr (Code.run o (Code.const () : Code q r .unit .unit)) uo
      (fun _ _ _ => rfl) c x s ()
  · exact run_snd_of (Code.run o (Code.const () : Code q r .unit .unit)) (fun _ _ => rfl) c x s

/-- Evaluation of a code against an oracle with trivial state. -/
def ev {q r a b : Ty} (o : Oracle q r Unit) (c : Code q r a b) (x : a.Val) : b.Val :=
  (Code.run o c x ()).1

theorem ev_branch {q r a b : Ty} (o : Oracle q r Unit) (t : Code q r a .bit)
    (y n : Code q r a b) (x : a.Val) :
    ev o (Code.branch t y n) x = if ev o t x = true then ev o y x else ev o n x := by
  show (if ev o t x = true then (ev o y x, ()) else (ev o n x, ())).1 = _
  cases h : ev o t x <;> rfl

theorem ev_loop {q r a b : Ty} (o : Oracle q r Unit) (cnt wd : Code q r a .word)
    (init : Code q r a b) (step : Code q r (.prod a b) b) (x : a.Val) :
    ev o (Code.loop cnt wd init step) x =
      (runLoop (fun (v : b.Val) (t : Unit) => (ev o step (x, v), t)) (b.clip (ev o wd x).length)
        (b.clip (ev o wd x).length (ev o init x)) () (ev o cnt x).length).1 :=
  rfl

theorem ev_lift {q r a b : Ty} (o : Oracle q r Unit) (c : OMA.S_mo_10972.Pure a b)
    (x : a.Val) : ev o (liftP c) x = Pure.eval c x :=
  congrArg Prod.fst (run_lift o c x ())

def andC {a : Ty} (c1 c2 : OMA.S_mo_10972.Pure a .bit) : OMA.S_mo_10972.Pure a .bit :=
  Code.branch c1 c2 (Code.const false)

theorem eval_andC {a : Ty} (c1 c2 : OMA.S_mo_10972.Pure a .bit) (x : a.Val) :
    Pure.eval (andC c1 c2) x = (Pure.eval c1 x && Pure.eval c2 x) := by
  show ev uo (Code.branch c1 c2 (Code.const false)) x = (ev uo c1 x && ev uo c2 x)
  rw [ev_branch]
  cases h : ev uo c1 x <;> rfl

/-! Search oracles answer the decision question -/

theorem response_fst {q : Ty} (cand : q.Val → Word → Prop) (x : q.Val) (a : Reply.Val)
    (h : Response cand x a) : a.1 = true ↔ ∃ w, cand x w := by
  unfold Response at h
  split_ifs at h with ha
  · exact ⟨fun _ => ⟨_, h⟩, fun _ => ha⟩
  · exact ⟨fun h' => absurd h' ha, fun h' => absurd h' h.2⟩

theorem pnp_to_ask (L : Set Word) (h : PNP L) : AskAndReceive L := by
  obtain ⟨q, V, c, hc⟩ := h
  refine ⟨q, V, substC (Code.seq Code.ask Code.fst : Code q Reply q .bit) c, ?_⟩
  intro σ o ho x s
  rw [run_subst]
  have key : ∀ (y : q.Val) (t₁ : σ) (t₂ : Unit),
      (Code.run o (Code.seq Code.ask Code.fst : Code q Reply q .bit) y t₁).1 =
        (membership V y t₂).1 := by
    intro y t₁ t₂
    apply Bool.eq_iff_iff.mpr
    refine Iff.trans (response_fst V.accepts y (o y t₁).1 (ho y t₁)) ?_
    unfold membership
    simp only [decide_eq_true_eq]
  rw [run_fst_congr _ _ key c x s ()]
  exact hc x ()

/-! Finding a witness with membership queries -/

/-- `((y, p), u) ↦ p ++ u` -/
def catC {q : Ty} : OMA.S_mo_10972.Pure (.prod (.prod q .word) .word) .word :=
  Code.seq (Code.pair (Code.seq Code.fst Code.snd) Code.snd) (Code.prim Prim.append)

/-- Queries `(y, p)`: is there a witness for `y` extending `p`? -/
def extV {q : Ty} (V : Verifier q) : Verifier (.prod q .word) where
  bound := Code.seq Code.fst V.bound
  test := andC
    (Code.seq (Code.pair catC (Code.seq (Code.seq Code.fst Code.fst) V.bound))
      (Code.prim Prim.leLength))
    (Code.seq (Code.pair (Code.seq Code.fst Code.fst) catC) V.test)

theorem extV_test {q : Ty} (V : Verifier q) (y : q.Val) (p u : Word) :
    Pure.eval (extV V).test ((y, p), u) =
      (decide ((p ++ u).length ≤ (Pure.eval V.bound y).length) &&
        Pure.eval V.test (y, p ++ u)) := by
  show Pure.eval (andC (a := .prod (.prod q .word) .word) _ _) ((y, p), u) = _
  rw [eval_andC]
  rfl

theorem extV_accepts {q : Ty} (V : Verifier q) (y : q.Val) (p u : Word) :
    (extV V).accepts (y, p) u ↔
      u.length ≤ (Pure.eval V.bound y).length ∧ V.accepts y (p ++ u) := by
  show u.length ≤ (Pure.eval V.bound y).length ∧ Pure.eval (extV V).test ((y, p), u) = true ↔ _
  rw [extV_test, Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem ex_extV {q : Ty} (V : Verifier q) (y : q.Val) (p : Word) :
    (∃ u, (extV V).accepts (y, p) u) ↔ ∃ u, V.accepts y (p ++ u) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, ((extV_accepts V y p u).1 hu).2⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, (extV_accepts V y p u).2 ⟨?_, hu⟩⟩
    obtain ⟨hl, _⟩ := hu
    simp only [List.length_append] at hl
    omega

theorem mem_ans {q : Ty} (V : Verifier q) (y : q.Val) (w : Word) (t : Unit) :
    (membership (extV V) (y, w) t).1 = true ↔ ∃ u, V.accepts y (w ++ u) := by
  rw [← ex_extV V y w]
  unfold membership
  simp only [decide_eq_true_eq]

/-- `(y, p) ↦ [p is a witness for y]` -/
def accC {q : Ty} (V : Verifier q) : OMA.S_mo_10972.Pure (.prod q .word) .bit :=
  andC (Code.seq (Code.pair Code.snd (Code.seq Code.fst V.bound)) (Code.prim Prim.leLength))
    V.test

theorem accC_eval {q : Ty} (V : Verifier q) (y : q.Val) (p : Word) :
    Pure.eval (accC V) (y, p) = true ↔ V.accepts y p := by
  show Pure.eval (andC (a := .prod q .word) _ _) (y, p) = true ↔ _
  rw [eval_andC]
  show (decide (p.length ≤ (Pure.eval V.bound y).length) && Pure.eval V.test (y, p)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq]
  rfl

def extB {q : Ty} (b : Bool) : Code (.prod q .word) .bit (.prod q .word) .word :=
  Code.seq (Code.pair Code.snd (Code.const b)) (Code.prim Prim.snoc)

def stepS {q : Ty} (V : Verifier q) : Code (.prod q .word) .bit (.prod q .word) .word :=
  Code.branch (liftP (accC V)) Code.snd
    (Code.branch (Code.seq (Code.pair Code.fst (extB false)) Code.ask) (extB false) (extB true))

def loopS {q : Ty} (V : Verifier q) : Code (.prod q .word) .bit q .word :=
  Code.loop (liftP (Code.seq (Code.pair V.bound (Code.const [false])) (Code.prim Prim.append)))
    (liftP V.bound) (Code.const []) (stepS V)

def searchS {q : Ty} (V : Verifier q) : Code (.prod q .word) .bit q Reply :=
  Code.branch (Code.seq (Code.pair Code.ident (Code.const [])) Code.ask)
    (Code.pair (Code.const true) (loopS V)) (Code.const (false, []))

theorem stepS_spec {q : Ty} (V : Verifier q) (y : q.Val) (p : Word)
    (hp : ∃ u, V.accepts y (p ++ u)) :
    (∃ u, V.accepts y (ev (membership (extV V)) (stepS V) (y, p) ++ u)) ∧
    (V.accepts y p → ev (membership (extV V)) (stepS V) (y, p) = p) ∧
    (¬ V.accepts y p → (ev (membership (extV V)) (stepS V) (y, p)).length = p.length + 1) := by
  have e1 : ev (membership (extV V)) (stepS V) (y, p) =
      if Pure.eval (accC V) (y, p) = true then p else
        if (membership (extV V) (y, p ++ [false]) ()).1 = true then p ++ [false]
        else p ++ [true] := by
    unfold stepS
    rw [ev_branch, ev_lift, ev_branch]
    rfl
  rw [e1]
  by_cases ha : V.accepts y p
  · rw [if_pos ((accC_eval V y p).2 ha)]
    exact ⟨hp, fun _ => rfl, fun h => absurd ha h⟩
  · rw [if_neg (fun h => ha ((accC_eval V y p).1 h))]
    by_cases hq : (membership (extV V) (y, p ++ [false]) ()).1 = true
    · rw [if_pos hq]
      exact ⟨(mem_ans V y (p ++ [false]) ()).1 hq, fun h => absurd h ha, fun _ => by simp⟩
    · rw [if_neg hq]
      refine ⟨?_, fun h => absurd h ha, fun _ => by simp⟩
      obtain ⟨u, hu⟩ := hp
      cases u with
      | nil => exact absurd (by simpa using hu) ha
      | cons b u' =>
        cases b with
        | false =>
          exact absurd ((mem_ans V y (p ++ [false]) ()).2 ⟨u', by simpa using hu⟩) hq
        | true => exact ⟨u', by simpa using hu⟩

/-- The candidate word after `k` rounds of the search loop. -/
noncomputable def pS {q : Ty} (V : Verifier q) (y : q.Val) (k : ℕ) : Word :=
  (runLoop (fun (v : Word) (t : Unit) => (ev (membership (extV V)) (stepS V) (y, v), t))
    (Ty.clip .word (Pure.eval V.bound y).length)
    (Ty.clip .word (Pure.eval V.bound y).length []) () k).1

theorem pS_zero {q : Ty} (V : Verifier q) (y : q.Val) : pS V y 0 = [] :=
  List.take_nil

theorem pS_succ {q : Ty} (V : Verifier q) (y : q.Val) (k : ℕ) :
    pS V y (k + 1) =
      List.take (Pure.eval V.bound y).length (ev (membership (extV V)) (stepS V) (y, pS V y k)) :=
  rfl

theorem ev_loopS {q : Ty} (V : Verifier q) (y : q.Val) :
    ev (membership (extV V)) (loopS V) y = pS V y (Pure.eval V.bound y ++ [false]).length := by
  unfold loopS
  rw [ev_loop, ev_lift, ev_lift]
  rfl

theorem pS_spec {q : Ty} (V : Verifier q) (y : q.Val) (h0 : ∃ u, V.accepts y u) (k : ℕ) :
    (∃ u, V.accepts y (pS V y k ++ u)) ∧ (V.accepts y (pS V y k) ∨ (pS V y k).length = k) := by
  induction k with
  | zero =>
    rw [pS_zero]
    refine ⟨?_, Or.inr rfl⟩
    obtain ⟨u, hu⟩ := h0
    exact ⟨u, by simpa using hu⟩
  | succ k ih =>
    obtain ⟨hinv, hor⟩ := ih
    obtain ⟨⟨u, hu⟩, h2, h3⟩ := stepS_spec V y (pS V y k) hinv
    have hlen : (ev (membership (extV V)) (stepS V) (y, pS V y k)).length ≤
        (Pure.eval V.bound y).length := by
      obtain ⟨hl, _⟩ := hu
      simp only [List.length_append] at hl
      omega
    rw [pS_succ, List.take_of_length_le hlen]
    refine ⟨⟨u, hu⟩, ?_⟩
    by_cases ha : V.accepts y (pS V y k)
    · left
      rw [h2 ha]
      exact ha
    · right
      rcases hor with h | h
      · exact absurd h ha
      · rw [h3 ha, h]

theorem searchS_resp {q : Ty} (V : Verifier q) (y : q.Val) :
    Response V.accepts y (ev (membership (extV V)) (searchS V) y) := by
  have e1 : ev (membership (extV V)) (searchS V) y =
      if (membership (extV V) (y, []) ()).1 = true then
        (true, ev (membership (extV V)) (loopS V) y)
      else (false, []) := by
    unfold searchS
    rw [ev_branch]
    rfl
  rw [e1]
  by_cases h : (membership (extV V) (y, []) ()).1 = true
  · rw [if_pos h]
    have h0 : ∃ u, V.accepts y u := by
      obtain ⟨u, hu⟩ := (mem_ans V y [] ()).1 h
      exact ⟨u, by simpa using hu⟩
    show V.accepts y (ev (membership (extV V)) (loopS V) y)
    rw [ev_loopS]
    obtain ⟨⟨u, hu⟩, hor⟩ := pS_spec V y h0 (Pure.eval V.bound y ++ [false]).length
    rcases hor with ha | hl
    · exact ha
    · exfalso
      obtain ⟨hl', _⟩ := hu
      simp only [List.length_append, List.length_cons, List.length_nil] at hl hl'
      omega
  · rw [if_neg h]
    show ([] : Word) = [] ∧ ¬ ∃ w, V.accepts y w
    refine ⟨rfl, ?_⟩
    rintro ⟨w, hw⟩
    exact h ((mem_ans V y [] ()).2 ⟨w, by simpa using hw⟩)

theorem ask_to_pnp (L : Set Word) (h : AskAndReceive L) : PNP L := by
  obtain ⟨q, V, c, hc⟩ := h
  refine ⟨.prod q .word, extV V, substC (searchS V) c, ?_⟩
  intro x s
  rw [run_subst]
  refine hc Unit (Code.run (membership (extV V)) (searchS V)) ?_ x s
  intro y t
  exact searchS_resp V y

/-! Parallel workers -/

def parV {q : Ty} (V : Verifier q) (W : OMA.S_mo_10972.Pure (.prod q .word) Reply) :
    Verifier q where
  bound := V.bound
  test := andC (Code.seq (Code.pair (Code.seq Code.fst V.bound) Code.snd) (Code.prim Prim.leLength))
    (andC (Code.seq W Code.fst)
      (andC (Code.seq (Code.pair (Code.seq W Code.snd) (Code.seq Code.fst V.bound))
          (Code.prim Prim.leLength))
        (Code.seq (Code.pair Code.fst (Code.seq W Code.snd)) V.test)))

theorem parV_test {q : Ty} (V : Verifier q) (W : OMA.S_mo_10972.Pure (.prod q .word) Reply)
    (y : q.Val) (br : Word) :
    Pure.eval (parV V W).test (y, br) =
      (decide ((Pure.eval V.bound y).length ≤ br.length) && ((Pure.eval W (y, br)).1 &&
        (decide ((Pure.eval W (y, br)).2.length ≤ (Pure.eval V.bound y).length) &&
          Pure.eval V.test (y, (Pure.eval W (y, br)).2)))) := by
  show Pure.eval (andC (a := .prod q .word) _ (andC _ (andC _ _))) (y, br) = _
  rw [eval_andC, eval_andC, eval_andC]
  rfl

theorem parV_accepts {q : Ty} (V : Verifier q) (W : OMA.S_mo_10972.Pure (.prod q .word) Reply)
    (y : q.Val) (br : Word) :
    (parV V W).accepts y br ↔
      (br.length ≤ (Pure.eval V.bound y).length ∧ (Pure.eval V.bound y).length ≤ br.length ∧
        (Pure.eval W (y, br)).1 = true ∧
        (Pure.eval W (y, br)).2.length ≤ (Pure.eval V.bound y).length ∧
        Pure.eval V.test (y, (Pure.eval W (y, br)).2) = true) := by
  show br.length ≤ (Pure.eval V.bound y).length ∧ Pure.eval (parV V W).test (y, br) = true ↔ _
  rw [parV_test, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]

def postP {q : Ty} (W : OMA.S_mo_10972.Pure (.prod q .word) Reply) :
    OMA.S_mo_10972.Pure (.prod Reply q) Reply :=
  Code.branch (Code.seq Code.fst Code.fst)
    (Code.pair (Code.const true)
      (Code.seq (Code.seq (Code.pair Code.snd (Code.seq Code.fst Code.snd)) W) Code.snd))
    (Code.const (false, []))

theorem postP_true {q : Ty} (W : OMA.S_mo_10972.Pure (.prod q .word) Reply) (br : Word)
    (y : q.Val) : Pure.eval (postP W) ((true, br), y) = (true, (Pure.eval W (y, br)).2) :=
  rfl

theorem postP_false {q : Ty} (W : OMA.S_mo_10972.Pure (.prod q .word) Reply) (br : Word)
    (y : q.Val) : Pure.eval (postP W) ((false, br), y) = (false, []) :=
  rfl

def subP {q : Ty} (W : OMA.S_mo_10972.Pure (.prod q .word) Reply) : Code q Reply q Reply :=
  Code.seq (Code.pair Code.ask Code.ident) (liftP (postP W))

theorem subP_run {q : Ty} (W : OMA.S_mo_10972.Pure (.prod q .word) Reply) {σ : Type}
    (o : Oracle q Reply σ) (y : q.Val) (t : σ) :
    (Code.run o (subP W) y t).1 = Pure.eval (postP W) ((o y t).1, y) := by
  show (Code.run o (liftP (postP W)) ((o y t).1, y) (o y t).2).1 = _
  exact congrArg Prod.fst (run_lift o (postP W) ((o y t).1, y) (o y t).2)

theorem par_resp {q : Ty} (V : Verifier q) (W : OMA.S_mo_10972.Pure (.prod q .word) Reply)
    (y : q.Val) (a : Reply.Val) (h : Response (parV V W).accepts y a) :
    Response (ParallelCandidates V W) y (Pure.eval (postP W) (a, y)) := by
  obtain ⟨b, br⟩ := a
  cases b with
  | true =>
    rw [postP_true]
    have hacc : (parV V W).accepts y br := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := (parV_accepts V W y br).1 hacc
    show ParallelCandidates V W y (Pure.eval W (y, br)).2
    exact ⟨⟨h4, h5⟩, br, le_antisymm h1 h2, Prod.ext h3 rfl⟩
  | false =>
    rw [postP_false]
    have h' : br = [] ∧ ¬ ∃ u, (parV V W).accepts y u := h
    show ([] : Word) = [] ∧ ¬ ∃ w, ParallelCandidates V W y w
    refine ⟨rfl, ?_⟩
    rintro ⟨w, ⟨hw1, hw2⟩, b', hb1, hb2⟩
    apply h'.2
    refine ⟨b', (parV_accepts V W y b').2 ⟨hb1.le, hb1.ge, ?_, ?_, ?_⟩⟩
    · rw [hb2]
    · rw [hb2]
      exact hw1
    · rw [hb2]
      exact hw2

theorem par_to_ask (L : Set Word) (h : Parallel L) : AskAndReceive L := by
  obtain ⟨q, V, W, c, hc⟩ := h
  refine ⟨q, parV V W, substC (subP W) c, ?_⟩
  intro σ o ho x s
  rw [run_subst]
  refine hc σ (Code.run o (subP W)) ?_ x s
  intro y t
  rw [subP_run]
  exact par_resp V W y _ (ho y t)

/-! Decoding a branch index into a word of length at most the bound -/

def gD (v : Word) : Word := if v.headD false = true then v else v.drop 1

def decStep {q : Ty} : OMA.S_mo_10972.Pure (.prod (.prod q .word) .word) .word :=
  Code.branch (Code.seq Code.snd (Code.prim Prim.head)) Code.snd
    (Code.seq Code.snd (Code.prim Prim.tail))

def decL {q : Ty} : OMA.S_mo_10972.Pure (.prod q .word) .word :=
  Code.loop Code.snd Code.snd Code.snd decStep

def decW {q : Ty} : OMA.S_mo_10972.Pure (.prod q .word) Reply :=
  Code.pair (Code.const true) (Code.seq decL (Code.prim Prim.tail))

def padV {q : Ty} (V : Verifier q) : Verifier q where
  bound := Code.seq (Code.pair V.bound (Code.const [false])) (Code.prim Prim.append)
  test := V.test

theorem decStep_eval {q : Ty} (z : (Ty.prod q .word).Val) (v : Word) :
    Pure.eval (decStep : OMA.S_mo_10972.Pure (.prod (.prod q .word) .word) .word) (z, v) =
      gD v := by
  cases v with
  | nil => rfl
  | cons b v' => cases b <;> rfl

theorem dec_eval {q : Ty} (z : q.Val) (br : Word) :
    Pure.eval (decL : OMA.S_mo_10972.Pure (.prod q .word) .word) (z, br) =
      (runLoop (fun (v : Word) (t : Unit) => (gD v, t)) (fun v => v.take br.length)
        (br.take br.length) () br.length).1 := by
  have hf : (fun (v : Word) (t : Unit) =>
      (Pure.eval (decStep : OMA.S_mo_10972.Pure (.prod (.prod q .word) .word) .word)
        ((z, br), v), t)) = (fun (v : Word) (t : Unit) => (gD v, t)) := by
    funext v t
    rw [decStep_eval]
  show (runLoop (fun (v : Word) (t : Unit) =>
      (Pure.eval (decStep : OMA.S_mo_10972.Pure (.prod (.prod q .word) .word) .word)
        ((z, br), v), t)) (fun v => v.take br.length) (br.take br.length) () br.length).1 = _
  rw [hf]

theorem dec_len {q : Ty} (z : q.Val) (br : Word) :
    (Pure.eval (decL : OMA.S_mo_10972.Pure (.prod q .word) .word) (z, br)).length ≤
      br.length := by
  rw [dec_eval]
  cases br.length with
  | zero => exact List.length_take_le _ _
  | succ n => exact List.length_take_le _ _

theorem dec_iter (br u : Word) (j : ℕ) (hbr : br = List.replicate j false ++ true :: u) :
    ∀ k : ℕ, (runLoop (fun (v : Word) (t : Unit) => (gD v, t)) (fun v => v.take br.length)
      (br.take br.length) () k).1 = List.replicate (j - k) false ++ true :: u := by
  have hlen : br.length = j + 1 + u.length := by
    rw [hbr]
    simp only [List.length_append, List.length_replicate, List.length_cons]
    omega
  intro k
  induction k with
  | zero =>
    show br.take br.length = _
    rw [Nat.sub_zero, List.take_length, hbr]
  | succ k ih =>
    show List.take br.length (gD (runLoop (fun (v : Word) (t : Unit) => (gD v, t))
      (fun v => v.take br.length) (br.take br.length) () k).1) = _
    rw [ih]
    rcases Nat.eq_zero_or_pos (j - k) with h | h
    · rw [h, show j - (k + 1) = 0 by omega]
      show List.take br.length (true :: u) = List.replicate 0 false ++ true :: u
      exact List.take_of_length_le (by simp only [List.length_cons]; omega)
    · obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
      rw [hm, show j - (k + 1) = m by omega]
      show List.take br.length (List.replicate m false ++ true :: u) = _
      exact List.take_of_length_le
        (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega)

theorem cand_iff {q : Ty} (V : Verifier q) (y : q.Val) (w : Word) :
    ParallelCandidates (padV V) (decW : OMA.S_mo_10972.Pure (.prod q .word) Reply) y w ↔
      V.accepts y w := by
  have hB : Pure.eval (padV V).bound y = Pure.eval V.bound y ++ [false] := rfl
  have hW : ∀ br, Pure.eval (decW : OMA.S_mo_10972.Pure (.prod q .word) Reply) (y, br) =
      (true, (Pure.eval (decL : OMA.S_mo_10972.Pure (.prod q .word) .word) (y, br)).drop 1) :=
    fun br => rfl
  constructor
  · rintro ⟨⟨hl, ht⟩, br, hbl, hdec⟩
    refine ⟨?_, ht⟩
    rw [hW] at hdec
    have hw : w = (Pure.eval (decL : OMA.S_mo_10972.Pure (.prod q .word) .word) (y, br)).drop 1 :=
      (congrArg Prod.snd hdec).symm
    have h1 := dec_len y br
    rw [hbl, hB] at h1
    rw [hw, List.length_drop]
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega
  · rintro ⟨hl, ht⟩
    refine ⟨⟨?_, ht⟩,
      List.replicate ((Pure.eval V.bound y).length - w.length) false ++ true :: w, ?_, ?_⟩
    · rw [hB]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hB]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
    · have e3 : (Pure.eval V.bound y).length - w.length -
          (List.replicate ((Pure.eval V.bound y).length - w.length) false ++ true :: w).length
            = 0 := by
        simp only [List.length_append, List.length_replicate, List.length_cons]
        omega
      rw [hW, dec_eval,
        dec_iter (List.replicate ((Pure.eval V.bound y).length - w.length) false ++ true :: w) w
          ((Pure.eval V.bound y).length - w.length) rfl, e3]
      all_goals rfl

theorem ask_to_par (L : Set Word) (h : AskAndReceive L) : Parallel L := by
  obtain ⟨q, V, hc⟩ := h
  have e : ParallelCandidates (padV V) (decW : OMA.S_mo_10972.Pure (.prod q .word) Reply) =
      V.accepts := by
    funext y w
    exact propext (cand_iff V y w)
  refine ⟨q, padV V, decW, ?_⟩
  rw [e]
  exact hc

/-! Coins and batches simulate each other exactly -/

theorem be_transfer {q r q' r' : Ty} (L : Set Word) (o : (ℕ → Bool) → Oracle q r ℕ)
    (o' : (ℕ → Bool) → Oracle q' r' ℕ) (sub : Code q' r' q r)
    (hsub : ∀ tape, Code.run (o' tape) sub = o tape) (h : BoundedError L o) :
    BoundedError L o' := by
  obtain ⟨c, p, h1, h2⟩ := h
  have hrun : ∀ tape, Code.run (o' tape) (substC sub c) = Code.run (o tape) c := by
    intro tape
    rw [run_subst, hsub]
  refine ⟨substC sub c, p, ?_, ?_⟩
  · intro x tape
    rw [hrun]
    exact h1 x tape
  · intro x
    have hs : successes L (substC sub c) o' x (p.eval x.length) =
        successes L c o x (p.eval x.length) := by
      classical
      unfold successes
      apply Finset.filter_congr
      intro seed _
      rw [hrun]
    rw [hs]
    exact h2 x

def subC : Code .word .word .unit .bit :=
  Code.seq (Code.const [false]) (Code.seq Code.ask (Code.prim Prim.head))

theorem subC_run (tape : ℕ → Bool) : Code.run (batch tape) subC = coin tape := by
  funext y i
  rfl

def stepB : Code .unit .bit (.prod .word .word) .word :=
  Code.seq (Code.pair Code.snd (Code.seq (Code.const ()) Code.ask)) (Code.prim Prim.snoc)

def subB : Code .unit .bit .word .word :=
  Code.loop Code.ident Code.ident (Code.const []) stepB

theorem chunk_length (tape : ℕ → Bool) (i k : ℕ) : (chunk tape i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chunk, ih]

theorem subB_loop (tape : ℕ → Bool) (req : Word) (i : ℕ) :
    ∀ k, k ≤ req.length →
      runLoop (fun acc => Code.run (coin tape) stepB (req, acc)) (Ty.clip .word req.length)
        (Ty.clip .word req.length []) i k = (chunk tape i k, i + k) := by
  intro k
  induction k with
  | zero =>
    intro _
    show (List.take req.length [], i) = ([], i)
    rw [List.take_nil]
  | succ k ih =>
    intro hk
    rw [runLoop_succ, ih (by omega)]
    show (List.take req.length (chunk tape i k ++ [tape (i + k)]), i + k + 1) =
      (chunk tape i (k + 1), i + (k + 1))
    have hlen : (chunk tape i k ++ [tape (i + k)]).length ≤ req.length := by
      simp only [List.length_append, chunk_length, List.length_cons, List.length_nil]
      omega
    rw [List.take_of_length_le hlen]
    all_goals rfl

theorem subB_run (tape : ℕ → Bool) : Code.run (coin tape) subB = batch tape := by
  funext req i
  exact subB_loop tape req i req.length le_rfl

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_10972.main := by
  refine ⟨?_, ?_, ?_⟩
  · funext L
    exact propext ⟨Sol.ask_to_pnp L, Sol.pnp_to_ask L⟩
  · funext L
    exact propext ⟨fun h => Sol.ask_to_pnp L (Sol.par_to_ask L h),
      fun h => Sol.ask_to_par L (Sol.pnp_to_ask L h)⟩
  · funext L
    exact propext ⟨Sol.be_transfer L _ _ Sol.subB Sol.subB_run,
      Sol.be_transfer L _ _ Sol.subC Sol.subC_run⟩
