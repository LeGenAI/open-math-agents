import OMAStatements.S_mo_510179

namespace Sol

open OMA.S_mo_510179

/-! Elementary facts about `Q4` -/

theorem dual_and (a b : Q4) : q4Dual (q4And a b) = q4Or (q4Dual a) (q4Dual b) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> decide

theorem dual_or (a b : Q4) : q4Dual (q4Or a b) = q4And (q4Dual a) (q4Dual b) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> decide

theorem dual_bang (a : Q4) : q4Dual (q4Bang a) = q4Whynot (q4Dual a) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> decide

theorem dual_whynot (a : Q4) : q4Dual (q4Whynot a) = q4Bang (q4Dual a) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> decide

theorem dual_dual_q (a : Q4) : q4Dual (q4Dual a) = a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_ax (a : Q4) : q4Or a (q4Or (q4Dual a) (false, false)) = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_lc (a b c : Q4) : q4Or a (q4Or b c) = q4Or b (q4Or a c) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases c with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_assoc (a b c : Q4) : q4Or (q4Or a b) c = q4Or a (q4Or b c) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases c with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_nil (g : Q4) : q4Or (false, false) g = g := by
  rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_top (g : Q4) : q4Or (true, true) g = (true, true) := by
  rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_tens (a b g d : Q4) :
    q4Or a g = (true, true) → q4Or b d = (true, true) →
      q4Or (q4And a b) (q4Or g d) = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases g with ⟨_ | _, _ | _⟩ <;> rcases d with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_with (a b g : Q4) :
    q4Or a g = (true, true) → q4Or b g = (true, true) →
      q4Or (q4And a b) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_plusL (a b g : Q4) :
    q4Or a g = (true, true) → q4Or (q4Or a b) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_plusR (a b g : Q4) :
    q4Or b g = (true, true) → q4Or (q4Or a b) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_bang (a g : Q4) :
    q4Or a g = (true, true) → g.1 = g.2 → q4Or (q4Bang a) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_wk (a g : Q4) : g = (true, true) → q4Or (q4Whynot a) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_contr (a g : Q4) :
    q4Or (q4Whynot a) (q4Or (q4Whynot a) g) = (true, true) →
      q4Or (q4Whynot a) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_derel (a g : Q4) :
    q4Or a g = (true, true) → q4Or (q4Whynot a) g = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_cut (a g d : Q4) :
    q4Or a g = (true, true) → q4Or (q4Dual a) d = (true, true) →
      q4Or g d = (true, true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases g with ⟨_ | _, _ | _⟩ <;>
    rcases d with ⟨_ | _, _ | _⟩ <;> decide

theorem lem_whynot_eq (a g : Q4) :
    g.1 = g.2 → (q4Or (q4Whynot a) g).1 = (q4Or (q4Whynot a) g).2 := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases g with ⟨_ | _, _ | _⟩ <;> decide

/-! Folds over the sixteen predicates -/

theorem dual_foldr_and (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    q4Dual (L.foldr (fun x acc => q4And (f x) acc) (true, true)) =
      L.foldr (fun x acc => q4Or (q4Dual (f x)) acc) (false, false) := by
  induction L with
  | nil => rfl
  | cons y L ih => simp only [List.foldr_cons, dual_and, ih]

theorem dual_foldr_or (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    q4Dual (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) =
      L.foldr (fun x acc => q4And (q4Dual (f x)) acc) (true, true) := by
  induction L with
  | nil => rfl
  | cons y L ih => simp only [List.foldr_cons, dual_or, ih]

theorem foldr_and_good (f : (Bool → Q4) → Q4) (g : Q4) (L : List (Bool → Q4))
    (h : ∀ x ∈ L, q4Or (f x) g = (true, true)) :
    q4Or (L.foldr (fun x acc => q4And (f x) acc) (true, true)) g = (true, true) := by
  induction L with
  | nil => exact lem_top g
  | cons y L ih =>
    simp only [List.foldr_cons]
    exact lem_with _ _ _ (h y (List.mem_cons.2 (Or.inl rfl)))
      (ih (fun x hx => h x (List.mem_cons.2 (Or.inr hx))))

theorem foldr_or_good (f : (Bool → Q4) → Q4) (g : Q4) (L : List (Bool → Q4))
    (x0 : Bool → Q4) (hx : x0 ∈ L) (h : q4Or (f x0) g = (true, true)) :
    q4Or (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) g = (true, true) := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with hy | hx'
    · subst hy
      exact lem_plusL _ _ _ h
    · exact lem_plusR _ _ _ (ih hx')

theorem mem_allQ4 (x : Q4) : x ∈ allQ4 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> decide

theorem mem_allPred4 (f : Bool → Q4) : f ∈ allPred4 := by
  unfold allPred4
  rw [List.mem_flatMap]
  refine ⟨f false, mem_allQ4 _, ?_⟩
  rw [List.mem_map]
  refine ⟨f true, mem_allQ4 _, ?_⟩
  funext b
  cases b <;> rfl

/-! Duality, lifting, substitution -/

theorem dual_dual (A : LLForm) : A.dual.dual = A := by
  induction A <;> simp only [LLForm.dual, *]

theorem llLift_dual (A : LLForm) : ∀ c d : Nat, llLift c d A.dual = (llLift c d A).dual := by
  induction A with
  | var n b =>
    intro c d
    by_cases h : n < c <;> simp [LLForm.dual, llLift, h]
  | nvar n b =>
    intro c d
    by_cases h : n < c <;> simp [LLForm.dual, llLift, h]
  | one => intro c d; rfl
  | bot => intro c d; rfl
  | top => intro c d; rfl
  | zero => intro c d; rfl
  | tens A B iA iB => intro c d; simp only [LLForm.dual, llLift, iA, iB]
  | par A B iA iB => intro c d; simp only [LLForm.dual, llLift, iA, iB]
  | withF A B iA iB => intro c d; simp only [LLForm.dual, llLift, iA, iB]
  | plus A B iA iB => intro c d; simp only [LLForm.dual, llLift, iA, iB]
  | bang A iA => intro c d; simp only [LLForm.dual, llLift, iA]
  | whynot A iA => intro c d; simp only [LLForm.dual, llLift, iA]
  | all A iA => intro c d; simp only [LLForm.dual, llLift, iA]
  | ex A iA => intro c d; simp only [LLForm.dual, llLift, iA]

theorem llSubst_dual (A : LLForm) :
    ∀ (k : Nat) (P : Bool → LLForm), llSubst k P A.dual = (llSubst k P A).dual := by
  induction A with
  | var n b =>
    intro k P
    rcases lt_trichotomy n k with h | h | h
    · simp [LLForm.dual, llSubst, h]
    · subst h
      simp [LLForm.dual, llSubst]
    · have h1 : ¬ n < k := by omega
      have h2 : n ≠ k := by omega
      simp [LLForm.dual, llSubst, h1, h2]
  | nvar n b =>
    intro k P
    rcases lt_trichotomy n k with h | h | h
    · simp [LLForm.dual, llSubst, h]
    · subst h
      simp [LLForm.dual, llSubst, dual_dual]
    · have h1 : ¬ n < k := by omega
      have h2 : n ≠ k := by omega
      simp [LLForm.dual, llSubst, h1, h2]
  | one => intro k P; rfl
  | bot => intro k P; rfl
  | top => intro k P; rfl
  | zero => intro k P; rfl
  | tens A B iA iB => intro k P; simp only [LLForm.dual, llSubst, iA, iB]
  | par A B iA iB => intro k P; simp only [LLForm.dual, llSubst, iA, iB]
  | withF A B iA iB => intro k P; simp only [LLForm.dual, llSubst, iA, iB]
  | plus A B iA iB => intro k P; simp only [LLForm.dual, llSubst, iA, iB]
  | bang A iA => intro k P; simp only [LLForm.dual, llSubst, iA]
  | whynot A iA => intro k P; simp only [LLForm.dual, llSubst, iA]
  | all A iA => intro k P; simp only [LLForm.dual, llSubst, iA]
  | ex A iA => intro k P; simp only [LLForm.dual, llSubst, iA]

theorem llSubst_var_lift (X : LLForm) :
    ∀ k : Nat, llSubst k (fun b => LLForm.var k b) (llLift (k + 1) 1 X) = X := by
  induction X with
  | var n b =>
    intro k
    rcases lt_trichotomy n k with h | h | h
    · have h1 : n < k + 1 := by omega
      simp [llLift, llSubst, h, h1]
    · subst h
      simp [llLift, llSubst]
    · have h1 : ¬ n < k + 1 := by omega
      have h2 : ¬ n + 1 < k := by omega
      have h3 : n + 1 ≠ k := by omega
      simp [llLift, llSubst, h1, h2, h3]
  | nvar n b =>
    intro k
    rcases lt_trichotomy n k with h | h | h
    · have h1 : n < k + 1 := by omega
      simp [llLift, llSubst, h, h1]
    · subst h
      simp [llLift, llSubst, LLForm.dual]
    · have h1 : ¬ n < k + 1 := by omega
      have h2 : ¬ n + 1 < k := by omega
      have h3 : n + 1 ≠ k := by omega
      simp [llLift, llSubst, h1, h2, h3]
  | one => intro k; rfl
  | bot => intro k; rfl
  | top => intro k; rfl
  | zero => intro k; rfl
  | tens A B iA iB => intro k; simp only [llLift, llSubst, iA, iB]
  | par A B iA iB => intro k; simp only [llLift, llSubst, iA, iB]
  | withF A B iA iB => intro k; simp only [llLift, llSubst, iA, iB]
  | plus A B iA iB => intro k; simp only [llLift, llSubst, iA, iB]
  | bang A iA => intro k; simp only [llLift, llSubst, iA]
  | whynot A iA => intro k; simp only [llLift, llSubst, iA]
  | all A iA => intro k; simp [llLift, llSubst, iA]
  | ex A iA => intro k; simp [llLift, llSubst, iA]

theorem llSubst_var_lift0 (X : LLForm) :
    llSubst 0 (fun b => LLForm.var 0 b) (llLift 1 1 X) = X :=
  llSubst_var_lift X 0

theorem lkToLL_lift (A : LKForm) :
    ∀ c d : Nat, lkToLL (lkLift c d A) = llLift c d (lkToLL A) := by
  induction A with
  | var n b =>
    intro c d
    by_cases h : n < c <;> simp [lkLift, llLift, lkToLL, h]
  | bot => intro c d; rfl
  | imp A B iA iB =>
    intro c d
    simp only [lkLift, llLift, lkToLL, iA, iB, llLift_dual]
  | all A iA =>
    intro c d
    simp only [lkLift, llLift, lkToLL, iA]

/-! Semantics of lifting and substitution -/

def shiftEnv (c d : Nat) (ρ : Nat → Bool → Q4) (n : Nat) : Bool → Q4 :=
  if n < c then ρ n else ρ (n + d)

def substEnv (k : Nat) (f : Bool → Q4) (ρ : Nat → Bool → Q4) (n : Nat) : Bool → Q4 :=
  if n < k then ρ n else if n = k then f else ρ (n - 1)

theorem envCons_shift (x : Bool → Q4) (c d : Nat) (ρ : Nat → Bool → Q4) :
    envCons x (shiftEnv c d ρ) = shiftEnv (c + 1) d (envCons x ρ) := by
  funext n
  cases n with
  | zero => simp [envCons, shiftEnv]
  | succ m =>
    by_cases h : m < c
    · simp [envCons, shiftEnv, h]
    · have e : m + 1 + d = m + d + 1 := by omega
      simp [envCons, shiftEnv, h, e]

theorem envCons_subst (x : Bool → Q4) (k : Nat) (f : Bool → Q4) (ρ : Nat → Bool → Q4) :
    envCons x (substEnv k f ρ) = substEnv (k + 1) f (envCons x ρ) := by
  funext n
  cases n with
  | zero => simp [envCons, substEnv]
  | succ m =>
    rcases lt_trichotomy m k with h | h | h
    · simp [envCons, substEnv, h]
    · subst h
      simp [envCons, substEnv]
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have h1 : ¬ j + 1 < k := by omega
      have h2 : j + 1 ≠ k := by omega
      simp [envCons, substEnv, h1, h2]

theorem shift01 (x : Bool → Q4) (ρ : Nat → Bool → Q4) : shiftEnv 0 1 (envCons x ρ) = ρ := by
  funext n
  simp [shiftEnv, envCons]

theorem subst0 (f : Bool → Q4) (ρ : Nat → Bool → Q4) : substEnv 0 f ρ = envCons f ρ := by
  funext n
  cases n <;> simp [substEnv, envCons]

theorem eval_dual (A : LLForm) : ∀ ρ, evalLL ρ A.dual = q4Dual (evalLL ρ A) := by
  induction A with
  | var n b => intro ρ; rfl
  | nvar n b => intro ρ; simp only [LLForm.dual, evalLL, dual_dual_q]
  | one => intro ρ; rfl
  | bot => intro ρ; rfl
  | top => intro ρ; rfl
  | zero => intro ρ; rfl
  | tens A B iA iB => intro ρ; simp only [LLForm.dual, evalLL, iA, iB, dual_and]
  | par A B iA iB => intro ρ; simp only [LLForm.dual, evalLL, iA, iB, dual_or]
  | withF A B iA iB => intro ρ; simp only [LLForm.dual, evalLL, iA, iB, dual_and]
  | plus A B iA iB => intro ρ; simp only [LLForm.dual, evalLL, iA, iB, dual_or]
  | bang A iA => intro ρ; simp only [LLForm.dual, evalLL, iA, dual_bang]
  | whynot A iA => intro ρ; simp only [LLForm.dual, evalLL, iA, dual_whynot]
  | all A iA =>
    intro ρ
    simp only [LLForm.dual, evalLL, iA]
    exact (dual_foldr_and (fun x => evalLL (envCons x ρ) A) allPred4).symm
  | ex A iA =>
    intro ρ
    simp only [LLForm.dual, evalLL, iA]
    exact (dual_foldr_or (fun x => evalLL (envCons x ρ) A) allPred4).symm

theorem eval_lift (A : LLForm) :
    ∀ (c d : Nat) (ρ : Nat → Bool → Q4), evalLL ρ (llLift c d A) = evalLL (shiftEnv c d ρ) A := by
  induction A with
  | var n b =>
    intro c d ρ
    by_cases h : n < c <;> simp [llLift, evalLL, shiftEnv, h]
  | nvar n b =>
    intro c d ρ
    by_cases h : n < c <;> simp [llLift, evalLL, shiftEnv, h]
  | one => intro c d ρ; rfl
  | bot => intro c d ρ; rfl
  | top => intro c d ρ; rfl
  | zero => intro c d ρ; rfl
  | tens A B iA iB => intro c d ρ; simp only [llLift, evalLL, iA, iB]
  | par A B iA iB => intro c d ρ; simp only [llLift, evalLL, iA, iB]
  | withF A B iA iB => intro c d ρ; simp only [llLift, evalLL, iA, iB]
  | plus A B iA iB => intro c d ρ; simp only [llLift, evalLL, iA, iB]
  | bang A iA => intro c d ρ; simp only [llLift, evalLL, iA]
  | whynot A iA => intro c d ρ; simp only [llLift, evalLL, iA]
  | all A iA => intro c d ρ; simp only [llLift, evalLL, iA, envCons_shift]
  | ex A iA => intro c d ρ; simp only [llLift, evalLL, iA, envCons_shift]

theorem eval_lift01 (x : Bool → Q4) (ρ : Nat → Bool → Q4) (A : LLForm) :
    evalLL (envCons x ρ) (llLift 0 1 A) = evalLL ρ A := by
  rw [eval_lift, shift01]

theorem eval_subst (A : LLForm) :
    ∀ (k : Nat) (P : Bool → LLForm) (ρ : Nat → Bool → Q4),
      evalLL ρ (llSubst k P A) = evalLL (substEnv k (fun b => evalLL ρ (P b)) ρ) A := by
  induction A with
  | var n b =>
    intro k P ρ
    rcases lt_trichotomy n k with h | h | h
    · simp [llSubst, evalLL, substEnv, h]
    · subst h
      simp [llSubst, evalLL, substEnv]
    · have h1 : ¬ n < k := by omega
      have h2 : n ≠ k := by omega
      simp [llSubst, evalLL, substEnv, h1, h2]
  | nvar n b =>
    intro k P ρ
    rcases lt_trichotomy n k with h | h | h
    · simp [llSubst, evalLL, substEnv, h]
    · subst h
      simp [llSubst, evalLL, substEnv, eval_dual]
    · have h1 : ¬ n < k := by omega
      have h2 : n ≠ k := by omega
      simp [llSubst, evalLL, substEnv, h1, h2]
  | one => intro k P ρ; rfl
  | bot => intro k P ρ; rfl
  | top => intro k P ρ; rfl
  | zero => intro k P ρ; rfl
  | tens A B iA iB => intro k P ρ; simp only [llSubst, evalLL, iA, iB]
  | par A B iA iB => intro k P ρ; simp only [llSubst, evalLL, iA, iB]
  | withF A B iA iB => intro k P ρ; simp only [llSubst, evalLL, iA, iB]
  | plus A B iA iB => intro k P ρ; simp only [llSubst, evalLL, iA, iB]
  | bang A iA => intro k P ρ; simp only [llSubst, evalLL, iA]
  | whynot A iA => intro k P ρ; simp only [llSubst, evalLL, iA]
  | all A iA => intro k P ρ; simp only [llSubst, evalLL, iA, eval_lift01, envCons_subst]
  | ex A iA => intro k P ρ; simp only [llSubst, evalLL, iA, eval_lift01, envCons_subst]

/-! Soundness in `Q4` -/

theorem ev_append (ρ : Nat → Bool → Q4) (Γ Δ : List LLForm) :
    evalSeq ρ (Γ ++ Δ) = q4Or (evalSeq ρ Γ) (evalSeq ρ Δ) := by
  induction Γ with
  | nil => exact (lem_nil _).symm
  | cons A Γ ih =>
    simp only [List.cons_append, evalSeq, ih]
    exact (lem_assoc _ _ _).symm

theorem evalSeq_lift (x : Bool → Q4) (ρ : Nat → Bool → Q4) (Γ : List LLForm) :
    evalSeq (envCons x ρ) (Γ.map (llLift 0 1)) = evalSeq ρ Γ := by
  induction Γ with
  | nil => rfl
  | cons B Γ ih => simp only [List.map_cons, evalSeq, eval_lift01, ih]

theorem allWhynot_eq (Γ : List LLForm) (hΓ : AllWhynot Γ) (ρ : Nat → Bool → Q4) :
    (evalSeq ρ Γ).1 = (evalSeq ρ Γ).2 := by
  induction Γ with
  | nil => rfl
  | cons X Γ ih =>
    cases X with
    | whynot A => exact lem_whynot_eq _ _ (ih hΓ)
    | _ => exact False.elim hΓ

theorem sound {Γ : List LLForm} (h : LLProof Γ) : ∀ ρ, evalSeq ρ Γ = (true, true) := by
  induction h with
  | ax A =>
    intro ρ
    simp only [evalSeq, eval_dual]
    exact lem_ax _
  | @exch Γ₁ Γ₂ A B h ih =>
    intro ρ
    have h1 := ih ρ
    rw [ev_append] at h1 ⊢
    simp only [evalSeq] at h1 ⊢
    rw [lem_lc (evalLL ρ B)]
    exact h1
  | one => intro ρ; rfl
  | bot h ih =>
    intro ρ
    simp only [evalSeq, evalLL]
    rw [lem_nil]
    exact ih ρ
  | top Γ =>
    intro ρ
    simp only [evalSeq, evalLL]
    exact lem_top _
  | tens h1 h2 ih1 ih2 =>
    intro ρ
    have e1 := ih1 ρ
    have e2 := ih2 ρ
    simp only [evalSeq, evalLL, ev_append] at e1 e2 ⊢
    exact lem_tens _ _ _ _ e1 e2
  | par h ih =>
    intro ρ
    have e := ih ρ
    simp only [evalSeq, evalLL] at e ⊢
    rw [lem_assoc]
    exact e
  | withR h1 h2 ih1 ih2 =>
    intro ρ
    have e1 := ih1 ρ
    have e2 := ih2 ρ
    simp only [evalSeq, evalLL] at e1 e2 ⊢
    exact lem_with _ _ _ e1 e2
  | plusL h ih =>
    intro ρ
    have e := ih ρ
    simp only [evalSeq, evalLL] at e ⊢
    exact lem_plusL _ _ _ e
  | plusR h ih =>
    intro ρ
    have e := ih ρ
    simp only [evalSeq, evalLL] at e ⊢
    exact lem_plusR _ _ _ e
  | @bang Γ A hΓ h ih =>
    intro ρ
    have e := ih ρ
    have e2 := allWhynot_eq Γ hΓ ρ
    simp only [evalSeq, evalLL] at e ⊢
    exact lem_bang _ _ e e2
  | wk A h ih =>
    intro ρ
    simp only [evalSeq, evalLL]
    exact lem_wk _ _ (ih ρ)
  | contr h ih =>
    intro ρ
    have e := ih ρ
    simp only [evalSeq, evalLL] at e ⊢
    exact lem_contr _ _ e
  | derel h ih =>
    intro ρ
    have e := ih ρ
    simp only [evalSeq, evalLL] at e ⊢
    exact lem_derel _ _ e
  | @all Γ A h ih =>
    intro ρ
    have key : ∀ x ∈ allPred4, q4Or (evalLL (envCons x ρ) A) (evalSeq ρ Γ) = (true, true) := by
      intro x _
      have e := ih (envCons x ρ)
      simp only [evalSeq] at e
      rwa [evalSeq_lift] at e
    simp only [evalSeq, evalLL]
    exact foldr_and_good (fun x => evalLL (envCons x ρ) A) (evalSeq ρ Γ) allPred4 key
  | @ex Γ A P h ih =>
    intro ρ
    have e := ih ρ
    simp only [evalSeq] at e
    rw [eval_subst, subst0] at e
    simp only [evalSeq, evalLL]
    exact foldr_or_good (fun x => evalLL (envCons x ρ) A) (evalSeq ρ Γ) allPred4 _
      (mem_allPred4 _) e
  | @cut Γ Δ A h1 h2 ih1 ih2 =>
    intro ρ
    have e1 := ih1 ρ
    have e2 := ih2 ρ
    simp only [evalSeq, eval_dual] at e1 e2
    rw [ev_append]
    exact lem_cut _ _ _ e1 e2

theorem not1 : ¬ LLProof [.plus (.bang (.var 0 false)) (.bang (.nvar 0 false))] := fun h =>
  absurd (sound h (fun _ _ => (true, false))) (by decide)

theorem not2 : ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.nvar 0 false)))] :=
  fun h => absurd (sound h (fun _ _ => (true, false))) (by decide)

theorem not3 :
    ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.bang (.nvar 0 false))))] :=
  fun h => absurd (sound h (fun _ _ => (true, false))) (by decide)

/-! Structural rules -/

theorem perm_aux {l₁ l₂ : List LLForm} (hp : l₁.Perm l₂) :
    ∀ Γ₁ : List LLForm, LLProof (Γ₁ ++ l₁) → LLProof (Γ₁ ++ l₂) := by
  induction hp with
  | nil => intro Γ₁ h; exact h
  | @cons x l₁ l₂ _ ih =>
    intro Γ₁ h
    have h' : LLProof ((Γ₁ ++ [x]) ++ l₁) := by simpa using h
    have := ih (Γ₁ ++ [x]) h'
    simpa using this
  | swap x y l =>
    intro Γ₁ h
    exact LLProof.exch h
  | trans _ _ ih1 ih2 =>
    intro Γ₁ h
    exact ih2 Γ₁ (ih1 Γ₁ h)

theorem perm {Γ Δ : List LLForm} (h : LLProof Γ) (hp : Γ.Perm Δ) : LLProof Δ :=
  perm_aux hp [] h

theorem sw0 {A B : LLForm} {Γ : List LLForm} (h : LLProof (A :: B :: Γ)) :
    LLProof (B :: A :: Γ) :=
  LLProof.exch (Γ₁ := []) h

theorem sw1 {C A B : LLForm} {Γ : List LLForm} (h : LLProof (C :: A :: B :: Γ)) :
    LLProof (C :: B :: A :: Γ) :=
  LLProof.exch (Γ₁ := [C]) h

theorem axd (A : LLForm) : LLProof [A.dual, A] := sw0 (LLProof.ax A)

theorem axw (A : LLForm) : LLProof [A.dual, .whynot A] := sw0 (LLProof.derel (LLProof.ax A))

/-! Negative formulas -/

theorem neg_whynot (X : LLForm) : LLProof [.bang (LLForm.whynot X).dual, .whynot X] :=
  LLProof.bang trivial (LLProof.bang trivial (axw X))

theorem neg_bot : LLProof [.bang LLForm.bot.dual, LLForm.bot] :=
  sw0 (LLProof.bot (LLProof.bang trivial LLProof.one))

theorem neg_par (X M : LLForm) (hM : LLProof [.bang M.dual, M]) :
    LLProof [.bang (LLForm.par (.whynot X) M).dual, .par (.whynot X) M] := by
  have p1 : LLProof [.bang X.dual, .whynot X] := LLProof.bang trivial (axw X)
  have p3 : LLProof [.tens (.bang X.dual) M.dual, .whynot X, .whynot M] :=
    LLProof.tens p1 (axw M)
  have p4 : LLProof [.bang (.tens (.bang X.dual) M.dual), .whynot X, .whynot M] :=
    LLProof.bang trivial p3
  have p5 : LLProof [.whynot M, .bang (.tens (.bang X.dual) M.dual), .whynot X] :=
    sw0 (sw1 p4)
  have p6 : LLProof [.bang (.tens (.bang X.dual) M.dual), .whynot X, M] :=
    LLProof.cut (.whynot M) p5 hM
  have p7 : LLProof [.whynot X, M, .bang (.tens (.bang X.dual) M.dual)] := sw1 (sw0 p6)
  exact sw0 (LLProof.par p7)

theorem neg_all (N : LLForm) (hN : LLProof [.bang N.dual, N]) :
    LLProof [.bang (LLForm.all N).dual, .all N] := by
  have q1 : LLProof [llSubst 0 (fun b => LLForm.var 0 b) (llLift 1 1 N.dual), .whynot N] := by
    rw [llSubst_var_lift0]
    exact axw N
  have q3 : LLProof [.bang (.ex (llLift 1 1 N.dual)), .whynot N] :=
    LLProof.bang trivial (LLProof.ex (fun b => LLForm.var 0 b) q1)
  have q6 : LLProof [.bang (.ex (llLift 1 1 N.dual)), N] := LLProof.cut (.whynot N) (sw0 q3) hN
  have q8 : LLProof [.all N, .bang (.ex N.dual)] := LLProof.all (sw0 q6)
  exact sw0 q8

theorem neg_lk (A : LKForm) : LLProof [.bang (lkToLL A).dual, lkToLL A] := by
  induction A with
  | var n c => exact neg_whynot (LLForm.var n c)
  | bot => exact neg_bot
  | imp A B _ ihB => exact neg_par (lkToLL A).dual (lkToLL B) ihB
  | all A ih => exact neg_all (lkToLL A) ih

/-! Linear equivalence and substitution -/

def LEq (X Y : LLForm) : Prop := LLProof [X.dual, Y] ∧ LLProof [Y.dual, X]

theorem leq_refl (X : LLForm) : LEq X X := ⟨axd X, axd X⟩

theorem leq_whynot_self (N : LLForm) (hN : LLProof [.bang N.dual, N]) : LEq (.whynot N) N :=
  ⟨hN, axw N⟩

theorem leq_dual {X Y : LLForm} (h : LEq X Y) : LEq X.dual Y.dual := by
  constructor
  · rw [dual_dual]
    exact sw0 h.2
  · rw [dual_dual]
    exact sw0 h.1

theorem leq_whynot {X Y : LLForm} (h : LEq X Y) : LEq (.whynot X) (.whynot Y) :=
  ⟨LLProof.bang trivial (sw0 (LLProof.derel (sw0 h.1))),
    LLProof.bang trivial (sw0 (LLProof.derel (sw0 h.2)))⟩

theorem par_intro {X1 X2 Y1 Y2 : LLForm} (h1 : LLProof [X1.dual, Y1])
    (h2 : LLProof [X2.dual, Y2]) : LLProof [(LLForm.par X1 X2).dual, .par Y1 Y2] := by
  have r1 : LLProof [.tens X1.dual X2.dual, Y1, Y2] := LLProof.tens h1 h2
  have r2 : LLProof [Y1, Y2, .tens X1.dual X2.dual] := sw1 (sw0 r1)
  exact sw0 (LLProof.par r2)

theorem leq_par {X1 X2 Y1 Y2 : LLForm} (h1 : LEq X1 Y1) (h2 : LEq X2 Y2) :
    LEq (.par X1 X2) (.par Y1 Y2) :=
  ⟨par_intro h1.1 h2.1, par_intro h1.2 h2.2⟩

theorem all_intro {X Y : LLForm} (h : LLProof [X.dual, Y]) :
    LLProof [(LLForm.all X).dual, .all Y] := by
  have r1 : LLProof [llSubst 0 (fun b => LLForm.var 0 b) (llLift 1 1 X.dual), Y] := by
    rw [llSubst_var_lift0]
    exact h
  have r2 : LLProof [.ex (llLift 1 1 X.dual), Y] := LLProof.ex (fun b => LLForm.var 0 b) r1
  have r3 : LLProof [.all Y, .ex X.dual] := LLProof.all (sw0 r2)
  exact sw0 r3

theorem leq_all {X Y : LLForm} (h : LEq X Y) : LEq (.all X) (.all Y) :=
  ⟨all_intro h.1, all_intro h.2⟩

theorem subst_equiv (A : LKForm) :
    ∀ (k : Nat) (P : Bool → LKForm),
      LEq (llSubst k (fun b => lkToLL (P b)) (lkToLL A)) (lkToLL (lkSubst k P A)) := by
  induction A with
  | var n c =>
    intro k P
    rcases lt_trichotomy n k with h | h | h
    · have e1 : llSubst k (fun b => lkToLL (P b)) (lkToLL (LKForm.var n c)) =
          LLForm.whynot (LLForm.var n c) := by simp [lkToLL, llSubst, h]
      have e2 : lkToLL (lkSubst k P (LKForm.var n c)) = LLForm.whynot (LLForm.var n c) := by
        simp [lkToLL, lkSubst, h]
      rw [e1, e2]
      exact leq_refl _
    · subst h
      have e1 : llSubst n (fun b => lkToLL (P b)) (lkToLL (LKForm.var n c)) =
          LLForm.whynot (lkToLL (P c)) := by simp [lkToLL, llSubst]
      have e2 : lkToLL (lkSubst n P (LKForm.var n c)) = lkToLL (P c) := by
        simp [lkSubst]
      rw [e1, e2]
      exact leq_whynot_self _ (neg_lk (P c))
    · have h1 : ¬ n < k := by omega
      have h2 : n ≠ k := by omega
      have e1 : llSubst k (fun b => lkToLL (P b)) (lkToLL (LKForm.var n c)) =
          LLForm.whynot (LLForm.var (n - 1) c) := by simp [lkToLL, llSubst, h1, h2]
      have e2 : lkToLL (lkSubst k P (LKForm.var n c)) = LLForm.whynot (LLForm.var (n - 1) c) := by
        simp [lkToLL, lkSubst, h1, h2]
      rw [e1, e2]
      exact leq_refl _
  | bot => intro k P; exact leq_refl LLForm.bot
  | imp A B ihA ihB =>
    intro k P
    have e1 : llSubst k (fun b => lkToLL (P b)) (lkToLL (LKForm.imp A B)) =
        LLForm.par (.whynot (llSubst k (fun b => lkToLL (P b)) (lkToLL A)).dual)
          (llSubst k (fun b => lkToLL (P b)) (lkToLL B)) := by
      simp only [lkToLL, llSubst, llSubst_dual]
    have e2 : lkToLL (lkSubst k P (LKForm.imp A B)) =
        LLForm.par (.whynot (lkToLL (lkSubst k P A)).dual) (lkToLL (lkSubst k P B)) := rfl
    rw [e1, e2]
    exact leq_par (leq_whynot (leq_dual (ihA k P))) (ihB k P)
  | all A ih =>
    intro k P
    have e1 : llSubst k (fun b => lkToLL (P b)) (lkToLL (LKForm.all A)) =
        LLForm.all (llSubst (k + 1) (fun b => lkToLL (lkLift 0 1 (P b))) (lkToLL A)) := by
      simp only [lkToLL, llSubst, lkToLL_lift]
    have e2 : lkToLL (lkSubst k P (LKForm.all A)) =
        LLForm.all (lkToLL (lkSubst (k + 1) (fun b => lkLift 0 1 (P b)) A)) := rfl
    rw [e1, e2]
    exact leq_all (ih (k + 1) (fun b => lkLift 0 1 (P b)))

/-! Double negation -/

theorem dne_aux (N : LLForm) (hN : LLProof [.bang N.dual, N]) :
    LLProof [.par (.whynot (.tens (.bang (LLForm.par (.whynot N.dual) .bot).dual.dual) .one)) N] := by
  rw [dual_dual]
  have r1 : LLProof [.whynot N.dual, .whynot N] := LLProof.derel (axw N)
  have r2 : LLProof [.par (.whynot N.dual) .bot, .whynot N] := LLProof.par (sw0 (LLProof.bot r1))
  have r3 : LLProof [.bang (.par (.whynot N.dual) .bot), .whynot N] := LLProof.bang trivial r2
  have r4 : LLProof [.whynot (.tens (.bang (.par (.whynot N.dual) .bot)) .one), .whynot N] :=
    LLProof.derel (LLProof.tens r3 LLProof.one)
  have r5 : LLProof [.whynot (.tens (.bang (.par (.whynot N.dual) .bot)) .one), N] :=
    LLProof.cut (.whynot N) (sw0 r4) hN
  exact LLProof.par r5

theorem dneLL (A : LKForm) : LLProof [lkToLL (lkDNE A)] := dne_aux (lkToLL A) (neg_lk A)

/-! Soundness of the translation -/

def ctx (Γ : List LKForm) : List LLForm := Γ.map (fun B => LLForm.whynot (lkToLL B).dual)

theorem ctx_cons (B : LKForm) (Γ : List LKForm) :
    ctx (B :: Γ) = .whynot (lkToLL B).dual :: ctx Γ := rfl

theorem allWhynot_ctx (Γ : List LKForm) : AllWhynot (ctx Γ) := by
  induction Γ with
  | nil => exact True.intro
  | cons B Γ ih => exact ih

theorem wk_ctx (Γ : List LKForm) {Δ : List LLForm} (h : LLProof Δ) : LLProof (ctx Γ ++ Δ) := by
  induction Γ with
  | nil => exact h
  | cons B Γ ih => exact LLProof.wk _ ih

theorem wk_tail (Γ : List LKForm) {Δ : List LLForm} (h : LLProof Δ) : LLProof (Δ ++ ctx Γ) :=
  perm (wk_ctx Γ h) List.perm_append_comm

theorem contr_ctx (Γ : List LKForm) :
    ∀ Δ : List LLForm, LLProof (ctx Γ ++ (ctx Γ ++ Δ)) → LLProof (ctx Γ ++ Δ) := by
  induction Γ with
  | nil => intro Δ h; exact h
  | cons B Γ ih =>
    intro Δ h
    have h0 : LLProof (.whynot (lkToLL B).dual ::
        (ctx Γ ++ (.whynot (lkToLL B).dual :: (ctx Γ ++ Δ)))) := h
    have h1 : LLProof (.whynot (lkToLL B).dual :: .whynot (lkToLL B).dual ::
        (ctx Γ ++ (ctx Γ ++ Δ))) :=
      perm h0 (List.Perm.cons _ (List.perm_middle (l₁ := ctx Γ) (l₂ := ctx Γ ++ Δ)))
    have h2 := LLProof.contr h1
    have hp1 : (LLForm.whynot (lkToLL B).dual :: (ctx Γ ++ (ctx Γ ++ Δ))).Perm
        (ctx Γ ++ (LLForm.whynot (lkToLL B).dual :: (ctx Γ ++ Δ))) :=
      (List.perm_middle (l₁ := ctx Γ) (l₂ := ctx Γ ++ Δ)).symm
    have hp2 : (ctx Γ ++ (LLForm.whynot (lkToLL B).dual :: (ctx Γ ++ Δ))).Perm
        (ctx Γ ++ (ctx Γ ++ (LLForm.whynot (lkToLL B).dual :: Δ))) :=
      List.Perm.append_left _ (List.perm_middle (l₁ := ctx Γ) (l₂ := Δ)).symm
    have h3 := ih _ (perm h2 (hp1.trans hp2))
    have h4 : LLProof (.whynot (lkToLL B).dual :: (ctx Γ ++ Δ)) :=
      perm h3 (List.perm_middle (l₁ := ctx Γ) (l₂ := Δ))
    exact h4

theorem T_ax {Γ : List LKForm} {A : LKForm} (h : A ∈ Γ) : LLProof (lkToLL A :: ctx Γ) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  have p0 : LLProof [lkToLL A, .whynot (lkToLL A).dual] := sw0 (LLProof.derel (axd (lkToLL A)))
  have e1 : ctx (s ++ t) = ctx s ++ ctx t := by simp [ctx]
  have e2 : ctx (s ++ A :: t) = ctx s ++ (.whynot (lkToLL A).dual :: ctx t) := by simp [ctx]
  have p1 : LLProof (lkToLL A :: .whynot (lkToLL A).dual :: (ctx s ++ ctx t)) := by
    rw [← e1]
    exact wk_tail (s ++ t) p0
  rw [e2]
  exact perm p1 (List.Perm.cons _ (List.perm_middle (l₁ := ctx s) (l₂ := ctx t)).symm)

theorem T_impI {Γ : List LKForm} {A B : LKForm} (h : LLProof (lkToLL B :: ctx (A :: Γ))) :
    LLProof (lkToLL (.imp A B) :: ctx Γ) :=
  LLProof.par (sw0 h)

theorem T_impE {Γ : List LKForm} {A B : LKForm} (h1 : LLProof (lkToLL (.imp A B) :: ctx Γ))
    (h2 : LLProof (lkToLL A :: ctx Γ)) : LLProof (lkToLL B :: ctx Γ) := by
  have q1 : LLProof (.bang (lkToLL A).dual.dual :: ctx Γ) := by
    rw [dual_dual]
    exact LLProof.bang (allWhynot_ctx Γ) h2
  have q3 : LLProof (.tens (.bang (lkToLL A).dual.dual) (lkToLL B).dual :: (ctx Γ ++ [lkToLL B])) :=
    LLProof.tens q1 (axd (lkToLL B))
  have q4 : LLProof (ctx Γ ++ (ctx Γ ++ [lkToLL B])) := LLProof.cut (lkToLL (.imp A B)) h1 q3
  have q5 := contr_ctx Γ [lkToLL B] q4
  exact perm q5 List.perm_append_comm

theorem T_dne {Γ : List LKForm} {A : LKForm}
    (h : LLProof (lkToLL .bot :: ctx (lkNot A :: Γ))) : LLProof (lkToLL A :: ctx Γ) := by
  have h1 : LLProof (lkToLL (.imp (lkNot A) .bot) :: ctx Γ) := T_impI h
  have h2 : LLProof (lkToLL (lkDNE A) :: ctx Γ) := wk_tail Γ (dneLL A)
  exact T_impE (A := lkNot (lkNot A)) (B := A) h2 h1

theorem ctx_lift (Γ : List LKForm) :
    (ctx Γ).map (llLift 0 1) = ctx (Γ.map (lkLift 0 1)) := by
  induction Γ with
  | nil => rfl
  | cons B Γ ih =>
    simp only [ctx_cons, List.map_cons, ih, llLift, llLift_dual, lkToLL_lift]

theorem T_allI {Γ : List LKForm} {A : LKForm}
    (h : LLProof (lkToLL A :: ctx (Γ.map (lkLift 0 1)))) : LLProof (lkToLL (.all A) :: ctx Γ) := by
  have h' : LLProof (lkToLL A :: (ctx Γ).map (llLift 0 1)) := by
    rw [ctx_lift]
    exact h
  exact LLProof.all h'

theorem T_allE {Γ : List LKForm} {A : LKForm} (P : Bool → LKForm)
    (h : LLProof (lkToLL (.all A) :: ctx Γ)) : LLProof (lkToLL (lkSubst 0 P A) :: ctx Γ) := by
  have e : LLProof [llSubst 0 (fun b => lkToLL (P b)) (lkToLL A).dual, lkToLL (lkSubst 0 P A)] := by
    rw [llSubst_dual]
    exact (subst_equiv A 0 P).1
  have e' : LLProof [.ex (lkToLL A).dual, lkToLL (lkSubst 0 P A)] := LLProof.ex _ e
  have c : LLProof (ctx Γ ++ [lkToLL (lkSubst 0 P A)]) := LLProof.cut (.all (lkToLL A)) h e'
  exact perm c List.perm_append_comm

theorem lk_sound {Γ : List LKForm} {A : LKForm} (h : LKProof Γ A) :
    LLProof (lkToLL A :: ctx Γ) := by
  induction h with
  | ax hm => exact T_ax hm
  | impI _ ih => exact T_impI ih
  | impE _ _ ih1 ih2 => exact T_impE ih1 ih2
  | dne A _ ih => exact T_dne ih
  | allI _ ih => exact T_allI ih
  | allE P _ ih => exact T_allE P ih

/-! The example -/

theorem p4a : LKProof [] (lkOr (witnessP false) (witnessP true)) := by
  show LKProof [] (LKForm.imp (lkNot (.var 0 false)) (lkNot (.var 0 false)))
  exact LKProof.impI (LKProof.ax (by simp))

theorem p4b : LKProof [] exExample := by
  show LKProof [] (LKForm.imp (LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))) LKForm.bot)
  apply LKProof.impI
  have h1 : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
      (LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))) := LKProof.ax (by simp)
  have h2 : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
      (LKForm.imp (lkOr (witnessP false) (witnessP true)) LKForm.bot) := LKProof.allE witnessP h1
  have h3 : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
      (LKForm.imp (lkNot (.var 0 false)) (lkNot (.var 0 false))) :=
    LKProof.impI (LKProof.ax (by simp))
  exact LKProof.impE h2 h3

theorem p4c : LLProof [lkToLL exExample] := lk_sound p4b

theorem p4d : LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false))))] := by
  have t3 : LLProof [.nvar 0 false, .whynot (.var 0 false)] :=
    sw0 (LLProof.derel (LLProof.ax (.var 0 false)))
  have t4 : LLProof [.bang (.nvar 0 false), .whynot (.var 0 false)] := LLProof.bang trivial t3
  have t6 : LLProof [.whynot (.var 0 false), .whynot (.bang (.nvar 0 false))] :=
    sw0 (LLProof.derel t4)
  exact LLProof.bang trivial (LLProof.par t6)

theorem p4e :
    LLProof [.whynot (.ex (.bang (.par (.whynot (.var 0 false)) (.whynot (.var 0 true)))))] := by
  have s5 : LLProof [.whynot (.var 0 false), .whynot (.nvar 0 false)] :=
    sw0 (LLProof.derel (sw0 (LLProof.derel (LLProof.ax (.var 0 false)))))
  have s7 : LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.nvar 0 false)))] :=
    LLProof.bang trivial (LLProof.par s5)
  exact LLProof.derel
    (LLProof.ex (fun b => if b then LLForm.nvar 0 false else LLForm.var 0 false) s7)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_510179.main := by
  refine ⟨⟨fun Γ h ρ => Sol.sound h ρ, Sol.not1, Sol.not2, Sol.not3⟩,
    ⟨Sol.neg_lk, fun k P A => Sol.subst_equiv A k P, Sol.dneLL⟩,
    fun Γ A h => Sol.lk_sound h, Sol.p4a, Sol.p4b, Sol.p4c, Sol.p4d, Sol.p4e⟩
