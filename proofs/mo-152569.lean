import OMAStatements.S_mo_152569
import Mathlib

namespace Sol

open OMA.S_mo_152569

-- Terms

theorem evalTerm_liftTerm (ρ : Nat → Nat) (c v : Nat) (t : Term) :
    evalTerm (shift0 ρ c v) (liftTerm c t) = evalTerm ρ t := by
  induction t with
  | zero => rfl
  | var n =>
    by_cases h : n < c
    · simp [liftTerm, evalTerm, shift0, h]
    · have h1 : ¬ (n + 1 < c) := by omega
      have h2 : n + 1 ≠ c := by omega
      simp [liftTerm, evalTerm, shift0, h, h1, h2]
  | succ t ih => simp [liftTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [liftTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [liftTerm, evalTerm, ih₁, ih₂]

theorem evalTerm_substTerm (ρ : Nat → Nat) (c : Nat) (u t : Term) :
    evalTerm ρ (substTerm c u t) = evalTerm (shift0 ρ c (evalTerm ρ u)) t := by
  induction t with
  | zero => rfl
  | var n =>
    by_cases h1 : n < c
    · simp [substTerm, evalTerm, shift0, h1]
    · by_cases h2 : n = c
      · subst h2; simp [substTerm, evalTerm, shift0]
      · simp [substTerm, evalTerm, shift0, h1, h2]
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [substTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [substTerm, evalTerm, ih₁, ih₂]

theorem evalTerm_numeral (ρ : Nat → Nat) (n : Nat) : evalTerm ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, evalTerm, ih]

theorem shift0_comm (ρ : Nat → Nat) (c v m : Nat) :
    shift0 (shift0 ρ c v) 0 m = shift0 (shift0 ρ 0 m) (c + 1) v := by
  funext k
  simp only [shift0]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem shift0_zero_eq (ρ : Nat → Nat) (n : Nat) :
    shift0 ρ 0 n = fun k => if k = 0 then n else ρ (k - 1) := by
  funext k
  simp [shift0]

-- Second-order environments

theorem shift2_at {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ) (c : Nat)
    (X : Nat → Prop) (n : Nat) :
    shift2 ρ2 β c X β n = if n < c then ρ2 β n else if n = c then X else ρ2 β (n - 1) := by
  simp [shift2]

theorem shift2_ne {Λ : Type} [DecidableEq Λ] {α β : Λ} (h : α ≠ β)
    (ρ2 : Λ → Nat → Nat → Prop) (c : Nat) (X : Nat → Prop) (n : Nat) :
    shift2 ρ2 β c X α n = ρ2 α n := by
  simp [shift2, h]

theorem shift2_liftIdx {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ)
    (c : Nat) (X : Nat → Prop) (k : Nat) :
    shift2 ρ2 β c X β (liftIdx c k) = ρ2 β k := by
  rw [shift2_at]
  unfold liftIdx
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem shift2_substIdx {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ)
    (c v k : Nat) :
    shift2 ρ2 β c (ρ2 β v) β k = ρ2 β (substIdx c v k) := by
  rw [shift2_at]
  unfold substIdx
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem shift2_zero_succ {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ)
    (Y : Nat → Prop) (v : Nat) :
    shift2 ρ2 β 0 Y β (v + 1) = ρ2 β v := by
  rw [shift2_at]
  have h1 : ¬ (v + 1 < 0) := by omega
  have h2 : ¬ (v + 1 = 0) := by omega
  rw [if_neg h1, if_neg h2, Nat.add_sub_cancel]

theorem shift2_same {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ) (c : Nat)
    (X Y : Nat → Prop) :
    shift2 (shift2 ρ2 β c X) β 0 Y = shift2 (shift2 ρ2 β 0 Y) β (c + 1) X := by
  funext α k
  by_cases hα : α = β
  · subst hα
    simp only [shift2_at]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · simp only [shift2_ne hα]

theorem shift2_comm_ne {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β γ : Λ)
    (h : γ ≠ β) (c d : Nat) (X Y : Nat → Prop) :
    shift2 (shift2 ρ2 β c X) γ d Y = shift2 (shift2 ρ2 γ d Y) β c X := by
  funext α k
  by_cases h1 : α = β
  · have h2 : α ≠ γ := fun e => h (e.symm.trans h1)
    subst h1
    simp only [shift2_at, shift2_ne h2]
  · by_cases h2 : α = γ
    · subst h2
      simp only [shift2_at, shift2_ne h1]
    · simp only [shift2_ne h1, shift2_ne h2]

-- Semantic substitution lemmas

theorem sat_lift0 {Λ : Type} [DecidableEq Λ] (φ : Form Λ) :
    ∀ (c : Nat) (ρ : Nat → Nat) (v : Nat) (ρ2 : Λ → Nat → Nat → Prop),
    RamSat (shift0 ρ c v) ρ2 (liftForm0 c φ) ↔ RamSat ρ ρ2 φ := by
  induction φ with
  | bot => intro c ρ v ρ2; exact Iff.rfl
  | eq0 t₁ t₂ => intro c ρ v ρ2; simp only [liftForm0, RamSat, evalTerm_liftTerm]
  | mem t α X => intro c ρ v ρ2; simp only [liftForm0, RamSat, evalTerm_liftTerm]
  | imp φ ψ ih₁ ih₂ => intro c ρ v ρ2; simp only [liftForm0, RamSat, ih₁, ih₂]
  | all0 φ ih =>
    intro c ρ v ρ2
    simp only [liftForm0, RamSat]
    exact forall_congr' fun n => by rw [shift0_comm]; exact ih _ _ _ _
  | all2 α φ ih => intro c ρ v ρ2; simp only [liftForm0, RamSat, ih]

theorem sat_subst0 {Λ : Type} [DecidableEq Λ] (φ : Form Λ) :
    ∀ (c : Nat) (u : Term) (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop),
    RamSat ρ ρ2 (substForm0 c u φ) ↔ RamSat (shift0 ρ c (evalTerm ρ u)) ρ2 φ := by
  induction φ with
  | bot => intro c u ρ ρ2; exact Iff.rfl
  | eq0 t₁ t₂ => intro c u ρ ρ2; simp only [substForm0, RamSat, evalTerm_substTerm]
  | mem t α X => intro c u ρ ρ2; simp only [substForm0, RamSat, evalTerm_substTerm]
  | imp φ ψ ih₁ ih₂ => intro c u ρ ρ2; simp only [substForm0, RamSat, ih₁, ih₂]
  | all0 φ ih =>
    intro c u ρ ρ2
    simp only [substForm0, RamSat]
    refine forall_congr' fun n => ?_
    rw [ih, evalTerm_liftTerm, ← shift0_comm]
  | all2 α φ ih => intro c u ρ ρ2; simp only [substForm0, RamSat, ih]

theorem sat_lift2 {Λ : Type} [DecidableEq Λ] (φ : Form Λ) :
    ∀ (β : Λ) (c : Nat) (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop) (X : Nat → Prop),
    RamSat ρ (shift2 ρ2 β c X) (liftForm2 β c φ) ↔ RamSat ρ ρ2 φ := by
  induction φ with
  | bot => intro β c ρ ρ2 X; exact Iff.rfl
  | eq0 t₁ t₂ => intro β c ρ ρ2 X; exact Iff.rfl
  | mem t α k =>
    intro β c ρ ρ2 X
    simp only [liftForm2, RamSat]
    by_cases h : α = β
    · subst h
      rw [if_pos rfl, shift2_liftIdx]
    · rw [if_neg h, shift2_ne h]
  | imp φ ψ ih₁ ih₂ => intro β c ρ ρ2 X; simp only [liftForm2, RamSat, ih₁, ih₂]
  | all0 φ ih => intro β c ρ ρ2 X; simp only [liftForm2, RamSat, ih]
  | all2 γ φ ih =>
    intro β c ρ ρ2 X
    simp only [liftForm2, RamSat]
    by_cases h : γ = β
    · rw [if_pos h]
      subst h
      refine forall_congr' fun Y => ?_
      rw [shift2_same]
      exact ih _ _ _ _ _
    · rw [if_neg h]
      refine forall_congr' fun Y => ?_
      rw [shift2_comm_ne _ _ _ h]
      exact ih _ _ _ _ _

theorem sat_subst2 {Λ : Type} [DecidableEq Λ] (φ : Form Λ) :
    ∀ (β : Λ) (c v : Nat) (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop),
    RamSat ρ ρ2 (substForm2 β c v φ) ↔ RamSat ρ (shift2 ρ2 β c (ρ2 β v)) φ := by
  induction φ with
  | bot => intro β c v ρ ρ2; exact Iff.rfl
  | eq0 t₁ t₂ => intro β c v ρ ρ2; exact Iff.rfl
  | mem t α k =>
    intro β c v ρ ρ2
    simp only [substForm2, RamSat]
    by_cases h : α = β
    · subst h
      rw [if_pos rfl, shift2_substIdx]
    · rw [if_neg h, shift2_ne h]
  | imp φ ψ ih₁ ih₂ => intro β c v ρ ρ2; simp only [substForm2, RamSat, ih₁, ih₂]
  | all0 φ ih => intro β c v ρ ρ2; simp only [substForm2, RamSat, ih]
  | all2 γ φ ih =>
    intro β c v ρ ρ2
    simp only [substForm2]
    by_cases h : γ = β
    · rw [if_pos h]
      subst h
      simp only [RamSat]
      refine forall_congr' fun Y => ?_
      rw [ih, shift2_zero_succ, ← shift2_same]
    · rw [if_neg h]
      simp only [RamSat]
      refine forall_congr' fun Y => ?_
      rw [ih, shift2_ne (Ne.symm h), shift2_comm_ne _ _ _ h]

theorem sat_agree {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (β : Λ) (φ : Form Λ) :
    ∀ (ρ : Nat → Nat) (ρ2 ρ2' : Λ → Nat → Nat → Prop), LevelsBelow lt β φ →
    (∀ α, lt α β → ρ2 α = ρ2' α) → (RamSat ρ ρ2 φ ↔ RamSat ρ ρ2' φ) := by
  induction φ with
  | bot => intro ρ ρ2 ρ2' _ _; exact Iff.rfl
  | eq0 t₁ t₂ => intro ρ ρ2 ρ2' _ _; exact Iff.rfl
  | mem t α k =>
    intro ρ ρ2 ρ2' hL hag
    have h : lt α β := hL
    simp only [RamSat, hag α h]
  | imp φ ψ ih₁ ih₂ =>
    intro ρ ρ2 ρ2' hL hag
    have h : LevelsBelow lt β φ ∧ LevelsBelow lt β ψ := hL
    simp only [RamSat, ih₁ ρ ρ2 ρ2' h.1 hag, ih₂ ρ ρ2 ρ2' h.2 hag]
  | all0 φ ih =>
    intro ρ ρ2 ρ2' hL hag
    simp only [RamSat]
    exact forall_congr' fun n => ih _ _ _ hL hag
  | all2 γ φ ih =>
    intro ρ ρ2 ρ2' hL hag
    have h : lt γ β ∧ LevelsBelow lt β φ := hL
    simp only [RamSat]
    refine forall_congr' fun Y => ih _ _ _ h.2 ?_
    intro α hα
    funext n
    by_cases hαγ : α = γ
    · subst hαγ
      simp only [shift2_at, hag _ hα]
    · simp only [shift2_ne hαγ, hag _ hα]

theorem sat_fAnd {Λ : Type} [DecidableEq Λ] (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop)
    (φ ψ : Form Λ) : RamSat ρ ρ2 (fAnd φ ψ) ↔ RamSat ρ ρ2 φ ∧ RamSat ρ ρ2 ψ := by
  simp only [fAnd, fNot, RamSat]
  tauto

theorem sat_fIff {Λ : Type} [DecidableEq Λ] (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop)
    (φ ψ : Form Λ) : RamSat ρ ρ2 (fIff φ ψ) ↔ (RamSat ρ ρ2 φ ↔ RamSat ρ ρ2 ψ) := by
  simp only [fIff, sat_fAnd, RamSat]
  tauto

theorem sat_fEx2 {Λ : Type} [DecidableEq Λ] (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop)
    (α : Λ) (φ : Form Λ) :
    RamSat ρ ρ2 (fEx2 α φ) ↔ ∃ X, RamSat ρ (shift2 ρ2 α 0 X) φ := by
  simp only [fEx2, fNot, RamSat]
  constructor
  · intro h
    by_contra hc
    exact h (fun X hX => hc ⟨X, hX⟩)
  · rintro ⟨X, hX⟩ h
    exact h X hX

theorem sat_mem_var0 {Λ : Type} [DecidableEq Λ] (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop)
    (β : Λ) (X : Nat → Prop) (n : Nat) :
    RamSat (shift0 ρ 0 n) (shift2 ρ2 β 0 X) (Form.mem (Term.var 0) β 0) ↔ X n := by
  simp only [RamSat, evalTerm, shift2_at]
  simp [shift0]

-- Soundness

theorem finSound {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (hirr : ∀ x, ¬ lt x x) :
    ∀ {φ : Form Λ}, FinProof Λ lt φ →
      ∀ (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ ρ2 φ := by
  intro φ π
  induction π with
  | axK φ ψ => intro ρ ρ2 a _; exact a
  | axS φ ψ χ => intro ρ ρ2 h1 h2 h3; exact h1 h3 (h2 h3)
  | axDNE φ =>
    intro ρ ρ2 h
    by_contra hn
    exact h hn
  | axAll0Dist φ ψ => intro ρ ρ2 h1 h2 n; exact h1 n (h2 n)
  | axAll0Vac φ => intro ρ ρ2 h n; exact (sat_lift0 φ 0 ρ n ρ2).2 h
  | axAll0Inst φ t => intro ρ ρ2 h; exact (sat_subst0 φ 0 t ρ ρ2).2 (h _)
  | axAll2Dist α φ ψ => intro ρ ρ2 h1 h2 X; exact h1 X (h2 X)
  | axAll2Vac α φ => intro ρ ρ2 h X; exact (sat_lift2 φ α 0 ρ ρ2 X).2 h
  | axAll2Inst α φ v => intro ρ ρ2 h; exact (sat_subst2 φ α 0 v ρ ρ2).2 (h _)
  | axEqRefl t => intro ρ ρ2; exact rfl
  | axEqSymm t₁ t₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ = evalTerm ρ t₂ → evalTerm ρ t₂ = evalTerm ρ t₁
    exact Eq.symm
  | axEqTrans t₁ t₂ t₃ =>
    intro ρ ρ2
    show evalTerm ρ t₁ = evalTerm ρ t₂ → evalTerm ρ t₂ = evalTerm ρ t₃ →
      evalTerm ρ t₁ = evalTerm ρ t₃
    exact Eq.trans
  | axEqCongSucc t₁ t₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ = evalTerm ρ t₂ → evalTerm ρ t₁ + 1 = evalTerm ρ t₂ + 1
    intro h; rw [h]
  | axEqCongAdd t₁ t₂ u₁ u₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ = evalTerm ρ t₂ → evalTerm ρ u₁ = evalTerm ρ u₂ →
      evalTerm ρ t₁ + evalTerm ρ u₁ = evalTerm ρ t₂ + evalTerm ρ u₂
    intro h1 h2; rw [h1, h2]
  | axEqCongMul t₁ t₂ u₁ u₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ = evalTerm ρ t₂ → evalTerm ρ u₁ = evalTerm ρ u₂ →
      evalTerm ρ t₁ * evalTerm ρ u₁ = evalTerm ρ t₂ * evalTerm ρ u₂
    intro h1 h2; rw [h1, h2]
  | axEqCongMem t₁ t₂ α X =>
    intro ρ ρ2
    show evalTerm ρ t₁ = evalTerm ρ t₂ → ρ2 α X (evalTerm ρ t₁) → ρ2 α X (evalTerm ρ t₂)
    intro h hm; rw [← h]; exact hm
  | axZeroNeSucc t =>
    intro ρ ρ2
    show 0 = evalTerm ρ t + 1 → False
    intro h; omega
  | axSuccInj t₁ t₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ + 1 = evalTerm ρ t₂ + 1 → evalTerm ρ t₁ = evalTerm ρ t₂
    intro h; omega
  | axAddZero t =>
    intro ρ ρ2
    show evalTerm ρ t + 0 = evalTerm ρ t
    omega
  | axAddSucc t₁ t₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ + (evalTerm ρ t₂ + 1) = evalTerm ρ t₁ + evalTerm ρ t₂ + 1
    omega
  | axMulZero t =>
    intro ρ ρ2
    show evalTerm ρ t * 0 = 0
    simp
  | axMulSucc t₁ t₂ =>
    intro ρ ρ2
    show evalTerm ρ t₁ * (evalTerm ρ t₂ + 1) = evalTerm ρ t₁ * evalTerm ρ t₂ + evalTerm ρ t₁
    ring
  | axInd φ =>
    intro ρ ρ2
    show RamSat ρ ρ2 (substForm0 0 Term.zero φ) →
      (∀ n, RamSat (shift0 ρ 0 n) ρ2 φ →
        RamSat (shift0 ρ 0 n) ρ2 (substForm0 0 (Term.succ (Term.var 0)) (liftForm0 1 φ))) →
      ∀ n, RamSat (shift0 ρ 0 n) ρ2 φ
    intro h0 hs n
    induction n with
    | zero => exact (sat_subst0 φ 0 Term.zero ρ ρ2).1 h0
    | succ n ihn =>
      have h1 := (sat_subst0 _ 0 _ _ ρ2).1 (hs n ihn)
      have e : evalTerm (shift0 ρ 0 n) (Term.succ (Term.var 0)) = n + 1 := by
        simp [evalTerm, shift0]
      rw [e, shift0_comm] at h1
      exact (sat_lift0 φ 1 (shift0 ρ 0 (n + 1)) n ρ2).1 h1
  | axComp β φ hβ =>
    intro ρ ρ2
    rw [sat_fEx2]
    refine ⟨fun m => RamSat (shift0 ρ 0 m) ρ2 φ, ?_⟩
    show ∀ n, RamSat (shift0 ρ 0 n) (shift2 ρ2 β 0 (fun m => RamSat (shift0 ρ 0 m) ρ2 φ))
      (fIff (Form.mem (Term.var 0) β 0) φ)
    intro n
    rw [sat_fIff, sat_mem_var0]
    have hag : ∀ α, lt α β →
        shift2 ρ2 β 0 (fun m => RamSat (shift0 ρ 0 m) ρ2 φ) α = ρ2 α := by
      intro α hα
      have hne : α ≠ β := fun e => by subst e; exact hirr _ hα
      funext k
      exact shift2_ne hne ρ2 0 _ k
    exact (sat_agree lt β φ (shift0 ρ 0 n)
      (shift2 ρ2 β 0 (fun m => RamSat (shift0 ρ 0 m) ρ2 φ)) ρ2 hβ hag).symm
  | mp _ _ ih₁ ih₂ => intro ρ ρ2; exact ih₁ ρ ρ2 (ih₂ ρ ρ2)
  | gen0 _ ih => intro ρ ρ2 n; exact ih _ _
  | gen2 α _ ih => intro ρ ρ2 X; exact ih _ _

theorem omegaSound {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (hirr : ∀ x, ¬ lt x x) :
    ∀ {φ : Form Λ}, OmegaProof Λ lt φ →
      ∀ (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ ρ2 φ := by
  intro φ π
  induction π with
  | ofFin p => exact finSound lt hirr p
  | mp _ _ ih₁ ih₂ => intro ρ ρ2; exact ih₁ ρ ρ2 (ih₂ ρ ρ2)
  | gen0 _ ih => intro ρ ρ2 n; exact ih _ _
  | gen2 α _ ih => intro ρ ρ2 X; exact ih _ _
  | omegaRule φ f ih =>
    intro ρ ρ2 n
    have h := (sat_subst0 φ 0 (numeral n) ρ ρ2).1 (ih n ρ ρ2)
    rw [evalTerm_numeral] at h
    exact h

theorem sat_liftArith {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (φ : ArithForm) :
    ∀ ρ : Nat → Nat, RamSat ρ ρ2 (liftArith φ) ↔ evalArith ρ φ := by
  induction φ with
  | bot => intro ρ; exact Iff.rfl
  | eq0 t₁ t₂ => intro ρ; exact Iff.rfl
  | imp φ ψ ih₁ ih₂ => intro ρ; simp only [liftArith, RamSat, evalArith, ih₁, ih₂]
  | all0 φ ih =>
    intro ρ
    simp only [liftArith, RamSat, evalArith]
    exact forall_congr' fun n => by rw [ih, shift0_zero_eq]

-- Arithmetic formulas: substitution, size, closedness

def substA (c : Nat) (u : Term) : ArithForm → ArithForm
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 (substTerm c u t₁) (substTerm c u t₂)
  | .imp φ ψ => .imp (substA c u φ) (substA c u ψ)
  | .all0 φ => .all0 (substA (c + 1) (liftTerm 0 u) φ)

theorem lift_substA {Λ : Type} (φ : ArithForm) : ∀ (c : Nat) (u : Term),
    (liftArith (substA c u φ) : Form Λ) = substForm0 c u (liftArith φ) := by
  induction φ with
  | bot => intro c u; rfl
  | eq0 t₁ t₂ => intro c u; rfl
  | imp φ ψ ih₁ ih₂ => intro c u; simp only [substA, liftArith, substForm0, ih₁, ih₂]
  | all0 φ ih => intro c u; simp only [substA, liftArith, substForm0, ih]

def sizeA : ArithForm → Nat
  | .bot => 0
  | .eq0 _ _ => 0
  | .imp φ ψ => sizeA φ + sizeA ψ + 1
  | .all0 φ => sizeA φ + 1

theorem sizeA_substA (φ : ArithForm) : ∀ (c : Nat) (u : Term),
    sizeA (substA c u φ) = sizeA φ := by
  induction φ with
  | bot => intro c u; rfl
  | eq0 t₁ t₂ => intro c u; rfl
  | imp φ ψ ih₁ ih₂ => intro c u; simp only [substA, sizeA, ih₁, ih₂]
  | all0 φ ih => intro c u; simp only [substA, sizeA, ih]

theorem closed_liftTerm (t : Term) : ∀ (b c : Nat), TermClosedBelow b t →
    TermClosedBelow (b + 1) (liftTerm c t) := by
  induction t with
  | zero => intro b c _; exact True.intro
  | var n =>
    intro b c h
    have h' : n < b := h
    simp only [liftTerm]
    split_ifs <;> simp only [TermClosedBelow] <;> omega
  | succ t ih => intro b c h; exact ih b c h
  | add t₁ t₂ ih₁ ih₂ =>
    intro b c h
    exact And.intro (ih₁ b c (And.left h)) (ih₂ b c (And.right h))
  | mul t₁ t₂ ih₁ ih₂ =>
    intro b c h
    exact And.intro (ih₁ b c (And.left h)) (ih₂ b c (And.right h))

theorem closed_substTerm (t : Term) : ∀ (b c : Nat) (u : Term), c ≤ b → TermClosedBelow b u →
    TermClosedBelow (b + 1) t → TermClosedBelow b (substTerm c u t) := by
  induction t with
  | zero => intro b c u _ _ _; exact True.intro
  | var n =>
    intro b c u hc hu h
    have h' : n < b + 1 := h
    simp only [substTerm]
    split_ifs with h1 h2
    · show n < b
      omega
    · exact hu
    · show n - 1 < b
      omega
  | succ t ih => intro b c u hc hu h; exact ih b c u hc hu h
  | add t₁ t₂ ih₁ ih₂ =>
    intro b c u hc hu h
    exact And.intro (ih₁ b c u hc hu (And.left h)) (ih₂ b c u hc hu (And.right h))
  | mul t₁ t₂ ih₁ ih₂ =>
    intro b c u hc hu h
    exact And.intro (ih₁ b c u hc hu (And.left h)) (ih₂ b c u hc hu (And.right h))

theorem closed_substA (φ : ArithForm) : ∀ (b c : Nat) (u : Term), c ≤ b →
    TermClosedBelow b u → ArithClosedBelow (b + 1) φ → ArithClosedBelow b (substA c u φ) := by
  induction φ with
  | bot => intro b c u _ _ _; exact True.intro
  | eq0 t₁ t₂ =>
    intro b c u hc hu h
    exact And.intro (closed_substTerm t₁ b c u hc hu (And.left h))
      (closed_substTerm t₂ b c u hc hu (And.right h))
  | imp φ ψ ih₁ ih₂ =>
    intro b c u hc hu h
    exact And.intro (ih₁ b c u hc hu (And.left h)) (ih₂ b c u hc hu (And.right h))
  | all0 φ ih =>
    intro b c u hc hu h
    exact ih (b + 1) (c + 1) (liftTerm 0 u) (by omega) (closed_liftTerm u b 0 hu) h

theorem closed_numeral (b n : Nat) : TermClosedBelow b (numeral n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ih

theorem eval_substA (ρ : Nat → Nat) (c : Nat) (u : Term) (φ : ArithForm) :
    evalArith ρ (substA c u φ) ↔ evalArith (shift0 ρ c (evalTerm ρ u)) φ := by
  rw [← sat_liftArith (Λ := Unit) (fun _ _ _ => True) (substA c u φ) ρ, lift_substA,
    sat_subst0, sat_liftArith]

-- Derivations in the omega system

section Hilbert

variable {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}

theorem P_fin {φ : Form Λ} (p : FinProof Λ lt φ) : Nonempty (OmegaProof Λ lt φ) :=
  ⟨OmegaProof.ofFin p⟩

theorem P_mp {φ ψ : Form Λ} (h₁ : Nonempty (OmegaProof Λ lt (Form.imp φ ψ)))
    (h₂ : Nonempty (OmegaProof Λ lt φ)) : Nonempty (OmegaProof Λ lt ψ) := by
  obtain ⟨p⟩ := h₁
  obtain ⟨q⟩ := h₂
  exact ⟨OmegaProof.mp p q⟩

theorem P_omega {φ : Form Λ}
    (h : ∀ n, Nonempty (OmegaProof Λ lt (substForm0 0 (numeral n) φ))) :
    Nonempty (OmegaProof Λ lt (Form.all0 φ)) :=
  ⟨OmegaProof.omegaRule φ (fun n => Classical.choice (h n))⟩

theorem P_K (φ ψ : Form Λ) : Nonempty (OmegaProof Λ lt (Form.imp φ (Form.imp ψ φ))) :=
  P_fin (FinProof.axK φ ψ)

theorem P_S (φ ψ χ : Form Λ) : Nonempty (OmegaProof Λ lt
    (Form.imp (Form.imp φ (Form.imp ψ χ)) (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))) :=
  P_fin (FinProof.axS φ ψ χ)

theorem P_imp_self (φ : Form Λ) : Nonempty (OmegaProof Λ lt (Form.imp φ φ)) :=
  P_mp (P_mp (P_S φ (Form.imp φ φ) φ) (P_K φ (Form.imp φ φ))) (P_K φ φ)

theorem P_imp_trans {A B C : Form Λ} (h₁ : Nonempty (OmegaProof Λ lt (Form.imp A B)))
    (h₂ : Nonempty (OmegaProof Λ lt (Form.imp B C))) :
    Nonempty (OmegaProof Λ lt (Form.imp A C)) :=
  P_mp (P_mp (P_S A B C) (P_mp (P_K (Form.imp B C) A) h₂)) h₁

theorem P_imp_mp_right {A B C : Form Λ} (h₁ : Nonempty (OmegaProof Λ lt (Form.imp A (Form.imp B C))))
    (h₂ : Nonempty (OmegaProof Λ lt B)) : Nonempty (OmegaProof Λ lt (Form.imp A C)) :=
  P_mp (P_mp (P_S A B C) h₁) (P_mp (P_K B A) h₂)

theorem P_weaken {A B : Form Λ} (h : Nonempty (OmegaProof Λ lt B)) :
    Nonempty (OmegaProof Λ lt (Form.imp A B)) :=
  P_mp (P_K B A) h

theorem P_efq (A : Form Λ) : Nonempty (OmegaProof Λ lt (Form.imp Form.bot A)) :=
  P_imp_trans (P_K Form.bot (fNot A)) (P_fin (FinProof.axDNE A))

theorem P_imp_of_not {A B : Form Λ} (h : Nonempty (OmegaProof Λ lt (fNot A))) :
    Nonempty (OmegaProof Λ lt (Form.imp A B)) :=
  P_imp_trans h (P_efq B)

theorem P_not_imp {A B : Form Λ} (hA : Nonempty (OmegaProof Λ lt A))
    (hB : Nonempty (OmegaProof Λ lt (fNot B))) :
    Nonempty (OmegaProof Λ lt (fNot (Form.imp A B))) :=
  P_imp_trans (P_imp_mp_right (P_imp_self (Form.imp A B)) hA) hB

theorem P_refl (a : Term) : Nonempty (OmegaProof Λ lt (Form.eq0 a a)) :=
  P_fin (FinProof.axEqRefl a)

theorem P_symm {a b : Term} (h : Nonempty (OmegaProof Λ lt (Form.eq0 a b))) :
    Nonempty (OmegaProof Λ lt (Form.eq0 b a)) :=
  P_mp (P_fin (FinProof.axEqSymm a b)) h

theorem P_trans {a b c : Term} (h₁ : Nonempty (OmegaProof Λ lt (Form.eq0 a b)))
    (h₂ : Nonempty (OmegaProof Λ lt (Form.eq0 b c))) :
    Nonempty (OmegaProof Λ lt (Form.eq0 a c)) :=
  P_mp (P_mp (P_fin (FinProof.axEqTrans a b c)) h₁) h₂

theorem P_succ {a b : Term} (h : Nonempty (OmegaProof Λ lt (Form.eq0 a b))) :
    Nonempty (OmegaProof Λ lt (Form.eq0 (Term.succ a) (Term.succ b))) :=
  P_mp (P_fin (FinProof.axEqCongSucc a b)) h

theorem P_add {a b c d : Term} (h₁ : Nonempty (OmegaProof Λ lt (Form.eq0 a b)))
    (h₂ : Nonempty (OmegaProof Λ lt (Form.eq0 c d))) :
    Nonempty (OmegaProof Λ lt (Form.eq0 (Term.add a c) (Term.add b d))) :=
  P_mp (P_mp (P_fin (FinProof.axEqCongAdd a b c d)) h₁) h₂

theorem P_mul {a b c d : Term} (h₁ : Nonempty (OmegaProof Λ lt (Form.eq0 a b)))
    (h₂ : Nonempty (OmegaProof Λ lt (Form.eq0 c d))) :
    Nonempty (OmegaProof Λ lt (Form.eq0 (Term.mul a c) (Term.mul b d))) :=
  P_mp (P_mp (P_fin (FinProof.axEqCongMul a b c d)) h₁) h₂

theorem P_add_num (a : Nat) : ∀ b : Nat,
    Nonempty (OmegaProof Λ lt (Form.eq0 (Term.add (numeral a) (numeral b)) (numeral (a + b))))
  | 0 => P_fin (FinProof.axAddZero (numeral a))
  | b + 1 => P_trans (P_fin (FinProof.axAddSucc (numeral a) (numeral b))) (P_succ (P_add_num a b))

theorem P_mul_num (a : Nat) : ∀ b : Nat,
    Nonempty (OmegaProof Λ lt (Form.eq0 (Term.mul (numeral a) (numeral b)) (numeral (a * b))))
  | 0 => P_fin (FinProof.axMulZero (numeral a))
  | b + 1 => P_trans (P_fin (FinProof.axMulSucc (numeral a) (numeral b)))
      (P_trans (P_add (P_mul_num a b) (P_refl (numeral a))) (P_add_num (a * b) a))

theorem P_term (ρ : Nat → Nat) : ∀ t : Term, TermClosedBelow 0 t →
    Nonempty (OmegaProof Λ lt (Form.eq0 t (numeral (evalTerm ρ t))))
  | .zero, _ => P_refl _
  | .var n, h => absurd h (Nat.not_lt_zero n)
  | .succ t, h => P_succ (P_term ρ t h)
  | .add t₁ t₂, h => P_trans (P_add (P_term ρ t₁ (And.left h)) (P_term ρ t₂ (And.right h)))
      (P_add_num _ _)
  | .mul t₁ t₂, h => P_trans (P_mul (P_term ρ t₁ (And.left h)) (P_term ρ t₂ (And.right h)))
      (P_mul_num _ _)

theorem P_num_ne : ∀ a b : Nat, a ≠ b →
    Nonempty (OmegaProof Λ lt (fNot (Form.eq0 (numeral a) (numeral b))))
  | 0, 0, h => absurd rfl h
  | 0, b + 1, _ => P_fin (FinProof.axZeroNeSucc (numeral b))
  | a + 1, 0, _ => P_imp_trans (P_fin (FinProof.axEqSymm (Term.succ (numeral a)) Term.zero))
      (P_fin (FinProof.axZeroNeSucc (numeral a)))
  | a + 1, b + 1, h => P_imp_trans (P_fin (FinProof.axSuccInj (numeral a) (numeral b)))
      (P_num_ne a b (by omega))

theorem P_eq_false {t₁ t₂ : Term} {a b : Nat}
    (e₁ : Nonempty (OmegaProof Λ lt (Form.eq0 t₁ (numeral a))))
    (e₂ : Nonempty (OmegaProof Λ lt (Form.eq0 t₂ (numeral b)))) (h : a ≠ b) :
    Nonempty (OmegaProof Λ lt (fNot (Form.eq0 t₁ t₂))) := by
  have s1 : Nonempty (OmegaProof Λ lt (Form.imp (Form.eq0 t₁ t₂) (Form.eq0 (numeral a) t₂))) :=
    P_mp (P_fin (FinProof.axEqTrans (numeral a) t₁ t₂)) (P_symm e₁)
  have s2 : Nonempty (OmegaProof Λ lt
      (Form.imp (Form.eq0 (numeral a) t₂) (Form.eq0 (numeral a) (numeral b)))) :=
    P_imp_mp_right (P_fin (FinProof.axEqTrans (numeral a) t₂ (numeral b))) e₂
  exact P_imp_trans (P_imp_trans s1 s2) (P_num_ne a b h)

theorem arith_complete (s : Nat) : ∀ φ : ArithForm, sizeA φ < s → ClosedArith φ →
    (evalArith (fun _ => 0) φ → Nonempty (OmegaProof Λ lt (liftArith φ))) ∧
    (¬ evalArith (fun _ => 0) φ → Nonempty (OmegaProof Λ lt (fNot (liftArith φ)))) := by
  induction s with
  | zero => intro φ hs; exact absurd hs (Nat.not_lt_zero _)
  | succ s ih =>
    intro φ hs hcl
    cases φ with
    | bot => exact ⟨fun h => False.elim h, fun _ => P_imp_self _⟩
    | eq0 t₁ t₂ =>
      have hcl' : TermClosedBelow 0 t₁ ∧ TermClosedBelow 0 t₂ := hcl
      have e₁ := P_term (Λ := Λ) (lt := lt) (fun _ => 0) t₁ hcl'.1
      have e₂ := P_term (Λ := Λ) (lt := lt) (fun _ => 0) t₂ hcl'.2
      constructor
      · intro h
        have h' : evalTerm (fun _ => 0) t₁ = evalTerm (fun _ => 0) t₂ := h
        rw [h'] at e₁
        exact P_trans e₁ (P_symm e₂)
      · intro h
        exact P_eq_false e₁ e₂ h
    | imp φ ψ =>
      have hs' : sizeA φ + sizeA ψ + 1 < s + 1 := hs
      have hcl' : ClosedArith φ ∧ ClosedArith ψ := hcl
      obtain ⟨tφ, fφ⟩ := ih φ (by omega) hcl'.1
      obtain ⟨tψ, fψ⟩ := ih ψ (by omega) hcl'.2
      constructor
      · intro h
        have h' : evalArith (fun _ => 0) φ → evalArith (fun _ => 0) ψ := h
        by_cases hφ : evalArith (fun _ => 0) φ
        · exact P_weaken (tψ (h' hφ))
        · exact P_imp_of_not (fφ hφ)
      · intro h
        have h' : ¬ (evalArith (fun _ => 0) φ → evalArith (fun _ => 0) ψ) := h
        have hφ : evalArith (fun _ => 0) φ := by
          by_contra hc
          exact h' (fun x => absurd x hc)
        have hψ : ¬ evalArith (fun _ => 0) ψ := fun x => h' (fun _ => x)
        exact P_not_imp (tφ hφ) (fψ hψ)
    | all0 φ =>
      have hs' : sizeA φ + 1 < s + 1 := hs
      have hc : ArithClosedBelow 1 φ := hcl
      have hn : ∀ n, ClosedArith (substA 0 (numeral n) φ) := fun n =>
        closed_substA φ 0 0 (numeral n) le_rfl (closed_numeral 0 n) hc
      have hsz : ∀ n, sizeA (substA 0 (numeral n) φ) < s := fun n => by
        rw [sizeA_substA]; omega
      have hev : ∀ n, evalArith (fun _ => 0) (substA 0 (numeral n) φ) ↔
          evalArith (fun k => if k = 0 then n else 0) φ := by
        intro n
        rw [eval_substA, evalTerm_numeral, shift0_zero_eq]
      constructor
      · intro htrue
        have htrue' : ∀ n, evalArith (fun k => if k = 0 then n else 0) φ := htrue
        apply P_omega
        intro n
        rw [← lift_substA]
        exact (ih _ (hsz n) (hn n)).1 ((hev n).2 (htrue' n))
      · intro hfalse
        have hfalse' : ¬ ∀ n, evalArith (fun k => if k = 0 then n else 0) φ := hfalse
        obtain ⟨n, hn'⟩ := not_forall.1 hfalse'
        have h1 := (ih _ (hsz n) (hn n)).2 (fun h => hn' ((hev n).1 h))
        rw [lift_substA] at h1
        exact P_imp_trans (P_fin (FinProof.axAll0Inst (liftArith φ) (numeral n))) h1

end Hilbert

-- Level compression

def mapF {Λ : Type} (f : Λ → Nat) : Form Λ → Form Nat
  | .bot => .bot
  | .eq0 t₁ t₂ => .eq0 t₁ t₂
  | .mem t α X => .mem t (f α) X
  | .imp φ ψ => .imp (mapF f φ) (mapF f ψ)
  | .all0 φ => .all0 (mapF f φ)
  | .all2 α φ => .all2 (f α) (mapF f φ)

theorem mapF_liftArith {Λ : Type} (f : Λ → Nat) (φ : ArithForm) :
    mapF f (liftArith φ) = liftArith φ := by
  induction φ with
  | bot => rfl
  | eq0 t₁ t₂ => rfl
  | imp φ ψ ih₁ ih₂ => simp only [liftArith, mapF, ih₁, ih₂]
  | all0 φ ih => simp only [liftArith, mapF, ih]

theorem mapF_liftForm0 {Λ : Type} (f : Λ → Nat) (φ : Form Λ) :
    ∀ c, mapF f (liftForm0 c φ) = liftForm0 c (mapF f φ) := by
  induction φ with
  | bot => intro c; rfl
  | eq0 t₁ t₂ => intro c; rfl
  | mem t α X => intro c; rfl
  | imp φ ψ ih₁ ih₂ => intro c; simp only [liftForm0, mapF, ih₁, ih₂]
  | all0 φ ih => intro c; simp only [liftForm0, mapF, ih]
  | all2 α φ ih => intro c; simp only [liftForm0, mapF, ih]

theorem mapF_substForm0 {Λ : Type} (f : Λ → Nat) (φ : Form Λ) :
    ∀ c u, mapF f (substForm0 c u φ) = substForm0 c u (mapF f φ) := by
  induction φ with
  | bot => intro c u; rfl
  | eq0 t₁ t₂ => intro c u; rfl
  | mem t α X => intro c u; rfl
  | imp φ ψ ih₁ ih₂ => intro c u; simp only [substForm0, mapF, ih₁, ih₂]
  | all0 φ ih => intro c u; simp only [substForm0, mapF, ih]
  | all2 α φ ih => intro c u; simp only [substForm0, mapF, ih]

theorem mapF_liftForm2 {Λ : Type} [DecidableEq Λ] (f : Λ → Nat) (β : Λ) (φ : Form Λ) :
    (∀ α ∈ formLevels φ, f α = f β → α = β) →
    ∀ c, mapF f (liftForm2 β c φ) = liftForm2 (f β) c (mapF f φ) := by
  induction φ with
  | bot => intro _ c; rfl
  | eq0 t₁ t₂ => intro _ c; rfl
  | mem t α X =>
    intro hinj c
    have h := hinj α (by simp [formLevels])
    by_cases hab : α = β
    · have hf : f α = f β := by rw [hab]
      simp only [liftForm2, mapF, if_pos hab, if_pos hf]
    · have hf : f α ≠ f β := fun e => hab (h e)
      simp only [liftForm2, mapF, if_neg hab, if_neg hf]
  | imp φ ψ ih₁ ih₂ =>
    intro hinj c
    have h₁ := ih₁ (fun α hα => hinj α (by simp [formLevels, hα]))
    have h₂ := ih₂ (fun α hα => hinj α (by simp [formLevels, hα]))
    simp only [liftForm2, mapF, h₁, h₂]
  | all0 φ ih =>
    intro hinj c
    have h₁ := ih hinj
    simp only [liftForm2, mapF, h₁]
  | all2 γ φ ih =>
    intro hinj c
    have hγ := hinj γ (by simp [formLevels])
    have h₁ := ih (fun α hα => hinj α (by simp [formLevels, hα]))
    by_cases hgb : γ = β
    · have hf : f γ = f β := by rw [hgb]
      simp only [liftForm2, mapF, if_pos hgb, if_pos hf, h₁]
    · have hf : f γ ≠ f β := fun e => hgb (hγ e)
      simp only [liftForm2, mapF, if_neg hgb, if_neg hf, h₁]

theorem mapF_substForm2 {Λ : Type} [DecidableEq Λ] (f : Λ → Nat) (β : Λ) (φ : Form Λ) :
    (∀ α ∈ formLevels φ, f α = f β → α = β) →
    ∀ c v, mapF f (substForm2 β c v φ) = substForm2 (f β) c v (mapF f φ) := by
  induction φ with
  | bot => intro _ c v; rfl
  | eq0 t₁ t₂ => intro _ c v; rfl
  | mem t α X =>
    intro hinj c v
    have h := hinj α (by simp [formLevels])
    by_cases hab : α = β
    · have hf : f α = f β := by rw [hab]
      simp only [substForm2, mapF, if_pos hab, if_pos hf]
    · have hf : f α ≠ f β := fun e => hab (h e)
      simp only [substForm2, mapF, if_neg hab, if_neg hf]
  | imp φ ψ ih₁ ih₂ =>
    intro hinj c v
    have h₁ := ih₁ (fun α hα => hinj α (by simp [formLevels, hα]))
    have h₂ := ih₂ (fun α hα => hinj α (by simp [formLevels, hα]))
    simp only [substForm2, mapF, h₁, h₂]
  | all0 φ ih =>
    intro hinj c v
    have h₁ := ih hinj
    simp only [substForm2, mapF, h₁]
  | all2 γ φ ih =>
    intro hinj c v
    have hγ := hinj γ (by simp [formLevels])
    have h₁ := ih (fun α hα => hinj α (by simp [formLevels, hα]))
    by_cases hgb : γ = β
    · have hf : f γ = f β := by rw [hgb]
      simp only [substForm2, mapF, if_pos hgb, if_pos hf, h₁]
    · have hf : f γ ≠ f β := fun e => hgb (hγ e)
      simp only [substForm2, mapF, if_neg hgb, if_neg hf, h₁]

theorem mapF_levelsBelow {Λ : Type} (lt : Λ → Λ → Prop) (f : Λ → Nat) (β : Λ) (φ : Form Λ) :
    (∀ α ∈ formLevels φ, lt α β → f α < f β) → LevelsBelow lt β φ →
    LevelsBelow (fun x y : Nat => x < y) (f β) (mapF f φ) := by
  induction φ with
  | bot => intro _ _; exact True.intro
  | eq0 t₁ t₂ => intro _ _; exact True.intro
  | mem t α X => intro hm hL; exact hm α (by simp [formLevels]) hL
  | imp φ ψ ih₁ ih₂ =>
    intro hm hL
    exact And.intro (ih₁ (fun α hα => hm α (by simp [formLevels, hα])) (And.left hL))
      (ih₂ (fun α hα => hm α (by simp [formLevels, hα])) (And.right hL))
  | all0 φ ih => intro hm hL; exact ih hm hL
  | all2 γ φ ih =>
    intro hm hL
    exact And.intro (hm γ (by simp [formLevels]) (And.left hL))
      (ih (fun α hα => hm α (by simp [formLevels, hα])) (And.right hL))

theorem translate {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (f : Λ → Nat) (S : Λ → Prop)
    (hinj : ∀ α β, S α → S β → f α = f β → α = β)
    (hmono : ∀ α β, S α → S β → lt α β → f α < f β) :
    ∀ {φ : Form Λ} (π : FinProof Λ lt φ), (∀ α ∈ proofLevels π, S α) →
      Nonempty (FinProof Nat (fun x y : Nat => x < y) (mapF f φ)) := by
  intro φ π
  induction π with
  | axK φ ψ => intro _; exact ⟨FinProof.axK (mapF f φ) (mapF f ψ)⟩
  | axS φ ψ χ => intro _; exact ⟨FinProof.axS (mapF f φ) (mapF f ψ) (mapF f χ)⟩
  | axDNE φ => intro _; exact ⟨FinProof.axDNE (mapF f φ)⟩
  | axAll0Dist φ ψ => intro _; exact ⟨FinProof.axAll0Dist (mapF f φ) (mapF f ψ)⟩
  | axAll0Vac φ =>
    intro _
    have p := FinProof.axAll0Vac (lt := fun x y : Nat => x < y) (mapF f φ)
    rw [← mapF_liftForm0] at p
    exact ⟨p⟩
  | axAll0Inst φ t =>
    intro _
    have p := FinProof.axAll0Inst (lt := fun x y : Nat => x < y) (mapF f φ) t
    rw [← mapF_substForm0] at p
    exact ⟨p⟩
  | axAll2Dist α φ ψ => intro _; exact ⟨FinProof.axAll2Dist (f α) (mapF f φ) (mapF f ψ)⟩
  | axAll2Vac α φ =>
    intro hS
    have hα : S α := hS α (by simp [proofLevels])
    have hφ : ∀ γ ∈ formLevels φ, f γ = f α → γ = α := fun γ hγ e =>
      hinj γ α (hS γ (by simp [proofLevels, hγ])) hα e
    have p := FinProof.axAll2Vac (lt := fun x y : Nat => x < y) (f α) (mapF f φ)
    rw [← mapF_liftForm2 f α φ hφ] at p
    exact ⟨p⟩
  | axAll2Inst α φ v =>
    intro hS
    have hα : S α := hS α (by simp [proofLevels])
    have hφ : ∀ γ ∈ formLevels φ, f γ = f α → γ = α := fun γ hγ e =>
      hinj γ α (hS γ (by simp [proofLevels, hγ])) hα e
    have p := FinProof.axAll2Inst (lt := fun x y : Nat => x < y) (f α) (mapF f φ) v
    rw [← mapF_substForm2 f α φ hφ] at p
    exact ⟨p⟩
  | axEqRefl t => intro _; exact ⟨FinProof.axEqRefl t⟩
  | axEqSymm t₁ t₂ => intro _; exact ⟨FinProof.axEqSymm t₁ t₂⟩
  | axEqTrans t₁ t₂ t₃ => intro _; exact ⟨FinProof.axEqTrans t₁ t₂ t₃⟩
  | axEqCongSucc t₁ t₂ => intro _; exact ⟨FinProof.axEqCongSucc t₁ t₂⟩
  | axEqCongAdd t₁ t₂ u₁ u₂ => intro _; exact ⟨FinProof.axEqCongAdd t₁ t₂ u₁ u₂⟩
  | axEqCongMul t₁ t₂ u₁ u₂ => intro _; exact ⟨FinProof.axEqCongMul t₁ t₂ u₁ u₂⟩
  | axEqCongMem t₁ t₂ α X => intro _; exact ⟨FinProof.axEqCongMem t₁ t₂ (f α) X⟩
  | axZeroNeSucc t => intro _; exact ⟨FinProof.axZeroNeSucc t⟩
  | axSuccInj t₁ t₂ => intro _; exact ⟨FinProof.axSuccInj t₁ t₂⟩
  | axAddZero t => intro _; exact ⟨FinProof.axAddZero t⟩
  | axAddSucc t₁ t₂ => intro _; exact ⟨FinProof.axAddSucc t₁ t₂⟩
  | axMulZero t => intro _; exact ⟨FinProof.axMulZero t⟩
  | axMulSucc t₁ t₂ => intro _; exact ⟨FinProof.axMulSucc t₁ t₂⟩
  | axInd φ =>
    intro _
    have p := FinProof.axInd (lt := fun x y : Nat => x < y) (mapF f φ)
    rw [← mapF_substForm0, ← mapF_liftForm0, ← mapF_substForm0] at p
    exact ⟨p⟩
  | axComp β φ hβ =>
    intro hS
    have hb : S β := hS β (by simp [proofLevels])
    have hm : ∀ γ ∈ formLevels φ, lt γ β → f γ < f β := fun γ hγ h =>
      hmono γ β (hS γ (by simp [proofLevels, hγ])) hb h
    exact ⟨FinProof.axComp (f β) (mapF f φ) (mapF_levelsBelow lt f β φ hm hβ)⟩
  | mp _ _ ih₁ ih₂ =>
    intro hS
    obtain ⟨p⟩ := ih₁ (fun α h => hS α (List.mem_append_left _ h))
    obtain ⟨q⟩ := ih₂ (fun α h => hS α (List.mem_append_right _ h))
    exact ⟨FinProof.mp p q⟩
  | gen0 _ ih =>
    intro hS
    obtain ⟨p⟩ := ih hS
    exact ⟨FinProof.gen0 p⟩
  | gen2 α _ ih =>
    intro hS
    obtain ⟨p⟩ := ih (fun γ h => hS γ (List.mem_cons_of_mem _ h))
    exact ⟨FinProof.gen2 (f α) p⟩

def rankOf {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt] (L : List Λ)
    (α : Λ) : Nat :=
  (L.toFinset.filter (fun γ => lt γ α)).card

theorem rankOf_lt {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z) (L : List Λ)
    (α β : Λ) (hα : α ∈ L) (h : lt α β) : rankOf lt L α < rankOf lt L β := by
  unfold rankOf
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨α, ?_, ?_⟩
    · rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hα, h⟩
    · rw [Finset.mem_filter]
      exact fun h' => hirr α h'.2
  · intro γ hγ
    rw [Finset.mem_filter] at hγ ⊢
    exact ⟨hγ.1, htrans γ α β hγ.2 h⟩

theorem rankOf_inj {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htri : ∀ x y, lt x y ∨ x = y ∨ lt y x) (L : List Λ)
    (α β : Λ) (hα : α ∈ L) (hβ : β ∈ L) (e : rankOf lt L α = rankOf lt L β) : α = β := by
  rcases htri α β with h | h | h
  · have := rankOf_lt lt hirr htrans L α β hα h
    omega
  · exact h
  · have := rankOf_lt lt hirr htrans L β α hβ h
    omega

theorem list_bound (l : List Nat) : ∃ N, ∀ k ∈ l, k < N := by
  induction l with
  | nil => exact ⟨0, fun k hk => by simp at hk⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨a + 1 + N, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with h | h
    · omega
    · have := hN k h
      omega

-- The five parts

theorem part1 (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt]
    (hord : IsStrictLinearOrder lt) (φ : ArithForm) (π : FinProof Λ lt (liftArith φ)) :
    ∃ (N : Nat) (π' : FinProof Nat (fun x y : Nat => x < y) (liftArith φ)),
      ∀ k, k ∈ proofLevels π' → k < N := by
  obtain ⟨hirr, htrans, htri⟩ := hord
  have hT := translate lt (rankOf lt (proofLevels π)) (fun α => α ∈ proofLevels π)
    (fun α β hα hβ e => rankOf_inj lt hirr htrans htri _ α β hα hβ e)
    (fun α β hα _ h => rankOf_lt lt hirr htrans _ α β hα h) π (fun α h => h)
  rw [mapF_liftArith] at hT
  obtain ⟨π'⟩ := hT
  obtain ⟨N, hN⟩ := list_bound (proofLevels π')
  exact ⟨N, π', hN⟩

theorem part2 (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) (hord : IsStrictLinearOrder lt)
    (φ : Form Λ) (π : OmegaProof Λ lt φ) (ρ : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop) :
    RamSat ρ ρ2 φ := by
  obtain ⟨hirr, _, _⟩ := hord
  exact omegaSound lt hirr π ρ ρ2

theorem part2b (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) (hord : IsStrictLinearOrder lt) :
    (OmegaProof Λ lt Form.bot → False) ∧ (FinProof Λ lt Form.bot → False) := by
  obtain ⟨hirr, _, _⟩ := hord
  exact ⟨fun π => omegaSound lt hirr π (fun _ => 0) (fun _ _ _ => True),
    fun π => omegaSound lt hirr (OmegaProof.ofFin π) (fun _ => 0) (fun _ _ _ => True)⟩

theorem part3 (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) (hord : IsStrictLinearOrder lt)
    (φ : ArithForm) (hφ : ClosedArith φ) :
    Nonempty (OmegaProof Λ lt (liftArith φ)) ↔ evalArith (fun _ => 0) φ := by
  obtain ⟨hirr, _, _⟩ := hord
  constructor
  · rintro ⟨π⟩
    exact (sat_liftArith (fun _ _ _ => True) φ (fun _ => 0)).1 (omegaSound lt hirr π _ _)
  · intro h
    exact (arith_complete (Λ := Λ) (lt := lt) (sizeA φ + 1) φ (Nat.lt_succ_self _) hφ).1 h

def branch (n : Nat) : FinProof Nat (fun x y : Nat => x < y) (Form.eq0 Term.zero Term.zero) :=
  FinProof.mp
    (FinProof.mp
      (FinProof.axK (Form.eq0 Term.zero Term.zero)
        (Form.imp (Form.mem Term.zero n 0) (Form.imp Form.bot (Form.mem Term.zero n 0))))
      (FinProof.axEqRefl Term.zero))
    (FinProof.axK (Form.mem Term.zero n 0) Form.bot)

theorem branch_uses (n : Nat) : n ∈ proofLevels (branch n) := by
  simp [branch, proofLevels, formLevels]

theorem part4 : ∃ (φ : Form Nat) (π : OmegaProof Nat (fun x y : Nat => x < y) φ),
    ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ UsesLevel k π := by
  refine ⟨_, OmegaProof.omegaRule (Form.eq0 Term.zero Term.zero)
    (fun n => OmegaProof.ofFin (branch n)), ?_⟩
  intro N
  refine ⟨N, le_rfl, ?_⟩
  simp only [UsesLevel]
  exact ⟨N, branch_uses N⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_152569.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Λ _ lt _ hord φ π
    exact Sol.part1 Λ lt hord φ π
  · intro Λ _ lt hord φ π ρ ρ2
    exact Sol.part2 Λ lt hord φ π ρ ρ2
  · intro Λ _ lt hord
    exact Sol.part2b Λ lt hord
  · intro Λ _ lt hord φ hφ
    exact Sol.part3 Λ lt hord φ hφ
  · exact Sol.part4
