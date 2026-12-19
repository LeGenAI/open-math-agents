import OMAStatements.S_mo_56728
import Mathlib

namespace Sol

open OMA.S_mo_56728

/-- `tailP R n b`: there is an `R`-path of `n` steps from `b` through non-looped vertices
ending at a non-looped sink. -/
def tailP {B : Type*} (R : B → B → Prop) : ℕ → B → Prop
  | 0, b => ¬ R b b ∧ ∀ c, ¬ R b c
  | n + 1, b => ∃ c, ¬ R c c ∧ R b c ∧ tailP R n c

theorem tailP_zero {B : Type*} (R : B → B → Prop) (b : B) :
    tailP R 0 b ↔ (¬ R b b ∧ ∀ c, ¬ R b c) := Iff.rfl

theorem tailP_succ {B : Type*} (R : B → B → Prop) (n : ℕ) (b : B) :
    tailP R (n + 1) b ↔ ∃ c, ¬ R c c ∧ R b c ∧ tailP R n c := Iff.rfl

theorem otherVar_ne : ∀ u : Fin 3, u ≠ otherVar u := by decide

theorem thirdVar_ne : ∀ u v : Fin 3, u ≠ thirdVar u v ∧ v ≠ thirdVar u v := by decide

theorem tail_eval {B : Type*} (R : B → B → Prop) :
    ∀ (n : ℕ) (u v : Fin 3), u ≠ v → ∀ ρ : Fin 3 → B,
      evalBin R ρ (tailFormula n u v) ↔ tailP R n (ρ u) := by
  intro n
  induction n with
  | zero =>
    intro u v huv ρ
    simp only [tailFormula, evalBin, tailP_zero, Function.update_self,
      Function.update_of_ne huv, not_exists]
  | succ n ih =>
    intro u v huv ρ
    simp only [tailFormula, evalBin, tailP_succ, Function.update_self,
      Function.update_of_ne huv]
    refine exists_congr fun a => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [ih v u (Ne.symm huv), Function.update_self]

theorem edge_eval {B : Type*} (R : B → B → Prop) (u v : Fin 3) (ρ : Fin 3 → B) :
    evalBin R ρ (edgeFormula u v) ↔ ∃ c, ¬ R c c ∧ R (ρ u) c ∧ R c (ρ v) := by
  obtain ⟨hu, hv⟩ := thirdVar_ne u v
  simp only [edgeFormula, evalBin, Function.update_self, Function.update_of_ne hu,
    Function.update_of_ne hv]

/-- Correctness of `transInner` relative to a map `f : A → B` onto the looped points. -/
theorem trans_eval {A B : Type*} (R : B → B → Prop) (E : A → A → Prop) (P : ℕ → A → Prop)
    (f : A → B)
    (h1 : ∀ b, R b b ↔ ∃ a, f a = b)
    (h2 : ∀ a a', E a a' ↔ ∃ c, ¬ R c c ∧ R (f a) c ∧ R c (f a'))
    (h3 : ∀ k a, P k a ↔ tailP R (k + 2) (f a)) :
    ∀ (φ : FO3BinUn) (ρ : Fin 3 → A),
      evalBin R (f ∘ ρ) (transInner φ) ↔ evalBinUn E P ρ φ := by
  intro φ
  induction φ with
  | rel u v =>
    intro ρ
    exact (edge_eval R u v (f ∘ ρ)).trans (h2 (ρ u) (ρ v)).symm
  | un k u =>
    intro ρ
    exact (tail_eval R (k + 2) u (otherVar u) (otherVar_ne u) (f ∘ ρ)).trans (h3 k (ρ u)).symm
  | not φ ih =>
    intro ρ
    exact not_congr (ih ρ)
  | and φ ψ ihφ ihψ =>
    intro ρ
    exact and_congr (ihφ ρ) (ihψ ρ)
  | ex v φ ih =>
    intro ρ
    simp only [transInner, evalBin, evalBinUn, Function.update_self]
    constructor
    · rintro ⟨b, hb, hφ⟩
      obtain ⟨a, rfl⟩ := (h1 b).1 hb
      refine ⟨a, (ih _).1 ?_⟩
      rw [Function.comp_update f ρ v a]
      exact hφ
    · rintro ⟨a, ha⟩
      refine ⟨f a, (h1 (f a)).2 ⟨a, rfl⟩, ?_⟩
      rw [← Function.comp_update f ρ v a]
      exact (ih _).2 ha

/-- An upper bound for `k + 2` over the unary predicates `P_k` occurring in a formula. -/
def bnd : FO3BinUn → ℕ
  | .rel _ _ => 0
  | .un k _ => k + 2
  | .not φ => bnd φ
  | .and φ ψ => max (bnd φ) (bnd ψ)
  | .ex _ φ => bnd φ

theorem trunc_eval {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    ∀ φ : FO3BinUn, bnd φ ≤ N → ∀ ρ : Fin 3 → A,
      evalBinUn E (fun k a => k + 1 < N ∧ P k a) ρ φ ↔ evalBinUn E P ρ φ := by
  intro φ
  induction φ with
  | rel u v =>
    intro _ ρ
    exact Iff.rfl
  | un k u =>
    intro h ρ
    have hk : k + 2 ≤ N := h
    exact ⟨fun h' => And.right h', fun h' => And.intro (by omega) h'⟩
  | not φ ih =>
    intro h ρ
    exact not_congr (ih h ρ)
  | and φ ψ ihφ ihψ =>
    intro h ρ
    have h' : max (bnd φ) (bnd ψ) ≤ N := h
    exact and_congr (ihφ (le_trans (le_max_left _ _) h') ρ)
      (ihψ (le_trans (le_max_right _ _) h') ρ)
  | ex v φ ih =>
    intro h ρ
    exact exists_congr fun a => ih h _

/-- The binary relation of the model built from `(A, E, P)`: the points `inl a` are
self-looped, `inr (inl (a, b))` is a witness for `E a b`, and the points `inr (inr j)`
form a descending chain used for the unary predicates. -/
def mR {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    A ⊕ (A × A) ⊕ Fin N → A ⊕ (A × A) ⊕ Fin N → Prop
  | .inl a, .inl a' => a = a'
  | .inl a, .inr (.inl p) => a = p.1 ∧ E p.1 p.2
  | .inl a, .inr (.inr j) => 1 ≤ j.val ∧ P (j.val - 1) a
  | .inr (.inl p), .inl a => p.2 = a
  | .inr (.inl _), .inr _ => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inr _), .inr (.inl _) => False
  | .inr (.inr j), .inr (.inr j') => j.val = j'.val + 1

theorem mR_loop {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ)
    (b : A ⊕ (A × A) ⊕ Fin N) : mR E P N b b ↔ ∃ a, Sum.inl a = b := by
  rcases b with a | p | j
  · exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  · refine ⟨fun h => False.elim h, ?_⟩
    rintro ⟨a, ha⟩
    cases ha
  · refine ⟨fun h => ?_, ?_⟩
    · have h' : j.val = j.val + 1 := h
      omega
    · rintro ⟨a, ha⟩
      cases ha

theorem mR_edge {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (a a' : A) :
    E a a' ↔ ∃ c, ¬ mR E P N c c ∧ mR E P N (Sum.inl a) c ∧ mR E P N c (Sum.inl a') := by
  constructor
  · intro h
    exact ⟨Sum.inr (Sum.inl (a, a')), fun h' => h', And.intro rfl h, rfl⟩
  · rintro ⟨c, hc, hac, hca⟩
    rcases c with b | p | j
    · exact (hc rfl).elim
    · have h1 : a = p.1 ∧ E p.1 p.2 := hac
      have h2 : p.2 = a' := hca
      rw [h1.1, ← h2]
      exact h1.2
    · exact False.elim hca

theorem mR_chain {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    ∀ (n : ℕ) (j : Fin N), tailP (mR E P N) n (Sum.inr (Sum.inr j)) ↔ j.val = n := by
  intro n
  induction n with
  | zero =>
    intro j
    have hjN := j.isLt
    rw [tailP_zero]
    constructor
    · rintro ⟨_, hs⟩
      by_contra hj
      exact hs (Sum.inr (Sum.inr ⟨j.val - 1, by omega⟩)) (show j.val = j.val - 1 + 1 by omega)
    · intro hj
      refine ⟨fun h => ?_, fun c hc => ?_⟩
      · have h' : j.val = j.val + 1 := h
        omega
      · rcases c with b | p | j'
        · exact hc
        · exact hc
        · have h' : j.val = j'.val + 1 := hc
          omega
  | succ n ih =>
    intro j
    have hjN := j.isLt
    rw [tailP_succ]
    constructor
    · rintro ⟨c, _, hjc, hT⟩
      rcases c with b | p | j'
      · exact False.elim hjc
      · exact False.elim hjc
      · have h1 : j.val = j'.val + 1 := hjc
        have h2 := (ih j').1 hT
        omega
    · intro hj
      refine ⟨Sum.inr (Sum.inr ⟨n, by omega⟩), fun h => ?_, hj, (ih _).2 rfl⟩
      have h' : n = n + 1 := h
      omega

theorem mR_wit {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (n : ℕ)
    (p : A × A) : ¬ tailP (mR E P N) n (Sum.inr (Sum.inl p)) := by
  cases n with
  | zero =>
    rw [tailP_zero]
    rintro ⟨_, hs⟩
    exact hs (Sum.inl p.2) rfl
  | succ n =>
    rw [tailP_succ]
    rintro ⟨c, hc, hpc, _⟩
    rcases c with b | q | j
    · exact hc rfl
    · exact hpc
    · exact hpc

theorem mR_real {A : Type*} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (k : ℕ) (a : A) :
    (k + 1 < N ∧ P k a) ↔ tailP (mR E P N) (k + 2) (Sum.inl a) := by
  rw [tailP_succ]
  constructor
  · rintro ⟨hk, hP⟩
    refine ⟨Sum.inr (Sum.inr ⟨k + 1, hk⟩), fun h => ?_, ?_, (mR_chain E P N (k + 1) _).2 rfl⟩
    · have h' : k + 1 = k + 1 + 1 := h
      omega
    · show 1 ≤ k + 1 ∧ P (k + 1 - 1) a
      exact And.intro (by omega) hP
  · rintro ⟨c, hc, hac, hT⟩
    rcases c with b | p | j
    · exact (hc rfl).elim
    · exact absurd hT (mR_wit E P N (k + 1) p)
    · have h1 : 1 ≤ j.val ∧ P (j.val - 1) a := hac
      have h2 : j.val = k + 1 := (mR_chain E P N (k + 1) j).1 hT
      have hjN := j.isLt
      refine And.intro (by omega) ?_
      have h3 : j.val - 1 = k := by omega
      rw [← h3]
      exact h1.2

theorem sat_fwd (φ : FO3BinUn) (A : Type) (E : A → A → Prop) (P : ℕ → A → Prop)
    (ρ : Fin 3 → A) (h : evalBinUn E P ρ φ) :
    evalBin (mR E P (bnd φ)) (Sum.inl ∘ ρ) (translateSat φ) := by
  have key := trans_eval (mR E P (bnd φ)) E (fun k a => k + 1 < bnd φ ∧ P k a) Sum.inl
    (mR_loop E P (bnd φ)) (mR_edge E P (bnd φ)) (fun k a => mR_real E P (bnd φ) k a) φ ρ
  have ht := trunc_eval E P (bnd φ) φ le_rfl ρ
  exact ⟨rfl, rfl, rfl, key.2 (ht.2 h)⟩

theorem sat_bwd (φ : FO3BinUn) (B : Type) (R : B → B → Prop) (σ : Fin 3 → B)
    (h : evalBin R σ (translateSat φ)) :
    ∃ ρ : Fin 3 → {b // R b b},
      evalBinUn (fun a a' : {b // R b b} => ∃ c, ¬ R c c ∧ R a.1 c ∧ R c a'.1)
        (fun k a => tailP R (k + 2) a.1) ρ φ := by
  obtain ⟨h0, h1, h2, hφ⟩ := h
  have hloop : ∀ i, R (σ i) (σ i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨fun i => ⟨σ i, hloop i⟩, ?_⟩
  have key := trans_eval R (fun a a' : {b // R b b} => ∃ c, ¬ R c c ∧ R a.1 c ∧ R c a'.1)
    (fun k a => tailP R (k + 2) a.1) Subtype.val
    (fun b => ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) φ (fun i => ⟨σ i, hloop i⟩)
  exact key.1 hφ

theorem part_sat (φ : FO3BinUn) : SatBinUn φ ↔ SatBin (translateSat φ) := by
  constructor
  · rintro ⟨A, hA, E, P, ρ, h⟩
    exact ⟨A ⊕ (A × A) ⊕ Fin (bnd φ), ⟨Sum.inl (Classical.choice hA)⟩, mR E P (bnd φ),
      Sum.inl ∘ ρ, sat_fwd φ A E P ρ h⟩
  · rintro ⟨B, hB, R, σ, h⟩
    obtain ⟨ρ, hρ⟩ := sat_bwd φ B R σ h
    exact ⟨{b // R b b}, ⟨ρ 0⟩, _, _, ρ, hρ⟩

theorem part_finsat (φ : FO3BinUn) : FinSatBinUn φ ↔ FinSatBin (translateSat φ) := by
  constructor
  · rintro ⟨A, hF, hA, E, P, ρ, h⟩
    exact ⟨A ⊕ (A × A) ⊕ Fin (bnd φ), inferInstance, ⟨Sum.inl (Classical.choice hA)⟩,
      mR E P (bnd φ), Sum.inl ∘ ρ, sat_fwd φ A E P ρ h⟩
  · rintro ⟨B, hF, hB, R, σ, h⟩
    obtain ⟨ρ, hρ⟩ := sat_bwd φ B R σ h
    exact ⟨{b // R b b}, Fintype.ofFinite _, ⟨ρ 0⟩, _, _, ρ, hρ⟩

theorem validUn_iff (φ : FO3BinUn) : ValidBinUn φ ↔ ¬ SatBinUn (FO3BinUn.not φ) := by
  constructor
  · rintro hv ⟨A, hA, E, P, ρ, h⟩
    exact h (hv A E P ρ)
  · intro hs A hA E P ρ
    by_contra h
    exact hs ⟨A, hA, E, P, ρ, h⟩

theorem valid_iff (φ : FO3BinUn) :
    ValidBin (translateValid φ) ↔ ¬ SatBin (translateSat (FO3BinUn.not φ)) := by
  constructor
  · rintro hv ⟨B, hB, R, σ, h⟩
    exact hv B R σ h
  · intro hs B hB R σ h
    exact hs ⟨B, hB, R, σ, h⟩

theorem part_valid (φ : FO3BinUn) : ValidBinUn φ ↔ ValidBin (translateValid φ) :=
  (validUn_iff φ).trans ((not_congr (part_sat (FO3BinUn.not φ))).trans (valid_iff φ).symm)

theorem embed_eval {A : Type*} (R : A → A → Prop) (P : ℕ → A → Prop) :
    ∀ (ψ : FO3Bin) (ρ : Fin 3 → A), evalBinUn R P ρ (embedBin ψ) ↔ evalBin R ρ ψ := by
  intro ψ
  induction ψ with
  | rel u v =>
    intro ρ
    exact Iff.rfl
  | not ψ ih =>
    intro ρ
    exact not_congr (ih ρ)
  | and ψ χ ih1 ih2 =>
    intro ρ
    exact and_congr (ih1 ρ) (ih2 ρ)
  | ex v ψ ih =>
    intro ρ
    exact exists_congr fun a => ih _

theorem part_embed (ψ : FO3Bin) :
    (SatBin ψ ↔ SatBinUn (embedBin ψ)) ∧ (FinSatBin ψ ↔ FinSatBinUn (embedBin ψ)) ∧
      (ValidBin ψ ↔ ValidBinUn (embedBin ψ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, hA, R, ρ, h⟩
    exact ⟨A, hA, R, fun _ _ => False, ρ, (embed_eval R (fun _ _ => False) ψ ρ).2 h⟩
  · rintro ⟨A, hA, R, P, ρ, h⟩
    exact ⟨A, hA, R, ρ, (embed_eval R P ψ ρ).1 h⟩
  · rintro ⟨A, hF, hA, R, ρ, h⟩
    exact ⟨A, hF, hA, R, fun _ _ => False, ρ, (embed_eval R (fun _ _ => False) ψ ρ).2 h⟩
  · rintro ⟨A, hF, hA, R, P, ρ, h⟩
    exact ⟨A, hF, hA, R, ρ, (embed_eval R P ψ ρ).1 h⟩
  · intro hv A hA R P ρ
    exact (embed_eval R P ψ ρ).2 (hv A R ρ)
  · intro hv A hA R ρ
    exact (embed_eval R (fun _ _ => False) ψ ρ).1 (hv A R (fun _ _ => False) ρ)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_56728.main :=
  ⟨Sol.part_sat, Sol.part_finsat, Sol.part_valid, Sol.part_embed⟩
