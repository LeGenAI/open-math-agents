import OMAStatements.S_mo_279060
import Mathlib

namespace Sol

open OMA.S_mo_279060

theorem consEnv_map {D D' : Type} (f : D → D') (v : D) (env : Nat → D) :
    consEnv (f v) (fun n => f (env n)) = fun n => f (consEnv v env n) := by
  funext n
  cases n <;> rfl

theorem env2_map {D D' : Type} (f : D → D') (x y : D) :
    (fun n => f (env2 x y n)) = env2 (f x) (f y) := by
  funext n
  cases n <;> rfl

theorem upRen_comp {D : Type} (σ : Nat → Nat) (z : D) (env : Nat → D) :
    (fun n => consEnv z env (upRen σ n)) = consEnv z (fun n => env (σ n)) := by
  funext n
  cases n <;> rfl

theorem delta0_abs (M N : SetModel) (E : EndExtension M N) (φ : Delta0Formula) :
    ∀ env : Nat → M.Dom, evalDelta0 M env φ ↔ evalDelta0 N (fun n => E.emb (env n)) φ := by
  induction φ with
  | eq i j =>
    intro env
    simp only [evalDelta0]
    exact ⟨fun h => by rw [h], fun h => E.inj _ _ h⟩
  | mem i j =>
    intro env
    simp only [evalDelta0]
    exact E.pres_mem _ _
  | not φ ih =>
    intro env
    simp only [evalDelta0]
    exact not_congr (ih env)
  | and φ ψ ih1 ih2 =>
    intro env
    simp only [evalDelta0]
    exact and_congr (ih1 env) (ih2 env)
  | or φ ψ ih1 ih2 =>
    intro env
    simp only [evalDelta0]
    exact or_congr (ih1 env) (ih2 env)
  | bExists b φ ih =>
    intro env
    simp only [evalDelta0]
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨E.emb z, (E.pres_mem _ _).mp hz, ?_⟩
      rw [consEnv_map E.emb z env]
      exact (ih _).mp h
    · rintro ⟨z, hz, h⟩
      obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
      refine ⟨z₀, hz₀, ?_⟩
      rw [consEnv_map E.emb z₀ env] at h
      exact (ih _).mpr h
  | bForall b φ ih =>
    intro env
    simp only [evalDelta0]
    constructor
    · intro h z hz
      obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
      rw [consEnv_map E.emb z₀ env]
      exact (ih _).mp (h z₀ hz₀)
    · intro h z hz
      have h2 := h (E.emb z) ((E.pres_mem _ _).mp hz)
      rw [consEnv_map E.emb z env] at h2
      exact (ih _).mpr h2

theorem sigma1_up (M N : SetModel) (E : EndExtension M N) (φ : Sigma1Formula) :
    ∀ env : Nat → M.Dom, evalSigma1 M env φ → evalSigma1 N (fun n => E.emb (env n)) φ := by
  induction φ with
  | ofDelta0 φ =>
    intro env h
    simp only [evalSigma1] at h ⊢
    exact (delta0_abs M N E φ env).mp h
  | and φ ψ ih1 ih2 =>
    intro env h
    simp only [evalSigma1] at h ⊢
    exact ⟨ih1 env h.1, ih2 env h.2⟩
  | or φ ψ ih1 ih2 =>
    intro env h
    simp only [evalSigma1] at h ⊢
    exact h.imp (ih1 env) (ih2 env)
  | bExists b φ ih =>
    intro env h
    simp only [evalSigma1] at h ⊢
    obtain ⟨z, hz, h⟩ := h
    refine ⟨E.emb z, (E.pres_mem _ _).mp hz, ?_⟩
    rw [consEnv_map E.emb z env]
    exact ih _ h
  | bForall b φ ih =>
    intro env h
    simp only [evalSigma1] at h ⊢
    intro z hz
    obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
    rw [consEnv_map E.emb z₀ env]
    exact ih _ (h z₀ hz₀)
  | uExists φ ih =>
    intro env h
    simp only [evalSigma1] at h ⊢
    obtain ⟨z, h⟩ := h
    refine ⟨E.emb z, ?_⟩
    rw [consEnv_map E.emb z env]
    exact ih _ h

theorem part1 : ∀ (M N : SetModel) (E : EndExtension M N) (φ : Sigma1Formula),
      Functional N φ → ∀ x y : M.Dom, Graph M φ x y →
      ∀ z : N.Dom, Graph N φ (E.emb x) z ↔ z = E.emb y := by
  intro M N E φ hF x y hxy z
  have h1 : Graph N φ (E.emb x) (E.emb y) := by
    unfold OMA.S_mo_279060.Graph at hxy ⊢
    rw [← env2_map E.emb x y]
    exact sigma1_up M N E φ _ hxy
  constructor
  · intro hz
    exact hF _ _ _ hz h1
  · rintro rfl
    exact h1

theorem subst_delta0 (M : SetModel) (φ : Delta0Formula) :
    ∀ (σ : Nat → Nat) (env : Nat → M.Dom),
      evalDelta0 M env (substDelta0 σ φ) ↔ evalDelta0 M (fun n => env (σ n)) φ := by
  induction φ with
  | eq i j =>
    intro σ env
    simp only [substDelta0, evalDelta0]
  | mem i j =>
    intro σ env
    simp only [substDelta0, evalDelta0]
  | not φ ih =>
    intro σ env
    simp only [substDelta0, evalDelta0]
    exact not_congr (ih σ env)
  | and φ ψ ih1 ih2 =>
    intro σ env
    simp only [substDelta0, evalDelta0]
    exact and_congr (ih1 σ env) (ih2 σ env)
  | or φ ψ ih1 ih2 =>
    intro σ env
    simp only [substDelta0, evalDelta0]
    exact or_congr (ih1 σ env) (ih2 σ env)
  | bExists b φ ih =>
    intro σ env
    simp only [substDelta0, evalDelta0]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [ih, upRen_comp]
  | bForall b φ ih =>
    intro σ env
    simp only [substDelta0, evalDelta0]
    refine forall_congr' fun z => imp_congr Iff.rfl ?_
    rw [ih, upRen_comp]

theorem subst_sigma1 (M : SetModel) (φ : Sigma1Formula) :
    ∀ (σ : Nat → Nat) (env : Nat → M.Dom),
      evalSigma1 M env (substSigma1 σ φ) ↔ evalSigma1 M (fun n => env (σ n)) φ := by
  induction φ with
  | ofDelta0 φ =>
    intro σ env
    simp only [substSigma1, evalSigma1]
    exact subst_delta0 M φ σ env
  | and φ ψ ih1 ih2 =>
    intro σ env
    simp only [substSigma1, evalSigma1]
    exact and_congr (ih1 σ env) (ih2 σ env)
  | or φ ψ ih1 ih2 =>
    intro σ env
    simp only [substSigma1, evalSigma1]
    exact or_congr (ih1 σ env) (ih2 σ env)
  | bExists b φ ih =>
    intro σ env
    simp only [substSigma1, evalSigma1]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [ih, upRen_comp]
  | bForall b φ ih =>
    intro σ env
    simp only [substSigma1, evalSigma1]
    refine forall_congr' fun z => imp_congr Iff.rfl ?_
    rw [ih, upRen_comp]
  | uExists φ ih =>
    intro σ env
    simp only [substSigma1, evalSigma1]
    refine exists_congr fun z => ?_
    rw [ih, upRen_comp]

theorem comp_graph (M : SetModel) (φ ψ : Sigma1Formula) (x y : M.Dom) :
    Graph M (compSigma1 φ ψ) x y ↔ ∃ z : M.Dom, Graph M φ x z ∧ Graph M ψ z y := by
  unfold OMA.S_mo_279060.Graph compSigma1
  simp only [evalSigma1]
  refine exists_congr fun z => and_congr ?_ ?_
  · rw [subst_sigma1]
    refine iff_of_eq (congrArg (fun e => evalSigma1 M e φ) ?_)
    funext n
    cases n <;> simp [consEnv, env2]
  · rw [subst_sigma1]
    refine iff_of_eq (congrArg (fun e => evalSigma1 M e ψ) ?_)
    funext n
    cases n <;> simp [consEnv, env2]

theorem comp_functional (M : SetModel) (φ ψ : Sigma1Formula) (hF : Functional M φ)
    (hG : Functional M ψ) : Functional M (compSigma1 φ ψ) := by
  intro x y1 y2 h1 h2
  obtain ⟨z1, a1, b1⟩ := (comp_graph M φ ψ x y1).mp h1
  obtain ⟨z2, a2, b2⟩ := (comp_graph M φ ψ x y2).mp h2
  have hz : z1 = z2 := hF x z1 z2 a1 a2
  subst hz
  exact hG z1 y1 y2 b1 b2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_279060.main :=
  ⟨Sol.part1, fun φ ψ => ⟨OMA.S_mo_279060.compSigma1 φ ψ, fun M =>
    ⟨Sol.comp_graph M φ ψ, Sol.comp_functional M φ ψ⟩⟩⟩
