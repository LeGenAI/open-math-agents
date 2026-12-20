import OMAStatements.S_mo_191073
import Mathlib

namespace Sol

theorem part1 (R : Type) [CommRing R] :
    (OMA.S_mo_191073.modelE R).Δ = 289 ∧
    (OMA.S_mo_191073.modelE R).toProjective.Equation (OMA.S_mo_191073.ptP R) ∧
    (OMA.S_mo_191073.modelE R).toProjective.Equation (OMA.S_mo_191073.ptQ R) ∧
    (OMA.S_mo_191073.modelE R).toProjective.neg (OMA.S_mo_191073.ptP R) =
      OMA.S_mo_191073.ptP R ∧
    (OMA.S_mo_191073.modelE R).toProjective.neg (OMA.S_mo_191073.ptQ R) =
      OMA.S_mo_191073.ptQ R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, OMA.S_mo_191073.modelE]
    norm_num
  · rw [WeierstrassCurve.Projective.equation_iff]
    norm_num [OMA.S_mo_191073.modelE, OMA.S_mo_191073.ptP]
  · rw [WeierstrassCurve.Projective.equation_iff]
    norm_num [OMA.S_mo_191073.modelE, OMA.S_mo_191073.ptQ, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · funext i
    fin_cases i <;>
      simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
        OMA.S_mo_191073.modelE, OMA.S_mo_191073.ptP] <;> norm_num
  · funext i
    fin_cases i <;>
      simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY,
        OMA.S_mo_191073.modelE, OMA.S_mo_191073.ptQ] <;> norm_num

theorem part2 (K : Type) [Field K] :
    (∀ c : K, OMA.S_mo_191073.ptP K ≠ c • OMA.S_mo_191073.neutral K) ∧
    ((2 : K) ≠ 0 → ∀ c : K, OMA.S_mo_191073.ptQ K ≠ c • OMA.S_mo_191073.neutral K) := by
  refine ⟨?_, ?_⟩
  · intro c h
    have h2 := congrFun h 2
    simp [OMA.S_mo_191073.ptP, OMA.S_mo_191073.neutral] at h2
  · intro h2 c h
    have h0 := congrFun h 0
    simp only [OMA.S_mo_191073.ptQ, OMA.S_mo_191073.neutral, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero] at h0
    exact h2 (neg_eq_zero.mp h0)

theorem part3 : OMA.S_mo_191073.ptQ (ZMod 2) = OMA.S_mo_191073.neutral (ZMod 2) ∧
    (OMA.S_mo_191073.modelE (ZMod 2)).Δ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · decide
  · rw [(part1 (ZMod 2)).1]
    decide

theorem part4 (A : Type) [AddCommGroup A] (P Q : A) :
    (∀ x y : A, OMA.S_mo_191073.sameClass (P, Q) (x, 0) (y, 0) ↔
      x = y ∨ (x = y + P ∧ Q = 0)) ∧
    (P ≠ 0 → ((∀ x y : A, OMA.S_mo_191073.sameClass (P, Q) (x, 0) (y, 0) → x = y) ↔
      Q ≠ 0)) := by
  have key : ∀ x y : A, OMA.S_mo_191073.sameClass (P, Q) (x, 0) (y, 0) ↔
      x = y ∨ (x = y + P ∧ Q = 0) := by
    intro x y
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Prod.fst h)
      · right
        have h1 : x = y + P := by simpa using congrArg Prod.fst h
        have h2 : Q = 0 := by simpa using (congrArg Prod.snd h).symm
        exact ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · left
        rw [h]
      · right
        simp [h1, h2]
  refine ⟨key, fun hP => ⟨fun h hQ => hP ?_, fun hQ x y hs => ?_⟩⟩
  · exact h P 0 ((key P 0).mpr (Or.inr ⟨by simp, hQ⟩))
  · rcases (key x y).mp hs with h | ⟨_, h⟩
    · exact h
    · exact absurd h hQ

theorem part5a (A V : Type) [AddCommGroup A] [AddCommGroup V] (P Q : A) :
    ∀ z : (A × A) × (V × V), OMA.S_mo_191073.sameClass (P, Q) z.1 0 →
      ∃! v : V × V, OMA.S_mo_191073.sameClass ((P, Q), (0 : V × V)) z (0, v) := by
  rintro ⟨a, w⟩ hz
  refine ⟨w, ?_, ?_⟩
  · rcases hz with h | h
    · left
      have ha : a = 0 := h
      rw [ha]
    · right
      have ha : a = 0 + (P, Q) := h
      simp [ha]
  · intro v hv
    rcases hv with h | h
    · exact (congrArg Prod.snd h).symm
    · simpa using (congrArg Prod.snd h).symm

theorem part5b (R A V : Type) [CommRing R] [AddCommGroup A] [AddCommGroup V] [Module R V]
    (P Q : A) :
    ∃ s : (V × V) →ₗ[R] V, ∀ v : V, ∀ w : V × V,
      OMA.S_mo_191073.sameClass ((P, Q), (0 : V × V)) (0, (v, 0)) (0, w) → s w = v := by
  refine ⟨LinearMap.fst R V V, ?_⟩
  intro v w h
  rcases h with h | h
  · have hw : w = (v, 0) := by simpa using (congrArg Prod.snd h).symm
    simp [hw]
  · have hw : w = (v, 0) := by simpa using (congrArg Prod.snd h).symm
    simp [hw]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _
    exact Sol.part1 R
  · intro K _
    exact Sol.part2 K
  · exact Sol.part3
  · intro A _ P Q
    exact Sol.part4 A P Q
  · intro R A V _ _ _ _ P Q
    exact ⟨Sol.part5a A V P Q, Sol.part5b R A V P Q⟩
