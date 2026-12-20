import OMAStatements.S_mo_359169
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Sol

open OMA.S_mo_359169

theorem sumFinInt_eq : ∀ {m : ℕ} (f : Fin m → ℤ), sumFinInt f = ∑ i, f i
  | 0, f => (Fin.sum_univ_zero f).symm
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, ← sumFinInt_eq (fun i => f i.castSucc)]
    rfl

theorem sumFinRat_eq : ∀ {m : ℕ} (f : Fin m → ℚ), sumFinRat f = ∑ i, f i
  | 0, f => (Fin.sum_univ_zero f).symm
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, ← sumFinRat_eq (fun i => f i.castSucc)]
    rfl

theorem sumFinInt_succ {m : ℕ} (f : Fin (m + 1) → ℤ) :
    sumFinInt f = f ⟨0, Nat.succ_pos m⟩ + ∑ i : Fin m, f i.succ :=
  (sumFinInt_eq f).trans (Fin.sum_univ_succ f)

theorem altSign_eq (k : ℕ) : altSign k = (-1) ^ k := by
  unfold altSign
  split_ifs with h
  · exact ((Nat.even_iff.2 h).neg_one_pow).symm
  · exact ((Nat.odd_iff.2 (by omega)).neg_one_pow).symm

theorem cons_congr {G : Groupoid} {n : ℕ} {x y : G.Obj} {f g : G.Mor} (hfg : f = g)
    (h1 : G.src f = x) (h2 : G.tgt f = y) (h1' : G.src g = x) (h2' : G.tgt g = y)
    (r : Chain G n x) : Chain.cons f h1 h2 r = Chain.cons g h1' h2' r := by
  subst hfg
  rfl

theorem fk_fk (G : Groupoid) (n : ℕ) : ∀ (i j : ℕ) (hi : i < n + 1) (hj : j + 1 < n + 2),
    i ≤ j → ∀ {y : G.Obj} (c : Chain G (n + 2) y),
    faceKeepTgt G n ⟨i, hi⟩ (faceKeepTgt G (n + 1) ⟨j + 1, hj⟩ c) =
    faceKeepTgt G n ⟨j, by omega⟩ (faceKeepTgt G (n + 1) ⟨i, by omega⟩ c) := by
  induction n with
  | zero =>
    intro i j hi hj hij y c
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    cases c with
    | cons f1 h1 h1' rest =>
      cases rest with
      | cons f2 h2 h2' rest2 =>
        cases rest2
        rfl
  | succ n ih =>
    intro i j hi hj hij y c
    cases c with
    | cons f1 h1 h1' rest =>
      rcases i with _ | i
      · rcases j with _ | j
        · cases rest with
          | cons f2 h2 h2' rest2 =>
            cases rest2 with
            | cons f3 h3 h3' rest3 =>
              exact cons_congr
                (G.comp_assoc f1 f2 f3 (h1.trans h2'.symm) (h2.trans h3'.symm)).symm
                _ _ _ _ rest3
        · cases rest with
          | cons f2 h2 h2' rest2 => rfl
      · rcases j with _ | j
        · omega
        · exact congrArg (Chain.cons f1 h1 h1') (ih i j (by omega) (by omega) (by omega) rest)

theorem face_face (G : Groupoid) (n i j : ℕ) (hi : i < n + 2) (hj : j + 1 < n + 3) (hij : i ≤ j)
    (σ : Nerve G (n + 2)) :
    face G n ⟨i, hi⟩ (face G (n + 1) ⟨j + 1, hj⟩ σ) =
    face G n ⟨j, by omega⟩ (face G (n + 1) ⟨i, by omega⟩ σ) := by
  obtain ⟨y, c⟩ := σ
  rcases i with _ | i
  · rcases j with _ | j
    · cases c with
      | cons f1 h1 h1' rest =>
        cases rest with
        | cons f2 h2 h2' rest2 => rfl
    · cases c with
      | cons f1 h1 h1' rest => rfl
  · rcases j with _ | j
    · omega
    · exact congrArg (Sigma.mk y) (fk_fk G n i j (by omega) (by omega) (by omega) c)

def swp (p : ℕ × ℕ) : ℕ × ℕ := if p.2 < p.1 then (p.2, p.1 - 1) else (p.2 + 1, p.1)

theorem swp_lt {a b : ℕ} (h : b < a) : swp (a, b) = (b, a - 1) := if_pos h

theorem swp_ge {a b : ℕ} (h : ¬ b < a) : swp (a, b) = (b + 1, a) := if_neg h

theorem invol (m : ℕ) (G : ℕ → ℕ → ℤ) (hG : ∀ i j, i ≤ j → j ≤ m → G (j + 1) i = G i j) :
    ∑ p ∈ Finset.range (m + 2) ×ˢ Finset.range (m + 1), (-1 : ℤ) ^ (p.2 + p.1) * G p.1 p.2 = 0 := by
  refine Finset.sum_involution (fun p _ => swp p) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : b < a
    · rw [swp_lt h]
      dsimp only
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [Nat.add_sub_cancel, hG b a' (by omega) (by omega)]
      ring
    · rw [swp_ge h]
      dsimp only
      rw [hG a b (by omega) (by omega)]
      ring
  · rintro ⟨a, b⟩ _ _
    by_cases h : b < a
    · rw [swp_lt h]
      intro heq
      rw [Prod.mk.injEq] at heq
      omega
    · rw [swp_ge h]
      intro heq
      rw [Prod.mk.injEq] at heq
      omega
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases h : b < a
    · rw [swp_lt h, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · rw [swp_ge h, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
  · rintro ⟨a, b⟩ _
    by_cases h : b < a
    · rw [swp_lt h, swp_ge (by omega : ¬ a - 1 < b)]
      congr 1
      omega
    · rw [swp_ge h, swp_lt (by omega : a < b + 1), Nat.add_sub_cancel]

def extF (m : ℕ) (F : Fin (m + 2) → Fin (m + 1) → ℤ) (j i : ℕ) : ℤ :=
  if h : j < m + 2 ∧ i < m + 1 then F ⟨j, h.1⟩ ⟨i, h.2⟩ else 0

theorem extF_mk (m : ℕ) (F : Fin (m + 2) → Fin (m + 1) → ℤ) (j i : ℕ) (hj : j < m + 2)
    (hi : i < m + 1) : extF m F j i = F ⟨j, hj⟩ ⟨i, hi⟩ :=
  dif_pos (And.intro hj hi)

theorem extF_fin (m : ℕ) (F : Fin (m + 2) → Fin (m + 1) → ℤ) (j : Fin (m + 2))
    (i : Fin (m + 1)) : extF m F j i = F j i :=
  extF_mk m F j i j.isLt i.isLt

theorem double_sum_cancel (m : ℕ) (F : Fin (m + 2) → Fin (m + 1) → ℤ)
    (hF : ∀ (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1), i ≤ j →
      F ⟨j + 1, by omega⟩ ⟨i, hi⟩ = F ⟨i, by omega⟩ ⟨j, hj⟩) :
    ∑ j : Fin (m + 2), ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.val + j.val) * F j i = 0 := by
  have hG : ∀ i j, i ≤ j → j ≤ m → extF m F (j + 1) i = extF m F i j := by
    intro i j hij hjm
    rw [extF_mk m F (j + 1) i (by omega) (by omega), extF_mk m F i j (by omega) (by omega)]
    exact hF i j (by omega) (by omega) hij
  have key := invol m (extF m F) hG
  rw [Finset.sum_product] at key
  dsimp only at key
  rw [← key, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extF_fin]

theorem dd_zero (G : Groupoid) (n : ℕ) (c : Nerve G n → ℤ) (σ : Nerve G (n + 2)) :
    nerveDiff G (n + 1) (nerveDiff G n c) σ = 0 := by
  have h1 : nerveDiff G (n + 1) (nerveDiff G n c) σ =
      ∑ j : Fin (n + 1 + 2), ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i.val + j.val) * c (face G n i (face G (n + 1) j σ)) := by
    show sumFinInt (fun j : Fin (n + 1 + 2) => altSign j.val *
      sumFinInt (fun i : Fin (n + 2) => altSign i.val * c (face G n i (face G (n + 1) j σ)))) = _
    rw [sumFinInt_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sumFinInt_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [altSign_eq, altSign_eq]
    ring
  rw [h1]
  exact double_sum_cancel (n + 1) (fun j i => c (face G n i (face G (n + 1) j σ)))
    (fun i j hi hj hij => congrArg c (face_face G n i j hi (by omega) hij σ))

theorem face_cone_zero {X : Type} (x0 : X) (n : ℕ) (σ : Nerve (PairGroupoid X) n) :
    face (PairGroupoid X) n ⟨0, Nat.succ_pos _⟩ (pairCone x0 n σ) = σ := rfl

theorem face_cone_succ {X : Type} (x0 : X) (n i : ℕ) (hi : i < n + 2)
    (σ : Nerve (PairGroupoid X) (n + 1)) :
    face (PairGroupoid X) (n + 1) ⟨i + 1, by omega⟩ (pairCone x0 (n + 1) σ) =
    pairCone x0 n (face (PairGroupoid X) n ⟨i, hi⟩ σ) := by
  obtain ⟨y, c⟩ := σ
  rcases i with _ | i
  · cases c with
    | cons f hs ht rest =>
      subst hs
      rfl
  · rfl

theorem pair_htpy {X : Type} (x0 : X) (n : ℕ) (c : Nerve (PairGroupoid X) (n + 1) → ℤ)
    (σ : Nerve (PairGroupoid X) (n + 1)) :
    nerveDiff (PairGroupoid X) n (pairHomotopy x0 n c) σ +
    pairHomotopy x0 (n + 1) (nerveDiff (PairGroupoid X) (n + 1) c) σ = c σ := by
  have h1 : nerveDiff (PairGroupoid X) n (pairHomotopy x0 n c) σ =
      ∑ i : Fin (n + 2), altSign i.val * c (pairCone x0 n (face (PairGroupoid X) n i σ)) :=
    sumFinInt_eq _
  have es : ∀ i : Fin (n + 2), altSign (i.succ).val *
      c (face (PairGroupoid X) (n + 1) i.succ (pairCone x0 (n + 1) σ)) =
      -(altSign i.val * c (pairCone x0 n (face (PairGroupoid X) n i σ))) := by
    intro i
    have e : face (PairGroupoid X) (n + 1) i.succ (pairCone x0 (n + 1) σ) =
        pairCone x0 n (face (PairGroupoid X) n i σ) := face_cone_succ x0 n i.val i.isLt σ
    rw [e, Fin.val_succ, altSign_eq, altSign_eq, pow_succ]
    ring
  have h2 : pairHomotopy x0 (n + 1) (nerveDiff (PairGroupoid X) (n + 1) c) σ =
      altSign 0 * c σ +
        ∑ i : Fin (n + 2), -(altSign i.val * c (pairCone x0 n (face (PairGroupoid X) n i σ))) := by
    show sumFinInt (fun j : Fin (n + 1 + 2) => altSign j.val *
      c (face (PairGroupoid X) (n + 1) j (pairCone x0 (n + 1) σ))) = _
    rw [sumFinInt_succ]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => es i)
  rw [h1, h2, altSign_eq, pow_zero, one_mul, Finset.sum_neg_distrib]
  ring

theorem diff0 {G : Groupoid} (c : Nerve G 0 → ℤ) {x y : G.Obj} (f : G.Mor)
    (hs : G.src f = x) (ht : G.tgt f = y) :
    nerveDiff G 0 c ⟨y, Chain.cons f hs ht (Chain.nil x)⟩ =
      c ⟨x, Chain.nil x⟩ - c ⟨y, Chain.nil y⟩ := by
  show sumFinInt (fun i : Fin 2 => altSign i.val *
    c (face G 0 i ⟨y, Chain.cons f hs ht (Chain.nil x)⟩)) = _
  rw [sumFinInt_eq, Fin.sum_univ_two]
  show altSign 0 * c ⟨x, Chain.nil x⟩ + altSign 1 * c ⟨y, Chain.nil y⟩ = _
  rw [altSign_eq, altSign_eq]
  ring

theorem pairContraction : PairContraction := by
  refine ⟨fun X x0 n c σ => pair_htpy x0 n c σ, ?_, ?_⟩
  · intro X x0 n c hc
    refine ⟨pairHomotopy x0 n c, fun σ => ?_⟩
    have h := pair_htpy x0 n c σ
    have h0 : pairHomotopy x0 (n + 1) (nerveDiff (PairGroupoid X) (n + 1) c) σ = 0 :=
      hc (pairCone x0 (n + 1) σ)
    rw [h0, add_zero] at h
    exact h
  · intro X c
    constructor
    · intro h x y
      exact sub_eq_zero.1 ((diff0 c (x := x) (y := y) (y, x) rfl rfl).symm.trans (h _))
    · intro h τ
      obtain ⟨y, cτ⟩ := τ
      cases cτ with
      | cons f hs ht rest =>
        cases rest
        exact (diff0 c f hs ht).trans (sub_eq_zero.2 (h _ _))

def pt1 (a : Bool) : Nerve BG_Z2 1 :=
  ⟨(), @Chain.cons BG_Z2 0 () () ((a, ()) : Bool × Unit) rfl rfl (@Chain.nil BG_Z2 ())⟩

def pt2 (a b : Bool) : Nerve BG_Z2 2 :=
  ⟨(), @Chain.cons BG_Z2 1 () () ((a, ()) : Bool × Unit) rfl rfl
    (@Chain.cons BG_Z2 0 () () ((b, ()) : Bool × Unit) rfl rfl (@Chain.nil BG_Z2 ()))⟩

def pt3 (a b c : Bool) : Nerve BG_Z2 3 :=
  ⟨(), @Chain.cons BG_Z2 2 () () ((a, ()) : Bool × Unit) rfl rfl
    (@Chain.cons BG_Z2 1 () () ((b, ()) : Bool × Unit) rfl rfl
      (@Chain.cons BG_Z2 0 () () ((c, ()) : Bool × Unit) rfl rfl (@Chain.nil BG_Z2 ())))⟩

theorem nerve2_cases : ∀ σ : Nerve BG_Z2 2, ∃ a b : Bool, σ = pt2 a b
  | ⟨_, Chain.cons (a, _) _ _ (Chain.cons (b, _) _ _ (Chain.nil _))⟩ => ⟨a, b, rfl⟩

theorem nerve3_cases : ∀ σ : Nerve BG_Z2 3, ∃ a b c : Bool, σ = pt3 a b c
  | ⟨_, Chain.cons (a, _) _ _ (Chain.cons (b, _) _ _ (Chain.cons (c, _) _ _ (Chain.nil _)))⟩ =>
    ⟨a, b, c, rfl⟩

theorem z2_closed (σ : Nerve BG_Z2 3) : nerveDiff BG_Z2 2 z2Cocycle σ = 0 := by
  obtain ⟨a, b, c, rfl⟩ := nerve3_cases σ
  cases a <;> cases b <;> cases c <;> decide

theorem eval1 (β : Nerve BG_Z2 1 → ℤ) (a b : Bool) :
    nerveDiff BG_Z2 1 β (pt2 a b) = β (pt1 b) - β (pt1 (xor a b)) + β (pt1 a) := by
  show sumFinInt (fun i : Fin 3 => altSign i.val * β (face BG_Z2 1 i (pt2 a b))) = _
  rw [sumFinInt_eq, Fin.sum_univ_three]
  show altSign 0 * β (pt1 b) + altSign 1 * β (pt1 (xor a b)) + altSign 2 * β (pt1 a) = _
  rw [altSign_eq, altSign_eq, altSign_eq]
  ring

theorem not_cob :
    ¬ ∃ β : Nerve BG_Z2 1 → ℤ, ∀ σ : Nerve BG_Z2 2, nerveDiff BG_Z2 1 β σ = z2Cocycle σ := by
  rintro ⟨β, hβ⟩
  have h1 : β (pt1 true) - β (pt1 false) + β (pt1 true) = 1 := by
    have h := hβ (pt2 true true)
    rw [eval1] at h
    exact h
  have h2 : β (pt1 false) - β (pt1 false) + β (pt1 false) = 0 := by
    have h := hβ (pt2 false false)
    rw [eval1] at h
    exact h
  omega

def betaQ : Nerve BG_Z2 1 → ℚ
  | ⟨_, Chain.cons (true, _) _ _ _⟩ => 1 / 2
  | _ => 0

theorem evalQ (β : Nerve BG_Z2 1 → ℚ) (a b : Bool) :
    nerveDiffRat BG_Z2 1 β (pt2 a b) = β (pt1 b) - β (pt1 (xor a b)) + β (pt1 a) := by
  show sumFinRat (fun i : Fin 3 => altSignRat i.val * β (face BG_Z2 1 i (pt2 a b))) = _
  rw [sumFinRat_eq, Fin.sum_univ_three]
  show altSignRat 0 * β (pt1 b) + altSignRat 1 * β (pt1 (xor a b)) +
    altSignRat 2 * β (pt1 a) = _
  rw [show altSignRat 0 = 1 from rfl, show altSignRat 1 = -1 from rfl,
    show altSignRat 2 = 1 from rfl]
  ring

theorem ratCob (σ : Nerve BG_Z2 2) : nerveDiffRat BG_Z2 1 betaQ σ = Rat.ofInt (z2Cocycle σ) := by
  obtain ⟨a, b, rfl⟩ := nerve2_cases σ
  rw [evalQ]
  cases a <;> cases b
  · show (0 : ℚ) - 0 + 0 = Rat.ofInt 0
    norm_num [Rat.ofInt_eq_cast]
  · show (1 / 2 : ℚ) - 1 / 2 + 0 = Rat.ofInt 0
    norm_num [Rat.ofInt_eq_cast]
  · show (0 : ℚ) - 1 / 2 + 1 / 2 = Rat.ofInt 0
    norm_num [Rat.ofInt_eq_cast]
  · show (1 / 2 : ℚ) - 0 + 1 / 2 = Rat.ofInt 1
    norm_num [Rat.ofInt_eq_cast]

theorem integralClass : IntegralClass :=
  ⟨z2_closed, not_cob, ⟨betaQ, ratCob⟩⟩

def beta2 : Nerve BG_Z2 1 → ℤ
  | ⟨_, Chain.cons (true, _) _ _ _⟩ => 1
  | _ => 0

theorem twice (σ : Nerve BG_Z2 2) : nerveDiff BG_Z2 1 beta2 σ = 2 * z2Cocycle σ := by
  obtain ⟨a, b, rfl⟩ := nerve2_cases σ
  cases a <;> cases b <;> decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_359169.main :=
  ⟨fun G n c σ => Sol.dd_zero G n c σ, Sol.pairContraction, Sol.integralClass,
    ⟨Sol.beta2, Sol.twice⟩⟩
