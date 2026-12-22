import OMAStatements.S_mo_217707
import Mathlib

namespace Sol

open OMA.S_mo_217707 (HechlerCond HechlerLe IsDense IsFilter domDense boundDense
  StrictlyDominates patch IsTree prefixOf IsPath IsIllFounded BoundedBy truncTree HasAllLevels
  kbLt kbLtOn ArithTerm ArithFormula evalTerm pushEnv evalFormula ArithIn charFn natPair
  godelBeta betaList TreeFamilyCode)

/-! ## Part 1: Hechler forcing -/

theorem hle_refl (c : HechlerCond) : HechlerLe c c := by
  refine ⟨fun _ _ h => h, fun _ => le_refl _, fun k v h1 h2 => ?_⟩
  rw [h1] at h2
  cases h2

theorem hle_trans (c₁ c₂ c₃ : HechlerCond) (h12 : HechlerLe c₁ c₂) (h23 : HechlerLe c₂ c₃) :
    HechlerLe c₁ c₃ := by
  obtain ⟨a1, b1, d1⟩ := h12
  obtain ⟨a2, b2, d2⟩ := h23
  refine ⟨fun k v h => a1 k v (a2 k v h), fun n => le_trans (b2 n) (b1 n), ?_⟩
  intro k v h1 h3
  cases h2 : c₂.p k with
  | none => exact lt_of_le_of_lt (b2 k) (d1 k v h1 h2)
  | some w =>
    have hw : c₁.p k = some w := a1 k w h2
    rw [hw] at h1
    obtain rfl : w = v := Option.some.inj h1
    exact d2 k _ h2 h3

def fsum : List HechlerCond → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => c.f n + fsum cs n

theorem le_fsum : ∀ (cs : List HechlerCond) (c : HechlerCond), c ∈ cs → ∀ n, c.f n ≤ fsum cs n
  | [], c, h, n => by simp at h
  | d :: cs, c, h, n => by
    rcases List.mem_cons.1 h with h' | h'
    · subst h'; simp only [fsum]; omega
    · have := le_fsum cs c h' n; simp only [fsum]; omega

theorem centered (p : ℕ → Option ℕ) (B : ℕ) (hB : ∀ k, B ≤ k → p k = none)
    (cs : List HechlerCond) (hcs : ∀ c, c ∈ cs → c.p = p) :
    ∃ cStar : HechlerCond, cStar.p = p ∧ ∀ c, c ∈ cs → HechlerLe cStar c := by
  refine ⟨⟨p, B, hB, fsum cs⟩, rfl, ?_⟩
  intro c hc
  have hp := hcs c hc
  refine ⟨fun k v h => ?_, fun n => le_fsum cs c hc n, fun k v h1 h2 => ?_⟩
  · rw [hp] at h; exact h
  · have h1' : p k = some v := h1
    rw [hp, h1'] at h2
    cases h2

theorem dom_dense (k : ℕ) : IsDense (domDense k) := by
  intro c
  cases hk : c.p k with
  | some v => exact ⟨c, hle_refl c, v, hk⟩
  | none =>
    refine ⟨⟨fun j => if j = k then some (c.f k + 1) else c.p j, max c.domBound (k + 1), ?_, c.f⟩,
      ⟨fun j v h => ?_, fun n => le_refl _, fun j v h1 h2 => ?_⟩, c.f k + 1, ?_⟩
    · intro j hj
      have h3 : k + 1 ≤ j := le_trans (le_max_right _ _) hj
      have h1 : j ≠ k := by omega
      have h2 : c.domBound ≤ j := le_trans (le_max_left _ _) hj
      show (if j = k then some (c.f k + 1) else c.p j) = none
      rw [if_neg h1]
      exact c.hFin j h2
    · show (if j = k then some (c.f k + 1) else c.p j) = some v
      by_cases hjk : j = k
      · subst hjk; rw [hk] at h; cases h
      · rw [if_neg hjk]; exact h
    · change (if j = k then some (c.f k + 1) else c.p j) = some v at h1
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl] at h1
        obtain rfl := Option.some.inj h1
        omega
      · rw [if_neg hjk] at h1; rw [h1] at h2; cases h2
    · show (if k = k then some (c.f k + 1) else c.p k) = some (c.f k + 1)
      rw [if_pos rfl]

theorem bound_dense (g : ℕ → ℕ) : IsDense (boundDense g) := by
  intro c
  refine ⟨⟨c.p, c.domBound, c.hFin, fun n => max (c.f n) (g n)⟩,
    ⟨fun k v h => h, fun n => le_max_left _ _, fun k v h1 h2 => ?_⟩, fun n => le_max_right _ _⟩
  have h1' : c.p k = some v := h1
  rw [h1'] at h2
  cases h2

def bigS (G : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => bigS G k j + G j k

theorem le_bigS (G : ℕ → ℕ → ℕ) (k : ℕ) : ∀ j i, i < j → G i k ≤ bigS G k j
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h => by
    simp only [bigS]
    by_cases h' : i < j
    · have := le_bigS G k j i h'; omega
    · have : i = j := by omega
      subst this; omega

def genR (G : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := bigS G k (k + 1) + 1

theorem genR_gt (G : ℕ → ℕ → ℕ) (i k : ℕ) (h : i ≤ k) : G i k < genR G k := by
  have := le_bigS G k (k + 1) i (by omega)
  unfold genR
  omega

theorem genR_pos (G : ℕ → ℕ → ℕ) (k : ℕ) : 0 < genR G k := by
  unfold genR; omega

def HG (r : ℕ → ℕ) (c : HechlerCond) : Prop :=
  (∀ k v, c.p k = some v → r k = v) ∧ (∀ k, c.p k = none → c.f k < r k)

def pjoin (p q : ℕ → Option ℕ) (k : ℕ) : Option ℕ :=
  match p k with
  | some v => some v
  | none => q k

theorem pjoin_of_some {p q : ℕ → Option ℕ} {k v : ℕ} (h : p k = some v) :
    pjoin p q k = some v := by
  simp only [pjoin, h]

theorem pjoin_of_none {p q : ℕ → Option ℕ} {k : ℕ} (h : p k = none) : pjoin p q k = q k := by
  simp only [pjoin, h]

def hjoin (c1 c2 : HechlerCond) : HechlerCond where
  p := pjoin c1.p c2.p
  domBound := max c1.domBound c2.domBound
  hFin := by
    intro k hk
    have h1 : c1.p k = none := c1.hFin k (le_trans (le_max_left _ _) hk)
    have h2 : c2.p k = none := c2.hFin k (le_trans (le_max_right _ _) hk)
    rw [pjoin_of_none h1, h2]
  f := fun n => max (c1.f n) (c2.f n)

theorem HG_join {r : ℕ → ℕ} {c1 c2 : HechlerCond} (h1 : HG r c1) (h2 : HG r c2) :
    HG r (hjoin c1 c2) := by
  constructor
  · intro k v h
    change pjoin c1.p c2.p k = some v at h
    cases hc : c1.p k with
    | none => rw [pjoin_of_none hc] at h; exact h2.1 k v h
    | some w =>
      rw [pjoin_of_some hc] at h
      obtain rfl := Option.some.inj h
      exact h1.1 k _ hc
  · intro k hk
    change pjoin c1.p c2.p k = none at hk
    cases hc : c1.p k with
    | none =>
      rw [pjoin_of_none hc] at hk
      exact max_lt (h1.2 k hc) (h2.2 k hk)
    | some w => rw [pjoin_of_some hc] at hk; cases hk

theorem join_le_left {r : ℕ → ℕ} {c1 c2 : HechlerCond} (h1 : HG r c1) (h2 : HG r c2) :
    HechlerLe (hjoin c1 c2) c1 := by
  refine ⟨fun k v h => pjoin_of_some h,
    fun n => show c1.f n ≤ max (c1.f n) (c2.f n) from le_max_left _ _, fun k v h hn => ?_⟩
  have h3 := (HG_join h1 h2).1 k v h
  rw [← h3]
  exact h1.2 k hn

theorem join_le_right {r : ℕ → ℕ} {c1 c2 : HechlerCond} (h1 : HG r c1) (h2 : HG r c2) :
    HechlerLe (hjoin c1 c2) c2 := by
  refine ⟨fun k v h => ?_,
    fun n => show c2.f n ≤ max (c1.f n) (c2.f n) from le_max_right _ _, fun k v h hn => ?_⟩
  · show pjoin c1.p c2.p k = some v
    cases hc : c1.p k with
    | none => rw [pjoin_of_none hc]; exact h
    | some w =>
      rw [pjoin_of_some hc]
      have e1 := h1.1 k w hc
      have e2 := h2.1 k v h
      rw [← e1, ← e2]
  · have h3 := (HG_join h1 h2).1 k v h
    rw [← h3]
    exact h2.2 k hn

theorem generic (G : ℕ → (ℕ → ℕ)) :
    ∃ (H : HechlerCond → Prop) (r : ℕ → ℕ),
      IsFilter H ∧
      (∀ k, ∃ c, H c ∧ domDense k c) ∧
      (∀ i, ∃ c, H c ∧ boundDense (G i) c) ∧
      (∀ c k v, H c → c.p k = some v → r k = v) ∧
      (∀ i, StrictlyDominates r (G i)) := by
  refine ⟨HG (genR G), genR G, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => none, 0, fun _ _ => rfl, fun _ => 0⟩,
      (fun k v (h : (none : Option ℕ) = some v) => by cases h), fun k _ => genR_pos G k⟩
  · intro c1 c2 h1 h12
    obtain ⟨a, b, d⟩ := h12
    refine ⟨fun k v h => h1.1 k v (a k v h), fun k hk => ?_⟩
    cases hc : c1.p k with
    | none => exact lt_of_le_of_lt (b k) (h1.2 k hc)
    | some v => rw [h1.1 k v hc]; exact d k v hc hk
  · intro c1 c2 h1 h2
    exact ⟨hjoin c1 c2, HG_join h1 h2, join_le_left h1 h2, join_le_right h1 h2⟩
  · intro k
    refine ⟨⟨fun j => if j = k then some (genR G j) else none, k + 1, ?_, fun _ => 0⟩,
      ⟨?_, ?_⟩, genR G k, ?_⟩
    · intro j hj
      have hne : j ≠ k := by omega
      show (if j = k then some (genR G j) else none) = none
      rw [if_neg hne]
    · intro j v h
      change (if j = k then some (genR G j) else none) = some v at h
      by_cases hjk : j = k
      · rw [if_pos hjk] at h; exact Option.some.inj h
      · rw [if_neg hjk] at h; cases h
    · intro j _
      exact genR_pos G j
    · show (if k = k then some (genR G k) else none) = some (genR G k)
      rw [if_pos rfl]
  · intro i
    refine ⟨⟨fun j => if j < i then some (genR G j) else none, i, ?_, G i⟩,
      ⟨?_, ?_⟩, fun n => le_refl _⟩
    · intro j hj
      show (if j < i then some (genR G j) else none) = none
      rw [if_neg (Nat.not_lt.2 hj)]
    · intro j v h
      change (if j < i then some (genR G j) else none) = some v at h
      by_cases hji : j < i
      · rw [if_pos hji] at h; exact Option.some.inj h
      · rw [if_neg hji] at h; cases h
    · intro j hj
      change (if j < i then some (genR G j) else none) = none at hj
      by_cases hji : j < i
      · rw [if_pos hji] at hj; cases hj
      · exact genR_gt G i j (Nat.not_lt.1 hji)
  · intro c k v hc hk
    exact hc.1 k v hk
  · intro i
    exact ⟨i, fun k hk => genR_gt G i k hk⟩

/-! ## Part 2: trees, truncation and Konig -/

theorem tree_append {T : List ℕ → Prop} (hT : IsTree T) :
    ∀ (τ σ : List ℕ), T (σ ++ τ) → T σ
  | [], σ, h => by simpa using h
  | a :: τ, σ, h => by
    have h' : T ((σ ++ [a]) ++ τ) := by rw [List.append_assoc]; exact h
    exact hT σ a (tree_append hT τ (σ ++ [a]) h')

theorem trunc_tree {T : List ℕ → Prop} (hT : IsTree T) (b : ℕ → ℕ) : IsTree (truncTree T b) := by
  intro σ a h
  refine ⟨hT σ a h.1, fun i v hv => h.2 i v ?_⟩
  have hi : i < σ.length := (List.getElem?_eq_some_iff.1 hv).1
  rw [List.getElem?_append_left hi]
  exact hv

theorem prefixOf_eq (p : ℕ → ℕ) : ∀ n, prefixOf p n = (List.range n).map p
  | 0 => rfl
  | n + 1 => by
    rw [prefixOf, prefixOf_eq p n, List.range_succ, List.map_append]
    rfl

theorem prefixOf_length (p : ℕ → ℕ) (n : ℕ) : (prefixOf p n).length = n := by
  rw [prefixOf_eq]; simp

theorem prefixOf_get (p : ℕ → ℕ) (n i : ℕ) (h : i < n) : (prefixOf p n)[i]? = some (p i) := by
  rw [prefixOf_eq, List.getElem?_map, List.getElem?_range h]
  rfl

theorem prefixOf_some (p : ℕ → ℕ) (n i v : ℕ) (h : (prefixOf p n)[i]? = some v) : v = p i := by
  have hi : i < n := by
    have := (List.getElem?_eq_some_iff.1 h).1
    rwa [prefixOf_length] at this
  rw [prefixOf_get p n i hi] at h
  exact (Option.some.inj h).symm

def Good (S : List ℕ → Prop) (σ : List ℕ) : Prop :=
  ∀ m, ∃ τ : List ℕ, m ≤ τ.length ∧ S (σ ++ τ)

theorem good_step {T : List ℕ → Prop} (hT : IsTree T) (b : ℕ → ℕ) (σ : List ℕ)
    (hσ : Good (truncTree T b) σ) : ∃ a, Good (truncTree T b) (σ ++ [a]) := by
  by_contra hcon
  push_neg at hcon
  have hm : ∀ a, ∃ m, ∀ τ : List ℕ, m ≤ τ.length → ¬ truncTree T b (σ ++ [a] ++ τ) := by
    intro a
    have := hcon a
    unfold Good at this
    push_neg at this
    exact this
  choose m hm using hm
  obtain ⟨M, hM⟩ : ∃ M, ∀ a, a < b σ.length → m a ≤ M :=
    ⟨bigS (fun a _ => m a) 0 (b σ.length), fun a ha => le_bigS (fun a _ => m a) 0 _ a ha⟩
  obtain ⟨τ, hlen, hS⟩ := hσ (M + 1)
  cases τ with
  | nil => simp at hlen
  | cons a τ' =>
    have hS' : truncTree T b ((σ ++ [a]) ++ τ') := by rw [List.append_assoc]; exact hS
    have ha : a < b σ.length := by
      have h1 : truncTree T b (σ ++ [a]) := tree_append (trunc_tree hT b) τ' _ hS'
      exact h1.2 σ.length a List.getElem?_concat_length
    have hle : m a ≤ M := hM a ha
    have hl : m a ≤ τ'.length := by simp at hlen; omega
    exact hm a τ' hl hS'

def iterL (nx : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => iterL nx n ++ [nx (iterL nx n)]

theorem prefixOf_iterL (nx : List ℕ → ℕ) :
    ∀ n, prefixOf (fun k => nx (iterL nx k)) n = iterL nx n
  | 0 => rfl
  | n + 1 => by
    show prefixOf (fun k => nx (iterL nx k)) n ++ [nx (iterL nx n)] = iterL nx n ++ [nx (iterL nx n)]
    rw [prefixOf_iterL nx n]

theorem konig {T : List ℕ → Prop} (hT : IsTree T) (b : ℕ → ℕ) :
    IsIllFounded (truncTree T b) ↔ HasAllLevels (truncTree T b) := by
  constructor
  · rintro ⟨p, hp⟩ n
    exact ⟨prefixOf p n, prefixOf_length p n, hp n⟩
  · intro hall
    have hstep : ∀ σ, ∃ a, Good (truncTree T b) σ → Good (truncTree T b) (σ ++ [a]) := by
      intro σ
      by_cases h : Good (truncTree T b) σ
      · obtain ⟨a, ha⟩ := good_step hT b σ h
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose nx hnx using hstep
    have hgood : ∀ n, Good (truncTree T b) (iterL nx n) := by
      intro n
      induction n with
      | zero =>
        intro m
        obtain ⟨σ, hl, hσ⟩ := hall m
        exact ⟨σ, le_of_eq hl.symm, by simpa [iterL] using hσ⟩
      | succ n ih => exact hnx _ ih
    refine ⟨fun k => nx (iterL nx k), fun n => ?_⟩
    rw [prefixOf_iterL]
    obtain ⟨τ, _, h⟩ := hgood n 0
    exact tree_append (trunc_tree hT b) τ _ h

theorem wf_iff_bounded {T : List ℕ → Prop} (r : ℕ → ℕ) (hT : IsTree T)
    (hdom : IsIllFounded T → ∃ p, IsPath T p ∧ StrictlyDominates r p) :
    OMA.S_mo_217707.IsWellFounded T ↔
      ∀ u : List ℕ, ∃ n : ℕ, ∀ σ : List ℕ,
        σ.length = n → BoundedBy (patch u r) σ → ¬ T σ := by
  constructor
  · intro hwf u
    by_contra hcon
    push_neg at hcon
    have hall : HasAllLevels (truncTree T (patch u r)) := by
      intro n
      obtain ⟨σ, h1, h2, h3⟩ := hcon n
      exact ⟨σ, h1, h3, h2⟩
    obtain ⟨p, hp⟩ := (konig hT (patch u r)).2 hall
    exact hwf ⟨p, fun n => (hp n).1⟩
  · intro hb hill
    obtain ⟨p, hp, N, hN⟩ := hdom hill
    obtain ⟨n, hn⟩ := hb ((List.range N).map (fun k => p k + 1))
    apply hn (prefixOf p n) (prefixOf_length p n) _ (hp n)
    intro i v hv
    have hvi := prefixOf_some p n i v hv
    subst hvi
    unfold patch
    by_cases hi : i < N
    · rw [List.getElem?_map, List.getElem?_range hi]
      show p i < p i + 1
      omega
    · have hlen : ((List.range N).map (fun k => p k + 1)).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hlen]
      show p i < r i
      exact hN i (Nat.not_lt.1 hi)

/-! ## Part 3: Kleene-Brouwer -/

theorem kbLt_append_single : ∀ (σ : List ℕ) (a : ℕ), kbLt (σ ++ [a]) σ
  | [], _ => trivial
  | b :: σ, a => by
    show b < b ∨ (b = b ∧ kbLt (σ ++ [a]) σ)
    exact Or.inr ⟨rfl, kbLt_append_single σ a⟩

theorem kbLt_nil_left (τ : List ℕ) : ¬ kbLt [] τ := by
  intro h
  cases τ <;> exact h

theorem kbLt_append_iff : ∀ (π σ τ : List ℕ), kbLt (π ++ σ) (π ++ τ) ↔ kbLt σ τ
  | [], σ, τ => Iff.rfl
  | a :: π, σ, τ => by
    show (a < a ∨ (a = a ∧ kbLt (π ++ σ) (π ++ τ))) ↔ kbLt σ τ
    rw [kbLt_append_iff π σ τ]
    constructor
    · intro h
      rcases h with h | ⟨_, h⟩
      · exact absurd h (lt_irrefl a)
      · exact h
    · intro h
      exact Or.inr ⟨rfl, h⟩

theorem kbLt_cons_le {a b : ℕ} {σ τ : List ℕ} (h : kbLt (a :: σ) (b :: τ)) : a ≤ b := by
  have h' : a < b ∨ (a = b ∧ kbLt σ τ) := h
  rcases h' with h1 | ⟨h1, _⟩
  · exact le_of_lt h1
  · exact le_of_eq h1

theorem kb_of_wf {T : List ℕ → Prop} (h : WellFounded (kbLtOn T)) :
    OMA.S_mo_217707.IsWellFounded T := by
  rintro ⟨p, hp⟩
  obtain ⟨a, ⟨n, rfl⟩, hmin⟩ :=
    h.has_min (Set.range fun n => (⟨prefixOf p n, hp n⟩ : {σ : List ℕ // T σ})) ⟨_, 0, rfl⟩
  exact hmin ⟨prefixOf p (n + 1), hp (n + 1)⟩ ⟨n + 1, rfl⟩
    (kbLt_append_single (prefixOf p n) (p n))

theorem antitone_stable (g : ℕ → ℕ) (N : ℕ) (hg : ∀ n, N ≤ n → g (n + 1) ≤ g n) :
    ∃ M, N ≤ M ∧ ∀ n, M ≤ n → g n = g M := by
  classical
  have hex : ∃ v, ∃ M, N ≤ M ∧ g M = v := ⟨g N, N, le_refl _, rfl⟩
  obtain ⟨M, hNM, hM⟩ := Nat.find_spec hex
  have hmin : ∀ n, N ≤ n → g M ≤ g n := by
    intro n hn
    rw [hM]
    exact Nat.find_min' hex ⟨n, hn, rfl⟩
  have hdec : ∀ d, g (M + d) ≤ g M := by
    intro d
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact le_trans (hg (M + d) (by omega)) ih
  refine ⟨M, hNM, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact le_antisymm (hdec d) (hmin _ (by omega))

theorem kb_step (x : ℕ → List ℕ) (hdesc : ∀ n, kbLt (x (n + 1)) (x n)) (N : ℕ) (π : List ℕ)
    (h : ∀ n, N ≤ n → ∃ τ, x n = π ++ τ) :
    ∃ N' a, ∀ n, N' ≤ n → ∃ τ, x n = (π ++ [a]) ++ τ := by
  let t : ℕ → List ℕ := fun n => (x n).drop π.length
  have ht : ∀ n, N ≤ n → x n = π ++ t n := by
    intro n hn
    obtain ⟨τ, hτ⟩ := h n hn
    show x n = π ++ (x n).drop π.length
    rw [hτ, List.drop_left]
  have htd : ∀ n, N ≤ n → kbLt (t (n + 1)) (t n) := by
    intro n hn
    have := hdesc n
    rw [ht (n + 1) (by omega), ht n hn, kbLt_append_iff] at this
    exact this
  have hne : ∀ n, N + 1 ≤ n → ∃ a τ, t n = a :: τ := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := htd m (by omega)
    cases hc : t (m + 1) with
    | nil => rw [hc] at this; exact absurd this (kbLt_nil_left _)
    | cons a τ => exact ⟨a, τ, rfl⟩
  let g : ℕ → ℕ := fun n => (t n).headD 0
  have hg : ∀ n, N + 1 ≤ n → g (n + 1) ≤ g n := by
    intro n hn
    obtain ⟨a, τ, ha⟩ := hne n hn
    obtain ⟨b, τ', hb⟩ := hne (n + 1) (by omega)
    have := htd n (by omega)
    rw [ha, hb] at this
    show (t (n + 1)).headD 0 ≤ (t n).headD 0
    rw [ha, hb]
    exact kbLt_cons_le this
  obtain ⟨M, hM, hMc⟩ := antitone_stable g (N + 1) hg
  refine ⟨M, g M, fun n hn => ?_⟩
  obtain ⟨a, τ, ha⟩ := hne n (by omega)
  have hgn : g n = g M := hMc n hn
  have hga : g n = a := by
    show (t n).headD 0 = a
    simp only [ha, List.headD_cons]
  refine ⟨τ, ?_⟩
  rw [ht n (by omega), ha, ← hga, hgn, List.append_assoc, List.singleton_append]

def iterS (nxt : ℕ × List ℕ → ℕ × List ℕ) : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | k + 1 => nxt (iterS nxt k)

theorem kb_path {T : List ℕ → Prop} (hT : IsTree T) (x : ℕ → List ℕ) (hx : ∀ n, T (x n))
    (hdesc : ∀ n, kbLt (x (n + 1)) (x n)) : IsIllFounded T := by
  have hs : ∀ s : ℕ × List ℕ, ∃ s' : ℕ × List ℕ, ∃ a : ℕ, s'.2 = s.2 ++ [a] ∧
      ((∀ n, s.1 ≤ n → ∃ τ, x n = s.2 ++ τ) → (∀ n, s'.1 ≤ n → ∃ τ, x n = s'.2 ++ τ)) := by
    intro s
    by_cases hq : ∀ n, s.1 ≤ n → ∃ τ, x n = s.2 ++ τ
    · obtain ⟨N', a, hN'⟩ := kb_step x hdesc s.1 s.2 hq
      exact ⟨(N', s.2 ++ [a]), a, rfl, fun _ => hN'⟩
    · exact ⟨(0, s.2 ++ [0]), 0, rfl, fun h => absurd h hq⟩
  choose nxt a hnxt using hs
  have hQ : ∀ k, ∀ n, (iterS nxt k).1 ≤ n → ∃ τ, x n = (iterS nxt k).2 ++ τ := by
    intro k
    induction k with
    | zero => intro n _; exact ⟨x n, rfl⟩
    | succ k ih => exact (hnxt (iterS nxt k)).2 ih
  have hpre : ∀ k, prefixOf (fun j => a (iterS nxt j)) k = (iterS nxt k).2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show prefixOf (fun j => a (iterS nxt j)) k ++ [a (iterS nxt k)] = (nxt (iterS nxt k)).2
      rw [ih, (hnxt (iterS nxt k)).1]
  refine ⟨fun j => a (iterS nxt j), fun k => ?_⟩
  rw [hpre k]
  obtain ⟨τ, hτ⟩ := hQ k (iterS nxt k).1 (le_refl _)
  have h1 := hx (iterS nxt k).1
  rw [hτ] at h1
  exact tree_append hT τ _ h1

theorem wf_of_kb {T : List ℕ → Prop} (hT : IsTree T) (h : OMA.S_mo_217707.IsWellFounded T) :
    WellFounded (kbLtOn T) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun f => h (kb_path hT (fun n => (f.1 n).1) (fun n => (f.1 n).2) (fun n => f.2 n))⟩

theorem kb_equiv (T : List ℕ → Prop) (hT : IsTree T) :
    OMA.S_mo_217707.IsWellFounded T ↔ WellFounded (kbLtOn T) :=
  ⟨wf_of_kb hT, kb_of_wf⟩

/-! ## Part 4: arithmetic -/

theorem pe0 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 0 = a := rfl
theorem peS (a : ℕ) (env : ℕ → ℕ) (n : ℕ) : pushEnv a env (n + 1) = env n := rfl
theorem pe1 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 1 = env 0 := rfl
theorem pe2 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 2 = env 1 := rfl
theorem pe3 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 3 = env 2 := rfl
theorem pe4 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 4 = env 3 := rfl
theorem pe5 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 5 = env 4 := rfl
theorem pe6 (a : ℕ) (env : ℕ → ℕ) : pushEnv a env 6 = env 5 := rfl

def renT (ρ : ℕ → ℕ) : ArithTerm → ArithTerm
  | .var i => .var (ρ i)
  | .zero => .zero
  | .succ t => .succ (renT ρ t)
  | .add a b => .add (renT ρ a) (renT ρ b)
  | .mul a b => .mul (renT ρ a) (renT ρ b)
  | .oracle t => .oracle (renT ρ t)

def liftR (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

def renF : (ℕ → ℕ) → ArithFormula → ArithFormula
  | ρ, .eq a b => .eq (renT ρ a) (renT ρ b)
  | ρ, .lt a b => .lt (renT ρ a) (renT ρ b)
  | ρ, .not φ => .not (renF ρ φ)
  | ρ, .and φ ψ => .and (renF ρ φ) (renF ρ ψ)
  | ρ, .ex φ => .ex (renF (liftR ρ) φ)

theorem evalTerm_renT (o : ℕ → ℕ) (ρ : ℕ → ℕ) (env : ℕ → ℕ) :
    ∀ t, evalTerm o env (renT ρ t) = evalTerm o (fun i => env (ρ i)) t
  | .var i => rfl
  | .zero => rfl
  | .succ t => by simp only [renT, evalTerm, evalTerm_renT o ρ env t]
  | .add a b => by simp only [renT, evalTerm, evalTerm_renT o ρ env a, evalTerm_renT o ρ env b]
  | .mul a b => by simp only [renT, evalTerm, evalTerm_renT o ρ env a, evalTerm_renT o ρ env b]
  | .oracle t => by simp only [renT, evalTerm, evalTerm_renT o ρ env t]

theorem evalF_renF (o : ℕ → ℕ) : ∀ (φ : ArithFormula) (ρ : ℕ → ℕ) (env : ℕ → ℕ),
    evalFormula o env (renF ρ φ) ↔ evalFormula o (fun i => env (ρ i)) φ
  | .eq a b, ρ, env => by simp only [renF, evalFormula, evalTerm_renT]
  | .lt a b, ρ, env => by simp only [renF, evalFormula, evalTerm_renT]
  | .not φ, ρ, env => by simp only [renF, evalFormula, evalF_renF o φ ρ env]
  | .and φ ψ, ρ, env => by
    simp only [renF, evalFormula, evalF_renF o φ ρ env, evalF_renF o ψ ρ env]
  | .ex φ, ρ, env => by
    have h : ∀ a, (fun i => pushEnv a env (liftR ρ i)) = pushEnv a (fun i => env (ρ i)) := by
      intro a; funext i; cases i <;> rfl
    show (∃ a, evalFormula o (pushEnv a env) (renF (liftR ρ) φ)) ↔
      ∃ a, evalFormula o (pushEnv a (fun i => env (ρ i))) φ
    apply exists_congr
    intro a
    rw [evalF_renF o φ (liftR ρ), h a]

def fAll (φ : ArithFormula) : ArithFormula := .not (.ex (.not φ))
def fImp (φ ψ : ArithFormula) : ArithFormula := .not (.and φ (.not ψ))
def fOr (φ ψ : ArithFormula) : ArithFormula := .not (.and (.not φ) (.not ψ))

theorem eval_fAll (o env : ℕ → ℕ) (φ : ArithFormula) :
    evalFormula o env (fAll φ) ↔ ∀ a, evalFormula o (pushEnv a env) φ := by
  simp only [fAll, evalFormula, not_exists, not_not]

theorem eval_fImp (o env : ℕ → ℕ) (φ ψ : ArithFormula) :
    evalFormula o env (fImp φ ψ) ↔ (evalFormula o env φ → evalFormula o env ψ) := by
  simp only [fImp, evalFormula, not_and, not_not]

theorem eval_fOr (o env : ℕ → ℕ) (φ ψ : ArithFormula) :
    evalFormula o env (fOr φ ψ) ↔ (evalFormula o env φ ∨ evalFormula o env ψ) := by
  simp only [fOr, evalFormula]
  tauto

/-! ### Pairing and beta coding -/

theorem tri_succ (s : ℕ) : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + s + 1 := by
  have h : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
  rw [h]
  omega

theorem natPair_inj {a b a' b' : ℕ} (h : natPair a b = natPair a' b') : a = a' ∧ b = b' := by
  unfold natPair at h
  have key : ∀ s t : ℕ, s < t → s * (s + 1) / 2 + s < t * (t + 1) / 2 := by
    intro s t hst
    have h1 := tri_succ s
    have h2 : (s + 1) * (s + 1 + 1) / 2 ≤ t * (t + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hst (by omega))
    omega
  have hs : a + b = a' + b' := by
    rcases lt_trichotomy (a + b) (a' + b') with hlt | heq | hgt
    · have := key _ _ hlt; omega
    · exact heq
    · have := key _ _ hgt; omega
  rw [hs] at h
  omega

theorem pair_spec (a b x : ℕ) : x + x = (a + b) * (a + b + 1) + b + b ↔ x = natPair a b := by
  have h2 : (a + b) * (a + b + 1) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_succ_self (a + b))
  unfold natPair
  omega

theorem mod_spec (c m v : ℕ) (hm : 0 < m) : (∃ q, c = q * m + v ∧ v < m) ↔ v = c % m := by
  constructor
  · rintro ⟨q, rfl, hv⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  · rintro rfl
    exact ⟨c / m, (Nat.div_add_mod' c m).symm, Nat.mod_lt c hm⟩

def fPair (a b x : ℕ) : ArithFormula :=
  .eq (.add (.var x) (.var x))
    (.add (.add (.mul (.add (.var a) (.var b)) (.succ (.add (.var a) (.var b)))) (.var b)) (.var b))

theorem eval_fPair (o env : ℕ → ℕ) (a b x : ℕ) :
    evalFormula o env (fPair a b x) ↔ env x = natPair (env a) (env b) := by
  simp only [fPair, evalFormula, evalTerm]
  exact pair_spec _ _ _

def fBeta (c d i v : ℕ) : ArithFormula :=
  .ex (.and (.eq (.var (c + 1)) (.add (.mul (.var 0)
      (.add (.succ .zero) (.mul (.succ (.var (i + 1))) (.var (d + 1))))) (.var (v + 1))))
    (.lt (.var (v + 1)) (.add (.succ .zero) (.mul (.succ (.var (i + 1))) (.var (d + 1))))))

theorem eval_fBeta (o env : ℕ → ℕ) (c d i v : ℕ) :
    evalFormula o env (fBeta c d i v) ↔ env v = godelBeta (env c) (env d) (env i) := by
  simp only [fBeta, evalFormula, evalTerm, pe0, peS, Nat.zero_add]
  unfold godelBeta
  exact mod_spec (env c) (1 + (env i + 1) * env d) (env v) (by omega)

def fBnd (m c' d' n c d : ℕ) : ArithFormula :=
  fAll (fImp (.lt (.var 0) (.var (n + 1)))
    (.ex (.and (fBeta (c + 1 + 1) (d + 1 + 1) 1 0)
      (fOr (.and (.lt (.var 1) (.var (m + 1 + 1)))
              (.ex (.and (fBeta (c' + 1 + 1 + 1) (d' + 1 + 1 + 1) 2 0) (.lt (.var 1) (.var 0)))))
           (.and (.not (.lt (.var 1) (.var (m + 1 + 1)))) (.lt (.var 0) (.oracle (.var 1))))))))

theorem eval_fBnd (r env : ℕ → ℕ) (m c' d' n c d : ℕ) :
    evalFormula r env (fBnd m c' d' n c d) ↔
      ∀ i, i < env n → godelBeta (env c) (env d) i <
        (if i < env m then godelBeta (env c') (env d') i else r i) := by
  simp only [fBnd, eval_fAll, eval_fImp, eval_fOr, evalFormula, evalTerm, eval_fBeta,
    pe0, pe1, pe2, peS]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨v, hv, h⟩
    rcases h with ⟨him, w, hw, hvw⟩ | ⟨him, hvr⟩
    · rw [if_pos him, ← hv, ← hw]; exact hvw
    · rw [if_neg him, ← hv]; exact hvr
  · intro h
    refine ⟨godelBeta (env c) (env d) i, rfl, ?_⟩
    by_cases him : i < env m
    · rw [if_pos him] at h; exact Or.inl ⟨him, _, rfl, h⟩
    · rw [if_neg him] at h; exact Or.inr ⟨him, h⟩

def fCode (φ : ArithFormula) (e n c d : ℕ) : ArithFormula :=
  .ex (.ex (.ex (.and (fPair (c + 1 + 1 + 1) (d + 1 + 1 + 1) 0)
    (.and (fPair (n + 1 + 1 + 1) 0 1)
      (.and (fPair (e + 1 + 1 + 1) 1 2) (renF (fun _ => 2) φ))))))

theorem eval_fCode (o env : ℕ → ℕ) (φ : ArithFormula) (e n c d : ℕ) :
    evalFormula o env (fCode φ e n c d) ↔
      evalFormula o (fun _ => natPair (env e) (natPair (env n) (natPair (env c) (env d)))) φ := by
  simp only [fCode, evalFormula, eval_fPair, evalF_renF, pe0, pe1, pe2, peS]
  constructor
  · rintro ⟨x, y, z, hz, hy, hx, h⟩
    subst hz
    subst hy
    subst hx
    exact h
  · intro h
    exact ⟨_, _, _, rfl, rfl, rfl, h⟩

def fWF (φ : ArithFormula) : ArithFormula :=
  fAll (fAll (fAll (.ex (fAll (fAll (fImp (fBnd 5 4 3 2 1 0) (.not (fCode φ 6 2 1 0))))))))

theorem eval_fWF (r : ℕ → ℕ) (φ : ArithFormula) (e : ℕ) :
    evalFormula r (fun _ => e) (fWF φ) ↔ ∀ m c' d' : ℕ, ∃ n : ℕ, ∀ c d : ℕ,
      (∀ i, i < n → godelBeta c d i < (if i < m then godelBeta c' d' i else r i)) →
      ¬ evalFormula r (fun _ => natPair e (natPair n (natPair c d))) φ := by
  simp only [fWF, eval_fAll, eval_fImp, evalFormula, eval_fBnd, eval_fCode,
    pe0, pe1, pe2, pe3, pe4, pe5, pe6, peS]
  exact Iff.rfl

theorem beta_surj (l : List ℕ) : ∃ c d, betaList l.length c d = l := by
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, ?_⟩
  apply List.ext_getElem
  · simp [betaList]
  · intro i h1 h2
    simp only [betaList, List.getElem_map, List.getElem_range]
    have h3 : godelBeta (Nat.unbeta l).unpair.1 (Nat.unbeta l).unpair.2 i =
        Nat.beta (Nat.unbeta l) i := by
      unfold godelBeta Nat.beta
      rw [Nat.add_comm 1]
    rw [h3]
    exact Nat.beta_unbeta_coe l ⟨i, h2⟩

theorem betaList_length (n c d : ℕ) : (betaList n c d).length = n := by
  simp [betaList]

theorem betaList_get (n c d i : ℕ) (h : i < n) :
    (betaList n c d)[i]? = some (godelBeta c d i) := by
  simp [betaList, List.getElem?_range h]

theorem betaList_get_none (n c d i : ℕ) (h : n ≤ i) : (betaList n c d)[i]? = none :=
  List.getElem?_eq_none (by rw [betaList_length]; exact h)

theorem patch_betaList (m c d : ℕ) (r : ℕ → ℕ) (i : ℕ) :
    patch (betaList m c d) r i = if i < m then godelBeta c d i else r i := by
  by_cases h : i < m
  · simp only [patch, betaList_get m c d i h, if_pos h]
  · simp only [patch, betaList_get_none m c d i (Nat.not_lt.1 h), if_neg h]

theorem boundedBy_betaList (b : ℕ → ℕ) (n c d : ℕ) :
    BoundedBy b (betaList n c d) ↔ ∀ i, i < n → godelBeta c d i < b i := by
  constructor
  · intro h i hi
    exact h i _ (betaList_get n c d i hi)
  · intro h i v hv
    have hi : i < n := by
      have := (List.getElem?_eq_some_iff.1 hv).1
      rwa [betaList_length] at this
    rw [betaList_get n c d i hi] at hv
    obtain rfl := Option.some.inj hv
    exact h i hi

theorem tfc_iff (F : ℕ → List ℕ → Prop) (e n c d : ℕ) :
    TreeFamilyCode F (natPair e (natPair n (natPair c d))) ↔ F e (betaList n c d) := by
  constructor
  · rintro ⟨e', n', c', d', hx, hF⟩
    obtain ⟨h1, hx2⟩ := natPair_inj hx
    obtain ⟨h2, hx3⟩ := natPair_inj hx2
    obtain ⟨h3, h4⟩ := natPair_inj hx3
    subst h1 h2 h3 h4
    exact hF
  · intro h
    exact ⟨e, n, c, d, rfl, h⟩

theorem wf_arith_iff (F : ℕ → List ℕ → Prop) (r : ℕ → ℕ) (e : ℕ) (hT : IsTree (F e))
    (hdom : IsIllFounded (F e) → ∃ p, IsPath (F e) p ∧ StrictlyDominates r p) :
    OMA.S_mo_217707.IsWellFounded (F e) ↔ ∀ m c' d' : ℕ, ∃ n : ℕ, ∀ c d : ℕ,
      (∀ i, i < n → godelBeta c d i < (if i < m then godelBeta c' d' i else r i)) →
      ¬ TreeFamilyCode F (natPair e (natPair n (natPair c d))) := by
  rw [wf_iff_bounded r hT hdom]
  constructor
  · intro h m c' d'
    obtain ⟨n, hn⟩ := h (betaList m c' d')
    refine ⟨n, fun c d hb => ?_⟩
    rw [tfc_iff]
    refine hn _ (betaList_length n c d) ?_
    rw [boundedBy_betaList]
    intro i hi
    rw [patch_betaList]
    exact hb i hi
  · intro h u
    obtain ⟨c', d', hu⟩ := beta_surj u
    obtain ⟨n, hn⟩ := h u.length c' d'
    refine ⟨n, fun σ hσ hb => ?_⟩
    obtain ⟨c, d, hcd⟩ := beta_surj σ
    rw [hσ] at hcd
    rw [← hcd, ← tfc_iff F]
    refine hn c d (fun i hi => ?_)
    rw [← hcd, boundedBy_betaList] at hb
    have := hb i hi
    rw [← hu, patch_betaList] at this
    exact this

theorem collapse (r : ℕ → ℕ) (F : ℕ → (List ℕ → Prop)) (hT : ∀ e, IsTree (F e))
    (hF : ArithIn r (TreeFamilyCode F))
    (hdom : ∀ e, IsIllFounded (F e) → ∃ p, IsPath (F e) p ∧ StrictlyDominates r p) :
    ArithIn r (fun e => OMA.S_mo_217707.IsWellFounded (F e)) := by
  obtain ⟨φ, hφ⟩ := hF
  refine ⟨fWF φ, fun e => ?_⟩
  show OMA.S_mo_217707.IsWellFounded (F e) ↔ evalFormula r (fun _ => e) (fWF φ)
  rw [eval_fWF, wf_arith_iff F r e (hT e) (hdom e)]
  simp only [hφ]

/-! ### Oracle elimination -/

def gr (fA : ArithFormula) : ArithTerm → ℕ → (ℕ → ℕ) → ArithFormula
  | .var i, oi, vm => .eq (.var oi) (.var (vm i))
  | .zero, oi, _ => .eq (.var oi) .zero
  | .succ t, oi, vm =>
    .ex (.and (gr fA t 0 (fun i => vm i + 1)) (.eq (.var (oi + 1)) (.succ (.var 0))))
  | .add a b, oi, vm =>
    .ex (.ex (.and (.and (gr fA a 1 (fun i => vm i + 1 + 1)) (gr fA b 0 (fun i => vm i + 1 + 1)))
      (.eq (.var (oi + 1 + 1)) (.add (.var 1) (.var 0)))))
  | .mul a b, oi, vm =>
    .ex (.ex (.and (.and (gr fA a 1 (fun i => vm i + 1 + 1)) (gr fA b 0 (fun i => vm i + 1 + 1)))
      (.eq (.var (oi + 1 + 1)) (.mul (.var 1) (.var 0)))))
  | .oracle t, oi, vm =>
    .ex (.and (gr fA t 0 (fun i => vm i + 1))
      (fOr (.and (renF (fun _ => 0) fA) (.eq (.var (oi + 1)) (.succ .zero)))
           (.and (.not (renF (fun _ => 0) fA)) (.eq (.var (oi + 1)) .zero))))

theorem eval_gr (r : ℕ → ℕ) (A : ℕ → Prop) (fA : ArithFormula)
    (hA : ∀ x, A x ↔ evalFormula r (fun _ => x) fA) :
    ∀ (t : ArithTerm) (oi : ℕ) (vm : ℕ → ℕ) (env : ℕ → ℕ),
      evalFormula r env (gr fA t oi vm) ↔ env oi = evalTerm (charFn A) (fun i => env (vm i)) t
  | .var i, oi, vm, env => Iff.rfl
  | .zero, oi, vm, env => Iff.rfl
  | .succ t, oi, vm, env => by
    simp only [gr, evalFormula, evalTerm, eval_gr r A fA hA t, pe0, peS]
    constructor
    · rintro ⟨z, rfl, h⟩; exact h
    · intro h; exact ⟨_, rfl, h⟩
  | .add a b, oi, vm, env => by
    simp only [gr, evalFormula, evalTerm, eval_gr r A fA hA a, eval_gr r A fA hA b,
      pe0, pe1, peS]
    constructor
    · rintro ⟨z1, z2, ⟨rfl, rfl⟩, h⟩; exact h
    · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  | .mul a b, oi, vm, env => by
    simp only [gr, evalFormula, evalTerm, eval_gr r A fA hA a, eval_gr r A fA hA b,
      pe0, pe1, peS]
    constructor
    · rintro ⟨z1, z2, ⟨rfl, rfl⟩, h⟩; exact h
    · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  | .oracle t, oi, vm, env => by
    simp only [gr, evalFormula, evalTerm, eval_gr r A fA hA t, eval_fOr, evalF_renF,
      pe0, peS, ← hA]
    constructor
    · rintro ⟨z, rfl, h⟩
      unfold charFn
      split_ifs with hz
      · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · omega
        · exact absurd hz h1
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hz
        · omega
    · intro h
      refine ⟨_, rfl, ?_⟩
      unfold charFn at h
      split_ifs at h with hz
      · exact Or.inl ⟨hz, by omega⟩
      · exact Or.inr ⟨hz, by omega⟩

def trF (fA : ArithFormula) : ArithFormula → ArithFormula
  | .eq a b => .ex (.ex (.and (.and (gr fA a 1 (fun i => i + 1 + 1)) (gr fA b 0 (fun i => i + 1 + 1)))
      (.eq (.var 1) (.var 0))))
  | .lt a b => .ex (.ex (.and (.and (gr fA a 1 (fun i => i + 1 + 1)) (gr fA b 0 (fun i => i + 1 + 1)))
      (.lt (.var 1) (.var 0))))
  | .not φ => .not (trF fA φ)
  | .and φ ψ => .and (trF fA φ) (trF fA ψ)
  | .ex φ => .ex (trF fA φ)

theorem eval_trF (r : ℕ → ℕ) (A : ℕ → Prop) (fA : ArithFormula)
    (hA : ∀ x, A x ↔ evalFormula r (fun _ => x) fA) :
    ∀ (φ : ArithFormula) (env : ℕ → ℕ),
      evalFormula r env (trF fA φ) ↔ evalFormula (charFn A) env φ
  | .eq a b, env => by
    simp only [trF, evalFormula, evalTerm, eval_gr r A fA hA, pe0, pe1, peS]
    constructor
    · rintro ⟨z1, z2, ⟨rfl, rfl⟩, h⟩; exact h
    · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  | .lt a b, env => by
    simp only [trF, evalFormula, evalTerm, eval_gr r A fA hA, pe0, pe1, peS]
    constructor
    · rintro ⟨z1, z2, ⟨rfl, rfl⟩, h⟩; exact h
    · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  | .not φ, env => by simp only [trF, evalFormula, eval_trF r A fA hA φ]
  | .and φ ψ, env => by
    simp only [trF, evalFormula, eval_trF r A fA hA φ, eval_trF r A fA hA ψ]
  | .ex φ, env => by simp only [trF, evalFormula, eval_trF r A fA hA φ]

theorem arith_trans (r : ℕ → ℕ) (A P : ℕ → Prop) (hA : ArithIn r A)
    (hP : ArithIn (charFn A) P) : ArithIn r P := by
  obtain ⟨fA, hfA⟩ := hA
  obtain ⟨ψ, hψ⟩ := hP
  exact ⟨trF fA ψ, fun x => (hψ x).trans (eval_trF r A fA hfA ψ _).symm⟩

theorem tower (r : ℕ → ℕ) (F : ℕ → ℕ → (List ℕ → Prop)) (hT : ∀ k e, IsTree (F k e))
    (h0 : ArithIn r (TreeFamilyCode (F 0)))
    (hs : ∀ k, ArithIn (charFn (fun e => OMA.S_mo_217707.IsWellFounded (F k e)))
      (TreeFamilyCode (F (k + 1))))
    (hdom : ∀ k e, IsIllFounded (F k e) → ∃ p, IsPath (F k e) p ∧ StrictlyDominates r p) :
    ∀ k : ℕ, ArithIn r (fun e => OMA.S_mo_217707.IsWellFounded (F k e)) := by
  intro k
  induction k with
  | zero => exact collapse r (F 0) (hT 0) h0 (hdom 0)
  | succ k ih =>
    exact collapse r (F (k + 1)) (hT (k + 1)) (arith_trans r _ _ ih (hs k)) (hdom (k + 1))

/-! ## Part 5: diagonalization -/

def encT : ArithTerm → ℕ
  | .var i => Nat.pair 0 i
  | .zero => Nat.pair 1 0
  | .succ t => Nat.pair 2 (encT t)
  | .add a b => Nat.pair 3 (Nat.pair (encT a) (encT b))
  | .mul a b => Nat.pair 4 (Nat.pair (encT a) (encT b))
  | .oracle t => Nat.pair 5 (encT t)

theorem encT_inj : ∀ s t : ArithTerm, encT s = encT t → s = t := by
  intro s
  induction s with
  | var i =>
    intro t h
    cases t <;> simp [encT, Nat.pair_eq_pair] at h ⊢
    exact h
  | zero =>
    intro t h
    cases t <;> simp [encT, Nat.pair_eq_pair] at h ⊢
  | succ s ih =>
    intro t h
    cases t <;> simp [encT, Nat.pair_eq_pair] at h ⊢
    exact ih _ h
  | add a b iha ihb =>
    intro t h
    cases t <;> simp [encT, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩
  | mul a b iha ihb =>
    intro t h
    cases t <;> simp [encT, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩
  | oracle s ih =>
    intro t h
    cases t <;> simp [encT, Nat.pair_eq_pair] at h ⊢
    exact ih _ h

def encF : ArithFormula → ℕ
  | .eq a b => Nat.pair 0 (Nat.pair (encT a) (encT b))
  | .lt a b => Nat.pair 1 (Nat.pair (encT a) (encT b))
  | .not φ => Nat.pair 2 (encF φ)
  | .and φ ψ => Nat.pair 3 (Nat.pair (encF φ) (encF ψ))
  | .ex φ => Nat.pair 4 (encF φ)

theorem encF_inj : ∀ s t : ArithFormula, encF s = encF t → s = t := by
  intro s
  induction s with
  | eq a b =>
    intro t h
    cases t <;> simp [encF, Nat.pair_eq_pair] at h ⊢
    exact ⟨encT_inj _ _ h.1, encT_inj _ _ h.2⟩
  | lt a b =>
    intro t h
    cases t <;> simp [encF, Nat.pair_eq_pair] at h ⊢
    exact ⟨encT_inj _ _ h.1, encT_inj _ _ h.2⟩
  | not φ ih =>
    intro t h
    cases t <;> simp [encF, Nat.pair_eq_pair] at h ⊢
    exact ih _ h
  | and φ ψ ih1 ih2 =>
    intro t h
    cases t <;> simp [encF, Nat.pair_eq_pair] at h ⊢
    exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | ex φ ih =>
    intro t h
    cases t <;> simp [encF, Nat.pair_eq_pair] at h ⊢
    exact ih _ h

theorem nontriv (r : ℕ → ℕ) : ∃ P : ℕ → Prop, ¬ ArithIn r P := by
  refine ⟨fun x => ∀ φ, encF φ = x → ¬ evalFormula r (fun _ => x) φ, ?_⟩
  rintro ⟨φ0, h0⟩
  have key := h0 (encF φ0)
  by_cases hv : evalFormula r (fun _ => encF φ0) φ0
  · exact (key.2 hv) φ0 rfl hv
  · apply hv
    apply key.1
    intro φ hφ
    rw [encF_inj _ _ hφ]
    exact hv

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_217707.main :=
  ⟨⟨Sol.hle_refl, Sol.hle_trans, Sol.centered, Sol.dom_dense, Sol.bound_dense, Sol.generic⟩,
   ⟨fun _ b hT => Sol.konig hT b, fun _ r hT hdom => Sol.wf_iff_bounded r hT hdom⟩,
   Sol.kb_equiv,
   ⟨Sol.collapse, Sol.arith_trans, Sol.tower⟩,
   Sol.nontriv⟩
