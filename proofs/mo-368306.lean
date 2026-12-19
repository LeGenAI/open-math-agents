import OMAStatements.S_mo_368306
import Mathlib

namespace Sol

open OMA.S_mo_368306

/-! Rooted trees: ancestors and walks -/

def Anc {t : Nat} (T : OMA.S_mo_368306.RootedTree t) (a x : Fin t) : Prop :=
  ∃ k : Nat, T.parent^[k] x = a

theorem parent_val_le {t : Nat} (T : OMA.S_mo_368306.RootedTree t) (x : Fin t) :
    (T.parent x).val ≤ x.val := by
  by_cases h : x.val = 0
  · have h0 := T.root_parent
    have hx : x = ⟨0, T.pos⟩ := Fin.ext h
    rw [hx]
    omega
  · have := T.parent_lt x h
    omega

theorem anc_refl {t : Nat} (T : OMA.S_mo_368306.RootedTree t) (x : Fin t) : Anc T x x :=
  ⟨0, rfl⟩

theorem anc_val_le {t : Nat} (T : OMA.S_mo_368306.RootedTree t) {a x : Fin t}
    (h : Anc T a x) : a.val ≤ x.val := by
  obtain ⟨k, hk⟩ := h
  subst hk
  induction k generalizing x with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (ih (x := T.parent x)) (parent_val_le T x)

theorem anc_parent_of_ne {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {a x : Fin t}
    (h : Anc T a x) (hne : x ≠ a) : Anc T a (T.parent x) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact (hne hk).elim
  | succ k => exact ⟨k, hk⟩

theorem anc_of_parent {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {a x : Fin t}
    (h : Anc T a (T.parent x)) : Anc T a x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, hk⟩

theorem walk_head {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {A : Fin t → Bool}
    {x y : Fin t} (h : TreeWalk T A x y) : A x = true := by
  cases h with
  | refl h => exact h
  | step h _ _ => exact h

theorem walk_mono {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {A A' : Fin t → Bool}
    (hAA : ∀ x, A x = true → A' x = true) {x y : Fin t} (h : TreeWalk T A x y) :
    TreeWalk T A' x y := by
  induction h with
  | refl h => exact TreeWalk.refl (hAA _ h)
  | step h1 h2 _ ih => exact TreeWalk.step (hAA _ h1) h2 ih

theorem walk_trans {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {A : Fin t → Bool}
    {x y z : Fin t} (h1 : TreeWalk T A x y) : TreeWalk T A y z → TreeWalk T A x z := by
  induction h1 with
  | refl _ => exact id
  | step h h' _ ih => exact fun h2 => TreeWalk.step h h' (ih h2)

theorem walk_exit {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {A : Fin t → Bool}
    {p y z : Fin t} (hw : TreeWalk T A y z) : Anc T p y → ¬ Anc T p z → A p = true := by
  induction hw with
  | refl _ => intro h1 h2; exact absurd h1 h2
  | @step x y' z' hAx hadj _ ih =>
    intro hx hz
    by_cases hy' : Anc T p y'
    · exact ih hy' hz
    · rcases hadj with ⟨_, hpx⟩ | ⟨_, hpy⟩
      · by_cases hxp : x = p
        · rw [← hxp]; exact hAx
        · subst hpx
          exact absurd (anc_parent_of_ne hx hxp) hy'
      · subst hpy
        exact absurd (anc_of_parent hx) hy'

theorem walk_anc {t : Nat} {T : OMA.S_mo_368306.RootedTree t} {A : Fin t → Bool}
    {a x y : Fin t} (hmin : ∀ z, A z = true → a.val ≤ z.val) (hw : TreeWalk T A x y) :
    Anc T a x → Anc T a y := by
  induction hw with
  | refl _ => exact id
  | @step x y' z' hAx hadj hw' ih =>
    intro hx
    apply ih
    rcases hadj with ⟨hx0, hpx⟩ | ⟨_, hpy⟩
    · subst hpx
      by_cases hxa : x = a
      · exfalso
        subst hxa
        have h1 := hmin _ (walk_head hw')
        have h2 := T.parent_lt x hx0
        omega
      · exact anc_parent_of_ne hx hxa
    · subst hpy
      exact anc_of_parent hx

theorem subtree_helly {t : Nat} (T : OMA.S_mo_368306.RootedTree t)
    (P : (Fin t → Bool) → Prop)
    (hne : ∃ A, P A) (hsub : ∀ A, P A → IsSubtree T A)
    (hint : ∀ A A', P A → P A' → ∃ x, A x = true ∧ A' x = true) :
    ∃ x, ∀ A, P A → A x = true := by
  classical
  have hmin : ∀ A, P A → ∃ a, A a = true ∧ ∀ z, A z = true → a.val ≤ z.val := by
    intro A hA
    obtain ⟨⟨x0, hx0⟩, _⟩ := hsub A hA
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun z => A z = true)) (fun z => z.val)
      ⟨x0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
    exact ⟨a, (Finset.mem_filter.1 ha).2,
      fun z hz => hamin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)⟩
  obtain ⟨A0, hA0⟩ := hne
  obtain ⟨a0, ha0, ha0min⟩ := hmin A0 hA0
  obtain ⟨x, hxQ, hxmax⟩ := Finset.exists_max_image
    (Finset.univ.filter
      (fun x : Fin t => ∃ A, P A ∧ A x = true ∧ ∀ z, A z = true → x.val ≤ z.val))
    (fun z => z.val)
    ⟨a0, Finset.mem_filter.2 ⟨Finset.mem_univ _, A0, hA0, ha0, ha0min⟩⟩
  obtain ⟨B, hB, hBx, hBmin⟩ := (Finset.mem_filter.1 hxQ).2
  refine ⟨x, fun A hA => ?_⟩
  obtain ⟨a, ha, hamin⟩ := hmin A hA
  obtain ⟨y, hyA, hyB⟩ := hint A B hA hB
  have hxy : Anc T x y := walk_anc hBmin ((hsub B hB).2 x y hBx hyB) (anc_refl T x)
  by_cases hxa : Anc T x a
  · have h1 : x.val ≤ a.val := anc_val_le T hxa
    have h2 : a.val ≤ x.val :=
      hxmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, A, hA, ha, hamin⟩)
    have hxa' : x = a := Fin.ext (by omega)
    rw [hxa']
    exact ha
  · exact walk_exit ((hsub A hA).2 y a hyA ha) hxy hxa

/-! From vertex sets to node sets of a decomposition -/

def nodeSet {n m t : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    (C : Fin n → Bool) : Fin t → Bool :=
  fun u => decide (∃ v, C v = true ∧ D.bag u v = true)

theorem nodeSet_iff {n m t : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    (C : Fin n → Bool) (u : Fin t) :
    nodeSet D C u = true ↔ ∃ v, C v = true ∧ D.bag u v = true := by
  simp only [nodeSet, decide_eq_true_eq]

theorem nodeSet_walk {n m t : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    {C : Fin n → Bool} {v v' : Fin n} (hw : WalkIn H C v v') {u' : Fin t} :
    D.bag u' v' = true → ∀ u, D.bag u v = true → TreeWalk D.T (nodeSet D C) u u' := by
  induction hw with
  | @refl a ha =>
    intro hu' u hu
    exact walk_mono (fun x hx => (nodeSet_iff D C x).2 ⟨a, ha, hx⟩)
      ((D.running_intersection a).2 u u' hu hu')
  | @step a b c ha hab _ ih =>
    intro hu' u hu
    obtain ⟨e, he1, he2⟩ := hab
    obtain ⟨w, hwe⟩ := D.edge_covered e
    have h1 : TreeWalk D.T (nodeSet D C) u w :=
      walk_mono (fun x hx => (nodeSet_iff D C x).2 ⟨a, ha, hx⟩)
        ((D.running_intersection a).2 u w hu (hwe a he1))
    exact walk_trans h1 (ih hu' w (hwe b he2))

theorem nodeSet_subtree {n m t : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    {C : Fin n → Bool} (hC : OMA.S_mo_368306.IsConnected H C) :
    IsSubtree D.T (nodeSet D C) := by
  obtain ⟨⟨v0, hv0⟩, hconn⟩ := hC
  obtain ⟨⟨u0, hu0⟩, _⟩ := D.running_intersection v0
  refine ⟨⟨u0, (nodeSet_iff D C u0).2 ⟨v0, hv0, hu0⟩⟩, fun u u' hu hu' => ?_⟩
  obtain ⟨v, hv, hbv⟩ := (nodeSet_iff D C u).1 hu
  obtain ⟨v', hv', hbv'⟩ := (nodeSet_iff D C u').1 hu'
  exact nodeSet_walk D (hconn v v' hv hv') hbv' u hbv

theorem nodeSet_meet {n m t : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    {C C' : Fin n → Bool} (h : Touches H C C') :
    ∃ x, nodeSet D C x = true ∧ nodeSet D C' x = true := by
  rcases h with ⟨v, hv, hv'⟩ | ⟨a, b, ha, hb, e, hea, heb⟩
  · obtain ⟨⟨u, hu⟩, _⟩ := D.running_intersection v
    exact ⟨u, (nodeSet_iff D C u).2 ⟨v, hv, hu⟩, (nodeSet_iff D C' u).2 ⟨v, hv', hu⟩⟩
  · obtain ⟨w, hw⟩ := D.edge_covered e
    exact ⟨w, (nodeSet_iff D C w).2 ⟨a, ha, hw a hea⟩, (nodeSet_iff D C' w).2 ⟨b, hb, hw b heb⟩⟩

theorem ghd_helly {n m t : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    (P : (Fin n → Bool) → Prop) (hne : ∃ C, P C)
    (hconn : ∀ C, P C → OMA.S_mo_368306.IsConnected H C)
    (htouch : ∀ C C', P C → P C' → Touches H C C') :
    ∃ u, ∀ C, P C → ∃ v, C v = true ∧ D.bag u v = true := by
  obtain ⟨x, hx⟩ := subtree_helly D.T (fun A => ∃ C, P C ∧ A = nodeSet D C)
    (by obtain ⟨C, hC⟩ := hne; exact ⟨_, C, hC, rfl⟩)
    (by rintro A ⟨C, hC, rfl⟩; exact nodeSet_subtree D (hconn C hC))
    (by rintro A A' ⟨C, hC, rfl⟩ ⟨C', hC', rfl⟩; exact nodeSet_meet D (htouch C C' hC hC'))
  exact ⟨x, fun C hC => (nodeSet_iff D C x).1 (hx _ ⟨C, hC, rfl⟩)⟩

/-! Part 1 -/

theorem part1 {n m r t k : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (B : HBramble H r)
    (D : GHD H t) (hB : BrambleOrderGt B k) : ¬ D.widthBound k := by
  intro hw
  obtain ⟨u, hu⟩ := ghd_helly D (fun C => ∃ i, B.elem i = C)
    ⟨B.elem ⟨0, B.pos⟩, ⟨0, B.pos⟩, rfl⟩
    (by rintro C ⟨i, rfl⟩; exact B.conn i)
    (by rintro C C' ⟨i, rfl⟩ ⟨j, rfl⟩; exact B.touch i j)
  obtain ⟨i, hi⟩ := hB (D.cover u) (hw u)
  apply hi
  obtain ⟨v, hv, hbag⟩ := hu (B.elem i) ⟨i, rfl⟩
  exact ⟨v, hv, D.bag_covered u v hbag⟩

/-! Part 2 -/

theorem sumFin_add_le {n : Nat} (f g h : Fin n → Nat) (hfg : ∀ i, f i + g i ≤ h i) :
    sumFin f + sumFin g ≤ sumFin h := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hfg _)
    have h2 := hfg ⟨n, Nat.lt_succ_self n⟩
    omega

theorem weight_disjoint {n : Nat} (w : Fin n → Nat) (C C' : Fin n → Bool)
    (h : ∀ v, C v = true → C' v = true → False) :
    weightSum w C + weightSum w C' ≤ sumFin w := by
  unfold weightSum
  apply sumFin_add_le
  intro v
  have hv := h v
  show (if C v = true then w v else 0) + (if C' v = true then w v else 0) ≤ w v
  by_cases h1 : C v = true <;> by_cases h2 : C' v = true
  · exact (hv h1 h2).elim
  · rw [if_pos h1, if_neg h2]; omega
  · rw [if_neg h1, if_pos h2]; omega
  · rw [if_neg h1, if_neg h2]; omega

theorem part2 {n m t k : Nat} {H : OMA.S_mo_368306.Hypergraph n m} (D : GHD H t)
    (hk : D.widthBound k) (w : Fin n → Nat) :
    ∃ L : List (Fin m), L.length ≤ k ∧
      ∀ C : Fin n → Bool, OMA.S_mo_368306.IsConnected H C →
        (∀ v : Fin n, C v = true → ¬ EdgeCoverSet H L v) →
        2 * weightSum w C ≤ sumFin w := by
  by_cases hne : ∃ C, OMA.S_mo_368306.IsConnected H C ∧ sumFin w < 2 * weightSum w C
  · obtain ⟨u, hu⟩ := ghd_helly D
      (fun C => OMA.S_mo_368306.IsConnected H C ∧ sumFin w < 2 * weightSum w C)
      hne (fun C hC => hC.1) (by
        intro C C' hC hC'
        refine Or.inl ?_
        by_contra hdis
        have h1 : sumFin w < 2 * weightSum w C := hC.2
        have h2 : sumFin w < 2 * weightSum w C' := hC'.2
        have h3 := weight_disjoint w C C' (fun v hv hv' => hdis ⟨v, hv, hv'⟩)
        omega)
    refine ⟨D.cover u, hk u, fun C hC hL => ?_⟩
    by_contra hlt
    obtain ⟨v, hv, hbag⟩ := hu C ⟨hC, by omega⟩
    exact hL v hv (D.bag_covered u v hbag)
  · refine ⟨[], Nat.zero_le _, fun C hC _ => ?_⟩
    by_contra hlt
    exact hne ⟨C, hC, by omega⟩

/-! Counting covered vertices -/

theorem cover_card {n m : Nat} (H : OMA.S_mo_368306.Hypergraph n m)
    (hdeg : ∀ e : Fin m, ∃ a b : Nat, ∀ v : Fin n, H.inc e v = true → v.val = a ∨ v.val = b)
    (L : List (Fin m)) :
    ∃ S : Finset Nat, S.card ≤ 2 * L.length ∧ ∀ v : Fin n, EdgeCoverSet H L v → v.val ∈ S := by
  induction L with
  | nil =>
    refine ⟨∅, by simp, fun v hv => ?_⟩
    obtain ⟨e, he, _⟩ := hv
    simp at he
  | cons e L ih =>
    obtain ⟨S, hS, hSv⟩ := ih
    obtain ⟨a, b, hab⟩ := hdeg e
    refine ⟨insert a (insert b S), ?_, ?_⟩
    · have h1 := Finset.card_insert_le a (insert b S)
      have h2 := Finset.card_insert_le b S
      simp only [List.length_cons]
      omega
    · intro v hv
      obtain ⟨e', he', hv'⟩ := hv
      rcases List.mem_cons.1 he' with h | h
      · subst h
        rcases hab v hv' with h' | h'
        · rw [h']; exact Finset.mem_insert_self _ _
        · rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSv v ⟨e', h, hv'⟩))

theorem div_eq_aux {a b n : Nat} (hb : b < n) : (b + a * n) / n = a := by
  rw [Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem mod_eq_aux {a b n : Nat} (hb : b < n) : (b + a * n) % n = b := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem lt_aux {a b n : Nat} (ha : a < n) (hb : b < n) : b + a * n < n * n := by
  have h1 : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have h2 : (a + 1) * n = a * n + n := Nat.succ_mul a n
  omega

/-! Part 3: complete graphs -/

theorem complete_inc {n : Nat} (e : Fin (n * n)) (v : Fin n) :
    (completeHypergraph n).inc e v = true ↔ (v.val = e.val / n ∨ v.val = e.val % n) := by
  simp only [completeHypergraph, decide_eq_true_eq]

def singletonB (n : Nat) (i : Fin n) : Fin n → Bool := fun v => decide (v = i)

theorem singleton_conn {n : Nat} (i : Fin n) :
    OMA.S_mo_368306.IsConnected (completeHypergraph n) (singletonB n i) := by
  refine ⟨⟨i, decide_eq_true rfl⟩, fun u v hu hv => ?_⟩
  have hu' : u = i := of_decide_eq_true hu
  have hv' : v = i := of_decide_eq_true hv
  rw [hu', hv']
  exact WalkIn.refl (decide_eq_true rfl)

theorem singleton_touch {n : Nat} (i j : Fin n) :
    Touches (completeHypergraph n) (singletonB n i) (singletonB n j) := by
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨i, decide_eq_true rfl, decide_eq_true rfl⟩
  · refine Or.inr ⟨i, j, decide_eq_true rfl, decide_eq_true rfl,
      ⟨j.val + i.val * n, lt_aux i.isLt j.isLt⟩, ?_, ?_⟩
    · exact (complete_inc _ _).2 (Or.inl (div_eq_aux j.isLt).symm)
    · exact (complete_inc _ _).2 (Or.inr (mod_eq_aux j.isLt).symm)

def completeBramble (n : Nat) (hn : 1 ≤ n) : HBramble (completeHypergraph n) n where
  pos := by omega
  elem := singletonB n
  conn := singleton_conn
  touch := singleton_touch

theorem complete_order {n k : Nat} (hn : 1 ≤ n) (hk : 2 * k < n) :
    BrambleOrderGt (completeBramble n hn) k := by
  intro L hL
  by_contra hcon
  push_neg at hcon
  obtain ⟨S, hS, hSv⟩ := cover_card (completeHypergraph n)
    (fun e => ⟨e.val / n, e.val % n, fun v hv => (complete_inc e v).1 hv⟩) L
  have hsub : Finset.range n ⊆ S := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    obtain ⟨v, hv, hcov⟩ := hcon ⟨i, hi'⟩
    have hvi : v = ⟨i, hi'⟩ := of_decide_eq_true hv
    have hmem := hSv v hcov
    rw [hvi] at hmem
    exact hmem
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  omega

def oneTree : OMA.S_mo_368306.RootedTree 1 where
  pos := Nat.one_pos
  parent := fun x => x
  root_parent := rfl
  parent_lt := fun i hi => absurd (Nat.lt_one_iff.mp i.isLt) hi

def pairEdge (n : Nat) (i : Fin ((n + 1) / 2)) : Fin (n * n) :=
  ⟨(2 * i.val + 1) % n + (2 * i.val) * n,
    lt_aux (by have := i.isLt; omega) (Nat.mod_lt _ (by have := i.isLt; omega))⟩

theorem pair_cover {n : Nat} (v : Fin n) :
    EdgeCoverSet (completeHypergraph n) (List.ofFn (pairEdge n)) v := by
  have hv := v.isLt
  have hi : v.val / 2 < (n + 1) / 2 := by omega
  refine ⟨pairEdge n ⟨v.val / 2, hi⟩, List.mem_ofFn.2 ⟨_, rfl⟩, ?_⟩
  rw [complete_inc]
  have hb : (2 * (v.val / 2) + 1) % n < n := Nat.mod_lt _ (by omega)
  have he : (pairEdge n ⟨v.val / 2, hi⟩).val =
      (2 * (v.val / 2) + 1) % n + (2 * (v.val / 2)) * n := rfl
  rw [he, div_eq_aux hb, mod_eq_aux hb]
  by_cases h : v.val % 2 = 0
  · left
    omega
  · right
    rw [Nat.mod_eq_of_lt (show 2 * (v.val / 2) + 1 < n by omega)]
    omega

def completeGHD (n : Nat) : GHD (completeHypergraph n) 1 where
  T := oneTree
  bag := fun _ _ => true
  cover := fun _ => List.ofFn (pairEdge n)
  bag_covered := fun _ v _ => pair_cover v
  edge_covered := fun _ => ⟨⟨0, Nat.one_pos⟩, fun _ _ => rfl⟩
  running_intersection := fun _ => ⟨⟨⟨0, Nat.one_pos⟩, rfl⟩, fun x y _ hy => by
    have hxy : x = y := Subsingleton.elim x y
    rw [hxy]
    exact TreeWalk.refl hy⟩

theorem completeGHD_width (n : Nat) : (completeGHD n).widthBound ((n + 1) / 2) := by
  intro u
  show (List.ofFn (pairEdge n)).length ≤ (n + 1) / 2
  exact le_of_eq List.length_ofFn

/-! Part 4: grids -/

theorem grid_inc_h {g r c : Nat} (e : Fin (2 * (g * g))) (v : Fin (g * g)) (hr : r < g)
    (hc : c + 1 < g) (he : e.val = c + r * g) :
    (gridHypergraph g).inc e v = true ↔ (v.val = r * g + c ∨ v.val = r * g + (c + 1)) := by
  have hc0 : c < g := by omega
  have h1 : e.val < g * g := by rw [he]; exact lt_aux hr hc0
  have hd : e.val / g = r := by rw [he]; exact div_eq_aux hc0
  have hm : e.val % g = c := by rw [he]; exact mod_eq_aux hc0
  have h2 : e.val % g + 1 < g := by rw [hm]; exact hc
  simp only [gridHypergraph, if_pos h1, if_pos h2]
  rw [decide_eq_true_eq, hd, hm]

theorem grid_inc_v {g r c : Nat} (e : Fin (2 * (g * g))) (v : Fin (g * g)) (hr : r + 1 < g)
    (hc : c < g) (he : e.val = g * g + (c + r * g)) :
    (gridHypergraph g).inc e v = true ↔ (v.val = r * g + c ∨ v.val = (r + 1) * g + c) := by
  have h1 : ¬ e.val < g * g := by rw [he]; omega
  have hs : e.val - g * g = c + r * g := by rw [he]; omega
  have hd : (e.val - g * g) / g = r := by rw [hs]; exact div_eq_aux hc
  have hm : (e.val - g * g) % g = c := by rw [hs]; exact mod_eq_aux hc
  have h2 : (e.val - g * g) / g + 1 < g := by rw [hd]; exact hr
  simp only [gridHypergraph, if_neg h1, if_pos h2]
  rw [decide_eq_true_eq, hd, hm]

theorem grid_deg {g : Nat} (e : Fin (2 * (g * g))) :
    ∃ a b : Nat, ∀ v : Fin (g * g), (gridHypergraph g).inc e v = true →
      v.val = a ∨ v.val = b := by
  by_cases h1 : e.val < g * g
  · by_cases h2 : e.val % g + 1 < g
    · refine ⟨e.val / g * g + e.val % g, e.val / g * g + (e.val % g + 1), fun v hv => ?_⟩
      simp only [gridHypergraph, if_pos h1, if_pos h2, decide_eq_true_eq] at hv
      exact hv
    · refine ⟨e.val / g * g + e.val % g, e.val / g * g + e.val % g, fun v hv => ?_⟩
      simp only [gridHypergraph, if_pos h1, if_neg h2, decide_eq_true_eq] at hv
      exact Or.inl hv
  · by_cases h2 : (e.val - g * g) / g + 1 < g
    · refine ⟨(e.val - g * g) / g * g + (e.val - g * g) % g,
        ((e.val - g * g) / g + 1) * g + (e.val - g * g) % g, fun v hv => ?_⟩
      simp only [gridHypergraph, if_neg h1, if_pos h2, decide_eq_true_eq] at hv
      exact hv
    · refine ⟨(e.val - g * g) / g * g + (e.val - g * g) % g,
        (e.val - g * g) / g * g + (e.val - g * g) % g, fun v hv => ?_⟩
      simp only [gridHypergraph, if_neg h1, if_neg h2, decide_eq_true_eq] at hv
      exact Or.inl hv

theorem grid_adj_h {g r c : Nat} (hr : r < g) (hc : c + 1 < g) (x y : Fin (g * g))
    (hx : x.val = c + r * g) (hy : y.val = (c + 1) + r * g) :
    PrimalAdj (gridHypergraph g) x y := by
  have he : c + r * g < g * g := lt_aux hr (by omega)
  obtain ⟨e, he'⟩ : ∃ e : Fin (2 * (g * g)), e.val = c + r * g := ⟨⟨_, by omega⟩, rfl⟩
  exact ⟨e, (grid_inc_h e x hr hc he').2 (by omega), (grid_inc_h e y hr hc he').2 (by omega)⟩

theorem grid_adj_v {g r c : Nat} (hr : r + 1 < g) (hc : c < g) (x y : Fin (g * g))
    (hx : x.val = c + r * g) (hy : y.val = c + (r + 1) * g) :
    PrimalAdj (gridHypergraph g) x y := by
  have he : c + r * g < g * g := lt_aux (by omega) hc
  obtain ⟨e, he'⟩ : ∃ e : Fin (2 * (g * g)), e.val = g * g + (c + r * g) :=
    ⟨⟨_, by omega⟩, rfl⟩
  exact ⟨e, (grid_inc_v e x hr hc he').2 (by omega), (grid_inc_v e y hr hc he').2 (by omega)⟩

def crossSet (g : Nat) (i : Fin (g * g)) : Fin (g * g) → Bool :=
  fun v => decide (v.val / g = i.val / g ∨ v.val % g = i.val % g)

theorem crossSet_iff {g : Nat} (i v : Fin (g * g)) :
    crossSet g i v = true ↔ (v.val / g = i.val / g ∨ v.val % g = i.val % g) := by
  simp only [crossSet, decide_eq_true_eq]

theorem walkIn_trans {n m : Nat} {H : OMA.S_mo_368306.Hypergraph n m} {S : Fin n → Bool}
    {u v w : Fin n} (h1 : WalkIn H S u v) : WalkIn H S v w → WalkIn H S u w := by
  induction h1 with
  | refl _ => exact id
  | step h h' _ ih => exact fun h2 => WalkIn.step h h' (ih h2)

theorem primal_symm {n m : Nat} {H : OMA.S_mo_368306.Hypergraph n m} {u v : Fin n}
    (h : PrimalAdj H u v) : PrimalAdj H v u := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h2, h1⟩

theorem walk_path {n m : Nat} {H : OMA.S_mo_368306.Hypergraph n m} {S : Fin n → Bool}
    (f : Nat → Fin n) (N : Nat) (hS : ∀ j, j ≤ N → S (f j) = true)
    (hadj : ∀ j, j < N → PrimalAdj H (f j) (f (j + 1))) :
    ∀ a b, a ≤ N → b ≤ N → WalkIn H S (f a) (f b) := by
  have fwd : ∀ d a, a + d ≤ N → WalkIn H S (f a) (f (a + d)) := by
    intro d
    induction d with
    | zero => intro a ha; exact WalkIn.refl (hS a (by omega))
    | succ d ih =>
      intro a ha
      have h := ih (a + 1) (by omega)
      rw [show a + 1 + d = a + (d + 1) by omega] at h
      exact WalkIn.step (hS a (by omega)) (hadj a (by omega)) h
  have bwd : ∀ d a, a + d ≤ N → WalkIn H S (f (a + d)) (f a) := by
    intro d
    induction d with
    | zero => intro a ha; exact WalkIn.refl (hS a (by omega))
    | succ d ih =>
      intro a ha
      have h := ih a (by omega)
      have hadj' := primal_symm (hadj (a + d) (by omega))
      exact WalkIn.step (hS (a + (d + 1)) ha) hadj' h
  intro a b ha hb
  by_cases hab : a ≤ b
  · have h := fwd (b - a) a (by omega)
    rw [show a + (b - a) = b by omega] at h
    exact h
  · have h := bwd (a - b) b (by omega)
    rw [show b + (a - b) = a by omega] at h
    exact h

theorem grid_pos {g : Nat} (i : Fin (g * g)) : 0 < g := by
  have h := i.isLt
  by_contra h0
  have h00 : g = 0 := by omega
  subst h00
  omega

theorem row_walk {g : Nat} (i u : Fin (g * g)) (hrow : u.val / g = i.val / g) :
    WalkIn (gridHypergraph g) (crossSet g i) u i ∧
      WalkIn (gridHypergraph g) (crossSet g i) i u := by
  have hg := grid_pos i
  have hr0 : i.val / g < g := (Nat.div_lt_iff_lt_mul hg).2 i.isLt
  have hi : i.val = i.val % g + i.val / g * g := (Nat.mod_add_div' i.val g).symm
  have hu : u.val = u.val % g + u.val / g * g := (Nat.mod_add_div' u.val g).symm
  have huc : u.val % g < g := Nat.mod_lt _ hg
  have hic : i.val % g < g := Nat.mod_lt _ hg
  let f : Nat → Fin (g * g) := fun j => ⟨j % g + i.val / g * g, lt_aux hr0 (Nat.mod_lt j hg)⟩
  have hS : ∀ j, j ≤ g - 1 → crossSet g i (f j) = true := fun j _ =>
    (crossSet_iff i (f j)).2 (Or.inl (div_eq_aux (Nat.mod_lt j hg)))
  have hadj : ∀ j, j < g - 1 → PrimalAdj (gridHypergraph g) (f j) (f (j + 1)) := by
    intro j hj
    apply grid_adj_h hr0 (c := j) (show j + 1 < g by omega)
    · show j % g + i.val / g * g = j + i.val / g * g
      rw [Nat.mod_eq_of_lt (show j < g by omega)]
    · show (j + 1) % g + i.val / g * g = j + 1 + i.val / g * g
      rw [Nat.mod_eq_of_lt (show j + 1 < g by omega)]
  have e1 : f (u.val % g) = u := by
    apply Fin.ext
    show u.val % g % g + i.val / g * g = u.val
    rw [Nat.mod_eq_of_lt huc, ← hrow]
    omega
  have e2 : f (i.val % g) = i := by
    apply Fin.ext
    show i.val % g % g + i.val / g * g = i.val
    rw [Nat.mod_eq_of_lt hic]
    omega
  have w1 := walk_path f (g - 1) hS hadj (u.val % g) (i.val % g) (by omega) (by omega)
  have w2 := walk_path f (g - 1) hS hadj (i.val % g) (u.val % g) (by omega) (by omega)
  rw [e1, e2] at w1 w2
  exact ⟨w1, w2⟩

theorem col_walk {g : Nat} (i u : Fin (g * g)) (hcol : u.val % g = i.val % g) :
    WalkIn (gridHypergraph g) (crossSet g i) u i ∧
      WalkIn (gridHypergraph g) (crossSet g i) i u := by
  have hg := grid_pos i
  have hr0 : i.val / g < g := (Nat.div_lt_iff_lt_mul hg).2 i.isLt
  have hur : u.val / g < g := (Nat.div_lt_iff_lt_mul hg).2 u.isLt
  have hi : i.val = i.val % g + i.val / g * g := (Nat.mod_add_div' i.val g).symm
  have hu : u.val = u.val % g + u.val / g * g := (Nat.mod_add_div' u.val g).symm
  have hic : i.val % g < g := Nat.mod_lt _ hg
  let f : Nat → Fin (g * g) := fun j => ⟨i.val % g + j % g * g, lt_aux (Nat.mod_lt j hg) hic⟩
  have hS : ∀ j, j ≤ g - 1 → crossSet g i (f j) = true := fun j _ =>
    (crossSet_iff i (f j)).2 (Or.inr (mod_eq_aux hic))
  have hadj : ∀ j, j < g - 1 → PrimalAdj (gridHypergraph g) (f j) (f (j + 1)) := by
    intro j hj
    apply grid_adj_v (r := j) (show j + 1 < g by omega) hic
    · show i.val % g + j % g * g = i.val % g + j * g
      rw [Nat.mod_eq_of_lt (show j < g by omega)]
    · show i.val % g + (j + 1) % g * g = i.val % g + (j + 1) * g
      rw [Nat.mod_eq_of_lt (show j + 1 < g by omega)]
  have e1 : f (u.val / g) = u := by
    apply Fin.ext
    show i.val % g + u.val / g % g * g = u.val
    rw [Nat.mod_eq_of_lt hur, ← hcol]
    omega
  have e2 : f (i.val / g) = i := by
    apply Fin.ext
    show i.val % g + i.val / g % g * g = i.val
    rw [Nat.mod_eq_of_lt hr0]
    omega
  have w1 := walk_path f (g - 1) hS hadj (u.val / g) (i.val / g) (by omega) (by omega)
  have w2 := walk_path f (g - 1) hS hadj (i.val / g) (u.val / g) (by omega) (by omega)
  rw [e1, e2] at w1 w2
  exact ⟨w1, w2⟩

theorem crossSet_conn {g : Nat} (i : Fin (g * g)) :
    OMA.S_mo_368306.IsConnected (gridHypergraph g) (crossSet g i) := by
  have hc : ∀ u, crossSet g i u = true →
      WalkIn (gridHypergraph g) (crossSet g i) u i ∧
        WalkIn (gridHypergraph g) (crossSet g i) i u := by
    intro u hu
    rcases (crossSet_iff i u).1 hu with h | h
    · exact row_walk i u h
    · exact col_walk i u h
  refine ⟨⟨i, (crossSet_iff i i).2 (Or.inl rfl)⟩, fun u v hu hv => ?_⟩
  exact walkIn_trans (hc u hu).1 (hc v hv).2

theorem crossSet_touch {g : Nat} (i j : Fin (g * g)) :
    Touches (gridHypergraph g) (crossSet g i) (crossSet g j) := by
  have hg := grid_pos i
  have hr : i.val / g < g := (Nat.div_lt_iff_lt_mul hg).2 i.isLt
  have hc : j.val % g < g := Nat.mod_lt _ hg
  refine Or.inl ⟨⟨j.val % g + i.val / g * g, lt_aux hr hc⟩, ?_, ?_⟩
  · exact (crossSet_iff _ _).2 (Or.inl (div_eq_aux hc))
  · exact (crossSet_iff _ _).2 (Or.inr (mod_eq_aux hc))

def gridBramble (g : Nat) (hg : 1 ≤ g) : HBramble (gridHypergraph g) (g * g) where
  pos := Nat.mul_pos (by omega) (by omega)
  elem := crossSet g
  conn := crossSet_conn
  touch := crossSet_touch

theorem free_line {g k : Nat} (hk : 2 * k < g) (S : Finset Nat) (hS : S.card ≤ 2 * k)
    (f : Nat → Nat) : ∃ r, r < g ∧ ∀ x ∈ S, f x ≠ r := by
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.range g ⊆ S.image f := by
    intro r hr
    obtain ⟨x, hx, hfx⟩ := hcon r (Finset.mem_range.1 hr)
    exact Finset.mem_image.2 ⟨x, hx, hfx⟩
  have h1 := Finset.card_le_card hsub
  have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
  rw [Finset.card_range] at h1
  omega

theorem grid_order {g k : Nat} (hg : 1 ≤ g) (hk : 2 * k < g) :
    BrambleOrderGt (gridBramble g hg) k := by
  intro L hL
  obtain ⟨S, hS, hSv⟩ := cover_card (gridHypergraph g) grid_deg L
  have hS' : S.card ≤ 2 * k := by omega
  obtain ⟨r, hr, hrS⟩ := free_line hk S hS' (fun x => x / g)
  obtain ⟨c, hc, hcS⟩ := free_line hk S hS' (fun x => x % g)
  refine ⟨⟨c + r * g, lt_aux hr hc⟩, ?_⟩
  rintro ⟨v, hv, hcov⟩
  have hvS := hSv v hcov
  have hv' : crossSet g ⟨c + r * g, lt_aux hr hc⟩ v = true := hv
  rcases (crossSet_iff _ v).1 hv' with h | h
  · have h' : v.val / g = r := by rw [h]; exact div_eq_aux hc
    exact hrS _ hvS h'
  · have h' : v.val % g = c := by rw [h]; exact mod_eq_aux hc
    exact hcS _ hvS h'

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_368306.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m r t k H B D hB
    exact Sol.part1 B D hB
  · intro n m t k H D hk w
    exact Sol.part2 D hk w
  · intro n hn
    refine ⟨fun k hk => ?_, ⟨Sol.completeGHD n, Sol.completeGHD_width n⟩⟩
    exact ⟨⟨Sol.completeBramble n hn, Sol.complete_order hn hk⟩,
      fun D => Sol.part1 (Sol.completeBramble n hn) D (Sol.complete_order hn hk)⟩
  · intro g hg k hk
    exact ⟨⟨Sol.gridBramble g hg, Sol.grid_order hg hk⟩,
      fun D => Sol.part1 (Sol.gridBramble g hg) D (Sol.grid_order hg hk)⟩
