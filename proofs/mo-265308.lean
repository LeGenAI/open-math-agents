import OMAStatements.S_mo_265308

namespace Sol
open OMA.S_mo_265308

/-! Basic computation lemmas -/

theorem cl_leaf {L : Type} : Child.leaves (Child.leaf : Child L) = 1 := by
  simp only [Child.leaves]

theorem cl_edge {L : Type} (t : L) (ds : List (Child L)) :
    Child.leaves (Child.edge t ds) = leavesList ds := by
  simp only [Child.leaves]

theorem ll_nil {L : Type} : leavesList ([] : List (Child L)) = 0 := by
  simp only [leavesList]

theorem ll_cons {L : Type} (c : Child L) (cs : List (Child L)) :
    leavesList (c :: cs) = c.leaves + leavesList cs := by
  simp only [leavesList]

theorem ll_single {L : Type} (c : Child L) : leavesList [c] = c.leaves := by
  rw [ll_cons, ll_nil, Nat.add_zero]

theorem ll_append {L : Type} (a b : List (Child L)) :
    leavesList (a ++ b) = leavesList a + leavesList b := by
  induction a with
  | nil => rw [List.nil_append, ll_nil, Nat.zero_add]
  | cons c a ih => rw [List.cons_append, ll_cons, ll_cons, ih, Nat.add_assoc]

theorem pt_leaves_leaf {L : Type} : (PTree.leaf : PTree L).leaves = 1 := rfl

theorem pt_leaves_node {L : Type} (cs : List (Child L)) :
    (PTree.node cs).leaves = leavesList cs := rfl

theorem pt_leaves_stump {L : Type} : (stump : PTree L).leaves = 0 := by
  show leavesList ([] : List (Child L)) = 0
  exact ll_nil

theorem gl_nil {L : Type} (S : EdgeScale L) (ds : List (Child L)) (i : Nat) :
    graftList S ds [] i = [] := by
  simp only [graftList]

theorem gl_cons {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) :
    graftList S ds (c :: cs) i =
      if i < c.leaves then c.graft S ds i :: cs else c :: graftList S ds cs (i - c.leaves) := by
  simp only [graftList]

theorem gl_cons_lt {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) (h : i < c.leaves) :
    graftList S ds (c :: cs) i = c.graft S ds i :: cs := by
  rw [gl_cons, if_pos h]

theorem gl_cons_ge {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) (h : ¬ i < c.leaves) :
    graftList S ds (c :: cs) i = c :: graftList S ds cs (i - c.leaves) := by
  rw [gl_cons, if_neg h]

theorem gl_single_lt {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (i : Nat) (h : i < c.leaves) : graftList S ds [c] i = [c.graft S ds i] :=
  gl_cons_lt S ds c [] i h

theorem gl_single_ge {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (i : Nat) (h : ¬ i < c.leaves) : graftList S ds [c] i = [c] := by
  rw [gl_cons_ge S ds c [] i h, gl_nil]

theorem cg_leaf0 {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    Child.graft S ds Child.leaf 0 = Child.edge S.one ds := by
  simp only [Child.graft]

theorem cg_leaf_succ {L : Type} (S : EdgeScale L) (ds : List (Child L)) (k : Nat) :
    Child.graft S ds Child.leaf (k + 1) = Child.leaf := by
  simp only [Child.graft]

theorem cg_edge {L : Type} (S : EdgeScale L) (ds : List (Child L)) (t : L)
    (cs : List (Child L)) (i : Nat) :
    Child.graft S ds (Child.edge t cs) i = Child.edge t (graftList S ds cs i) := by
  simp only [Child.graft]

theorem gl_of_le {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (cs : List (Child L)) (i : Nat), leavesList cs ≤ i → graftList S ds cs i = cs
  | [], i, _ => gl_nil S ds i
  | c :: cs, i, h => by
      rw [ll_cons] at h
      rw [gl_cons_ge S ds c cs i (by omega), gl_of_le S ds cs (i - c.leaves) (by omega)]

theorem gl_append {L : Type} (S : EdgeScale L) (ds : List (Child L)) (a b : List (Child L))
    (i : Nat) :
    graftList S ds (a ++ b) i =
      if i < leavesList a then graftList S ds a i ++ b
      else a ++ graftList S ds b (i - leavesList a) := by
  induction a generalizing i with
  | nil =>
    have h : ¬ i < leavesList ([] : List (Child L)) := by rw [ll_nil]; omega
    rw [if_neg h, List.nil_append, List.nil_append, ll_nil, Nat.sub_zero]
  | cons c a ih =>
    rw [List.cons_append, ll_cons]
    by_cases hc : i < c.leaves
    · have h1 : i < c.leaves + leavesList a := by omega
      rw [gl_cons_lt S ds c (a ++ b) i hc, gl_cons_lt S ds c a i hc, if_pos h1, List.cons_append]
    · rw [gl_cons_ge S ds c (a ++ b) i hc, gl_cons_ge S ds c a i hc, ih]
      by_cases h2 : i - c.leaves < leavesList a
      · have h3 : i < c.leaves + leavesList a := by omega
        rw [if_pos h2, if_pos h3, List.cons_append]
      · have h3 : ¬ i < c.leaves + leavesList a := by omega
        rw [if_neg h2, if_neg h3, Nat.sub_sub, List.cons_append]

theorem pg_leaf0 {L : Type} (S : EdgeScale L) (T : PTree L) : PTree.graft S .leaf 0 T = T := rfl

theorem pg_node_leaf {L : Type} (S : EdgeScale L) (cs : List (Child L)) (i : Nat) :
    PTree.graft S (.node cs) i .leaf = .node cs := rfl

theorem pg_node_node {L : Type} (S : EdgeScale L) (cs ds : List (Child L)) (i : Nat) :
    PTree.graft S (.node cs) i (.node ds) = .node (graftList S ds cs i) := rfl

theorem pg_stump {L : Type} (S : EdgeScale L) (cs : List (Child L)) (i : Nat) :
    PTree.graft S (.node cs) i stump = .node (graftList S [] cs i) := rfl

theorem pg_graft_leaf {L : Type} (S : EdgeScale L) (T : PTree L) (i : Nat) :
    T.graft S i .leaf = T := by
  cases T with
  | leaf => cases i <;> rfl
  | node cs => rfl

/-! Leaves after grafting -/

mutual
theorem lg_child {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (c : Child L) (i : Nat), i < c.leaves →
      (c.graft S ds i).leaves + 1 = c.leaves + leavesList ds
  | .leaf, 0, _ => by rw [cg_leaf0, cl_edge, cl_leaf, Nat.add_comm]
  | .leaf, k + 1, h => by rw [cl_leaf] at h; omega
  | .edge t cs, i, h => by
      rw [cl_edge] at h
      rw [cg_edge, cl_edge, cl_edge]
      exact lg_list S ds cs i h

theorem lg_list {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (cs : List (Child L)) (i : Nat), i < leavesList cs →
      leavesList (graftList S ds cs i) + 1 = leavesList cs + leavesList ds
  | [], i, h => by rw [ll_nil] at h; omega
  | c :: cs, i, h => by
      rw [ll_cons] at h
      by_cases hc : i < c.leaves
      · rw [gl_cons_lt S ds c cs i hc, ll_cons, ll_cons]
        have := lg_child S ds c i hc
        omega
      · rw [gl_cons_ge S ds c cs i hc, ll_cons, ll_cons]
        have := lg_list S ds cs (i - c.leaves) (by omega)
        omega
end

theorem pg_leaves {L : Type} (S : EdgeScale L) (T U : PTree L) (i : Nat) (hi : i < T.leaves) :
    (T.graft S i U).leaves + 1 = T.leaves + U.leaves := by
  cases T with
  | leaf =>
    rw [pt_leaves_leaf] at hi
    have : i = 0 := by omega
    subst this
    rw [pg_leaf0, pt_leaves_leaf, Nat.add_comm]
  | node cs =>
    cases U with
    | leaf => rw [pg_node_leaf, pt_leaves_leaf]
    | node ds =>
      rw [pt_leaves_node] at hi
      rw [pg_node_node, pt_leaves_node, pt_leaves_node, pt_leaves_node]
      exact lg_list S ds cs i hi

/-! Operad associativity (exact equalities) -/

mutual
theorem sa_child {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (c : Child L) (i j : Nat), i < c.leaves → j < leavesList ds →
      (c.graft S ds i).graft S es (i + j) = c.graft S (graftList S es ds j) i
  | .leaf, 0, j, _, _ => by rw [cg_leaf0, cg_leaf0, cg_edge, Nat.zero_add]
  | .leaf, k + 1, _, h, _ => by rw [cl_leaf] at h; omega
  | .edge t cs, i, j, hi, hj => by
      rw [cl_edge] at hi
      rw [cg_edge, cg_edge, cg_edge, sa_list S ds es cs i j hi hj]

theorem sa_list {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (cs : List (Child L)) (i j : Nat), i < leavesList cs → j < leavesList ds →
      graftList S es (graftList S ds cs i) (i + j) = graftList S (graftList S es ds j) cs i
  | [], i, _, h, _ => by rw [ll_nil] at h; omega
  | c :: cs, i, j, hi, hj => by
      rw [ll_cons] at hi
      by_cases hc : i < c.leaves
      · have hl := lg_child S ds c i hc
        have h2 : i + j < (c.graft S ds i).leaves := by omega
        rw [gl_cons_lt S ds c cs i hc, gl_cons_lt S es (c.graft S ds i) cs (i + j) h2,
          gl_cons_lt S (graftList S es ds j) c cs i hc, sa_child S ds es c i j hc hj]
      · have hl : ¬ (i + j < c.leaves) := by omega
        rw [gl_cons_ge S ds c cs i hc, gl_cons_ge S es c _ (i + j) hl,
          gl_cons_ge S (graftList S es ds j) c cs i hc]
        have e : i + j - c.leaves = (i - c.leaves) + j := by omega
        rw [e, sa_list S ds es cs (i - c.leaves) j (by omega) hj]
end

mutual
theorem pa_child {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (c : Child L) (i j : Nat), i < j → j < c.leaves →
      (c.graft S ds i).graft S es (j + leavesList ds - 1) = (c.graft S es j).graft S ds i
  | .leaf, _, _, _, hj => by rw [cl_leaf] at hj; omega
  | .edge t cs, i, j, hij, hj => by
      rw [cl_edge] at hj
      rw [cg_edge, cg_edge, cg_edge, cg_edge, pa_list S ds es cs i j hij hj]

theorem pa_list {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (cs : List (Child L)) (i j : Nat), i < j → j < leavesList cs →
      graftList S es (graftList S ds cs i) (j + leavesList ds - 1) =
        graftList S ds (graftList S es cs j) i
  | [], _, _, _, h => by rw [ll_nil] at h; omega
  | c :: cs, i, j, hij, hj => by
      rw [ll_cons] at hj
      by_cases hjc : j < c.leaves
      · have hic : i < c.leaves := by omega
        have l1 := lg_child S ds c i hic
        have l2 := lg_child S es c j hjc
        have h1 : j + leavesList ds - 1 < (c.graft S ds i).leaves := by omega
        have h2 : i < (c.graft S es j).leaves := by omega
        rw [gl_cons_lt S ds c cs i hic, gl_cons_lt S es (c.graft S ds i) cs _ h1,
          gl_cons_lt S es c cs j hjc, gl_cons_lt S ds (c.graft S es j) cs i h2,
          pa_child S ds es c i j hij hjc]
      · by_cases hic : i < c.leaves
        · have l1 := lg_child S ds c i hic
          have h1 : ¬ (j + leavesList ds - 1 < (c.graft S ds i).leaves) := by omega
          rw [gl_cons_lt S ds c cs i hic, gl_cons_ge S es (c.graft S ds i) cs _ h1,
            gl_cons_ge S es c cs j hjc, gl_cons_lt S ds c _ i hic]
          have e : j + leavesList ds - 1 - (c.graft S ds i).leaves = j - c.leaves := by omega
          rw [e]
        · have h1 : ¬ (j + leavesList ds - 1 < c.leaves) := by omega
          rw [gl_cons_ge S ds c cs i hic, gl_cons_ge S es c _ _ h1,
            gl_cons_ge S es c cs j hjc, gl_cons_ge S ds c _ i hic]
          have e : j + leavesList ds - 1 - c.leaves = (j - c.leaves) + leavesList ds - 1 := by
            omega
          rw [e, pa_list S ds es cs (i - c.leaves) (j - c.leaves) (by omega) (by omega)]
end

theorem seq_assoc {L : Type} (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat)
    (hi : i < T₁.leaves) (hj : j < T₂.leaves) :
    (T₁.graft S i T₂).graft S (i + j) T₃ = T₁.graft S i (T₂.graft S j T₃) := by
  cases T₁ with
  | leaf =>
    rw [pt_leaves_leaf] at hi
    have : i = 0 := by omega
    subst this
    rw [pg_leaf0, pg_leaf0, Nat.zero_add]
  | node cs =>
    cases T₂ with
    | leaf =>
      rw [pt_leaves_leaf] at hj
      have : j = 0 := by omega
      subst this
      rw [pg_node_leaf, pg_leaf0, Nat.add_zero]
    | node ds =>
      cases T₃ with
      | leaf => simp only [pg_graft_leaf]
      | node es =>
        rw [pt_leaves_node] at hi hj
        simp only [pg_node_node]
        exact congrArg PTree.node (sa_list S ds es cs i j hi hj)

theorem par_assoc {L : Type} (S : EdgeScale L) (T₁ T₂ T₃ : PTree L) (i j : Nat)
    (hij : i < j) (hj : j < T₁.leaves) :
    (T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃ = (T₁.graft S j T₃).graft S i T₂ := by
  cases T₁ with
  | leaf => rw [pt_leaves_leaf] at hj; omega
  | node cs =>
    cases T₂ with
    | leaf => simp only [pt_leaves_leaf, pg_node_leaf, pg_graft_leaf, Nat.add_sub_cancel]
    | node ds =>
      cases T₃ with
      | leaf => simp only [pg_graft_leaf]
      | node es =>
        rw [pt_leaves_node] at hj
        simp only [pg_node_node, pt_leaves_node]
        exact congrArg PTree.node (pa_list S ds es cs i j hij hj)

/-! Relations: leaves preservation -/

theorem cons_rel {L : Type} {S : EdgeScale L} {b : Bool} {x y : Child L}
    {xs ys : List (Child L)} (h₁ : ListRel S b [x] [y]) (h₂ : ListRel S b xs ys) :
    ListRel S b (x :: xs) (y :: ys) := by
  have := ListRel.append h₁ h₂
  rwa [List.singleton_append, List.singleton_append] at this

theorem drop_stump {L : Type} (S : EdgeScale L) (t : L) (xs : List (Child L)) :
    ListRel S true (Child.edge t [] :: xs) xs := by
  have := ListRel.append (ListRel.prune_stump (S := S) t rfl) (ListRel.refl xs)
  rwa [List.singleton_append, List.nil_append] at this

theorem listRel_leaves {L : Type} (S : EdgeScale L) (b : Bool) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S b cs₁ cs₂) : leavesList cs₁ = leavesList cs₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [ll_append, ll_append, ih₁, ih₂]
  | edge_congr t _ ih => rw [ll_single, ll_single, cl_edge, cl_edge, ih]
  | contract_zero ds => rw [ll_single, cl_edge]
  | elim_unary_leaf t => rw [ll_single, cl_edge]
  | elim_unary_edge t₁ t₂ ds => rw [ll_single, ll_single, cl_edge, cl_edge, ll_single, cl_edge]
  | prune_stump t _ => rw [ll_single, cl_edge]

theorem treeRel_leaves {L : Type} (S : EdgeScale L) (b : Bool) {T₁ T₂ : PTree L}
    (h : TreeRel S b T₁ T₂) : T₁.leaves = T₂.leaves := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node_congr h => rw [pt_leaves_node, pt_leaves_node]; exact listRel_leaves S b h
  | elim_root_leaf => rw [pt_leaves_node, pt_leaves_leaf, ll_single, cl_leaf]
  | elim_root_edge t ds => rw [pt_leaves_node, pt_leaves_node, ll_single, cl_edge]

/-! Graft congruence -/

theorem glcongr {L : Type} (S : EdgeScale L) (b : Bool) (ds : List (Child L))
    {cs₁ cs₂ : List (Child L)} (h : ListRel S b cs₁ cs₂) :
    ∀ i, ListRel S b (graftList S ds cs₁ i) (graftList S ds cs₂ i) := by
  induction h with
  | refl => intro i; exact ListRel.refl _
  | symm _ ih => intro i; exact ListRel.symm (ih i)
  | trans _ _ ih₁ ih₂ => intro i; exact ListRel.trans (ih₁ i) (ih₂ i)
  | @append pre₁ pre₂ post₁ post₂ h₁ h₂ ih₁ ih₂ =>
    intro i
    have hl := listRel_leaves S b h₁
    rw [gl_append, gl_append, hl]
    by_cases hc : i < leavesList pre₂
    · rw [if_pos hc, if_pos hc]; exact ListRel.append (ih₁ i) h₂
    · rw [if_neg hc, if_neg hc]; exact ListRel.append h₁ (ih₂ _)
  | @edge_congr t es₁ es₂ h ih =>
    intro i
    have hl := listRel_leaves S b h
    by_cases hc : i < leavesList es₁
    · have hc' : i < leavesList es₂ := by omega
      rw [gl_single_lt S ds (.edge t es₁) i (by rw [cl_edge]; exact hc),
        gl_single_lt S ds (.edge t es₂) i (by rw [cl_edge]; exact hc'), cg_edge, cg_edge]
      exact ListRel.edge_congr t (ih i)
    · have hc' : ¬ i < leavesList es₂ := by omega
      rw [gl_single_ge S ds (.edge t es₁) i (by rw [cl_edge]; exact hc),
        gl_single_ge S ds (.edge t es₂) i (by rw [cl_edge]; exact hc')]
      exact ListRel.edge_congr t h
  | contract_zero es =>
    intro i
    by_cases hc : i < leavesList es
    · rw [gl_single_lt S ds (.edge S.zero es) i (by rw [cl_edge]; exact hc), cg_edge]
      exact ListRel.contract_zero _
    · rw [gl_single_ge S ds (.edge S.zero es) i (by rw [cl_edge]; exact hc),
        gl_of_le S ds es i (by omega)]
      exact ListRel.contract_zero _
  | elim_unary_leaf t =>
    intro i
    cases i with
    | zero =>
      have h0 : 0 < (Child.edge t [Child.leaf]).leaves := by
        rw [cl_edge, ll_single, cl_leaf]; omega
      have h1 : 0 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
      rw [gl_single_lt S ds (.edge t [.leaf]) 0 h0, cg_edge, gl_single_lt S ds .leaf 0 h1,
        cg_leaf0]
      have := ListRel.elim_unary_edge (S := S) (pruneStumps := b) t S.one ds
      rw [S.max_one_right] at this
      exact this
    | succ k =>
      have h0 : ¬ k + 1 < (Child.edge t [Child.leaf]).leaves := by
        rw [cl_edge, ll_single, cl_leaf]; omega
      have h1 : ¬ k + 1 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
      rw [gl_single_ge S ds (.edge t [.leaf]) (k + 1) h0, gl_single_ge S ds .leaf (k + 1) h1]
      exact ListRel.elim_unary_leaf t
  | elim_unary_edge t₁ t₂ es =>
    intro i
    by_cases hc : i < leavesList es
    · have h1 : i < (Child.edge t₁ [Child.edge t₂ es]).leaves := by
        rw [cl_edge, ll_single, cl_edge]; exact hc
      have h2 : i < (Child.edge t₂ es).leaves := by rw [cl_edge]; exact hc
      have h3 : i < (Child.edge (S.max t₁ t₂) es).leaves := by rw [cl_edge]; exact hc
      rw [gl_single_lt S ds _ i h1, cg_edge, gl_single_lt S ds _ i h2, cg_edge,
        gl_single_lt S ds _ i h3, cg_edge]
      exact ListRel.elim_unary_edge _ _ _
    · have h1 : ¬ i < (Child.edge t₁ [Child.edge t₂ es]).leaves := by
        rw [cl_edge, ll_single, cl_edge]; exact hc
      have h3 : ¬ i < (Child.edge (S.max t₁ t₂) es).leaves := by rw [cl_edge]; exact hc
      rw [gl_single_ge S ds _ i h1, gl_single_ge S ds _ i h3]
      exact ListRel.elim_unary_edge _ _ _
  | prune_stump t hb =>
    intro i
    have h0 : ¬ i < (Child.edge t ([] : List (Child L))).leaves := by
      rw [cl_edge, ll_nil]; omega
    rw [gl_single_ge S ds _ i h0, gl_nil]
    exact ListRel.prune_stump t hb

mutual
theorem gcr_child {L : Type} (S : EdgeScale L) (b : Bool) (ds ds' : List (Child L))
    (hd : ListRel S b [Child.edge S.one ds] [Child.edge S.one ds']) :
    ∀ (c : Child L) (i : Nat), ListRel S b [c.graft S ds i] [c.graft S ds' i]
  | .leaf, 0 => by rw [cg_leaf0, cg_leaf0]; exact hd
  | .leaf, k + 1 => by rw [cg_leaf_succ, cg_leaf_succ]; exact ListRel.refl _
  | .edge t cs, i => by
      rw [cg_edge, cg_edge]
      exact ListRel.edge_congr t (gcr_list S b ds ds' hd cs i)

theorem gcr_list {L : Type} (S : EdgeScale L) (b : Bool) (ds ds' : List (Child L))
    (hd : ListRel S b [Child.edge S.one ds] [Child.edge S.one ds']) :
    ∀ (cs : List (Child L)) (i : Nat), ListRel S b (graftList S ds cs i) (graftList S ds' cs i)
  | [], i => by rw [gl_nil, gl_nil]; exact ListRel.refl _
  | c :: cs, i => by
      by_cases hc : i < c.leaves
      · rw [gl_cons_lt S ds c cs i hc, gl_cons_lt S ds' c cs i hc]
        exact cons_rel (gcr_child S b ds ds' hd c i) (ListRel.refl _)
      · rw [gl_cons_ge S ds c cs i hc, gl_cons_ge S ds' c cs i hc]
        exact cons_rel (ListRel.refl _) (gcr_list S b ds ds' hd cs _)
end

mutual
theorem gleaf_child {L : Type} (S : EdgeScale L) (b : Bool) :
    ∀ (c : Child L) (i : Nat), ListRel S b [c.graft S [Child.leaf] i] [c]
  | .leaf, 0 => by rw [cg_leaf0]; exact ListRel.elim_unary_leaf S.one
  | .leaf, k + 1 => by rw [cg_leaf_succ]; exact ListRel.refl _
  | .edge t cs, i => by
      rw [cg_edge]
      exact ListRel.edge_congr t (gleaf_list S b cs i)

theorem gleaf_list {L : Type} (S : EdgeScale L) (b : Bool) :
    ∀ (cs : List (Child L)) (i : Nat), ListRel S b (graftList S [Child.leaf] cs i) cs
  | [], i => by rw [gl_nil]; exact ListRel.refl _
  | c :: cs, i => by
      by_cases hc : i < c.leaves
      · rw [gl_cons_lt S _ c cs i hc]
        exact cons_rel (gleaf_child S b c i) (ListRel.refl _)
      · rw [gl_cons_ge S _ c cs i hc]
        exact cons_rel (ListRel.refl _) (gleaf_list S b cs _)
end

theorem gcr_tree {L : Type} (S : EdgeScale L) (cs : List (Child L)) (i : Nat)
    {T₂ T₂' : PTree L} (h : TreeRel S true T₂ T₂') :
    TreeRel S true ((PTree.node cs).graft S i T₂) ((PTree.node cs).graft S i T₂') := by
  induction h with
  | refl => exact TreeRel.refl _
  | symm _ ih => exact TreeRel.symm ih
  | trans _ _ ih₁ ih₂ => exact TreeRel.trans ih₁ ih₂
  | @node_congr ds ds' h =>
    rw [pg_node_node, pg_node_node]
    exact TreeRel.node_congr (gcr_list S true ds ds' (ListRel.edge_congr S.one h) cs i)
  | elim_root_leaf =>
    rw [pg_node_node, pg_node_leaf]
    exact TreeRel.node_congr (gleaf_list S true cs i)
  | elim_root_edge t es =>
    rw [pg_node_node, pg_node_node]
    have hd : ListRel S true [Child.edge S.one [Child.edge t es]] [Child.edge S.one es] := by
      have := ListRel.elim_unary_edge (S := S) (pruneStumps := true) S.one t es
      rwa [S.max_one_left] at this
    exact TreeRel.node_congr (gcr_list S true _ _ hd cs i)

theorem gcl_tree {L : Type} (S : EdgeScale L) (T₂ : PTree L) {T₁ T₁' : PTree L}
    (h : TreeRel S true T₁ T₁') :
    ∀ i, i < T₁.leaves → TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂) := by
  induction h with
  | refl => intro i _; exact TreeRel.refl _
  | @symm A B h ih =>
    intro i hi
    have e := treeRel_leaves S true h
    exact TreeRel.symm (ih i (by rw [e]; exact hi))
  | @trans A B C h₁ h₂ ih₁ ih₂ =>
    intro i hi
    have e := treeRel_leaves S true h₁
    exact TreeRel.trans (ih₁ i hi) (ih₂ i (by rw [← e]; exact hi))
  | @node_congr cs cs' h =>
    intro i _
    cases T₂ with
    | leaf => rw [pg_node_leaf, pg_node_leaf]; exact TreeRel.node_congr h
    | node ds =>
      rw [pg_node_node, pg_node_node]
      exact TreeRel.node_congr (glcongr S true ds h i)
  | elim_root_leaf =>
    intro i hi
    rw [pt_leaves_node, ll_single, cl_leaf] at hi
    have : i = 0 := by omega
    subst this
    cases T₂ with
    | leaf => rw [pg_node_leaf, pg_leaf0]; exact TreeRel.elim_root_leaf
    | node ds =>
      have h1 : 0 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
      rw [pg_node_node, pg_leaf0, gl_single_lt S ds .leaf 0 h1, cg_leaf0]
      exact TreeRel.elim_root_edge S.one ds
  | elim_root_edge t es =>
    intro i hi
    cases T₂ with
    | leaf => rw [pg_node_leaf, pg_node_leaf]; exact TreeRel.elim_root_edge t es
    | node ds =>
      have h' : i < (Child.edge t es).leaves := by
        rw [pt_leaves_node, ll_single] at hi; exact hi
      rw [pg_node_node, pg_node_node, gl_single_lt S ds _ i h', cg_edge]
      exact TreeRel.elim_root_edge t _

/-! Normalisation -/

theorem nl_nil {L : Type} (S : EdgeScale L) : normList S ([] : List (Child L)) = [] := by
  simp only [normList]

theorem nl_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    normList S (c :: cs) = normChild S c ++ normList S cs := by
  simp only [normList]

theorem nl_single {L : Type} (S : EdgeScale L) (c : Child L) : normList S [c] = normChild S c := by
  rw [nl_cons, nl_nil, List.append_nil]

theorem nl_append {L : Type} (S : EdgeScale L) (a b : List (Child L)) :
    normList S (a ++ b) = normList S a ++ normList S b := by
  induction a with
  | nil => rw [List.nil_append, nl_nil, List.nil_append]
  | cons c a ih => rw [List.cons_append, nl_cons, nl_cons, ih, List.append_assoc]

theorem nc_leaf {L : Type} (S : EdgeScale L) : normChild S (Child.leaf : Child L) = [Child.leaf] := by
  simp only [normChild]

theorem nc_nil {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L))
    (h : normList S ds = []) : normChild S (.edge t ds) = [] := by
  simp only [normChild, h]

theorem nc_one_leaf {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L))
    (h : normList S ds = [.leaf]) : normChild S (.edge t ds) = [.leaf] := by
  simp only [normChild, h]

theorem nc_one_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) (t₂ : L)
    (es : List (Child L)) (h : normList S ds = [.edge t₂ es]) :
    normChild S (.edge t ds) = [.edge (S.max t t₂) es] := by
  simp only [normChild, h]

theorem nc_two_zero {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L))
    (d₁ d₂ : Child L) (r : List (Child L)) (h : normList S ds = d₁ :: d₂ :: r)
    (ht : t = S.zero) : normChild S (.edge t ds) = d₁ :: d₂ :: r := by
  simp only [normChild, h]
  split
  · rfl
  · contradiction

theorem nc_two_ne {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L))
    (d₁ d₂ : Child L) (r : List (Child L)) (h : normList S ds = d₁ :: d₂ :: r)
    (ht : t ≠ S.zero) : normChild S (.edge t ds) = [.edge t (d₁ :: d₂ :: r)] := by
  simp only [normChild, h]
  split
  · contradiction
  · rfl

theorem nc_congr {L : Type} (S : EdgeScale L) (t : L) {ds₁ ds₂ : List (Child L)}
    (h : normList S ds₁ = normList S ds₂) : normChild S (.edge t ds₁) = normChild S (.edge t ds₂) := by
  simp only [normChild, h]

theorem nc_zero_eq {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    normChild S (.edge S.zero ds) = normList S ds := by
  rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
  · exact nc_nil S _ ds hn
  · cases d with
    | leaf => exact nc_one_leaf S _ ds hn
    | edge t₂ es => rw [nc_one_edge S _ ds t₂ es hn, S.max_zero_left]
  · exact nc_two_zero S _ ds d d₂ r hn rfl

theorem nc_unary {L : Type} (S : EdgeScale L) (t₁ t₂ : L) (ds : List (Child L)) :
    normChild S (.edge t₁ [.edge t₂ ds]) = normChild S (.edge (S.max t₁ t₂) ds) := by
  by_cases h2 : t₂ = S.zero
  · subst h2
    rw [S.max_zero_right]
    apply nc_congr
    rw [nl_single, nc_zero_eq]
  · rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
    · rw [nc_nil S (S.max t₁ t₂) ds hn]
      exact nc_nil S t₁ [.edge t₂ ds] (by rw [nl_single]; exact nc_nil S t₂ ds hn)
    · cases d with
      | leaf =>
        rw [nc_one_leaf S (S.max t₁ t₂) ds hn]
        exact nc_one_leaf S t₁ [.edge t₂ ds] (by rw [nl_single]; exact nc_one_leaf S t₂ ds hn)
      | edge t₃ es =>
        rw [nc_one_edge S (S.max t₁ t₂) ds t₃ es hn,
          nc_one_edge S t₁ [.edge t₂ ds] (S.max t₂ t₃) es
            (by rw [nl_single]; exact nc_one_edge S t₂ ds t₃ es hn), S.max_assoc]
    · have hm : S.max t₁ t₂ ≠ S.zero := fun e => h2 (S.max_eq_zero t₁ t₂ e).2
      rw [nc_two_ne S (S.max t₁ t₂) ds d d₂ r hn hm]
      exact nc_one_edge S t₁ [.edge t₂ ds] t₂ (d :: d₂ :: r)
        (by rw [nl_single]; exact nc_two_ne S t₂ ds d d₂ r hn h2)

theorem norm_sound {L : Type} (S : EdgeScale L) (b : Bool) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S b cs₁ cs₂) : normList S cs₁ = normList S cs₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [nl_append, nl_append, ih₁, ih₂]
  | edge_congr t _ ih => rw [nl_single, nl_single]; exact nc_congr S t ih
  | contract_zero ds => rw [nl_single]; exact nc_zero_eq S ds
  | elim_unary_leaf t =>
    rw [nl_single, nl_single, nc_leaf]
    exact nc_one_leaf S t [Child.leaf] (by rw [nl_single, nc_leaf])
  | elim_unary_edge t₁ t₂ ds => rw [nl_single, nl_single]; exact nc_unary S t₁ t₂ ds
  | prune_stump t _ => rw [nl_single, nl_nil]; exact nc_nil S t [] (nl_nil S)

theorem nz_leaf {L : Type} (S : EdgeScale L) : normalize S (PTree.leaf : PTree L) = .leaf := by
  simp only [normalize]

theorem nz_nil {L : Type} (S : EdgeScale L) (cs : List (Child L)) (h : normList S cs = []) :
    normalize S (.node cs) = .node [] := by
  simp only [normalize, h]

theorem nz_one_leaf {L : Type} (S : EdgeScale L) (cs : List (Child L))
    (h : normList S cs = [.leaf]) : normalize S (.node cs) = .leaf := by
  simp only [normalize, h]

theorem nz_one_edge {L : Type} (S : EdgeScale L) (cs : List (Child L)) (t : L)
    (ds : List (Child L)) (h : normList S cs = [.edge t ds]) :
    normalize S (.node cs) = .node ds := by
  simp only [normalize, h]

theorem nz_two {L : Type} (S : EdgeScale L) (cs : List (Child L)) (c₁ c₂ : Child L)
    (r : List (Child L)) (h : normList S cs = c₁ :: c₂ :: r) :
    normalize S (.node cs) = .node (c₁ :: c₂ :: r) := by
  simp only [normalize, h]

theorem nz_congr {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : normList S cs₁ = normList S cs₂) : normalize S (.node cs₁) = normalize S (.node cs₂) := by
  simp only [normalize, h]

theorem nz_root_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    normalize S (.node [.edge t ds]) = normalize S (.node ds) := by
  rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
  · rw [nz_nil S ds hn, nz_nil S [.edge t ds] (by rw [nl_single]; exact nc_nil S t ds hn)]
  · cases d with
    | leaf =>
      rw [nz_one_leaf S ds hn,
        nz_one_leaf S [.edge t ds] (by rw [nl_single]; exact nc_one_leaf S t ds hn)]
    | edge t₂ es =>
      rw [nz_one_edge S ds t₂ es hn,
        nz_one_edge S [.edge t ds] (S.max t t₂) es
          (by rw [nl_single]; exact nc_one_edge S t ds t₂ es hn)]
  · rw [nz_two S ds d d₂ r hn]
    by_cases ht : t = S.zero
    · exact nz_two S [.edge t ds] d d₂ r (by rw [nl_single]; exact nc_two_zero S t ds d d₂ r hn ht)
    · exact nz_one_edge S [.edge t ds] t (d :: d₂ :: r)
        (by rw [nl_single]; exact nc_two_ne S t ds d d₂ r hn ht)

theorem nzsound {L : Type} (S : EdgeScale L) (b : Bool) {T₁ T₂ : PTree L}
    (h : TreeRel S b T₁ T₂) : normalize S T₁ = normalize S T₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node_congr h => exact nz_congr S (norm_sound S b h)
  | elim_root_leaf => rw [nz_one_leaf S [Child.leaf] (by rw [nl_single, nc_leaf]), nz_leaf]
  | elim_root_edge t ds => exact nz_root_edge S t ds

mutual
theorem rel_nc {L : Type} (S : EdgeScale L) : ∀ c : Child L, ListRel S true [c] (normChild S c)
  | .leaf => by rw [nc_leaf]; exact ListRel.refl _
  | .edge t ds => by
      refine ListRel.trans (ListRel.edge_congr t (rel_nl S ds)) ?_
      rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
      · rw [nc_nil S t ds hn]; exact ListRel.prune_stump t rfl
      · cases d with
        | leaf => rw [nc_one_leaf S t ds hn]; exact ListRel.elim_unary_leaf t
        | edge t₂ es => rw [nc_one_edge S t ds t₂ es hn]; exact ListRel.elim_unary_edge t t₂ es
      · by_cases ht : t = S.zero
        · rw [nc_two_zero S t ds d d₂ r hn ht]
          subst ht
          exact ListRel.contract_zero _
        · rw [nc_two_ne S t ds d d₂ r hn ht]; exact ListRel.refl _

theorem rel_nl {L : Type} (S : EdgeScale L) : ∀ cs : List (Child L), ListRel S true cs (normList S cs)
  | [] => by rw [nl_nil]; exact ListRel.refl _
  | c :: cs => by
      rw [nl_cons]
      have := ListRel.append (rel_nc S c) (rel_nl S cs)
      rwa [List.singleton_append] at this
end

theorem rel_normalize {L : Type} (S : EdgeScale L) (T : PTree L) : TreeRel S true T (normalize S T) := by
  cases T with
  | leaf => rw [nz_leaf]; exact TreeRel.refl _
  | node cs =>
    refine TreeRel.trans (TreeRel.node_congr (rel_nl S cs)) ?_
    rcases hn : normList S cs with _ | ⟨c, _ | ⟨c₂, r⟩⟩
    · rw [nz_nil S cs hn]; exact TreeRel.refl _
    · cases c with
      | leaf => rw [nz_one_leaf S cs hn]; exact TreeRel.elim_root_leaf
      | edge t ds => rw [nz_one_edge S cs t ds hn]; exact TreeRel.elim_root_edge t ds
    · rw [nz_two S cs c c₂ r hn]; exact TreeRel.refl _

/-! Reduced trees -/

theorem irl_nil {L : Type} (S : EdgeScale L) : IsReducedList S ([] : List (Child L)) := by
  simp only [IsReducedList]

theorem irl_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    IsReducedList S (c :: cs) ↔ IsReducedChild S c ∧ IsReducedList S cs := by
  simp only [IsReducedList]

theorem irc_leaf {L : Type} (S : EdgeScale L) : IsReducedChild S (Child.leaf : Child L) := by
  simp only [IsReducedChild]

theorem irc_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    IsReducedChild S (.edge t ds) ↔ t ≠ S.zero ∧ ds.length ≥ 2 ∧ IsReducedList S ds := by
  simp only [IsReducedChild]

theorem irl_append {L : Type} (S : EdgeScale L) (a b : List (Child L)) :
    IsReducedList S (a ++ b) ↔ IsReducedList S a ∧ IsReducedList S b := by
  induction a with
  | nil => rw [List.nil_append]; exact ⟨fun h => ⟨irl_nil S, h⟩, fun h => h.2⟩
  | cons c a ih => rw [List.cons_append, irl_cons, irl_cons, ih, and_assoc]

theorem two_of_len {α : Type} (ds : List α) (h : ds.length ≥ 2) : ∃ a b r, ds = a :: b :: r := by
  match ds, h with
  | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
  | [], h => simp at h
  | [_], h => simp at h

theorem isRed_node {L : Type} (S : EdgeScale L) (cs : List (Child L)) (hl : cs.length ≥ 2)
    (hr : IsReducedList S cs) : IsReduced S (.node cs) := by
  obtain ⟨a, b, r, rfl⟩ := two_of_len cs hl
  exact (⟨hl, hr⟩ : (a :: b :: r).length ≥ 2 ∧ IsReducedList S (a :: b :: r))

mutual
theorem red_nc {L : Type} (S : EdgeScale L) : ∀ c : Child L, IsReducedList S (normChild S c)
  | .leaf => by rw [nc_leaf, irl_cons]; exact ⟨irc_leaf S, irl_nil S⟩
  | .edge t ds => by
      rcases hn : normList S ds with _ | ⟨d, _ | ⟨d₂, r⟩⟩
      · rw [nc_nil S t ds hn]; exact irl_nil S
      · cases d with
        | leaf => rw [nc_one_leaf S t ds hn, irl_cons]; exact ⟨irc_leaf S, irl_nil S⟩
        | edge t₂ es =>
          have ih : IsReducedList S [Child.edge t₂ es] := by rw [← hn]; exact red_nl S ds
          rw [nc_one_edge S t ds t₂ es hn, irl_cons, irc_edge]
          rw [irl_cons, irc_edge] at ih
          obtain ⟨⟨h1, h2, h3⟩, _⟩ := ih
          exact ⟨⟨fun e => h1 (S.max_eq_zero t t₂ e).2, h2, h3⟩, irl_nil S⟩
      · have ih : IsReducedList S (d :: d₂ :: r) := by rw [← hn]; exact red_nl S ds
        by_cases ht : t = S.zero
        · rw [nc_two_zero S t ds d d₂ r hn ht]; exact ih
        · rw [nc_two_ne S t ds d d₂ r hn ht, irl_cons, irc_edge]
          exact ⟨⟨ht, by simp only [List.length_cons]; omega, ih⟩, irl_nil S⟩

theorem red_nl {L : Type} (S : EdgeScale L) : ∀ cs : List (Child L), IsReducedList S (normList S cs)
  | [] => by rw [nl_nil]; exact irl_nil S
  | c :: cs => by rw [nl_cons, irl_append]; exact ⟨red_nc S c, red_nl S cs⟩
end

theorem red_normalize {L : Type} (S : EdgeScale L) (T : PTree L) : IsReduced S (normalize S T) := by
  cases T with
  | leaf => rw [nz_leaf]; exact (trivial : True)
  | node cs =>
    rcases hn : normList S cs with _ | ⟨c, _ | ⟨c₂, r⟩⟩
    · rw [nz_nil S cs hn]; exact (trivial : True)
    · cases c with
      | leaf => rw [nz_one_leaf S cs hn]; exact (trivial : True)
      | edge t ds =>
        have h : IsReducedList S [Child.edge t ds] := by rw [← hn]; exact red_nl S cs
        rw [nz_one_edge S cs t ds hn]
        rw [irl_cons, irc_edge] at h
        exact isRed_node S ds h.1.2.1 h.1.2.2
    · have h : IsReducedList S (c :: c₂ :: r) := by rw [← hn]; exact red_nl S cs
      rw [nz_two S cs c c₂ r hn]
      exact isRed_node S _ (by simp only [List.length_cons]; omega) h

mutual
theorem rc_leaves {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, IsReducedChild S c → c = .leaf ∨ 2 ≤ c.leaves
  | .leaf, _ => Or.inl rfl
  | .edge t ds, h => by
      rw [irc_edge] at h
      have := rl_leaves S ds h.2.2
      right
      rw [cl_edge]
      omega

theorem rl_leaves {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), IsReducedList S cs → cs.length ≤ leavesList cs
  | [], _ => by rw [ll_nil]; exact Nat.le_refl _
  | c :: cs, h => by
      rw [irl_cons] at h
      have h1 := rc_leaves S c h.1
      have h2 := rl_leaves S cs h.2
      have h0 : (Child.leaf : Child L).leaves = 1 := cl_leaf
      have p : 1 ≤ c.leaves := by
        rcases h1 with e | e
        · rw [e]; omega
        · omega
      rw [ll_cons, List.length_cons]
      omega
end

theorem rc_pos {L : Type} (S : EdgeScale L) (c : Child L) (h : IsReducedChild S c) : 1 ≤ c.leaves := by
  have h0 : (Child.leaf : Child L).leaves = 1 := cl_leaf
  rcases rc_leaves S c h with e | e
  · rw [e]; omega
  · omega

theorem red_cases {L : Type} (S : EdgeScale L) (U : PTree L) (hU : IsReduced S U) :
    U = .leaf ∨ U = stump ∨
      ∃ cs : List (Child L), U = .node cs ∧ cs.length ≥ 2 ∧ IsReducedList S cs := by
  cases U with
  | leaf => exact Or.inl rfl
  | node cs =>
    cases cs with
    | nil => exact Or.inr (Or.inl rfl)
    | cons c r =>
      have h : (c :: r).length ≥ 2 ∧ IsReducedList S (c :: r) := hU
      exact Or.inr (Or.inr ⟨c :: r, rfl, h.1, h.2⟩)

theorem red_two {L : Type} (S : EdgeScale L) (cs : List (Child L)) (hl : cs.length ≥ 2)
    (hr : IsReducedList S cs) (h : leavesList cs = 2) : cs = [.leaf, .leaf] := by
  obtain ⟨c₁, c₂, r, rfl⟩ := two_of_len cs hl
  rw [irl_cons, irl_cons] at hr
  rw [ll_cons, ll_cons] at h
  have h3 := rl_leaves S r hr.2.2
  have p1 := rc_pos S c₁ hr.1
  have p2 := rc_pos S c₂ hr.2.1
  have q1 := rc_leaves S c₁ hr.1
  have q2 := rc_leaves S c₂ hr.2.1
  cases r with
  | cons x r' => rw [List.length_cons] at h3; omega
  | nil =>
    rcases q1 with e1 | e1
    · rcases q2 with e2 | e2
      · rw [e1, e2]
      · omega
    · omega

theorem nf_leaves0 {L : Type} (S : EdgeScale L) (T : PTree L) (h : T.leaves = 0) :
    TreeRel S true T stump := by
  have h1 := rel_normalize S T
  have h2 := treeRel_leaves S true h1
  rcases red_cases S _ (red_normalize S T) with e | e | ⟨cs, e, hl, hr⟩
  · rw [e, pt_leaves_leaf] at h2; omega
  · rw [e] at h1; exact h1
  · have := rl_leaves S cs hr
    rw [e, pt_leaves_node] at h2; omega

theorem nf_leaves1 {L : Type} (S : EdgeScale L) (T : PTree L) (h : T.leaves = 1) :
    TreeRel S true T .leaf := by
  have h1 := rel_normalize S T
  have h2 := treeRel_leaves S true h1
  rcases red_cases S _ (red_normalize S T) with e | e | ⟨cs, e, hl, hr⟩
  · rw [e] at h1; exact h1
  · rw [e, pt_leaves_stump] at h2; omega
  · have := rl_leaves S cs hr
    rw [e, pt_leaves_node] at h2; omega

theorem nf_leaves2 {L : Type} (S : EdgeScale L) (T : PTree L) (h : T.leaves = 2) :
    TreeRel S true T (corolla 2) := by
  have h1 := rel_normalize S T
  have h2 := treeRel_leaves S true h1
  rcases red_cases S _ (red_normalize S T) with e | e | ⟨cs, e, hl, hr⟩
  · rw [e, pt_leaves_leaf] at h2; omega
  · rw [e, pt_leaves_stump] at h2; omega
  · rw [e, pt_leaves_node] at h2
    have hcs : cs = [.leaf, .leaf] := red_two S cs hl hr (by omega)
    rw [e, hcs] at h1
    exact h1

mutual
theorem nc_red {L : Type} (S : EdgeScale L) :
    ∀ c : Child L, IsReducedChild S c → normChild S c = [c]
  | .leaf, _ => nc_leaf S
  | .edge t ds, h => by
      rw [irc_edge] at h
      have e := nl_red S ds h.2.2
      obtain ⟨d₁, d₂, r, hds⟩ := two_of_len ds h.2.1
      have e' : normList S ds = d₁ :: d₂ :: r := by rw [e, hds]
      rw [nc_two_ne S t ds d₁ d₂ r e' h.1, hds]

theorem nl_red {L : Type} (S : EdgeScale L) :
    ∀ cs : List (Child L), IsReducedList S cs → normList S cs = cs
  | [], _ => nl_nil S
  | c :: cs, h => by
      rw [irl_cons] at h
      rw [nl_cons, nc_red S c h.1, nl_red S cs h.2, List.singleton_append]
end

theorem nz_red {L : Type} (S : EdgeScale L) (T : PTree L) (h : IsReduced S T) :
    normalize S T = T := by
  rcases red_cases S T h with e | e | ⟨cs, e, hl, hr⟩
  · subst e; exact nz_leaf S
  · subst e; exact nz_nil S [] (nl_nil S)
  · subst e
    obtain ⟨c₁, c₂, r, hcs⟩ := two_of_len cs hl
    rw [hcs] at hr ⊢
    exact nz_two S _ c₁ c₂ r (nl_red S _ hr)

/-! Zero scale -/

theorem zs_leaf {L : Type} (S : EdgeScale L) : Child.zeroScale S (Child.leaf : Child L) = .leaf := by
  simp only [Child.zeroScale]

theorem zs_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    Child.zeroScale S (.edge t ds) = .edge S.zero (zeroScaleList S ds) := by
  simp only [Child.zeroScale]

theorem zsl_nil {L : Type} (S : EdgeScale L) : zeroScaleList S ([] : List (Child L)) = [] := by
  simp only [zeroScaleList]

theorem zsl_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    zeroScaleList S (c :: cs) = c.zeroScale S :: zeroScaleList S cs := by
  simp only [zeroScaleList]

mutual
theorem zs_child {L : Type} (S : EdgeScale L) (b : Bool) :
    ∀ c : Child L, ListRel S b [c.zeroScale S] (List.replicate c.leaves .leaf)
  | .leaf => by rw [zs_leaf, cl_leaf]; exact ListRel.refl _
  | .edge t ds => by
      rw [zs_edge, cl_edge]
      exact ListRel.trans (ListRel.contract_zero _) (zs_list S b ds)

theorem zs_list {L : Type} (S : EdgeScale L) (b : Bool) :
    ∀ cs : List (Child L), ListRel S b (zeroScaleList S cs) (List.replicate (leavesList cs) .leaf)
  | [] => by rw [zsl_nil, ll_nil]; exact ListRel.refl _
  | c :: cs => by
      rw [zsl_cons, ll_cons, ← List.replicate_append_replicate]
      have := ListRel.append (zs_child S b c) (zs_list S b cs)
      rwa [List.singleton_append] at this
end

theorem zs_aux {L : Type} (S : EdgeScale L) (zs : List (Child L)) :
    ∀ n : Nat, ListRel S true zs (List.replicate n .leaf) → TreeRel S true (.node zs) (stdCorolla n)
  | 0, h => TreeRel.node_congr h
  | 1, h => TreeRel.trans (TreeRel.node_congr h) TreeRel.elim_root_leaf
  | _ + 2, h => TreeRel.node_congr h

theorem zs_tree {L : Type} (S : EdgeScale L) (T : PTree L) :
    TreeRel S true (T.zeroScale S) (stdCorolla T.leaves) := by
  cases T with
  | leaf => exact TreeRel.refl _
  | node cs => exact zs_aux S (zeroScaleList S cs) (leavesList cs) (zs_list S true cs)

/-! Separation of non-relative W(As) -/

mutual
def gC {L : Type} (S : EdgeScale L) : Child L → Prop
  | .leaf => False
  | .edge t ds => (t ≠ S.zero ∧ leavesList ds = 0) ∨ gL S ds

def gL {L : Type} (S : EdgeScale L) : List (Child L) → Prop
  | [] => False
  | c :: cs => gC S c ∨ gL S cs
end

def gT {L : Type} (S : EdgeScale L) : PTree L → Prop
  | .leaf => False
  | .node cs => leavesList cs ≠ 0 ∧ gL S cs

theorem gC_leaf {L : Type} (S : EdgeScale L) : gC S (Child.leaf : Child L) ↔ False := by
  simp only [gC]

theorem gC_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    gC S (.edge t ds) ↔ (t ≠ S.zero ∧ leavesList ds = 0) ∨ gL S ds := by
  simp only [gC]

theorem gL_nil {L : Type} (S : EdgeScale L) : gL S ([] : List (Child L)) ↔ False := by
  simp only [gL]

theorem gL_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    gL S (c :: cs) ↔ gC S c ∨ gL S cs := by
  simp only [gL]

theorem gL_single {L : Type} (S : EdgeScale L) (c : Child L) : gL S [c] ↔ gC S c := by
  rw [gL_cons, gL_nil, or_false]

theorem gL_append {L : Type} (S : EdgeScale L) (a b : List (Child L)) :
    gL S (a ++ b) ↔ gL S a ∨ gL S b := by
  induction a with
  | nil => rw [List.nil_append, gL_nil, false_or]
  | cons c a ih => rw [List.cons_append, gL_cons, gL_cons, ih, or_assoc]

theorem gT_leaf {L : Type} (S : EdgeScale L) : gT S (PTree.leaf : PTree L) ↔ False := Iff.rfl

theorem gT_node {L : Type} (S : EdgeScale L) (cs : List (Child L)) :
    gT S (.node cs) ↔ leavesList cs ≠ 0 ∧ gL S cs := Iff.rfl

theorem g_inv {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S false cs₁ cs₂) : gL S cs₁ ↔ gL S cs₂ := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [gL_append, gL_append, ih₁, ih₂]
  | edge_congr t h ih => rw [gL_single, gL_single, gC_edge, gC_edge, ih, listRel_leaves S false h]
  | contract_zero ds =>
    rw [gL_single, gC_edge]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact absurd rfl h
      · exact h
    · exact Or.inr
  | elim_unary_leaf t =>
    rw [gL_single, gL_single, gC_edge, gL_single, gC_leaf, ll_single, cl_leaf]
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact absurd h Nat.one_ne_zero
      · exact h
    · exact False.elim
  | elim_unary_edge t₁ t₂ ds =>
    rw [gL_single, gL_single, gC_edge, gC_edge, gL_single, gC_edge, ll_single, cl_edge]
    have hm : S.max t₁ t₂ ≠ S.zero ↔ (t₁ ≠ S.zero ∨ t₂ ≠ S.zero) := by
      constructor
      · intro h
        by_cases h1 : t₁ = S.zero
        · right
          intro h2
          apply h
          rw [h1, h2, S.max_zero_left]
        · left; exact h1
      · rintro (h | h) e
        · exact h (S.max_eq_zero _ _ e).1
        · exact h (S.max_eq_zero _ _ e).2
    rw [hm]
    constructor
    · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inr h
    · rintro (⟨(h1 | h1), h2⟩ | h)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h)
  | prune_stump t hb => exact absurd hb Bool.false_ne_true

theorem gT_inv {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L} (h : TreeRel S false T₁ T₂) :
    gT S T₁ ↔ gT S T₂ := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node_congr h => rw [gT_node, gT_node, g_inv S h, listRel_leaves S false h]
  | elim_root_leaf =>
    rw [gT_node, gT_leaf, gL_single, gC_leaf]
    exact ⟨fun h => h.2, False.elim⟩
  | elim_root_edge t ds =>
    rw [gT_node, gT_node, gL_single, gC_edge, ll_single, cl_edge]
    constructor
    · rintro ⟨h1, (⟨_, h2⟩ | h2)⟩
      · exact absurd h2 h1
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Or.inr h2⟩

theorem graft_c2_0 {L : Type} (S : EdgeScale L) :
    (corolla 2 : PTree L).graft S 0 stump = .node [.edge S.one [], .leaf] := by
  show PTree.graft S (PTree.node [Child.leaf, Child.leaf]) 0 stump = _
  have h1 : 0 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
  rw [pg_stump, gl_cons_lt S [] Child.leaf [Child.leaf] 0 h1, cg_leaf0]

theorem graft_c2_1 {L : Type} (S : EdgeScale L) :
    (corolla 2 : PTree L).graft S 1 stump = .node [.leaf, .edge S.one []] := by
  show PTree.graft S (PTree.node [Child.leaf, Child.leaf]) 1 stump = _
  have h1 : ¬ 1 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
  have h2 : 0 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
  rw [pg_stump, gl_cons_ge S [] Child.leaf [Child.leaf] 1 h1, cl_leaf, Nat.sub_self,
    gl_cons_lt S [] Child.leaf [] 0 h2, cg_leaf0]

theorem sep {L : Type} (S : EdgeScale L) (T : PTree L) (hT : gT S T) :
    ¬ TreeRel S false T .leaf := by
  intro h
  have := (gT_inv S h).1 hT
  rw [gT_leaf] at this
  exact this

theorem gpos0 {L : Type} (S : EdgeScale L) : gT S (PTree.node [.edge S.one [], .leaf]) := by
  rw [gT_node]
  refine ⟨?_, ?_⟩
  · rw [ll_cons, ll_cons, cl_edge, cl_leaf, ll_nil]; omega
  · rw [gL_cons, gC_edge, ll_nil]
    exact Or.inl (Or.inl ⟨fun e => S.zero_ne_one e.symm, rfl⟩)

theorem gpos1 {L : Type} (S : EdgeScale L) : gT S (PTree.node [.leaf, .edge S.one []]) := by
  rw [gT_node]
  refine ⟨?_, ?_⟩
  · rw [ll_cons, ll_cons, cl_edge, cl_leaf, ll_nil]; omega
  · rw [gL_cons, gL_cons, gC_edge, ll_nil]
    exact Or.inr (Or.inl (Or.inl ⟨fun e => S.zero_ne_one e.symm, rfl⟩))

/-! Stasheff K4 vertices -/

def vv {L : Type} (S : EdgeScale L) : Nat → PTree L
  | 0 => .node [.edge S.one [.edge S.one [.leaf, .leaf], .leaf], .leaf]
  | 1 => .node [.edge S.one [.leaf, .edge S.one [.leaf, .leaf]], .leaf]
  | 2 => .node [.edge S.one [.leaf, .leaf], .edge S.one [.leaf, .leaf]]
  | 3 => .node [.leaf, .edge S.one [.edge S.one [.leaf, .leaf], .leaf]]
  | 4 => .node [.leaf, .edge S.one [.leaf, .edge S.one [.leaf, .leaf]]]
  | _ => .leaf

def code {L : Type} : PTree L → Nat
  | .node [.edge _ [.edge _ _, _], _] => 0
  | .node [.edge _ [_, .edge _ _], _] => 1
  | .node [.edge _ _, .edge _ _] => 2
  | .node [.leaf, .edge _ [.edge _ _, _]] => 3
  | _ => 4

theorem vv_code {L : Type} (S : EdgeScale L) (n : Nat) (hn : n < 5) : code (vv S n) = n := by
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | k + 5, h => exact absurd h (by omega)

theorem vv_leaves {L : Type} (S : EdgeScale L) (n : Nat) (hn : n < 5) : (vv S n).leaves = 4 := by
  match n, hn with
  | 0, _ => simp only [vv, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
  | 1, _ => simp only [vv, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
  | 2, _ => simp only [vv, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
  | 3, _ => simp only [vv, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
  | 4, _ => simp only [vv, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
  | k + 5, h => exact absurd h (by omega)

theorem vv_red {L : Type} (S : EdgeScale L) (n : Nat) (hn : n < 5) : IsReduced S (vv S n) := by
  have hne : S.one ≠ S.zero := fun e => S.zero_ne_one e.symm
  match n, hn with
  | 0, _ =>
    exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])
  | 1, _ =>
    exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])
  | 2, _ =>
    exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])
  | 3, _ =>
    exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])
  | 4, _ =>
    exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])
  | k + 5, h => exact absurd h (by omega)

theorem left_red {L : Type} (S : EdgeScale L) : IsReduced S (leftAssoc S.one) := by
  have hne : S.one ≠ S.zero := fun e => S.zero_ne_one e.symm
  exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])

theorem right_red {L : Type} (S : EdgeScale L) : IsReduced S (rightAssoc S.one) := by
  have hne : S.one ≠ S.zero := fun e => S.zero_ne_one e.symm
  exact isRed_node S _ (by simp) (by simp [irl_cons, irl_nil, irc_leaf, irc_edge, hne])

theorem degen {L : Type} (S : EdgeScale L) (t₁ t₂ : L) :
    TreeRel S true
      ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
      (leftAssoc (S.max t₁ t₂)) := by
  have h0 : 0 < (Child.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]] : Child L).leaves := by
    rw [cl_edge, ll_cons, cl_leaf]; omega
  have h1 : 0 < (Child.leaf : Child L).leaves := by rw [cl_leaf]; omega
  rw [pg_stump, gl_cons_lt S [] _ _ 0 h0, cg_edge, gl_cons_lt S [] Child.leaf _ 0 h1, cg_leaf0]
  apply TreeRel.node_congr
  refine cons_rel ?_ (ListRel.refl _)
  exact ListRel.trans (ListRel.edge_congr t₁ (drop_stump S S.one _))
    (ListRel.elim_unary_edge t₁ t₂ [.leaf, .leaf])

/-! The scale on Fin 3 -/

def fmax (a b : Fin 3) : Fin 3 :=
  ⟨max a.val b.val, by have := a.isLt; have := b.isLt; omega⟩

def S3 : EdgeScale (Fin 3) where
  zero := 0
  one := 2
  max := fmax
  decEq := inferInstance
  zero_ne_one := by decide
  max_zero_left := fun a => Fin.ext (by show max 0 a.val = a.val; omega)
  max_zero_right := fun a => Fin.ext (by show max a.val 0 = a.val; omega)
  max_one_left := fun a => Fin.ext (by show max 2 a.val = 2; have := a.isLt; omega)
  max_one_right := fun a => Fin.ext (by show max a.val 2 = 2; have := a.isLt; omega)
  max_assoc := fun a b c => Fin.ext (by
    show max (max a.val b.val) c.val = max a.val (max b.val c.val); omega)
  max_eq_zero := fun a b h => by
    have h' : max a.val b.val = 0 := congrArg Fin.val h
    exact ⟨Fin.ext (by show a.val = 0; omega), Fin.ext (by show b.val = 0; omega)⟩

end Sol

open OMA.S_mo_265308 Sol

theorem OMA.solution : type_of% @OMA.S_mo_265308.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L S T₁ T₂
    refine ⟨rel_normalize S T₁, red_normalize S T₁, ⟨nzsound S true, fun h => ?_⟩,
      treeRel_leaves S true⟩
    exact TreeRel.trans (rel_normalize S T₁) (by rw [h]; exact TreeRel.symm (rel_normalize S T₂))
  · intro L S
    refine ⟨?_, fun T => pg_leaf0 S T, fun T i => pg_graft_leaf S T i, ?_, ?_, nf_leaves0 S, ?_, ?_⟩
    · intro T₁ T₁' T₂ T₂' i hi h₁ h₂
      refine TreeRel.trans (gcl_tree S T₂ h₁ i hi) ?_
      have hi' : i < T₁'.leaves := by rw [← treeRel_leaves S true h₁]; exact hi
      cases T₁' with
      | leaf =>
        rw [pt_leaves_leaf] at hi'
        have : i = 0 := by omega
        subst this
        rw [pg_leaf0, pg_leaf0]
        exact h₂
      | node cs => exact gcr_tree S cs i h₂
    · intro T₁ T₂ T₃ i j hi hj
      rw [seq_assoc S T₁ T₂ T₃ i j hi hj]
      exact TreeRel.refl _
    · intro T₁ T₂ T₃ i j hij hj
      rw [par_assoc S T₁ T₂ T₃ i j hij hj]
      exact TreeRel.refl _
    · rw [graft_c2_0 S]
      exact TreeRel.trans (TreeRel.node_congr (drop_stump S S.one [.leaf])) TreeRel.elim_root_leaf
    · rw [graft_c2_1 S]
      exact TreeRel.trans
        (TreeRel.node_congr (cons_rel (ListRel.refl _) (ListRel.prune_stump S.one rfl)))
        TreeRel.elim_root_leaf
  · intro L S
    refine ⟨?_, ?_⟩
    · rw [graft_c2_0 S]; exact sep S _ (gpos0 S)
    · rw [graft_c2_1 S]; exact sep S _ (gpos1 S)
  · intro L S
    refine ⟨nf_leaves1 S, nf_leaves2 S, ?_, ?_, ?_, ?_, ?_, fun t₁ t₂ => degen S t₁ t₂⟩
    · have h : ListRel S true ([Child.edge S.zero [.leaf, .leaf]] ++ [.leaf])
          ([.leaf, .leaf] ++ [.leaf]) :=
        ListRel.append (ListRel.contract_zero _) (ListRel.refl _)
      exact TreeRel.node_congr h
    · have h : ListRel S true ([Child.leaf] ++ [Child.edge S.zero [.leaf, .leaf]])
          ([.leaf] ++ [.leaf, .leaf]) :=
        ListRel.append (ListRel.refl _) (ListRel.contract_zero _)
      exact TreeRel.node_congr h
    · intro h
      have e := nzsound S true h
      rw [nz_red S _ (left_red S), nz_red S _ (right_red S)] at e
      simp [leftAssoc, rightAssoc] at e
    · intro t i hi
      have hl : (leftAssoc t : PTree L).leaves = 3 := by
        simp only [leftAssoc, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
      have hr : (rightAssoc t : PTree L).leaves = 3 := by
        simp only [rightAssoc, pt_leaves_node, ll_cons, ll_nil, cl_edge, cl_leaf]
      have hs : (stump : PTree L).leaves = 0 := pt_leaves_stump
      have a1 := pg_leaves S (leftAssoc t) stump i (by omega)
      have a2 := pg_leaves S (rightAssoc t) stump i (by omega)
      exact ⟨nf_leaves2 S _ (by omega), nf_leaves2 S _ (by omega)⟩
    · refine ⟨fun k => vv S k.val, fun k => vv_leaves S k.val k.isLt, ?_⟩
      intro k₁ k₂ hne hrel
      apply hne
      have hrel' : TreeRel S true (vv S k₁.val) (vv S k₂.val) := hrel
      have e := nzsound S true hrel'
      rw [nz_red S _ (vv_red S k₁.val k₁.isLt), nz_red S _ (vv_red S k₂.val k₂.isLt)] at e
      have e2 := congrArg code e
      rw [vv_code S k₁.val k₁.isLt, vv_code S k₂.val k₂.isLt] at e2
      exact Fin.ext e2
  · intro L S T
    exact zs_tree S T
  · exact ⟨S3, 1, by decide, by decide, by decide, by decide⟩
