import OMAStatements.S_mo_301160

namespace Sol

open OMA.S_mo_301160

/-! Linearity of `act` and of `step`. -/

theorem act_add {r s : ℕ} (M : Mat r s) (v w : Vec r) : act M (v + w) = act M v + act M w := by
  funext i
  simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem act_sub {r s : ℕ} (M : Mat r s) (v w : Vec r) : act M (v - w) = act M v - act M w := by
  funext i
  simp only [act, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem act_zero {r s : ℕ} (M : Mat r s) : act M 0 = 0 := by
  funext i
  simp [act]

theorem step_add {a b c d : ℕ} (bd : Mat a c) (du : Mat b c) (de : Mat b d) (x x' : PairV a b) :
    step bd du de (x + x') = step bd du de x + step bd du de x' := by
  refine Prod.ext ?_ ?_
  · show act du (x.2 + x'.2) - act bd (x.1 + x'.1) =
      (act du x.2 - act bd x.1) + (act du x'.2 - act bd x'.1)
    rw [act_add, act_add]
    abel
  · show act de (x.2 + x'.2) = act de x.2 + act de x'.2
    exact act_add de x.2 x'.2

theorem step_sub {a b c d : ℕ} (bd : Mat a c) (du : Mat b c) (de : Mat b d) (x x' : PairV a b) :
    step bd du de (x - x') = step bd du de x - step bd du de x' := by
  refine Prod.ext ?_ ?_
  · show act du (x.2 - x'.2) - act bd (x.1 - x'.1) =
      (act du x.2 - act bd x.1) - (act du x'.2 - act bd x'.1)
    rw [act_sub, act_sub]
    abel
  · show act de (x.2 - x'.2) = act de x.2 - act de x'.2
    exact act_sub de x.2 x'.2

theorem step_zero {a b c d : ℕ} (bd : Mat a c) (du : Mat b c) (de : Mat b d) :
    step bd du de 0 = 0 := by
  refine Prod.ext ?_ ?_
  · show act du 0 - act bd 0 = 0
    rw [act_zero, act_zero, sub_zero]
  · show act de 0 = 0
    exact act_zero de

/-! The filtration by layers. -/

theorem below_zero {k r s : ℕ} (L : Layers k r s) (i : ℕ) : Below L i (0 : PairV r s) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem below_zero_idx {k r s : ℕ} (L : Layers k r s) (x : PairV r s) : Below L 0 x :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem below_sub {k r s : ℕ} (L : Layers k r s) {i : ℕ} {x y : PairV r s}
    (hx : Below L i x) (hy : Below L i y) : Below L i (x - y) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · show x.1 j - y.1 j = 0
    rw [hx.1 j hj, hy.1 j hj, sub_zero]
  · show x.2 j - y.2 j = 0
    rw [hx.2 j hj, hy.2 j hj, sub_zero]

theorem below_slice {k r s : ℕ} (L : Layers k r s) {i : ℕ} {x : PairV r s} :
    Below L i (sliceAt L i x) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · show (if (L.first j).val = i then x.1 j else 0) = 0
    rw [if_neg (by omega)]
  · show (if (L.second j).val = i then x.2 j else 0) = 0
    rw [if_neg (by omega)]

theorem below_sub_slice {k r s : ℕ} (L : Layers k r s) {i : ℕ} {x : PairV r s}
    (hx : Below L i x) : Below L (i + 1) (x - sliceAt L i x) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · show x.1 j - (if (L.first j).val = i then x.1 j else 0) = 0
    by_cases hji : (L.first j).val = i
    · rw [if_pos hji, sub_self]
    · rw [if_neg hji, hx.1 j (by omega), sub_zero]
  · show x.2 j - (if (L.second j).val = i then x.2 j else 0) = 0
    by_cases hji : (L.second j).val = i
    · rw [if_pos hji, sub_self]
    · rw [if_neg hji, hx.2 j (by omega), sub_zero]

theorem slice_sub {k r s : ℕ} (L : Layers k r s) (i : ℕ) (x y : PairV r s) :
    sliceAt L i (x - y) = sliceAt L i x - sliceAt L i y := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · show (if (L.first j).val = i then x.1 j - y.1 j else 0) =
      (if (L.first j).val = i then x.1 j else 0) - (if (L.first j).val = i then y.1 j else 0)
    by_cases hji : (L.first j).val = i
    · rw [if_pos hji, if_pos hji, if_pos hji]
    · rw [if_neg hji, if_neg hji, if_neg hji, sub_zero]
  · show (if (L.second j).val = i then x.2 j - y.2 j else 0) =
      (if (L.second j).val = i then x.2 j else 0) - (if (L.second j).val = i then y.2 j else 0)
    by_cases hji : (L.second j).val = i
    · rw [if_pos hji, if_pos hji, if_pos hji]
    · rw [if_neg hji, if_neg hji, if_neg hji, sub_zero]

theorem slice_eq_zero_of_below {k r s : ℕ} (L : Layers k r s) {i : ℕ} {x : PairV r s}
    (hx : Below L (i + 1) x) : sliceAt L i x = 0 := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · show (if (L.first j).val = i then x.1 j else 0) = 0
    by_cases hji : (L.first j).val = i
    · rw [if_pos hji]
      exact hx.1 j (by omega)
    · rw [if_neg hji]
  · show (if (L.second j).val = i then x.2 j else 0) = 0
    by_cases hji : (L.second j).val = i
    · rw [if_pos hji]
      exact hx.2 j (by omega)
    · rw [if_neg hji]

theorem below_succ_of_slice {k r s : ℕ} (L : Layers k r s) {i : ℕ} {x : PairV r s}
    (hx : Below L i x) (h0 : sliceAt L i x = 0) : Below L (i + 1) x := by
  have h := below_sub_slice L hx
  rwa [h0, sub_zero] at h

theorem below_top {k r s : ℕ} (L : Layers k r s) {i : ℕ} {x : PairV r s}
    (hi : k ≤ i) (hx : Below L i x) : x = 0 := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact hx.1 j (by have := (L.first j).isLt; omega)
  · exact hx.2 j (by have := (L.second j).isLt; omega)

/-- Layerwise exactness of two triangular linear maps gives global exactness. -/
theorem filt {k a b c d e g : ℕ} (I : Layers k a b) (J : Layers k c d) (K : Layers k e g)
    (f : PairV a b → PairV c d) (h : PairV c d → PairV e g)
    (hf : ∀ x x', f (x + x') = f x + f x') (hf0 : f 0 = 0)
    (hh : ∀ y y', h (y - y') = h y - h y') (hhf : ∀ x, h (f x) = 0)
    (hL : LocalData I J K f h) :
    ∀ n i, k ≤ i + n → ∀ y, Below J i y → h y = 0 → ∃ x, f x = y := by
  obtain ⟨hLf, hLh, hLx⟩ := hL
  intro n
  induction n with
  | zero =>
    intro i hi y hy _
    exact ⟨0, by rw [hf0, below_top J (by omega) hy]⟩
  | succ n ih =>
    intro i hi y hy hhy
    by_cases hik : i < k
    · have hz : Below J (i + 1) (y - sliceAt J i y) := below_sub_slice J hy
      have hsl : sliceAt K i (h (sliceAt J i y)) = 0 := by
        have e1 : sliceAt J i y = y - (y - sliceAt J i y) := (sub_sub_cancel y _).symm
        rw [e1, hh, hhy, slice_sub, slice_eq_zero_of_below K (below_zero K (i + 1)),
          slice_eq_zero_of_below K (hLh (i + 1) _ hz), sub_zero]
      obtain ⟨x, hx⟩ := hLx i hik y hsl
      have hfx : Below J i (f (sliceAt I i x)) := hLf i _ (below_slice I)
      have hy' : Below J (i + 1) (y - f (sliceAt I i x)) := by
        have h1 : Below J i (y - f (sliceAt I i x)) := below_sub J hy hfx
        have h2 : sliceAt J i (y - f (sliceAt I i x)) = 0 := by
          rw [slice_sub, hx, sub_self]
        exact below_succ_of_slice J h1 h2
      have hhy' : h (y - f (sliceAt I i x)) = 0 := by
        rw [hh, hhy, hhf, sub_zero]
      obtain ⟨x', hx'⟩ := ih (i + 1) (by omega) _ hy' hhy'
      exact ⟨x' + sliceAt I i x, by rw [hf, hx', sub_add_cancel]⟩
    · exact ⟨0, by rw [hf0, below_top J (by omega) hy]⟩

/-! The two mapping-cone complexes. -/

theorem f2f1 {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A)
    (x : PairV o.leftSize U.prev) :
    step V.incoming A.now U.outgoing (step o.before A.prev U.incoming x) = 0 := by
  refine Prod.ext ?_ ?_
  · show act A.now (act U.incoming x.2) - act V.incoming (act A.prev x.2 - act o.before x.1) = 0
    rw [A.left, act_sub, o.before_sq, sub_zero, sub_self]
  · show act U.outgoing (act U.incoming x.2) = 0
    exact U.sq x.2

theorem f3f2 {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A)
    (x : PairV V.prev U.size) :
    step V.outgoing A.nextMat o.after (step V.incoming A.now U.outgoing x) = 0 := by
  refine Prod.ext ?_ ?_
  · show act A.nextMat (act U.outgoing x.2) - act V.outgoing (act A.now x.2 - act V.incoming x.1) = 0
    rw [act_sub, A.right, V.sq, sub_zero, sub_self]
  · show act o.after (act U.outgoing x.2) = 0
    exact o.after_sq x.2

/-- Uniqueness: cycles with equivalent images are equivalent. -/
theorem uniq {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A) (u v : Vec U.size)
    (hu : Cycle U u) (hv : Cycle U v) (h : Equivalent V (act A.now u) (act A.now v)) :
    Equivalent U u v := by
  obtain ⟨b, hb⟩ := h
  have hu' : act U.outgoing u = 0 := hu
  have hv' : act U.outgoing v = 0 := hv
  have hy : step V.incoming A.now U.outgoing ((b, u - v) : PairV V.prev U.size) = 0 := by
    refine Prod.ext ?_ ?_
    · show act A.now (u - v) - act V.incoming b = 0
      rw [act_sub, hb]
      abel
    · show act U.outgoing (u - v) = 0
      rw [act_sub, hu', hv', sub_zero]
  obtain ⟨x, hx⟩ := filt o.L o.I o.J (step o.before A.prev U.incoming)
    (step V.incoming A.now U.outgoing) (step_add _ _ _) (step_zero _ _ _) (step_sub _ _ _)
    (f2f1 A o) o.first o.k 0 (by omega) (b, u - v) (below_zero_idx _ _) hy
  have h2 : act U.incoming x.2 = u - v := congrArg Prod.snd hx
  refine ⟨x.2, ?_⟩
  rw [h2]
  abel

/-- Existence: every cycle is equivalent to the image of a cycle. -/
theorem exist {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A) (c : Vec V.size)
    (hc : Cycle V c) : ∃ u b, act U.outgoing u = 0 ∧ act A.now u = c + act V.incoming b := by
  have hc' : act V.outgoing c = 0 := hc
  have hy : step V.outgoing A.nextMat o.after ((c, 0) : PairV V.size U.nextSize) = 0 := by
    refine Prod.ext ?_ ?_
    · show act A.nextMat 0 - act V.outgoing c = 0
      rw [act_zero, hc', sub_zero]
    · show act o.after 0 = 0
      exact act_zero _
  obtain ⟨x, hx⟩ := filt o.I o.J o.K (step V.incoming A.now U.outgoing)
    (step V.outgoing A.nextMat o.after) (step_add _ _ _) (step_zero _ _ _) (step_sub _ _ _)
    (f3f2 A o) o.second o.k 0 (by omega) (c, 0) (below_zero_idx _ _) hy
  have h1 : act A.now x.2 - act V.incoming x.1 = c := congrArg Prod.fst hx
  have h2 : act U.outgoing x.2 = 0 := congrArg Prod.snd hx
  refine ⟨x.2, x.1, h2, ?_⟩
  rw [← h1]
  abel

/-! The search. -/

theorem trial_spec {U V : Block} {A : Mat U.size V.size} {c : Vec V.size} {n : ℕ}
    {u : Vec U.size} (h : trial U V A c n = some u) :
    act U.outgoing u = 0 ∧ ∃ b, act A u = c + act V.incoming b := by
  cases hd : (Encodable.decode n : Option (Vec U.size × Vec V.prev)) with
  | none => simp [trial, hd] at h
  | some p =>
    obtain ⟨u', b⟩ := p
    simp only [trial, hd] at h
    split_ifs at h with hcnd
    · cases h
      exact ⟨hcnd.1, b, hcnd.2⟩

theorem trial_encode {U V : Block} (A : Mat U.size V.size) (c : Vec V.size) (u : Vec U.size)
    (b : Vec V.prev) (h1 : act U.outgoing u = 0) (h2 : act A u = c + act V.incoming b) :
    trial U V A c (Encodable.encode (u, b)) = some u := by
  simp only [trial, Encodable.encodek]
  rw [if_pos ⟨h1, h2⟩]

theorem search_spec {U V : Block} (A : Mat U.size V.size) (c : Vec V.size) :
    ∀ (k : ℕ) (u : Vec U.size), search U V A c k = some u →
      act U.outgoing u = 0 ∧ ∃ b, act A u = c + act V.incoming b := by
  intro k
  induction k with
  | zero =>
    intro u h
    simp [search] at h
  | succ k ih =>
    intro u h
    have h' : (search U V A c k).or (trial U V A c k) = some u := h
    cases hs : search U V A c k with
    | none =>
      rw [hs] at h'
      have h'' : trial U V A c k = some u := h'
      exact trial_spec h''
    | some u' =>
      rw [hs] at h'
      have hu : u' = u := Option.some.inj h'
      subst hu
      exact ih u' hs

theorem search_stable {U V : Block} (A : Mat U.size V.size) (c : Vec V.size) (k : ℕ)
    (u : Vec U.size) (h : search U V A c k = some u) : ∀ n, search U V A c (k + n) = some u := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    show (search U V A c (k + n)).or (trial U V A c (k + n)) = some u
    rw [ih, Option.some_or]

theorem search_eventually {U V : Block} (A : Mat U.size V.size) (c : Vec V.size)
    (u0 : Vec U.size) (b0 : Vec V.prev) (h1 : act U.outgoing u0 = 0)
    (h2 : act A u0 = c + act V.incoming b0) :
    ∃ u, search U V A c (Encodable.encode (u0, b0) + 1) = some u := by
  show ∃ u, (search U V A c (Encodable.encode (u0, b0))).or
    (trial U V A c (Encodable.encode (u0, b0))) = some u
  cases search U V A c (Encodable.encode (u0, b0)) with
  | none => exact ⟨u0, trial_encode A c u0 b0 h1 h2⟩
  | some x => exact ⟨x, rfl⟩

theorem main_proof : type_of% @OMA.S_mo_301160.main := by
  intro U V T S A P D o c hc
  obtain ⟨u0, b0, hu0, hb0⟩ := exist A o c hc
  refine ⟨?_, ?_, uniq A o⟩
  · obtain ⟨u1, hu1⟩ := search_eventually A.now c u0 b0 hu0 hb0
    refine ⟨Encodable.encode (u0, b0) + 1, fun j hj => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨_, congrArg (Option.map (fun u => act D.now (act P.now u)))
      (search_stable A.now c _ u1 hu1 n)⟩
  · intro k d hd
    have hd' : (search U V A.now c k).map (fun u => act D.now (act P.now u)) = some d := hd
    cases hs : search U V A.now c k with
    | none =>
      rw [hs] at hd'
      exact absurd hd' (by simp)
    | some u =>
      rw [hs] at hd'
      have hdu : act D.now (act P.now u) = d := Option.some.inj hd'
      subst hdu
      obtain ⟨hu, b, hb⟩ := search_spec A.now c k u hs
      refine ⟨?_, ⟨u, hu, ⟨b, hb⟩, rfl⟩, ?_⟩
      · show act S.outgoing (act D.now (act P.now u)) = 0
        rw [D.right, P.right, hu, act_zero, act_zero]
      · intro c' u' hc' hu' hAu'
        obtain ⟨b1, hb1⟩ := hc'
        obtain ⟨b2, hb2⟩ := hAu'
        have hE : Equivalent V (act A.now u) (act A.now u') := by
          refine ⟨b - b1 - b2, ?_⟩
          rw [hb, hb2, hb1, act_sub, act_sub]
          abel
        obtain ⟨q, hq⟩ := uniq A o u u' hu hu' hE
        refine ⟨act D.prev (act P.prev q), ?_⟩
        rw [hq, act_add, act_add, P.left, D.left]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_301160.main :=
  Sol.main_proof
