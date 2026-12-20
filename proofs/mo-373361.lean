import OMAStatements.S_mo_373361

namespace Sol

open OMA.S_mo_373361

variable {I B : Type} [Fintype I] [DecidableEq I] {L : I → Grade I → ℕ} (K : Crystal L B)

theorem stem_eq_of_gr (i : I) (x : B) (h : K.gr (K.stem i x) i = K.gr x i) : K.stem i x = x :=
  K.unique i (K.stem i x) x (K.fixed i x) h

theorem gr_stem_le (i j : I) (x : B) : K.gr (K.stem i x) j ≤ K.gr x j := by
  by_cases h : j = i
  · rw [h]; exact K.lower i x
  · exact (K.same i x j h).le

theorem stem_of_zero (i : I) (x : B) (h : K.gr x i = 0) : K.stem i x = x :=
  stem_eq_of_gr K i x (by have := K.lower i x; omega)

theorem eq_top (y : B) (h : ∀ j, K.stem j y = y) : y = K.top := by
  by_contra hne
  obtain ⟨j, hj⟩ := K.up y hne
  exact hj (h j)

theorem fin_fiber (c : Grade I) : Set.Finite {x | K.gr x = c} :=
  Set.finite_coe_iff.mp (K.finite c)

theorem gr_le_bound : ∀ (w : List I) (x : B), x ∈ demazure K w → ∀ j, K.gr x j ≤ bound L w j
  | [], x, hx, j => by
    have hx' : x = K.top := hx
    rw [hx', congrFun K.origin j]
    exact Nat.zero_le _
  | i :: w, x, hx, j => by
    have hx' : K.stem i x ∈ demazure K w := hx
    have ih := gr_le_bound w (K.stem i x) hx'
    show K.gr x j ≤ Function.update (bound L w) i (L i (bound L w)) j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      have h1 := K.upper i x
      have h2 : L i (K.gr (K.stem i x)) = L i (K.gr x) :=
        K.constant i _ _ (fun k hk => K.same i x k hk)
      have h3 : L i (K.gr (K.stem i x)) ≤ L i (bound L w) :=
        K.monotone i (show K.gr (K.stem i x) ≤ bound L w from ih)
      omega
    · rw [Function.update_of_ne hj, ← K.same i x j hj]
      exact ih j

theorem mult_zero (w : List I) (b : Grade I) (h : ∀ x, x ∈ demazure K w → K.gr x = b → False) :
    multiplicity K w b = 0 := by
  unfold OMA.S_mo_373361.multiplicity
  haveI : IsEmpty {x // x ∈ demazure K w ∧ K.gr x = b} := ⟨fun x => h x.1 x.2.1 x.2.2⟩
  exact Nat.card_of_isEmpty

theorem card_stem (i : I) (E : Set B) (c : Grade I) (H : Finset B)
    (h1 : ∀ y, y ∈ E → K.gr y = c → K.stem i y ∈ H)
    (h2 : ∀ h ∈ H, ∃ y, y ∈ E ∧ K.gr y = c ∧ K.stem i y = h) :
    Nat.card {y // y ∈ E ∧ K.gr y = c} = H.card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun y => ⟨K.stem i y.1, h1 y.1 y.2.1 y.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨y1, hy1, hc1⟩ ⟨y2, hy2, hc2⟩ heq
    have heq' : K.stem i y1 = K.stem i y2 := congrArg Subtype.val heq
    exact Subtype.ext (K.unique i y1 y2 heq' (by rw [hc1, hc2]))
  · rintro ⟨h, hh⟩
    obtain ⟨y, hyE, hyc, hyh⟩ := h2 h hh
    exact ⟨⟨y, hyE, hyc⟩, Subtype.ext hyh⟩

theorem arith (s P : ℕ) (F : Bool) (hs : 2 * s ≤ P) : ∀ m : ℕ, 2 * m ≤ P →
    (if s ≤ m then 1 else 0) +
        ∑ t ∈ Finset.range m,
          (if s ≤ P - t ∧ P - t + s ≤ P ∧ (F = true ∨ P - t = s) then 1 else 0) =
      ∑ t ∈ Finset.range (m + 1), (if s ≤ t ∧ t + s ≤ P ∧ (F = true ∨ t = s) then 1 else 0)
  | 0, _ => by
    rw [Finset.sum_range_zero, Finset.sum_range_one]
    cases F <;> simp only [Bool.false_eq_true, false_or, eq_self_iff_true, true_or, and_true] <;>
      split_ifs <;> omega
  | m + 1, hm => by
    have ih := arith s P F hs m (by omega)
    rw [Finset.sum_range_succ _ m, Finset.sum_range_succ _ (m + 1), ← ih]
    cases F <;> simp only [Bool.false_eq_true, false_or, eq_self_iff_true, true_or, and_true] <;>
      split_ifs <;> omega

theorem mult_cons (hS : Strings K) (w : List I) (i : I) (b : Grade I) (P m : ℕ)
    (hP : L i b = P) (hm : m = min (b i) (P - b i)) (hb : b i ≤ P) :
    multiplicity K (i :: w) b +
        ∑ t ∈ Finset.range m, multiplicity K w (Function.update b i (P - t)) =
      ∑ t ∈ Finset.range (m + 1), multiplicity K w (Function.update b i t) := by
  have hLupd : ∀ t, L i (Function.update b i t) = P := fun t => by
    rw [← hP]
    exact K.constant i _ _ (fun j hj => Function.update_of_ne hj _ _)
  have hfin : Set.Finite {h | h ∈ demazure K w ∧ K.stem i h = h ∧
      (∀ j, j ≠ i → K.gr h j = b j) ∧ K.gr h i ≤ P} := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.range (P + 1)).finite_toSet
      (fun s _ => fin_fiber K (Function.update b i s))) ?_
    intro h hh
    obtain ⟨_, _, hagree, hle⟩ := hh
    refine Set.mem_iUnion₂.mpr ⟨K.gr h i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    show K.gr h = Function.update b i (K.gr h i)
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]; exact hagree j hj
  obtain ⟨H, memH⟩ : ∃ H : Finset B, ∀ h, h ∈ H ↔ (h ∈ demazure K w ∧ K.stem i h = h ∧
      (∀ j, j ≠ i → K.gr h j = b j) ∧ K.gr h i ≤ P) :=
    ⟨hfin.toFinset, fun h => hfin.mem_toFinset⟩
  obtain ⟨fb, hfb⟩ : ∃ fb : B → Bool, ∀ h, fb h = true ↔ ∀ y, K.stem i y = h → y ∈ demazure K w :=
    ⟨fun h => @decide _ (Classical.propDecidable (∀ y, K.stem i y = h → y ∈ demazure K w)),
      fun h => by classical exact decide_eq_true_iff⟩
  have hs : ∀ h ∈ H, 2 * K.gr h i ≤ P := fun h hh => by
    obtain ⟨_, hfix, hagree, _⟩ := (memH h).mp hh
    have h1 := K.upper i h
    rw [hfix, K.constant i _ _ hagree, hP] at h1
    omega
  have F1 : ∀ t, multiplicity K w (Function.update b i t) =
      (H.filter (fun h => K.gr h i ≤ t ∧ t + K.gr h i ≤ P ∧
        (fb h = true ∨ t = K.gr h i))).card := by
    intro t
    apply card_stem K i (demazure K w) (Function.update b i t)
    · intro y hy hyc
      have hyi : K.gr y i = t := by rw [hyc, Function.update_self]
      have hLy : L i (K.gr y) = P := by rw [hyc, hLupd]
      have hup := K.upper i y
      have hlo := K.lower i y
      rw [hLy, hyi] at hup
      rw [hyi] at hlo
      refine Finset.mem_filter.mpr ⟨(memH _).mpr ⟨(hS w i y hy).1, K.fixed i y, fun j hj => ?_,
        by omega⟩, hlo, hup, ?_⟩
      · rw [K.same i y j hj, hyc, Function.update_of_ne hj]
      · by_cases hyy : K.stem i y = y
        · right; rw [hyy, hyi]
        · left; exact (hfb _).mpr ((hS w i y hy).2 hyy)
    · intro h hh
      obtain ⟨hH, hst, htP, hor⟩ := Finset.mem_filter.mp hh
      obtain ⟨hD, hfix, hagree, _⟩ := (memH h).mp hH
      have hLh : L i (K.gr h) = P := by rw [K.constant i _ _ hagree, hP]
      obtain ⟨y, hyst, hyt⟩ := K.complete i h t (by rw [hfix]; exact hst)
        (by rw [hfix, hLh]; exact htP)
      have hyh : K.stem i y = h := hyst.trans hfix
      refine ⟨y, ?_, ?_, hyh⟩
      · rcases hor with hf | ht
        · exact (hfb h).mp hf y hyh
        · have hyeq : y = h := K.unique i y h hyst (hyt.trans ht)
          rw [hyeq]; exact hD
      · funext j
        by_cases hj : j = i
        · rw [hj, Function.update_self]; exact hyt
        · rw [Function.update_of_ne hj, ← K.same i y j hj, hyh]; exact hagree j hj
  have F2 : multiplicity K (i :: w) b = (H.filter (fun h => K.gr h i ≤ m)).card := by
    apply card_stem K i (demazure K (i :: w)) b
    · intro x hx hxb
      have hx' : K.stem i x ∈ demazure K w := hx
      have hLx : L i (K.gr x) = P := by rw [hxb, hP]
      have hup := K.upper i x
      have hlo := K.lower i x
      rw [hLx, hxb] at hup
      rw [hxb] at hlo
      refine Finset.mem_filter.mpr ⟨(memH _).mpr ⟨hx', K.fixed i x, fun j hj => ?_, by omega⟩,
        by omega⟩
      rw [K.same i x j hj, hxb]
    · intro h hh
      obtain ⟨hH, hsm⟩ := Finset.mem_filter.mp hh
      obtain ⟨hD, hfix, hagree, _⟩ := (memH h).mp hH
      have hLh : L i (K.gr h) = P := by rw [K.constant i _ _ hagree, hP]
      obtain ⟨y, hyst, hyt⟩ := K.complete i h (b i) (by rw [hfix]; omega)
        (by rw [hfix, hLh]; omega)
      have hyh : K.stem i y = h := hyst.trans hfix
      refine ⟨y, ?_, ?_, hyh⟩
      · show K.stem i y ∈ demazure K w
        rw [hyh]; exact hD
      · funext j
        by_cases hj : j = i
        · rw [hj]; exact hyt
        · rw [← K.same i y j hj, hyh]; exact hagree j hj
  have hm2 : 2 * m ≤ P := by omega
  rw [F2]
  simp only [F1, Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.range m), Finset.sum_comm (s := Finset.range (m + 1)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  exact arith (K.gr h i) P (fb h) (hs h hh) m hm2

theorem mult_eq_count (hS : Strings K) :
    ∀ (w : List I) (b : Grade I), multiplicity K w b = count L w b
  | [], b => by
    simp only [count]
    split_ifs with h0
    · have hb : b = 0 := funext h0
      unfold OMA.S_mo_373361.multiplicity
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y => Subtype.ext ((x.2.1 : x.1 = K.top).trans (y.2.1 : y.1 = K.top).symm)⟩,
        ⟨⟨K.top, Set.mem_singleton _, K.origin.trans hb.symm⟩⟩⟩
    · apply mult_zero K
      intro x hx hxb
      have hx' : x = K.top := hx
      apply h0
      intro j
      rw [← hxb, hx']
      exact congrFun K.origin j
  | i :: w, b => by
    have ih := mult_eq_count hS w
    simp only [count]
    split_ifs with hc
    · simp only [← ih]
      have key := mult_cons K hS w i b (L i b) (min (b i) (L i b - b i)) rfl rfl hc.2
      omega
    · apply mult_zero K
      intro x hx hxb
      apply hc
      refine ⟨fun j => ?_, ?_⟩
      · rw [← hxb]; exact gr_le_bound K (i :: w) x hx j
      · have h1 := K.upper i x
        rw [hxb] at h1
        omega

theorem coord_le_off (i j : I) (hj : j ≠ i) (c : Grade I) : c j ≤ off i c := by
  unfold off
  exact Finset.single_le_sum (fun k _ => Nat.zero_le (c k))
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

theorem off_le (i : I) (c c' : Grade I) (h : ∀ j, c j ≤ c' j) : off i c ≤ off i c' := by
  unfold off
  exact Finset.sum_le_sum (fun j _ => h j)

theorem off_lt (i : I) (c c' : Grade I) (h : ∀ j, c j ≤ c' j) (j : I) (hj : j ≠ i)
    (hlt : c j < c' j) : off i c < off i c' := by
  unfold off
  exact Finset.sum_lt_sum (fun k _ => h k) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hlt⟩

theorem foldl_le : ∀ (w : List I) (y : B) (j : I),
    K.gr (w.foldl (fun z k => K.stem k z) y) j ≤ K.gr y j
  | [], _, _ => le_refl _
  | k :: w, y, j => le_trans (foldl_le w (K.stem k y) j) (gr_stem_le K k j y)

theorem mem_append : ∀ (u v : List I) (x : B),
    x ∈ demazure K (u ++ v) ↔ u.foldl (fun z k => K.stem k z) x ∈ demazure K v
  | [], _, _ => Iff.rfl
  | k :: u, v, x => mem_append u v (K.stem k x)

theorem block (i : I) : ∀ (w : List I) (y : B), K.stem i y = y →
    off i (K.gr (w.foldl (fun z k => K.stem k z) y)) < off i (K.gr y) ∨
      (w.foldl (fun z k => K.stem k z) y = y ∧ ∀ j ∈ w, K.stem j y = y)
  | [], y, _ => Or.inr ⟨rfl, fun j hj => by simp at hj⟩
  | k :: w, y, hy => by
    simp only [List.foldl_cons]
    by_cases hk : K.stem k y = y
    · rw [hk]
      rcases block i w y hy with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with h3 | h3
        · rw [h3]; exact hk
        · exact h2 j h3
    · left
      have hki : k ≠ i := fun h => hk (by rw [h]; exact hy)
      have hlt : K.gr (K.stem k y) k < K.gr y k := by
        have h1 := K.lower k y
        have h2 : K.gr (K.stem k y) k ≠ K.gr y k := fun h => hk (stem_eq_of_gr K k y h)
        omega
      exact lt_of_le_of_lt (off_le i _ _ (foldl_le K w (K.stem k y)))
        (off_lt i _ _ (fun j => gr_stem_le K k j y) k hki hlt)

theorem sched_mem (i : I) (w : List I) : ∀ (d : ℕ) (x : B),
    (∀ j, j ≠ i → j ∉ w → K.gr x j = 0) → off i (K.gr x) ≤ d →
    x ∈ demazure K (schedule i w d)
  | 0, x, _, hoff => by
    show K.stem i x ∈ demazure K []
    show K.stem i x = K.top
    apply eq_top K
    intro j
    by_cases hj : j = i
    · rw [hj]; exact K.fixed i x
    · apply stem_of_zero K j
      rw [K.same i x j hj]
      have := coord_le_off i j hj (K.gr x)
      omega
  | d + 1, x, hP, hoff => by
    show K.stem i x ∈ demazure K (w ++ schedule i w d)
    rw [mem_append K]
    have hy : K.stem i (K.stem i x) = K.stem i x := K.fixed i x
    have hPy : ∀ j, j ≠ i → j ∉ w →
        K.gr (w.foldl (fun z k => K.stem k z) (K.stem i x)) j = 0 := by
      intro j hj hjw
      have h1 := foldl_le K w (K.stem i x) j
      have h2 := gr_stem_le K i j x
      have h3 := hP j hj hjw
      omega
    rcases block K i w (K.stem i x) hy with h | ⟨h1, h2⟩
    · apply sched_mem i w d _ hPy
      have h3 : off i (K.gr (K.stem i x)) ≤ off i (K.gr x) :=
        off_le i _ _ (fun j => gr_stem_le K i j x)
      omega
    · have htop : K.stem i x = K.top := by
        apply eq_top K
        intro j
        by_cases hj : j = i
        · rw [hj]; exact hy
        · by_cases hjw : j ∈ w
          · exact h2 j hjw
          · apply stem_of_zero K j
            rw [K.same i x j hj]; exact hP j hj hjw
      rw [h1, htop]
      have h0 : off i (K.gr K.top) = 0 := by rw [K.origin]; simp [off]
      exact sched_mem i w d K.top (fun j _ _ => congrFun K.origin j) (by omega)

theorem schedule_length (i : I) (w : List I) :
    ∀ d, (schedule i w d).length = (w.length + 1) * d + 1
  | 0 => by simp [schedule]
  | d + 1 => by
    simp only [schedule, List.length_cons, List.length_append, schedule_length i w d]
    ring

theorem full_eq (hS : Strings K) (i : I) (w : List I) (b : Grade I) (hcov : covered i w b) :
    (∀ x, K.gr x = b → x ∈ demazure K (schedule i w (off i b))) ∧
      full K b = count L (schedule i w (off i b)) b := by
  have hmem : ∀ x, K.gr x = b → x ∈ demazure K (schedule i w (off i b)) := by
    intro x hx
    apply sched_mem K i w (off i b) x
    · intro j hj hjw
      rw [hx]
      by_contra hne
      exact hjw (hcov j hj (Nat.pos_of_ne_zero hne))
    · exact (congrArg (off i) hx).le
  refine ⟨hmem, ?_⟩
  rw [← mult_eq_count K hS]
  unfold OMA.S_mo_373361.full OMA.S_mo_373361.multiplicity
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => ⟨fun h => ⟨hmem x h, h⟩, fun h => h.2⟩))

theorem count_refl : count twisted reflWord beta = 5 := by decide +kernel

theorem count_sched : count twisted (schedule true [false] 3) beta = 6 := by decide +kernel

theorem off_beta : off true beta = 3 := by decide +kernel

theorem cov_beta : covered true [false] beta := by
  intro j hj _
  cases j
  · exact List.mem_singleton.mpr rfl
  · exact absurd rfl hj

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_373361.main := by
  refine ⟨?_, ⟨Sol.count_refl, Sol.count_sched⟩, ?_⟩
  · intro I B _ _ L K hS
    exact ⟨Sol.mult_eq_count K hS, fun i w b hcov =>
      ⟨Sol.schedule_length i w _, Sol.full_eq K hS i w b hcov⟩⟩
  · intro B K hS
    refine ⟨?_, ?_⟩
    · rw [Sol.mult_eq_count K hS]; exact Sol.count_refl
    · rw [(Sol.full_eq K hS true [false] _ Sol.cov_beta).2, Sol.off_beta]
      exact Sol.count_sched
