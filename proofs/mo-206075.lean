import OMAStatements.S_mo_206075

namespace Sol

open Submodule

theorem step_lemma {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (K U U' : Submodule k V) (hUU : U ≤ U') (B T : Set V)
    (hBT : B ⊆ T) (hTU : T ⊆ (U : Set V)) (hT : LinearIndepOn k id T)
    (hB : span k B = K ⊓ U) (hTs : span k T = U) :
    ∃ B' T' : Set V, B' ⊆ T' ∧ T' ⊆ (U' : Set V) ∧ LinearIndepOn k id T' ∧
      B' ∩ (U : Set V) = B ∧ T' ∩ (U : Set V) = T ∧
      span k B' = K ⊓ U' ∧ span k T' = U' := by
  obtain ⟨T1, hT1sub, hTT1, hT1span, hT1ind⟩ :=
    exists_linearIndepOn_id_extension hT
      (Set.subset_union_left : T ⊆ T ∪ ((K ⊓ U' : Submodule k V) : Set V))
  have hT1U' : T1 ⊆ (U' : Set V) := by
    intro x hx
    rcases hT1sub hx with h | h
    · exact hUU (hTU h)
    · exact (Submodule.mem_inf.mp h).2
  obtain ⟨T', hT'sub, hT1T', hT'span, hT'ind⟩ :=
    exists_linearIndepOn_id_extension hT1ind hT1U'
  have hT'U : T' ∩ (U : Set V) = T := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxT', hxU⟩
      by_contra hxT
      have hins : LinearIndepOn k id (insert x T) :=
        hT'ind.mono (Set.insert_subset hxT' (hTT1.trans hT1T'))
      rw [linearIndepOn_id_insert hxT] at hins
      apply hins.2
      rw [hTs]
      exact hxU
    · intro x hx
      exact ⟨hT1T' (hTT1 hx), hTU hx⟩
  have hC : T1 \ T ⊆ ((K ⊓ U' : Submodule k V) : Set V) := by
    rintro x ⟨hx1, hx2⟩
    rcases hT1sub hx1 with h | h
    · exact absurd h hx2
    · exact h
  have hBK : B ⊆ ((K ⊓ U' : Submodule k V) : Set V) := by
    intro x hx
    have hx' : x ∈ K ⊓ U := by
      rw [← hB]
      exact subset_span hx
    have hx'' := Submodule.mem_inf.mp hx'
    exact Submodule.mem_inf.mpr ⟨hx''.1, hUU hx''.2⟩
  refine ⟨B ∪ (T1 \ T), T', ?_, hT'sub, hT'ind, ?_, hT'U, ?_, ?_⟩
  · exact Set.union_subset (hBT.trans (hTT1.trans hT1T')) (Set.sdiff_subset.trans hT1T')
  · apply Set.Subset.antisymm
    · rintro x ⟨hxB', hxU⟩
      rcases hxB' with hxB | ⟨hxT1, hxT⟩
      · exact hxB
      · have hmem : x ∈ T' ∩ (U : Set V) := ⟨hT1T' hxT1, hxU⟩
        rw [hT'U] at hmem
        exact absurd hmem hxT
    · intro x hx
      exact ⟨Or.inl hx, hTU (hBT hx)⟩
  · apply le_antisymm
    · rw [span_le]
      exact Set.union_subset hBK hC
    · intro x hx
      have hxspan : x ∈ span k T1 := hT1span (Set.mem_union_right T hx)
      have hsp : span k T1 = U ⊔ span k (T1 \ T) := by
        rw [← hTs, ← span_union, Set.union_sdiff_cancel hTT1]
      rw [hsp, Submodule.mem_sup] at hxspan
      obtain ⟨y, hy, c, hc, rfl⟩ := hxspan
      have hcK : c ∈ K ⊓ U' := (span_le.mpr hC) hc
      have hyK : y ∈ K := by
        have h1 := (Submodule.mem_inf.mp hx).1
        have h2 := (Submodule.mem_inf.mp hcK).1
        simpa using K.sub_mem h1 h2
      have hyB : y ∈ span k B := by
        rw [hB]
        exact Submodule.mem_inf.mpr ⟨hyK, hy⟩
      rw [span_union]
      exact Submodule.add_mem_sup hyB hc
  · apply le_antisymm
    · rw [span_le]
      exact hT'sub
    · intro x hx
      exact hT'span hx

theorem stages {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (K : Submodule k V) (F : ℕ → Submodule k V) (hF : Monotone F) (m : ℕ) :
    ∃ B T : Set V, B ⊆ T ∧ T ⊆ (F m : Set V) ∧ LinearIndepOn k id T ∧
      ∀ i ≤ m, span k (B ∩ (F i : Set V)) = K ⊓ F i ∧
        span k (T ∩ (F i : Set V)) = F i := by
  induction m with
  | zero =>
    obtain ⟨B', T', hBT', hT'U', hT'ind, -, -, hB', hT'⟩ :=
      step_lemma K ⊥ (F 0) bot_le ∅ ∅ (Set.empty_subset _) (Set.empty_subset _)
        (linearIndepOn_empty k id) (by simp) (by simp)
    refine ⟨B', T', hBT', hT'U', hT'ind, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [Set.inter_eq_left.mpr (hBT'.trans hT'U'), Set.inter_eq_left.mpr hT'U']
    exact ⟨hB', hT'⟩
  | succ m ih =>
    obtain ⟨B, T, hBT, hTU, hTind, hall⟩ := ih
    have hBm : B ∩ (F m : Set V) = B := Set.inter_eq_left.mpr (hBT.trans hTU)
    have hTm : T ∩ (F m : Set V) = T := Set.inter_eq_left.mpr hTU
    obtain ⟨hB, hT⟩ := hall m le_rfl
    rw [hBm] at hB
    rw [hTm] at hT
    obtain ⟨B', T', hBT', hT'U', hT'ind, hB'U, hT'U, hB', hT'⟩ :=
      step_lemma K (F m) (F (m + 1)) (hF (Nat.le_succ m)) B T hBT hTU hTind hB hT
    refine ⟨B', T', hBT', hT'U', hT'ind, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · have hi' : i ≤ m := Nat.lt_succ_iff.mp h
      have hFi : (F i : Set V) ⊆ (F m : Set V) := SetLike.coe_subset_coe.mpr (hF hi')
      have e1 : B' ∩ (F i : Set V) = B ∩ (F i : Set V) := by
        rw [← hB'U, Set.inter_assoc, Set.inter_eq_right.mpr hFi]
      have e2 : T' ∩ (F i : Set V) = T ∩ (F i : Set V) := by
        rw [← hT'U, Set.inter_assoc, Set.inter_eq_right.mpr hFi]
      rw [e1, e2]
      exact hall i hi'
    · obtain rfl : i = m + 1 := le_antisymm hi h
      rw [Set.inter_eq_left.mpr (hBT'.trans hT'U'), Set.inter_eq_left.mpr hT'U']
      exact ⟨hB', hT'⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_206075.main := by
  intro k V W _ _ _ _ _ f F n hF hFn
  obtain ⟨B, T, hBT, _, hTind, hall⟩ := Sol.stages (LinearMap.ker f) F hF n
  obtain ⟨hB, hT⟩ := hall n le_rfl
  rw [hFn] at hB hT
  simp only [Submodule.top_coe, Set.inter_univ, inf_top_eq] at hB hT
  exact ⟨B, T, hBT, hTind, hB, hT, hall⟩
