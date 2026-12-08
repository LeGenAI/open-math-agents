import OMAStatements.S_mo_127916

namespace ChiGridProof

open OMA.S_mo_127916
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal Topology

noncomputable section

private theorem chi_probability {K : ℕ} (hK : 2 ≤ K) : IsProbabilityMeasure (chi K) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (show 0 < K by omega)
  exact isProbabilityMeasure_gammaMeasure (div_pos hKpos (by norm_num)) (by norm_num)

private abbrev gridMeasure (N K : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => chi K

private def cell {N : ℕ} (m : ℕ) (z : Fin N → ℤ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun i => Set.Ioc ((z i : ℝ) / (m + 1 : ℕ)) (corner m z i)

private def gridIndex {N : ℕ} (m : ℕ) (x : Fin N → ℝ) (i : Fin N) : ℤ :=
  Int.ceil (x i * ((m + 1 : ℕ) : ℝ)) - 1

private theorem mem_cell_iff {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ} :
    x ∈ cell m z ↔ ∀ i, (z i : ℝ) / (m + 1 : ℕ) < x i ∧ x i ≤ corner m z i := by
  simp only [cell, Set.mem_univ_pi, Set.mem_Ioc]

private theorem mem_cell_iff_index {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ} :
    x ∈ cell m z ↔ gridIndex m x = z := by
  have hd : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [mem_cell_iff, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [corner, gridIndex, div_lt_iff₀ hd, le_div_iff₀ hd, sub_eq_iff_eq_add,
    Int.ceil_eq_iff, Int.cast_add, Int.cast_one, add_sub_cancel_right]

private theorem mem_index_cell {N : ℕ} (m : ℕ) (x : Fin N → ℝ) :
    x ∈ cell m (gridIndex m x) :=
  mem_cell_iff_index.mpr rfl

private theorem cell_distance {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ}
    (hx : x ∈ cell m z) (i : Fin N) : |x i - corner m z i| ≤ mesh m := by
  have hi := mem_cell_iff.mp hx i
  have hc : corner m z i = (z i : ℝ) / (m + 1 : ℕ) + mesh m := by
    simp only [corner, mesh, add_div]
  rw [abs_of_nonpos (sub_nonpos.mpr hi.2)]
  linarith only [hi.1, hc]

private theorem abs_sq_sub_sq_le {a b d : ℝ} (h : |a - b| ≤ d) :
    |a ^ 2 - b ^ 2| ≤ d * (2 * |b| + d) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  have ha := (abs_sub_abs_le_abs_sub a b).trans h
  have hs : |a + b| ≤ 2 * |b| + d :=
    (abs_add_le _ _).trans (by linarith only [ha])
  calc
    |a ^ 2 - b ^ 2| = |(a - b) * (a + b)| := by
      congr 1
      ring
    _ = |a - b| * |a + b| := abs_mul _ _
    _ ≤ _ := mul_le_mul h hs (abs_nonneg _) hd

private theorem score_distance {N m : ℕ} (w : Fin N → ℝ) (square : Bool)
    {z : Fin N → ℤ} {x : Fin N → ℝ} (hx : x ∈ cell m z) :
    |score w square x - score w square (corner m z)| ≤ error w square m z := by
  unfold score error
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  cases square
  · exact cell_distance hx i
  · exact abs_sq_sub_sq_le (cell_distance hx i)

private theorem deviation_distance {N m : ℕ} (k : ℝ) (w : Fin N → ℝ) (square : Bool)
    {z : Fin N → ℤ} {x : Fin N → ℝ} (hx : x ∈ cell m z) :
    |(|score w square x - k| - |score w square (corner m z) - k|)| ≤ error w square m z := by
  calc
    _ ≤ |(score w square x - k) - (score w square (corner m z) - k)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |score w square x - score w square (corner m z)| := by
      congr 1
      ring
    _ ≤ _ := score_distance w square hx

private def acceptedCell {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square inside : Bool)
    (e : ℝ) (m : ℕ) (z : Fin N → ℤ) : Set (Fin N → ℝ) := by
  classical
  exact if passes K w square inside e m z then cell m z else ∅

private def acceptedRegion {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square inside : Bool)
    (e : ℝ) (m : ℕ) : Set (Fin N → ℝ) :=
  ⋃ z, acceptedCell K w square inside e m z

private theorem mem_acceptedCell {N K m : ℕ} {w : Fin N → ℝ} {square inside : Bool}
    {e : ℝ} {z : Fin N → ℤ} {x : Fin N → ℝ} :
    x ∈ acceptedCell K w square inside e m z ↔ passes K w square inside e m z ∧ x ∈ cell m z := by
  classical
  by_cases h : passes K w square inside e m z
  · rw [acceptedCell, if_pos h]
    simp only [h, true_and]
  · rw [acceptedCell, if_neg h]
    simp only [h, false_and, Set.mem_empty_iff_false]

private theorem mem_acceptedRegion {N K m : ℕ} {w : Fin N → ℝ} {square inside : Bool}
    {e : ℝ} {x : Fin N → ℝ} :
    x ∈ acceptedRegion K w square inside e m ↔
      ∃ z, passes K w square inside e m z ∧ x ∈ cell m z := by
  simp only [acceptedRegion, Set.mem_iUnion, mem_acceptedCell]

private theorem measurable_acceptedCell {N : ℕ} (K : ℕ) (w : Fin N → ℝ)
    (square inside : Bool) (e : ℝ) (m : ℕ) (z : Fin N → ℤ) :
    MeasurableSet (acceptedCell K w square inside e m z) := by
  classical
  by_cases h : passes K w square inside e m z
  · rw [acceptedCell, if_pos h, cell]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  · rw [acceptedCell, if_neg h]
    exact MeasurableSet.empty

private theorem measurable_acceptedRegion {N : ℕ} (K : ℕ) (w : Fin N → ℝ)
    (square inside : Bool) (e : ℝ) (m : ℕ) :
    MeasurableSet (acceptedRegion K w square inside e m) :=
  MeasurableSet.iUnion (measurable_acceptedCell K w square inside e m)

private theorem acceptedCells_disjoint {N : ℕ} (K : ℕ) (w : Fin N → ℝ)
    (square inside : Bool) (e : ℝ) (m : ℕ) :
    Pairwise (fun a b : Fin N → ℤ =>
      Disjoint (acceptedCell K w square inside e m a) (acceptedCell K w square inside e m b)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro x ha hb
  have ha' := mem_cell_iff_index.mp (mem_acceptedCell.mp ha).2
  have hb' := mem_cell_iff_index.mp (mem_acceptedCell.mp hb).2
  exact hab (ha'.symm.trans hb')

private theorem mass_eq_real {N : ℕ} (K : ℕ) (w : Fin N → ℝ) [IsProbabilityMeasure (chi K)]
    (square inside : Bool) (e : ℝ) (m : ℕ) :
    mass K w square inside e m = (gridMeasure N K).real (acceptedRegion K w square inside e m) := by
  classical
  unfold mass MeasureTheory.Measure.real acceptedRegion
  rw [measure_iUnion (μ := gridMeasure N K) (acceptedCells_disjoint K w square inside e m)
    (measurable_acceptedCell K w square inside e m)]
  apply congrArg ENNReal.toReal
  refine tsum_congr fun z => ?_
  by_cases h : passes K w square inside e m z
  · simp only [acceptedCell, if_pos h, cell, gridMeasure, Measure.pi_pi]
  · simp only [acceptedCell, if_neg h, measure_empty]

private def insideSet {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool) (e : ℝ) :
    Set (Fin N → ℝ) :=
  {x | |score w square x - K| < e * K}

private theorem inside_subset {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool)
    (e : ℝ) (m : ℕ) : acceptedRegion K w square true e m ⊆ insideSet K w square e := by
  intro x hx
  obtain ⟨z, hp, hc⟩ := mem_acceptedRegion.mp hx
  have hpass : |score w square (corner m z) - K| + error w square m z < e * K := hp.2
  have hbound := (abs_le.mp (deviation_distance (K : ℝ) w square hc)).2
  change |score w square x - K| < e * K
  linarith only [hpass, hbound]

private theorem outside_subset {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool)
    (e : ℝ) (m : ℕ) : acceptedRegion K w square false e m ⊆
      {x | e * K ≤ |score w square x - K|} := by
  intro x hx
  obtain ⟨z, hp, hc⟩ := mem_acceptedRegion.mp hx
  have hpass : e * K + error w square m z ≤ |score w square (corner m z) - K| := hp.2
  have hbound := (abs_le.mp (deviation_distance (K : ℝ) w square hc)).1
  change e * K ≤ |score w square x - K|
  linarith only [hpass, hbound]

private theorem continuous_deviation {N : ℕ} (k : ℝ) (w : Fin N → ℝ) (square : Bool) :
    Continuous (fun x : Fin N → ℝ => |score w square x - k|) := by
  have hs : Continuous (score w square) := by
    unfold score
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hi : Continuous (fun x : Fin N → ℝ => x i) := continuous_apply i
    cases square
    · exact continuous_const.mul hi
    · exact continuous_const.mul (hi.pow 2)
  exact (hs.sub continuous_const).abs

private theorem measurable_insideSet {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool)
    (e : ℝ) : MeasurableSet (insideSet K w square e) :=
  measurableSet_lt (continuous_deviation (K : ℝ) w square).measurable measurable_const

private theorem insideSet_compl {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool) (e : ℝ) :
    (insideSet K w square e)ᶜ = {x | e * K ≤ |score w square x - K|} := by
  apply Set.ext
  intro x
  change (¬ (|score w square x - (K : ℝ)| < e * (K : ℝ))) ↔
    e * (K : ℝ) ≤ |score w square x - (K : ℝ)|
  exact not_lt

private theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem corner_tendsto {N : ℕ} (x : Fin N → ℝ) :
    Tendsto (fun m => corner m (gridIndex m x)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [mesh_tendsto.eventually_lt_const hε] with m hm
  rw [Real.dist_eq, abs_sub_comm]
  exact (cell_distance (mem_index_cell m x) i).trans_lt hm

private theorem error_tendsto {N : ℕ} (w : Fin N → ℝ) (square : Bool) (x : Fin N → ℝ) :
    Tendsto (fun m => error w square m (gridIndex m x)) atTop (𝓝 0) := by
  have hc := tendsto_pi_nhds.mp (corner_tendsto x)
  have hterm (i : Fin N) : Tendsto (fun m => |w i| *
      (if square then mesh m * (2 * |corner m (gridIndex m x) i| + mesh m) else mesh m))
      atTop (𝓝 0) := by
    cases square
    · change Tendsto (fun m => |w i| * mesh m) atTop (𝓝 0)
      simpa only [mul_zero] using (mesh_tendsto.const_mul (|w i|))
    · change Tendsto (fun m => |w i| * (mesh m * (2 * |corner m (gridIndex m x) i| + mesh m)))
        atTop (𝓝 0)
      have hb := ((hc i).abs.const_mul 2).add mesh_tendsto
      simpa only [mul_zero, zero_mul, add_zero] using
        ((mesh_tendsto.mul hb).const_mul (|w i|))
  simpa only [error, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => hterm i))

private theorem eventually_fits {N : ℕ} (x : Fin N → ℝ) :
    ∀ᶠ m in atTop, fits m (gridIndex m x) := by
  have hc := tendsto_pi_nhds.mp (corner_tendsto x)
  have hi (i : Fin N) : ∀ᶠ m in atTop, |corner m (gridIndex m x) i| ≤ (m : ℝ) + 1 := by
    obtain ⟨j, hj⟩ := exists_nat_gt (|x i|)
    filter_upwards [(hc i).abs.eventually_lt_const hj, eventually_ge_atTop j] with m hm hjm
    have hcast : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hjm
    linarith only [hm, hcast]
  simpa only [fits, Nat.cast_add, Nat.cast_one] using (Filter.eventually_all.mpr hi)

private theorem eventually_inside_iff {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool)
    (e : ℝ) (x : Fin N → ℝ) :
    ∀ᶠ m in atTop, x ∈ acceptedRegion K w square true e m ↔ x ∈ insideSet K w square e := by
  by_cases hx : x ∈ insideSet K w square e
  · have hx' : |score w square x - K| < e * K := hx
    have ht : Tendsto (fun m => |score w square (corner m (gridIndex m x)) - K| +
        error w square m (gridIndex m x)) atTop (𝓝 |score w square x - K|) := by
      simpa only [Function.comp_apply, add_zero] using
        ((((continuous_deviation (K : ℝ) w square).tendsto x).comp (corner_tendsto x)).add
          (error_tendsto w square x))
    filter_upwards [eventually_fits x, ht.eventually_lt_const hx'] with m hfit hlt
    exact ⟨fun _ => hx, fun _ => mem_acceptedRegion.mpr
      ⟨gridIndex m x, ⟨hfit, hlt⟩, mem_index_cell m x⟩⟩
  · exact Eventually.of_forall fun m =>
      ⟨fun h => inside_subset K w square e m h, fun h => (hx h).elim⟩

private theorem enclosure {N K : ℕ} (hK : 2 ≤ K) (w : Fin N → ℝ) (square : Bool) (e : ℝ) :
    (∀ m, mass K w square false e m ≤ tail K w square e ∧
      tail K w square e ≤ 1-mass K w square true e m) ∧
    Tendsto (fun m => 1-mass K w square true e m) atTop (𝓝 (tail K w square e)) := by
  letI : IsProbabilityMeasure (chi K) := chi_probability hK
  have hcompl : tail K w square e = 1 - (gridMeasure N K).real (insideSet K w square e) := by
    change (gridMeasure N K).real {x | e * K ≤ |score w square x - K|} = _
    rw [← insideSet_compl K w square e, probReal_compl_eq_one_sub (measurable_insideSet K w square e)]
  constructor
  · intro m
    have hm : mass K w square true e m ≤ (gridMeasure N K).real (insideSet K w square e) := by
      rw [mass_eq_real K w square true e m]
      exact measureReal_mono (inside_subset K w square e m) (measure_ne_top (gridMeasure N K) _)
    refine ⟨?_, ?_⟩
    · rw [mass_eq_real K w square false e m]
      exact measureReal_mono (outside_subset K w square e m) (measure_ne_top (gridMeasure N K) _)
    · rw [hcompl]
      linarith only [hm]
  · have hlim : Tendsto (fun m => gridMeasure N K (acceptedRegion K w square true e m))
        atTop (𝓝 (gridMeasure N K (insideSet K w square e))) :=
      tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (gridMeasure N K)
        (measurable_acceptedRegion K w square true e) (eventually_inside_iff K w square e)
    have hreal : Tendsto (fun m => mass K w square true e m) atTop
        (𝓝 ((gridMeasure N K).real (insideSet K w square e))) := by
      simp only [mass_eq_real]
      exact (ENNReal.tendsto_toReal (measure_ne_top (gridMeasure N K) _)).comp hlim
    rw [hcompl]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hreal

private theorem chi_two_interval_pos : 0 < (chi 2).real (Set.Ioo (2 : ℝ) 4) := by
  letI : IsProbabilityMeasure (chi 2) := chi_probability (by decide)
  change 0 < (chi 2 (Set.Ioo (2 : ℝ) 4)).toReal
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top (chi 2) _)
  let a : ℝ := ((2 : ℕ) : ℝ) / 2
  change 0 < gammaMeasure a (1 / 2) (Set.Ioo (2 : ℝ) 4)
  rw [gammaMeasure, withDensity_apply _ measurableSet_Ioo]
  have hm : Measurable (gammaPDF a (1 / 2)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  apply (setLIntegral_pos_iff hm).mpr
  have hsub : Set.Ioo (2 : ℝ) 4 ⊆ Function.support (gammaPDF a (1 / 2)) ∩ Set.Ioo (2 : ℝ) 4 := by
    intro x hx
    have hxpos : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 2) hx.1
    have hpdf : 0 < gammaPDF a (1 / 2) x :=
      ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (by norm_num [a]) (by norm_num) hxpos)
    exact ⟨ne_of_gt hpdf, hx⟩
  have hvol : 0 < volume (Set.Ioo (2 : ℝ) 4) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    norm_num
  exact hvol.trans_le (measure_mono hsub)

private theorem chi_two_comparison :
    (chi 2).real {x : ℝ | 2 ≤ |x-2|} < (chi 2).real {x : ℝ | 2 ≤ |x^2-2|} := by
  letI : IsProbabilityMeasure (chi 2) := chi_probability (by decide)
  let A : Set ℝ := {x | 2 ≤ |x - 2|}
  let B : Set ℝ := {x | 2 ≤ |x ^ 2 - 2|}
  let S := A ∩ Set.Ici (0 : ℝ)
  let J := Set.Ioo (2 : ℝ) 4
  have hnonneg : ∀ᵐ x ∂(chi 2), 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    change chi 2 (Set.Iio (0 : ℝ)) = 0
    rw [chi, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hA : (chi 2).real A = (chi 2).real S := by
    apply measureReal_congr
    filter_upwards [hnonneg] with x hx
    change (x ∈ A) = (x ∈ A ∧ 0 ≤ x)
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have hsplit {x : ℝ} (hx : x ∈ A) : x ≤ 0 ∨ 4 ≤ x := by
    change (2 : ℝ) ≤ |x - 2| at hx
    by_cases h : 0 ≤ x - 2
    · rw [abs_of_nonneg h] at hx
      exact Or.inr (by linarith only [hx])
    · rw [abs_of_neg (lt_of_not_ge h)] at hx
      exact Or.inl (by linarith only [hx])
  have hB {x : ℝ} (hx : 2 ≤ x) : x ∈ B := by
    change (2 : ℝ) ≤ |x ^ 2 - 2|
    refine le_trans ?_ (le_abs_self _)
    nlinarith only [hx, sq_nonneg (x - 2)]
  have hd : Disjoint S J := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hj
    change x ∈ A ∧ 0 ≤ x at hx
    change 2 < x ∧ x < 4 at hj
    rcases hsplit hx.1 with h | h
    · linarith only [h, hj.1]
    · exact (not_lt_of_ge h) hj.2
  have hsub : S ∪ J ⊆ B := by
    intro x hx
    change x ∈ S ∨ x ∈ J at hx
    rcases hx with hs | hj
    · change x ∈ A ∧ 0 ≤ x at hs
      rcases hsplit hs.1 with h | h
      · have hzero : x = 0 := le_antisymm h hs.2
        subst x
        change (2 : ℝ) ≤ |(0 : ℝ) ^ 2 - 2|
        norm_num
      · exact hB (by linarith only [h])
    · change 2 < x ∧ x < 4 at hj
      exact hB hj.1.le
  have hJpos : 0 < (chi 2).real J := chi_two_interval_pos
  have hJmeas : MeasurableSet J := measurableSet_Ioo
  change (chi 2).real A < (chi 2).real B
  calc
    (chi 2).real A = (chi 2).real S := hA
    _ < (chi 2).real S + (chi 2).real J := by linarith only [hJpos]
    _ = (chi 2).real (S ∪ J) :=
      (measureReal_union hd hJmeas (measure_ne_top (chi 2) _) (measure_ne_top (chi 2) _)).symm
    _ ≤ (chi 2).real B := measureReal_mono hsub (measure_ne_top (chi 2) _)

theorem main_proof :
    (∀ N K : ℕ, 2 ≤ K → ∀ w : Fin N → ℝ, ∀ square : Bool, ∀ e : ℝ,
      (∀ m, mass K w square false e m ≤ tail K w square e ∧
        tail K w square e ≤ 1-mass K w square true e m) ∧
      Tendsto (fun m => 1-mass K w square true e m) atTop (𝓝 (tail K w square e))) ∧
    (let ν := chi 2
     ν.real {x : ℝ | 2 ≤ |x-2|} < ν.real {x : ℝ | 2 ≤ |x^2-2|}) := by
  exact ⟨fun _ _ hK w square e => enclosure hK w square e, chi_two_comparison⟩

end

end ChiGridProof

theorem OMA.solution : type_of% @OMA.S_mo_127916.main := ChiGridProof.main_proof
