import OMAStatements.S_mo_488999

namespace CircleWordProof

open OMA.S_mo_488999

private abbrev CircleOne := AddCircle (1 : ℝ)

private noncomputable def lower (d t : ℝ) : ℝ :=
  max ((2 - d) * (d - t)) ((1 - d) * (t - d))

private noncomputable def upper (d t : ℝ) : ℝ :=
  1 - lower d (1 - t)

private theorem lower_left {d t : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (ht : t ≤ d) :
    lower d t = (2 - d) * (d - t) := by
  unfold lower
  apply max_eq_left
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hd.2]) (sub_nonpos.mpr ht)).trans
    (mul_nonneg (by linarith only [hd.2]) (sub_nonneg.mpr ht))

private theorem lower_right {d t : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (ht : d ≤ t) :
    lower d t = (1 - d) * (t - d) := by
  unfold lower
  apply max_eq_right
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hd.2]) (sub_nonpos.mpr ht)).trans
    (mul_nonneg (by linarith only [hd.2]) (sub_nonneg.mpr ht))

private theorem lower_nonneg {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (t : ℝ) :
    0 ≤ lower d t := by
  rcases le_total t d with h | h
  · rw [lower_left hd h]
    exact mul_nonneg (by linarith only [hd.2]) (sub_nonneg.mpr h)
  · rw [lower_right hd h]
    exact mul_nonneg (by linarith only [hd.2]) (sub_nonneg.mpr h)

private theorem lower_mem {d t : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : lower d t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨lower_nonneg hd t, ?_⟩
  unfold lower
  apply max_le
  · have h := mul_le_mul_of_nonneg_left
      (show d - t ≤ d by linarith only [ht.1]) (show 0 ≤ 2 - d by linarith only [hd.2])
    exact h.trans (by nlinarith only [hd.2, sq_nonneg d])
  · have h := mul_le_mul_of_nonneg_left
      (show t - d ≤ 1 - d by linarith only [ht.2]) (show 0 ≤ 1 - d by linarith only [hd.2])
    have hk : (1 - d) * (1 - d) ≤ 1 * (1 - d) :=
      mul_le_mul_of_nonneg_right (by linarith only [hd.1]) (by linarith only [hd.2])
    exact h.trans (hk.trans (by linarith only [hd.1]))

private theorem upper_mem {d t : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : upper d t ∈ Set.Icc (0 : ℝ) 1 := by
  have h := lower_mem hd (show 1 - t ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩)
  exact ⟨by unfold upper; linarith only [h.2], by unfold upper; linarith only [h.1]⟩

private theorem lower_end_sum {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    lower d 0 + lower d 1 = 1 := by
  rw [lower_left hd hd.1, lower_right hd (show d ≤ (1 : ℝ) by linarith only [hd.2])]
  ring

private theorem ends_zero {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    lower d 0 = upper d 0 := by
  simp only [upper, sub_zero]
  linarith only [lower_end_sum hd]

private theorem ends_one {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    lower d 1 = upper d 1 := by
  simp only [upper, sub_self]
  linarith only [lower_end_sum hd]

private theorem continuous_lower (d : ℝ) : Continuous (lower d) := by
  unfold lower
  exact (((continuous_const (y := d)).sub continuous_id).const_mul (2 - d)).max
    ((continuous_id.sub (continuous_const (y := d))).const_mul (1 - d))

private theorem continuous_upper (d : ℝ) : Continuous (upper d) :=
  (continuous_const (y := (1 : ℝ))).sub
    ((continuous_lower d).comp ((continuous_const (y := (1 : ℝ))).sub continuous_id))

private noncomputable def chart (d t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then lower d (2 * t) else upper d (2 * (1 - t))

private theorem continuous_chart {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    Continuous (chart d) := by
  have hleft : Continuous (fun t : ℝ => lower d (2 * t)) :=
    (continuous_lower d).comp (continuous_id.const_mul (2 : ℝ))
  have hright : Continuous (fun t : ℝ => upper d (2 * (1 - t))) :=
    (continuous_upper d).comp
      (((continuous_const (y := (1 : ℝ))).sub continuous_id).const_mul 2)
  unfold chart
  refine Continuous.if_le hleft hright (continuous_id : Continuous (id : ℝ → ℝ))
    (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ) / 2)) ?_
  intro t ht
  change t = (1 : ℝ) / 2 at ht
  subst t
  change lower d (2 * ((1 : ℝ) / 2)) = upper d (2 * (1 - (1 : ℝ) / 2))
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]
  exact ends_one hd

private theorem chart_ends {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    chart d 0 = chart d 1 := by
  unfold chart
  simp only [if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, sub_self]
  exact ends_zero hd

private noncomputable def height (d : ℝ) : CircleOne → ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (chart d)

private theorem continuous_height {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) :
    Continuous (height d) :=
  AddCircle.liftIco_zero_continuous (chart_ends hd) (continuous_chart hd).continuousOn

private theorem height_coe {d t : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : height d (t : CircleOne) = chart d t := by
  by_cases h : t < 1
  · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h⟩
  · have ht1 : t = 1 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    calc
      height d (↑(1 : ℝ) : CircleOne) = height d (↑(0 : ℝ) : CircleOne) := by
        rw [AddCircle.coe_period, AddCircle.coe_zero]
      _ = chart d 0 := AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩
      _ = chart d 1 := chart_ends hd

private theorem height_mem {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (x : CircleOne) :
    height d x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  rw [height_coe hd ⟨ht.1, ht.2.le⟩, chart]
  by_cases h : t ≤ 1 / 2
  · rw [if_pos h]
    exact lower_mem hd ⟨by linarith only [ht.1], by linarith only [h]⟩
  · rw [if_neg h]
    exact upper_mem hd ⟨by linarith only [ht.2], by linarith only [lt_of_not_ge h]⟩

private theorem height_hits {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (hdpos : 0 < d)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ∃ x : CircleOne, height d x = s := by
  have hbottom : lower d d = 0 := by simp only [lower, sub_self, mul_zero, max_self]
  have hleft : chart d (d / 2) = 0 := by
    rw [chart, if_pos (show d / 2 ≤ 1 / 2 by linarith only [hd.2]),
      show 2 * (d / 2) = d by ring, hbottom]
  have hright : chart d ((1 + d) / 2) = 1 := by
    rw [chart, if_neg (show ¬ (1 + d) / 2 ≤ 1 / 2 by linarith only [hdpos]),
      upper, show 1 - 2 * (1 - (1 + d) / 2) = d by ring, hbottom, sub_zero]
  have hcover := intermediate_value_Icc
    (show d / 2 ≤ (1 + d) / 2 by linarith) (continuous_chart hd).continuousOn
  rw [hleft, hright] at hcover
  obtain ⟨t, ht, hts⟩ := hcover hs
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hd.1, ht.1], by linarith only [hd.2, ht.2]⟩
  exact ⟨(t : CircleOne), (height_coe hd ht').trans hts⟩

private noncomputable def firstMap (d : ℝ) (x : CircleOne) : CircleOne :=
  (↑(height d x / 2) : CircleOne)

private noncomputable def secondMap (d : ℝ) (x : CircleOne) : CircleOne :=
  (↑(1 - height d x / 2) : CircleOne)

private theorem height_first {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (x : CircleOne) :
    height d (firstMap d x) = lower d (height d x) := by
  have hm := height_mem hd x
  have ht : height d x / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
  unfold firstMap
  rw [height_coe hd ht, chart,
    if_pos (show height d x / 2 ≤ 1 / 2 by linarith only [hm.2]),
    show 2 * (height d x / 2) = height d x by ring]

private theorem height_second {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (x : CircleOne) :
    height d (secondMap d x) = upper d (height d x) := by
  have hm := height_mem hd x
  have ht : 1 - height d x / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hm.2], by linarith only [hm.1]⟩
  unfold secondMap
  rw [height_coe hd ht]
  by_cases h : 1 - height d x / 2 ≤ 1 / 2
  · have he : height d x = 1 := by linarith only [hm.2, h]
    rw [he, chart, if_pos (show (1 : ℝ) - 1 / 2 ≤ 1 / 2 by norm_num),
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num]
    exact ends_one hd
  · rw [chart, if_neg h, show 2 * (1 - (1 - height d x / 2)) = height d x by ring]

private theorem ranges_cover {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8)) (hdpos : 0 < d) :
    Set.range (firstMap d) ∪ Set.range (secondMap d) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  by_cases h : t ≤ 1 / 2
  · obtain ⟨y, hy⟩ := height_hits hd hdpos
      (show 2 * t ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith only [ht.1], by linarith only [h]⟩)
    apply Or.inl
    refine ⟨y, ?_⟩
    rw [firstMap, hy, show 2 * t / 2 = t by ring]
  · obtain ⟨y, hy⟩ := height_hits hd hdpos
      (show 2 * (1 - t) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by linarith only [ht.2], by linarith only [lt_of_not_ge h]⟩)
    apply Or.inr
    refine ⟨y, ?_⟩
    rw [secondMap, hy, show 1 - 2 * (1 - t) / 2 = t by ring]

private theorem lower_gap {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |lower d u - lower d v| ≤ max (d * (2 - d)) ((1 - d) * |u - v|) := by
  have hk : 0 ≤ 1 - d := by linarith only [hd.2]
  have bound (s t : ℝ) (hs : 0 ≤ s) :
      lower d s - lower d t ≤ max (d * (2 - d)) ((1 - d) * |s - t|) := by
    apply sub_le_iff_le_add.mpr
    change max ((2 - d) * (d - s)) ((1 - d) * (s - d)) ≤
      max (d * (2 - d)) ((1 - d) * |s - t|) + lower d t
    apply max_le
    · have h₁ := mul_le_mul_of_nonneg_left
        (show d - s ≤ d by linarith only [hs]) (show 0 ≤ 2 - d by linarith only [hd.2])
      have h₂ := le_max_left (d * (2 - d)) ((1 - d) * |s - t|)
      nlinarith only [h₁, h₂, lower_nonneg hd t]
    · have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (s - t)) hk
      have h₂ := le_max_right (d * (2 - d)) ((1 - d) * |s - t|)
      have h₃ : (1 - d) * (t - d) ≤ lower d t := le_max_right _ _
      nlinarith only [h₁, h₂, h₃]
  refine abs_le.mpr ⟨?_, bound u v hu⟩
  have h := bound v u hv
  rw [abs_sub_comm v u] at h
  linarith only [h]

private theorem upper_gap {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    |upper d u - upper d v| ≤ max (d * (2 - d)) ((1 - d) * |u - v|) := by
  have h := lower_gap hd (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)
  rw [show (1 - v) - (1 - u) = u - v by ring] at h
  unfold upper
  rwa [show (1 - lower d (1 - u)) - (1 - lower d (1 - v)) =
    lower d (1 - v) - lower d (1 - u) by ring]

private theorem gap_iterate {d z B : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    (hz : z ≤ max (d * (2 - d)) B) :
    max (d * (2 - d)) ((1 - d) * z) ≤ max (d * (2 - d)) ((1 - d) * B) := by
  have hk : 0 ≤ 1 - d := by linarith only [hd.2]
  have ha : 0 ≤ d * (2 - d) := mul_nonneg hd.1 (by linarith only [hd.2])
  apply max_le (le_max_left _ _)
  calc
    (1 - d) * z ≤ (1 - d) * max (d * (2 - d)) B := mul_le_mul_of_nonneg_left hz hk
    _ ≤ max (d * (2 - d)) ((1 - d) * B) := by
      rcases le_total (d * (2 - d)) B with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        have hka : (1 - d) * (d * (2 - d)) ≤ d * (2 - d) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 by linarith only [hd.1]) ha
        exact hka.trans (le_max_left _ _)

private theorem height_word_gap {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (1 / 8))
    (w : List Bool) (x y : CircleOne) :
    |height d (compWord (firstMap d) (secondMap d) w x) -
        height d (compWord (firstMap d) (secondMap d) w y)| ≤
      max (d * (2 - d)) ((1 - d) ^ w.length) := by
  induction w with
  | nil =>
    change |height d x - height d y| ≤ max (d * (2 - d)) ((1 - d) ^ 0)
    rw [pow_zero]
    have hx := height_mem hd x
    have hy := height_mem hd y
    have h : |height d x - height d y| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
    exact h.trans (le_max_right _ _)
  | cons b w ih =>
    let u := compWord (firstMap d) (secondMap d) w x
    let v := compWord (firstMap d) (secondMap d) w y
    have hgap : |height d ((if b then firstMap d else secondMap d) u) -
          height d ((if b then firstMap d else secondMap d) v)| ≤
        max (d * (2 - d)) ((1 - d) * |height d u - height d v|) := by
      cases b with
      | false =>
        change |height d (secondMap d u) - height d (secondMap d v)| ≤ _
        rw [height_second hd u, height_second hd v]
        exact upper_gap hd (height_mem hd u).2 (height_mem hd v).2
      | true =>
        change |height d (firstMap d u) - height d (firstMap d v)| ≤ _
        rw [height_first hd u, height_first hd v]
        exact lower_gap hd (height_mem hd u).1 (height_mem hd v).1
    change |height d ((if b then firstMap d else secondMap d) u) -
        height d ((if b then firstMap d else secondMap d) v)| ≤
      max (d * (2 - d)) ((1 - d) ^ (w.length + 1))
    rw [pow_succ']
    exact hgap.trans (gap_iterate hd ih)

private theorem coe_dist_le (s t : ℝ) :
    dist (s : CircleOne) (t : CircleOne) ≤ |s - t| := by
  rw [dist_eq_norm_sub, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem maps_dist_le (d : ℝ) (b : Bool) (x y : CircleOne) :
    dist ((if b then firstMap d else secondMap d) x) ((if b then firstMap d else secondMap d) y) ≤
      |height d x - height d y| := by
  have hhalf : |(height d x - height d y) / 2| ≤ |height d x - height d y| := by
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith only [abs_nonneg (height d x - height d y)]
  cases b with
  | false =>
    change dist (secondMap d x) (secondMap d y) ≤ _
    unfold secondMap
    apply (coe_dist_le _ _).trans
    rw [show (1 - height d x / 2) - (1 - height d y / 2) =
      -((height d x - height d y) / 2) by ring, abs_neg]
    exact hhalf
  | true =>
    change dist (firstMap d x) (firstMap d y) ≤ _
    unfold firstMap
    apply (coe_dist_le _ _).trans
    rwa [show height d x / 2 - height d y / 2 = (height d x - height d y) / 2 by ring]

theorem main_proof : ∀ ε : ℝ, 0 < ε → ∃ f g : AddCircle (1:ℝ) → AddCircle (1:ℝ),
    Continuous f ∧ Continuous g ∧ Set.range f ∪ Set.range g = Set.univ ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : List Bool, w.length = N →
      Metric.diam (Set.range (compWord f g w)) < ε := by
  intro ε hε
  let d : ℝ := min (ε / 4) (1 / 8)
  have hdpos : 0 < d := lt_min (by linarith only [hε]) (by norm_num)
  have hd : d ∈ Set.Icc (0 : ℝ) (1 / 8) := ⟨hdpos.le, min_le_right _ _⟩
  have hdε : d ≤ ε / 4 := min_le_left _ _
  have ha : d * (2 - d) < ε := by nlinarith only [hdε, hε, sq_nonneg d]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show 1 - d < 1 by linarith only [hdpos])
  have hfirst : Continuous (firstMap d) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_height hd).div_const 2)
  have hsecond : Continuous (secondMap d) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_const (y := (1 : ℝ))).sub ((continuous_height hd).div_const 2))
  refine ⟨firstMap d, secondMap d, hfirst, hsecond, ranges_cover hd hdpos, n + 1, by omega, ?_⟩
  intro w hw
  cases w with
  | nil =>
    change 0 = n + 1 at hw
    omega
  | cons b w =>
    have hw' : w.length = n := by
      simp only [List.length_cons] at hw
      omega
    have hnonneg : 0 ≤ max (d * (2 - d)) ((1 - d) ^ n) :=
      (mul_nonneg hd.1 (show 0 ≤ 2 - d by linarith only [hd.2])).trans (le_max_left _ _)
    have hdiam : Metric.diam (Set.range (compWord (firstMap d) (secondMap d) (b :: w))) ≤
        max (d * (2 - d)) ((1 - d) ^ n) := by
      apply Metric.diam_le_of_forall_dist_le hnonneg
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have hxy := (maps_dist_le d b (compWord (firstMap d) (secondMap d) w x)
        (compWord (firstMap d) (secondMap d) w y)).trans (height_word_gap hd w x y)
      rw [hw'] at hxy
      exact hxy
    exact hdiam.trans_lt (max_lt_iff.mpr ⟨ha, hn⟩)

end CircleWordProof

theorem OMA.solution : type_of% @OMA.S_mo_488999.main := CircleWordProof.main_proof
