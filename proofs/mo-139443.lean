import OMAStatements.S_mo_139443

namespace BesovEndpointProof

open OMA.S_mo_139443
open MeasureTheory ENNReal Function Filter

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma fdiff_eq_iter {d : ℕ} (r : ℕ) (h : Space d) (u : Space d → ℝ) :
    fdiff r h u = (fwdDiff h)^[r] u := by
  funext x
  rw [fdiff, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkr : k ≤ r := by
    have := Finset.mem_range.mp hk
    omega
  have he : r + k = (r - k) + 2 * k := by omega
  have hsign : (-1 : ℝ) ^ (r + k) = (-1 : ℝ) ^ (r - k) := by
    calc
      _ = (-1 : ℝ) ^ (r - k) * ((-1 : ℝ) ^ 2) ^ k := by
        rw [← pow_mul, ← pow_add, ← he]
      _ = _ := by norm_num
  rw [hsign, ← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, smul_eq_mul]

private lemma memLp_fwdDiff {d : ℕ} {p : ℝ≥0∞} {u : Space d → ℝ}
    (h : Space d) (hu : MemLp u p volume) : MemLp (fwdDiff h u) p volume :=
  (hu.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu

private lemma memLp_fwdDiff_iter {d : ℕ} {p : ℝ≥0∞} {u : Space d → ℝ}
    (h : Space d) (hu : MemLp u p volume) (r : ℕ) :
    MemLp ((fwdDiff h)^[r] u) p volume := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    rw [iterate_succ_apply']
    exact memLp_fwdDiff h ih

private lemma eLpNorm_add_shift_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Space d → ℝ} (hg : MemLp g p volume) (h : Space d) :
    eLpNorm ((fun x => g (x + h)) + g) p volume ≤ 2 * eLpNorm g p volume := by
  have hm := measurePreserving_add_right volume h
  calc
    _ ≤ eLpNorm (fun x => g (x + h)) p volume + eLpNorm g p volume :=
      eLpNorm_add_le (hg.comp_measurePreserving hm).aestronglyMeasurable
        hg.aestronglyMeasurable hp
    _ = _ := by
      have he : eLpNorm (fun x => g (x + h)) p volume = eLpNorm g p volume :=
        eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hm
      rw [he, two_mul]

private lemma eLpNorm_fwdDiff_double_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemLp u p volume) (h : Space d) (r : ℕ) :
    eLpNorm ((fwdDiff (h + h))^[r] u) p volume ≤
      (2 : ℝ≥0∞) ^ r * eLpNorm ((fwdDiff h)^[r] u) p volume := by
  induction r generalizing u with
  | zero => simp only [iterate_zero_apply, pow_zero, one_mul, le_refl]
  | succ r ih =>
    have hsplit : fwdDiff (h + h) u = (fun x => fwdDiff h u (x + h)) + fwdDiff h u := by
      funext x
      simp only [fwdDiff, Pi.add_apply, add_assoc]
      ring
    have hcomm : (fwdDiff h)^[r] (fun x => fwdDiff h u (x + h)) =
        fun x => ((fwdDiff h)^[r] (fwdDiff h u)) (x + h) :=
      funext (fwdDiff_iter_comp_add h (fwdDiff h u) h r)
    simp only [iterate_succ_apply, pow_succ]
    refine (ih (u := fwdDiff (h + h) u) (memLp_fwdDiff (h + h) hu)).trans ?_
    rw [hsplit, fwdDiff_iter_add, hcomm, mul_assoc]
    exact mul_le_mul' le_rfl
      (eLpNorm_add_shift_le hp (memLp_fwdDiff_iter h (memLp_fwdDiff h hu) r) h)

private lemma fdiff_le_modSm {d : ℕ} {r : ℕ} {u : Space d → ℝ} {p : ℝ≥0∞}
    {t : ℝ} {h : Space d} (hh : h ∈ Metric.closedBall (0 : Space d) t) :
    eLpNorm (fdiff r h u) p volume ≤ modSm r u p t := by
  unfold modSm
  exact le_iSup₂ (f := fun (k : Space d) (_ : k ∈ Metric.closedBall (0 : Space d) t) =>
    eLpNorm (fdiff r k u) p volume) h hh

private lemma modSm_mono {d : ℕ} (r : ℕ) (u : Space d → ℝ) (p : ℝ≥0∞)
    {s t : ℝ} (hst : s ≤ t) : modSm r u p s ≤ modSm r u p t := by
  change (⨆ h ∈ Metric.closedBall (0 : Space d) s, eLpNorm (fdiff r h u) p volume) ≤ _
  refine iSup₂_le fun h hh => ?_
  exact fdiff_le_modSm (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hh).trans hst))

private lemma modSm_double_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemLp u p volume) (r : ℕ) (t : ℝ) :
    modSm r u p (2 * t) ≤ (2 : ℝ≥0∞) ^ r * modSm r u p t := by
  change (⨆ h ∈ Metric.closedBall (0 : Space d) (2 * t), eLpNorm (fdiff r h u) p volume) ≤ _
  refine iSup₂_le fun h hh => ?_
  let k : Space d := (1 / 2 : ℝ) • h
  have hk : k ∈ Metric.closedBall (0 : Space d) t := by
    rw [Metric.mem_closedBall, dist_zero_right] at hh ⊢
    change ‖(1 / 2 : ℝ) • h‖ ≤ t
    rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hkk : k + k = h := by
    rw [← two_smul ℝ k]
    change (2 : ℝ) • ((1 / 2 : ℝ) • h) = h
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  calc
    eLpNorm (fdiff r h u) p volume ≤ (2 : ℝ≥0∞) ^ r * eLpNorm (fdiff r k u) p volume := by
      rw [← hkk, fdiff_eq_iter r (k + k) u, fdiff_eq_iter r k u]
      exact eLpNorm_fwdDiff_double_le hp hu k r
    _ ≤ _ := mul_le_mul' le_rfl (fdiff_le_modSm hk)

private noncomputable def scaledMod {d : ℕ} (r : ℕ) (u : Space d → ℝ)
    (p : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t

private lemma scaledMod_double_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemLp u p volume) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    scaledMod r u p (2 * t) ≤ scaledMod r u p t := by
  have hc : ENNReal.ofReal ((2 * t) ^ (-(r : ℝ))) * (2 : ℝ≥0∞) ^ r =
      ENNReal.ofReal (t ^ (-(r : ℝ))) := by
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := ENNReal.ofReal_ofNat 2
    have hreal : (2 * t) ^ (-(r : ℝ)) * (2 : ℝ) ^ r = t ^ (-(r : ℝ)) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ) * t), Real.rpow_neg ht.le,
        Real.rpow_natCast (2 * t) r, Real.rpow_natCast t r, mul_pow, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
    rw [← htwo, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ (2 : ℝ) * t) _), hreal]
  unfold scaledMod
  calc
    _ ≤ ENNReal.ofReal ((2 * t) ^ (-(r : ℝ))) * ((2 : ℝ≥0∞) ^ r * modSm r u p t) :=
      mul_le_mul' le_rfl (modSm_double_le hp hu r t)
    _ = _ := by rw [← mul_assoc, hc]

private lemma scaledMod_dyadic_le {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemLp u p volume) (r : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    scaledMod r u p ((2 : ℝ) ^ n * t) ≤ scaledMod r u p t := by
  induction n with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ n ih =>
    rw [show (2 : ℝ) ^ n.succ * t = 2 * (2 ^ n * t) by rw [pow_succ', mul_assoc]]
    exact (scaledMod_double_le hp hu r (t := (2 : ℝ) ^ n * t) (by positivity)).trans ih

private lemma scaledMod_lower {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemLp u p volume) (r : ℕ) {t R : ℝ}
    (ht : 0 < t) (htR : t ≤ R) :
    ENNReal.ofReal ((2 * R) ^ (-(r : ℝ))) * modSm r u p R ≤ scaledMod r u p t := by
  have hr : 1 ≤ R / t := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using htR)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hr (by norm_num : (1 : ℝ) < 2)
  have hsmall : (2 : ℝ) ^ n * t ≤ R := (le_div_iff₀ ht).mp hn
  have hlarge : R < (2 : ℝ) ^ (n + 1) * t := (div_lt_iff₀ ht).mp hn'
  have hupper : (2 : ℝ) ^ (n + 1) * t ≤ 2 * R := by
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall (by norm_num)
  refine le_trans ?_ (scaledMod_dyadic_le hp hu r ht (n + 1))
  unfold scaledMod
  exact mul_le_mul'
    (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (ht.trans_le (htR.trans hlarge.le)) hupper
        (neg_nonpos.mpr (Nat.cast_nonneg r))))
    (modSm_mono r u p hlarge.le)

private lemma lintegral_inv_Ioc {R : ℝ} (hR : 0 < R) :
    (∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal t⁻¹) = ⊤ := by
  by_contra h
  have hinv : Measurable (fun t : ℝ => t⁻¹) := measurable_id.inv
  have hpos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc 0 R)] (fun t : ℝ => t⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := R))]
      with t ht using inv_nonneg.mpr ht.1.le
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 0 R) :=
    (lintegral_ofReal_ne_top_iff_integrable hinv.aestronglyMeasurable hpos).mp h
  have hi' : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hi
  exact (intervalIntegrable_inv_iff.mp hi').elim hR.ne (fun hm => hm Set.left_mem_uIcc)

private lemma modSm_eq_zero {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {q : ℝ} (hq : 0 ≤ q)
    {u : Space d → ℝ} (hu : MemLp u p volume) (r : ℕ)
    (hfin : ∫⁻ t in Set.Ioi (0 : ℝ), scaledMod r u p t ^ q * ENNReal.ofReal t⁻¹ ≠ ⊤)
    {R : ℝ} (hR : 0 < R) : modSm r u p R = 0 := by
  by_contra hmod
  let c : ℝ≥0∞ := (ENNReal.ofReal ((2 * R) ^ (-(r : ℝ))) * modSm r u p R) ^ q
  have hfactor : ENNReal.ofReal ((2 * R) ^ (-(r : ℝ))) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (by positivity : 0 < (2 : ℝ) * R) _)
  have hc : c ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.mul_pos hfactor hmod) hq).ne'
  have hle : (∫⁻ t in Set.Ioc (0 : ℝ) R, c * ENNReal.ofReal t⁻¹) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), scaledMod r u p t ^ q * ENNReal.ofReal t⁻¹ := by
    calc
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) R, scaledMod r u p t ^ q * ENNReal.ofReal t⁻¹ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
          (measurableSet_Ioc (a := 0) (b := R))] with t ht
        exact mul_le_mul' (ENNReal.rpow_le_rpow (scaledMod_lower hp hu r ht.1 ht.2) hq) le_rfl
      _ ≤ _ := lintegral_mono_set Set.Ioc_subset_Ioi_self
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [lintegral_const_mul c hm, lintegral_inv_Ioc hR, ENNReal.mul_top hc] at hle
  exact hfin (top_unique hle)

private lemma fdiff_ae_congr {d : ℕ} {u v : Space d → ℝ} (huv : u =ᵐ[volume] v)
    (r : ℕ) (h : Space d) : fdiff r h u =ᵐ[volume] fdiff r h v := by
  have hall : ∀ᵐ x ∂(volume : Measure (Space d)), ∀ k : ℕ,
      u (x + (k : ℝ) • h) = v (x + (k : ℝ) • h) :=
    ae_all_iff.mpr fun k =>
      (measurePreserving_add_right volume ((k : ℝ) • h)).quasiMeasurePreserving.ae huv
  filter_upwards [hall] with x hx
  unfold fdiff
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hx k]

private lemma memLp_affine {d : ℕ} {p : ℝ≥0∞} {u : Space d → ℝ} (hu : MemLp u p volume)
    (x : Space d) {a : ℝ} (ha : a ≠ 0) :
    MemLp (fun h => u (x + a • h)) p volume := by
  have hx : MemLp (fun y => u (x + y)) p volume :=
    hu.comp_measurePreserving (measurePreserving_add_left volume x)
  have hmap : MemLp (fun y => u (x + y)) p (Measure.map (a • ·) volume) := by
    rw [Measure.map_addHaar_smul volume ha]
    exact hx.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (measurable_const_smul a).aemeasurable

private lemma ae_zero_of_fdiff {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) {u : Space d → ℝ} (hu : MemLp u p volume) (r : ℕ)
    (hzero : ∀ h : Space d, fdiff r h u =ᵐ[volume] 0) : u =ᵐ[volume] 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol : (volume : Measure (Space d)) Set.univ = ⊤ :=
    measure_univ_of_isAddLeftInvariant volume
  let v := hu.aestronglyMeasurable.mk u
  have huv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv : MemLp v p volume := (memLp_congr_ae huv).mp hu
  have hvm : Measurable v := hu.aestronglyMeasurable.measurable_mk
  have hm : Measurable (fun z : Space d × Space d => fdiff r z.1 v z.2) := by
    unfold fdiff
    refine Finset.measurable_fun_sum _ ?_
    intro k _
    have hsmul : Measurable (fun z : Space d × Space d => (k : ℝ) • z.1) :=
      (measurable_const_smul (k : ℝ) :
        Measurable (fun h : Space d => (k : ℝ) • h)).comp measurable_fst
    exact measurable_const.mul (hvm.comp (measurable_snd.add hsmul))
  have hpass : ∀ᵐ h ∂(volume : Measure (Space d)), ∀ᵐ x ∂(volume : Measure (Space d)),
      fdiff r h v x = 0 :=
    ae_of_all _ fun h => by
      filter_upwards [fdiff_ae_congr huv r h, hzero h] with x hx hz
      exact hx.symm.trans hz
  have hswap : ∀ᵐ x ∂(volume : Measure (Space d)), ∀ᵐ h ∂(volume : Measure (Space d)),
      fdiff r h v x = 0 :=
    (Measure.ae_ae_comm (p := fun h x => fdiff r h v x = 0)
      (measurableSet_eq_fun hm measurable_const)).mp hpass
  refine huv.trans ?_
  filter_upwards [hswap] with x hx
  let tail (h : Space d) : ℝ :=
    ∑ k ∈ Finset.range r,
      ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ)) * v (x + ((k + 1 : ℕ) : ℝ) • h)
  have htail : MemLp tail p volume := by
    unfold tail
    refine memLp_finsetSum _ ?_
    intro k _
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (memLp_affine hv x hk).const_smul
      ((-1 : ℝ) ^ (r + (k + 1)) * (r.choose (k + 1) : ℝ))
  have htail_eq : -tail =ᵐ[volume] (fun _ : Space d => (-1 : ℝ) ^ r * v x) := by
    filter_upwards [hx] with h hh
    rw [fdiff, Finset.sum_range_succ'] at hh
    simp only [add_zero, Nat.cast_zero, zero_smul, Nat.choose_zero_right, Nat.cast_one, mul_one] at hh
    change tail h + (-1 : ℝ) ^ r * v x = 0 at hh
    change -tail h = (-1 : ℝ) ^ r * v x
    linarith only [hh]
  have hconst := (memLp_congr_ae htail_eq).mp htail.neg
  rcases (memLp_const_iff hp0 hpt).mp hconst with hc | hc
  · exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero r (by norm_num))
  · exact (hc.ne hvol).elim

theorem main_proof : ∀ (d : ℕ), 0 < d → ∀ (r : ℕ), 1 ≤ r → ∀ (p q : ℝ), 1 ≤ p → 1 ≤ q →
    ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, MemLp u (ENNReal.ofReal p) volume →
    ∫⁻ t in Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u (ENNReal.ofReal p) t) ^ q
        * ENNReal.ofReal t⁻¹ ≠ ⊤ →
    u =ᵐ[volume] 0 := by
  intro d hd r _ p q hp hq u hu hfin
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  refine ae_zero_of_fdiff hd hp0 ENNReal.ofReal_ne_top hu r ?_
  intro h
  have hR : 0 < ‖h‖ + 1 := by positivity
  have hz := modSm_eq_zero hp1 (zero_le_one.trans hq) hu r hfin hR
  have hh : h ∈ Metric.closedBall (0 : Space d) (‖h‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hle : eLpNorm (fdiff r h u) (ENNReal.ofReal p) volume ≤
      modSm r u (ENNReal.ofReal p) (‖h‖ + 1) := fdiff_le_modSm hh
  rw [hz] at hle
  have hm : AEStronglyMeasurable (fdiff r h u) volume := by
    rw [fdiff_eq_iter]
    exact (memLp_fwdDiff_iter h hu r).aestronglyMeasurable
  exact (eLpNorm_eq_zero_iff hm hp0).mp (le_antisymm hle zero_le)

end BesovEndpointProof

theorem OMA.solution : type_of% @OMA.S_mo_139443.main := BesovEndpointProof.main_proof
