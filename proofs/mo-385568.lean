import OMAStatements.S_mo_385568
import Mathlib

namespace Sol

open MeasureTheory Filter Topology Set

/-! The suspension (with constant roof one) of the two-sided fair-coin shift. -/

/-- The circle `ℝ/ℤ` times the two-sided coin space. -/
abbrev Sp := UnitAddCircle × (ℤ → Bool)

/-- The representative of a point of the circle in `[0, 1)`. -/
noncomputable def lift (y : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 y : ℝ)

theorem lift_mem (y : UnitAddCircle) : lift y ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 y).2
  exact ⟨h.1, lt_of_lt_of_eq h.2 (zero_add 1)⟩

theorem coe_lift (y : UnitAddCircle) : ((lift y : ℝ) : UnitAddCircle) = y :=
  AddCircle.coe_equivIco

theorem lift_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : lift (x : UnitAddCircle) = x := by
  unfold lift
  exact AddCircle.equivIco_coe_of_mem (by rw [zero_add]; exact hx)

theorem coe_intCast (z : ℤ) : (((z : ℝ)) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨z, by simp⟩

theorem coe_natCast (n : ℕ) : (((n : ℝ)) : UnitAddCircle) = 0 := by
  have h := coe_intCast (n : ℤ)
  simpa using h

theorem lift_add (t : ℝ) (y : UnitAddCircle) :
    lift ((t : UnitAddCircle) + y) = lift y + t - (⌊lift y + t⌋ : ℝ) := by
  have hmem : lift y + t - (⌊lift y + t⌋ : ℝ) ∈ Ico (0 : ℝ) 1 := by
    constructor
    · linarith [Int.floor_le (lift y + t)]
    · linarith [Int.lt_floor_add_one (lift y + t)]
  have hcoe : (((lift y + t - (⌊lift y + t⌋ : ℝ) : ℝ)) : UnitAddCircle)
      = (t : UnitAddCircle) + y := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, coe_lift, coe_intCast, sub_zero, add_comm]
  rw [← hcoe, lift_coe hmem]

theorem measurable_lift : Measurable lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/-- Integer powers of the left shift. -/
def sh (k : ℤ) (w : ℤ → Bool) : ℤ → Bool := fun j => w (j + k)

theorem sh_zero (w : ℤ → Bool) : sh 0 w = w := by
  funext j
  simp [sh]

theorem sh_sh (a b : ℤ) (w : ℤ → Bool) : sh a (sh b w) = sh (a + b) w := by
  funext j
  simp only [sh, add_assoc]

theorem measurable_sh (k : ℤ) : Measurable (sh k) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (j + k))

/-- The suspension flow. -/
noncomputable def flow (t : ℝ) (q : Sp) : Sp :=
  ((t : UnitAddCircle) + q.1, sh ⌊lift q.1 + t⌋ q.2)

theorem flow_zero : flow 0 = id := by
  funext q
  obtain ⟨y, w⟩ := q
  have h0 : ⌊lift y + 0⌋ = 0 := by
    rw [add_zero, Int.floor_eq_zero_iff]
    exact lift_mem y
  simp only [flow, h0, sh_zero, AddCircle.coe_zero, zero_add, id]

theorem flow_add (s t : ℝ) : flow (s + t) = flow s ∘ flow t := by
  funext q
  obtain ⟨y, w⟩ := q
  simp only [flow, Function.comp_apply, sh_sh, Prod.mk.injEq]
  constructor
  · rw [AddCircle.coe_add, add_assoc]
  · congr 1
    rw [lift_add]
    have h : lift y + t - (⌊lift y + t⌋ : ℝ) + s
        = (lift y + (s + t)) - ((⌊lift y + t⌋ : ℤ) : ℝ) := by ring
    rw [h, Int.floor_sub_intCast]
    ring

/-- The fair coin. -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance coin_prob : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, PMF.uniformOfFintype_apply,
    Fintype.card_bool]
  norm_num

/-- The Bernoulli measure on the two-sided coin space. -/
noncomputable def P : Measure (ℤ → Bool) := Measure.infinitePi (fun _ : ℤ => coin)

instance P_prob : IsProbabilityMeasure P := by
  unfold P
  infer_instance

theorem map_sh (k : ℤ) : Measure.map (sh k) P = P := by
  have hfun : sh k = ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.addRight k).symm) := by
    funext w j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp [sh]
  rw [hfun]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => coin) (Equiv.addRight k).symm

instance vol_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The invariant probability measure of the suspension flow. -/
noncomputable def mu : Measure Sp := (volume : Measure UnitAddCircle).prod P

instance mu_prob : IsProbabilityMeasure mu := by
  unfold mu
  infer_instance

theorem measurable_fiber (t : ℝ) :
    Measurable (fun q : Sp => sh ⌊lift q.1 + t⌋ q.2) := by
  have hH : Measurable (fun r : (ℤ → Bool) × ℤ => sh r.2 r.1) :=
    measurable_from_prod_countable_left (fun k => measurable_sh k)
  have hin : Measurable (fun q : Sp => (q.2, ⌊lift q.1 + t⌋)) :=
    measurable_snd.prodMk ((measurable_lift.comp measurable_fst).add_const t).floor
  exact hH.comp hin

theorem flow_mp (t : ℝ) : MeasurePreserving (flow t) mu mu := by
  have h := MeasurePreserving.skew_product (μa := (volume : Measure UnitAddCircle)) (μc := P)
    (μd := P) (measurePreserving_add_left volume (t : UnitAddCircle))
    (g := fun y w => sh ⌊lift y + t⌋ w) (measurable_fiber t)
    (Filter.Eventually.of_forall fun y => map_sh _)
  exact h

/-! Entropy of the time-one map. -/

theorem flow_one (y : UnitAddCircle) (w : ℤ → Bool) : flow 1 (y, w) = (y, sh 1 w) := by
  have h1 : (((1 : ℝ)) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  have h2 : ⌊lift y + 1⌋ = 1 := by
    rw [Int.floor_add_one, Int.floor_eq_zero_iff.2 (lift_mem y), zero_add]
  simp only [flow, h1, h2, zero_add]

theorem iter_flow_one (k : ℕ) (y : UnitAddCircle) (w : ℤ → Bool) :
    (flow 1)^[k] (y, w) = (y, sh k w) := by
  induction k with
  | zero => simp [sh_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, flow_one, sh_sh]
    have h : ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) := by push_cast; ring
    rw [h]

/-- The cylinder fixing the coordinates `0, ..., n - 1`. -/
def cyl {n : ℕ} (c : Fin n → Bool) : Set (ℤ → Bool) := {w | ∀ i : Fin n, w ((i : ℕ) : ℤ) = c i}

theorem cell_eq {n : ℕ} (c : Fin n → Bool) :
    {x : Sp | ∀ i : Fin n, ((flow 1)^[(i : ℕ)] x).2 0 = c i} = Set.univ ×ˢ cyl c := by
  ext ⟨y, w⟩
  simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, iter_flow_one, cyl, sh,
    zero_add]

/-- The embedding `Fin n → ℤ`. -/
def emb (n : ℕ) : Fin n ↪ ℤ :=
  ⟨fun i => ((i : ℕ) : ℤ), by
    intro a b h
    have h' : ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) := h
    exact Fin.ext (by exact_mod_cast h')⟩

theorem cyl_eq_pi {n : ℕ} (c : Fin n → Bool) :
    cyl c = Set.pi ((Finset.univ.map (emb n) : Finset ℤ) : Set ℤ)
      (fun j => {b : Bool | ∀ i : Fin n, ((i : ℕ) : ℤ) = j → b = c i}) := by
  ext w
  constructor
  · intro h j hj
    have h' : ∀ i : Fin n, w ((i : ℕ) : ℤ) = c i := h
    rw [Finset.mem_coe, Finset.mem_map] at hj
    obtain ⟨i, _, rfl⟩ := hj
    intro i' hi'
    have hi'' : ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) := hi'
    show w ((i : ℕ) : ℤ) = c i'
    rw [← hi'']
    exact h' i'
  · intro h i
    have := h (emb n i) (by
      rw [Finset.mem_coe, Finset.mem_map]
      exact ⟨i, Finset.mem_univ _, rfl⟩)
    exact this i rfl

theorem P_cyl {n : ℕ} (c : Fin n → Bool) : P (cyl c) = 2⁻¹ ^ n := by
  rw [cyl_eq_pi, P, Measure.infinitePi_pi (fun _ : ℤ => coin) (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_map]
  have h : ∀ i : Fin n, coin {b : Bool | ∀ i' : Fin n, ((i' : ℕ) : ℤ) = emb n i → b = c i'}
      = 2⁻¹ := by
    intro i
    have hs : {b : Bool | ∀ i' : Fin n, ((i' : ℕ) : ℤ) = emb n i → b = c i'} = {c i} := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hb
        exact hb i rfl
      · intro hb i' hi'
        have : i' = i := (emb n).injective hi'
        rw [this, hb]
    rw [hs, coin_singleton]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cell_real {n : ℕ} (c : Fin n → Bool) :
    mu.real {x : Sp | ∀ i : Fin n, ((flow 1)^[(i : ℕ)] x).2 0 = c i} = ((2 : ℝ)⁻¹) ^ n := by
  rw [cell_eq, measureReal_def, mu, Measure.prod_prod, measure_univ, one_mul, P_cyl]
  simp

theorem joinEntropy_eq (n : ℕ) :
    OMA.S_mo_385568.joinEntropy mu (flow 1) (fun q : Sp => q.2 0) n = n * Real.log 2 := by
  simp only [OMA.S_mo_385568.joinEntropy, cell_real, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  push_cast
  calc (2 : ℝ) ^ n * Real.negMulLog (((2 : ℝ)⁻¹) ^ n)
      = ((2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n) * (n * Real.log 2) := by
        rw [Real.negMulLog, Real.log_pow, Real.log_inv]
        ring
    _ = n * Real.log 2 := by rw [h2, one_mul]

theorem entropy_tendsto :
    Tendsto (fun n : ℕ => OMA.S_mo_385568.joinEntropy mu (flow 1) (fun q : Sp => q.2 0) n / n)
      atTop (𝓝 (Real.log 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [joinEntropy_eq, mul_div_cancel_left₀ _ hn']

/-! No invariant probability measure is mixing. -/

/-- The points whose circle coordinate lies in `[0, 1/2)`. -/
def A : Set Sp := {q | lift q.1 < 1 / 2}

theorem measurableSet_A : MeasurableSet A :=
  measurableSet_lt (measurable_lift.comp measurable_fst) measurable_const

theorem preimage_half : flow (1 / 2) ⁻¹' A = Aᶜ := by
  ext ⟨y, w⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, A, Set.mem_setOf_eq, flow, lift_add, not_lt]
  have hm := lift_mem y
  rcases lt_or_ge (lift y) (1 / 2) with h | h
  · have hf : ⌊lift y + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      constructor <;> linarith [hm.1]
    rw [hf]
    push_cast
    constructor <;> intro h' <;> linarith [hm.1]
  · have hf : ⌊lift y + 1 / 2⌋ = 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hm.2]
    rw [hf]
    push_cast
    constructor <;> intro h' <;> linarith [hm.2]

theorem preimage_nat (n : ℕ) : flow (n : ℝ) ⁻¹' A = A := by
  ext ⟨y, w⟩
  simp only [Set.mem_preimage, A, Set.mem_setOf_eq, flow, coe_natCast, zero_add]

theorem not_mixing (ν : Measure Sp) [IsProbabilityMeasure ν]
    (hν : ∀ t, MeasurePreserving (flow t) ν ν) : ¬ OMA.S_mo_385568.IsMixing ν flow := by
  intro hmix
  have hA := measurableSet_A
  have h1 : ν.real Aᶜ = ν.real A := by
    rw [← preimage_half]
    exact (hν (1 / 2)).measureReal_preimage hA.nullMeasurableSet
  have h2 : ν.real Aᶜ = 1 - ν.real A := probReal_compl_eq_one_sub hA
  have hhalf : ν.real A = 1 / 2 := by linarith
  have ht := hmix A A hA hA
  have hseq : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (ν.real A * ν.real A)) := by
    refine (ht.comp tendsto_natCast_atTop_atTop).congr (fun n => ?_)
    simp only [Function.comp_apply, preimage_nat, Set.inter_self, hhalf]
  have := tendsto_nhds_unique tendsto_const_nhds hseq
  rw [hhalf] at this
  norm_num at this

theorem not_mixing_restrict (S : Set Sp) (hS : MeasurableSet S) (hinv : ∀ t, flow t ⁻¹' S = S)
    (h0 : mu S ≠ 0) : ¬ OMA.S_mo_385568.IsMixing ((mu S)⁻¹ • mu.restrict S) flow := by
  haveI : IsProbabilityMeasure ((mu S)⁻¹ • mu.restrict S) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  apply not_mixing
  intro t
  have h := (flow_mp t).restrict_preimage hS
  rw [hinv t] at h
  exact h.smul_measure _

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_385568.main := by
  refine ⟨Sol.Sp, inferInstance, Sol.mu, Sol.flow, inferInstance,
    ⟨Sol.flow_zero, Sol.flow_add, Sol.flow_mp⟩, ⟨fun q => q.2 0, ?_, Sol.entropy_tendsto⟩,
    ?_, ?_⟩
  · exact (measurable_pi_apply 0).comp measurable_snd
  · intro ν hν hmp
    haveI := hν
    exact Sol.not_mixing ν hmp
  · intro S hS hinv h0
    exact Sol.not_mixing_restrict S hS hinv h0
