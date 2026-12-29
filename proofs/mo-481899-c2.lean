import OMAStatements.S_mo_481899_c2

namespace OMA.S_mo_481899_c2

open MeasureTheory

namespace Counterexample
noncomputable section

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def axis (u : ℝ) : Pt := !₂[u, 0]

def rect (a b : ℝ) : Set Pt :=
  {x : Pt | (a ≤ x 0 ∧ x 0 ≤ b) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1)}

def Q := rect (-1) 1

def U : Set Pt :=
  ({x : Pt | -1 < x 0} ∩ {x : Pt | x 0 < 1}) ∩
  ({x : Pt | -1 < x 1} ∩ {x : Pt | x 1 < 1})

lemma rect_preimage (a b : ℝ) :
    rect a b = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc ![a, -1] ![b, 1] := by
  apply Set.ext
  intro x
  change ((a ≤ x 0 ∧ x 0 ≤ b) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1)) ↔
    (∀ i : Fin 2, ![a, -1] i ≤ x i) ∧ (∀ i : Fin 2, x i ≤ ![b, 1] i)
  rw [Fin.forall_fin_two, Fin.forall_fin_two]
  constructor
  · intro hx
    exact ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2, hx.2.2⟩
  · intro hx
    exact ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2, hx.2.2⟩

lemma compact_rect (a b : ℝ) : IsCompact (rect a b) := by
  rw [rect_preimage]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage
    (s := Set.Icc ![a, -1] ![b, 1])).mpr isCompact_Icc

lemma area_rect {a b : ℝ} (h : a ≤ b) :
    volume.real (rect a b) = (b - a) * 2 := by
  have hab : ![a, (-1 : ℝ)] ≤ ![b, 1] := by
    change ∀ i : Fin 2, ![a, -1] i ≤ ![b, 1] i
    rw [Fin.forall_fin_two]
    exact ⟨h, show (-1 : ℝ) ≤ 1 by norm_num⟩
  rw [rect_preimage, measureReal_def,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi_toReal hab, Fin.prod_univ_two]
  change (b - a) * (1 - (-1)) = (b - a) * 2
  ring

lemma compact_Q : IsCompact Q := compact_rect _ _

lemma open_U : IsOpen U := by
  have hc (i : Fin 2) : Continuous (fun x : Pt => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have hl : Continuous (fun _ : Pt => (-1 : ℝ)) := continuous_const
  have hr : Continuous (fun _ : Pt => (1 : ℝ)) := continuous_const
  exact ((isOpen_lt hl (hc 0)).inter (isOpen_lt (hc 0) hr)).inter
    ((isOpen_lt hl (hc 1)).inter (isOpen_lt (hc 1) hr))

lemma U_sub : U ⊆ Q :=
  fun _ hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩

lemma axis_mem {u : ℝ} (hl : -1 < u) (hr : u < 1) : axis u ∈ U :=
  ⟨⟨hl, hr⟩, show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩

lemma center_mem : axis 0 ∈ Q :=
  U_sub (axis_mem (u := 0) (by norm_num) (by norm_num))

-- Each pair has opposite slopes. The first pair has indices 1 and 2.
def level (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

def rad (k : ℕ) : ℝ := 1 / (32 * level k)

lemma level_ge (k : ℕ) : 1 ≤ level k := by
  unfold level
  linarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]

lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  apply one_div_pos.mpr
  linarith [level_ge k]

lemma rad_le (k : ℕ) : rad k ≤ 1 / 8 := by
  unfold rad
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
  linarith [level_ge k]

lemma rad_scale (k : ℕ) : (32 * level k) * rad k = 1 :=
  mul_div_cancel₀ 1 (by linarith [level_ge k] : 32 * level k ≠ 0)

lemma rad_inj : Function.Injective rad := by
  intro i j h
  have h₁ := rad_scale i
  rw [h] at h₁
  have h₂ : level i = level j := by
    apply mul_left_cancel₀ (rad_pos j).ne'
    linarith [rad_scale j]
  unfold level at h₂
  have h₃ : (i : ℝ) + 1 = (j : ℝ) + 1 :=
    (sq_eq_sq₀ (by positivity : 0 ≤ (i : ℝ) + 1)
      (by positivity : 0 ≤ (j : ℝ) + 1)).mp h₂
  have h₄ : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast h₄

def slope : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n % 2 = 0 then rad (n / 2) else -rad (n / 2)

lemma slope_zero : slope 0 = 0 := rfl

lemma slope_succ (n : ℕ) :
    slope (n + 1) = if n % 2 = 0 then rad (n / 2) else -rad (n / 2) := rfl

lemma slope_plus (k : ℕ) : slope (2 * k + 1) = rad k := by
  rw [slope_succ, if_pos (by omega : (2 * k) % 2 = 0), show 2 * k / 2 = k by omega]

lemma slope_minus (k : ℕ) : slope (2 * k + 2) = -rad k := by
  change slope ((2 * k + 1) + 1) = _
  rw [slope_succ, if_neg (by omega : (2 * k + 1) % 2 ≠ 0), show (2 * k + 1) / 2 = k by omega]

lemma slope_bounds (i : ℕ) : -(1 / 8 : ℝ) ≤ slope i ∧ slope i ≤ 1 / 8 := by
  cases i with
  | zero => norm_num [slope_zero]
  | succ n =>
    change -(1 / 8 : ℝ) ≤ slope (n + 1) ∧ slope (n + 1) ≤ 1 / 8
    rw [slope_succ]
    split_ifs <;> constructor <;> linarith [rad_pos (n / 2), rad_le (n / 2)]

lemma slope_succ_ne (i : ℕ) : slope (i + 1) ≠ 0 := by
  rw [slope_succ]
  split <;> linarith [rad_pos (i / 2)]

lemma slope_inj : Function.Injective slope := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact ((slope_succ_ne j) h.symm).elim
  | succ i =>
    cases j with
    | zero => exact ((slope_succ_ne i) h).elim
    | succ j =>
      change slope (i + 1) = slope (j + 1) at h
      rw [slope_succ i, slope_succ j] at h
      split_ifs at h
      · have := rad_inj h
        omega
      · exfalso
        linarith only [h, rad_pos (i / 2), rad_pos (j / 2)]
      · exfalso
        linarith only [h, rad_pos (i / 2), rad_pos (j / 2)]
      · have := rad_inj (neg_inj.mp h)
        omega

-- Normalization, including the offset, preserves the breakpoints.
def denom (i : ℕ) : ℝ := Real.sqrt (1 + slope i ^ 2)

lemma denom_sq (i : ℕ) : denom i ^ 2 = 1 + slope i ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma denom_ge (i : ℕ) : 1 ≤ denom i :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg (slope i)])

lemma denom_pos (i : ℕ) : 0 < denom i := by linarith [denom_ge i]

lemma denom_le (i : ℕ) : denom i ≤ 2 := by
  obtain ⟨hl, hr⟩ := slope_bounds i
  unfold denom
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · have h : 0 ≤ (slope i + 1 / 8) * (1 / 8 - slope i) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

def offset (i : ℕ) : ℝ := slope i / denom i

def dir (i : ℕ) : Pt := !₂[1 / denom i, offset i]

lemma components_sq (i : ℕ) : (1 / denom i) ^ 2 + offset i ^ 2 = 1 := by
  unfold offset
  rw [div_pow, div_pow, ← add_div, one_pow, denom_sq]
  exact div_self (by positivity)

lemma dir_unit (i : ℕ) : ‖dir i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg (dir i)) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact components_sq i

lemma offset_inj : Function.Injective offset := by
  intro i j h
  have hi := components_sq i
  rw [h] at hi
  have he : 1 / denom i = 1 / denom j := by
    apply (sq_eq_sq₀ (one_div_pos.mpr (denom_pos i)).le (one_div_pos.mpr (denom_pos j)).le).mp
    linarith [components_sq j]
  have hd : denom i = denom j := by
    have := (div_eq_div_iff (denom_pos i).ne' (denom_pos j).ne').mp he
    linarith
  unfold offset at h
  rw [hd] at h
  exact slope_inj ((div_left_inj' (denom_pos j).ne').mp h)

lemma dir_inj : Function.Injective dir := by
  intro i j h
  exact offset_inj (congrArg (fun x : Pt => x 1) h)

def phi (i : ℕ) : Pt → ℝ := ridge (dir i) (offset i)

lemma cont_phi (i : ℕ) : Continuous (phi i) := by
  have hn : Continuous (fun _ : Pt => dir i) := continuous_const
  have ht : Continuous (fun _ : Pt => offset i) := continuous_const
  have hi : Continuous (fun x : Pt => inner ℝ (dir i) x) :=
    hn.inner (𝕜 := ℝ) continuous_id
  exact (hi.add ht).max (continuous_const (y := (0 : ℝ)))

def hinge (a : ℝ) (x : Pt) : ℝ := max (x 0 + a * (1 + x 1)) 0

lemma phi_eq (i : ℕ) (x : Pt) : phi i x = hinge (slope i) x / denom i := by
  unfold phi ridge hinge
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
  change max (1 / denom i * x 0 + slope i / denom i * x 1 + slope i / denom i) 0 = _
  rw [show 1 / denom i * x 0 + slope i / denom i * x 1 + slope i / denom i =
        (x 0 + slope i * (1 + x 1)) / denom i by ring,
      ← max_div_div_right (denom_pos i).le, zero_div]

lemma scaled_phi (i : ℕ) (x : Pt) : denom i * phi i x = hinge (slope i) x := by
  rw [phi_eq, mul_div_cancel₀ _ (denom_pos i).ne']

lemma phi_axis (i : ℕ) (u : ℝ) : phi i (axis u) = max (u + slope i) 0 / denom i := by
  rw [phi_eq]
  change max (u + slope i * (1 + 0)) 0 / denom i = _
  rw [add_zero, mul_one]

-- Bounds on the uncombined ridges.
lemma intQ {f : Pt → ℝ} (hf : Continuous f) : IntegrableOn f Q :=
  hf.continuousOn.integrableOn_compact compact_Q

lemma upper_rect {a b c : ℝ} (hab : a ≤ b) (f : Pt → ℝ)
    (hf : ∀ x ∈ rect a b, f x ^ 2 ≤ c) :
    (∫ x in rect a b, f x ^ 2) ≤ (b - a) * 2 * c := by
  calc
    _ ≤ ∫ _x in rect a b, c :=
      setIntegral_mono_of_nonneg (f := fun x => f x ^ 2) (g := fun _ => c)
        (fun x _ => sq_nonneg (f x)) hf (integrableOn_const (compact_rect a b).measure_ne_top)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, area_rect hab]

lemma tilt_bounds (i : ℕ) {y : ℝ} (hy : -1 ≤ y ∧ y ≤ 1) :
    -(1 / 4 : ℝ) ≤ slope i * (1 + y) ∧ slope i * (1 + y) ≤ 1 / 4 := by
  have h : 0 ≤ 1 + y := by linarith [hy.1]
  obtain ⟨hl, hr⟩ := slope_bounds i
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl h, hy.2]
  · linarith [mul_le_mul_of_nonneg_right hr h, hy.2]

lemma phi_upper (i : ℕ) (x : Pt) (hx : x ∈ Q) : phi i x ^ 2 ≤ 4 := by
  rw [phi_eq]
  unfold hinge
  have hl : 0 ≤ max (x 0 + slope i * (1 + x 1)) 0 / denom i :=
    div_nonneg (le_max_right _ _) (denom_pos i).le
  have hr : max (x 0 + slope i * (1 + x 1)) 0 / denom i ≤ 2 := by
    apply (div_le_iff₀ (denom_pos i)).mpr
    apply max_le
    · linarith [hx.1.2, (tilt_bounds i hx.2).2, denom_ge i]
    · linarith [denom_ge i]
  have hs := (sq_le_sq₀ hl (by norm_num : (0 : ℝ) ≤ 2)).mpr hr
  linarith

lemma phi_lower (i : ℕ) (x : Pt) (hx : x ∈ rect (1 / 2) 1) :
    1 / 64 ≤ phi i x ^ 2 := by
  have h : 1 / 8 ≤ phi i x := by
    rw [phi_eq]
    apply (le_div_iff₀ (denom_pos i)).mpr
    unfold hinge
    refine le_trans ?_ (le_max_left _ _)
    linarith [hx.1.1, (tilt_bounds i hx.2).1, denom_le i]
  have hs := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by linarith : 0 ≤ phi i x)).mpr h
  linarith

lemma norm_upper (i : ℕ) : (∫ x in Q, phi i x ^ 2) ≤ 16 := by
  have h := upper_rect (a := -1) (b := 1) (c := 4) (by norm_num) (phi i) (phi_upper i)
  unfold Q
  linarith

lemma norm_lower (i : ℕ) : 1 / 64 ≤ ∫ x in Q, phi i x ^ 2 := by
  have hs : rect (1 / 2) 1 ⊆ Q := by
    intro x hx
    exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  have hc := compact_rect (1 / 2) 1
  have hi : Continuous (fun x => phi i x ^ 2) := (cont_phi i).pow 2
  calc
    (1 / 64 : ℝ) = (1 / 64) * volume.real (rect (1 / 2) 1) := by
      rw [area_rect (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      norm_num
    _ ≤ ∫ x in rect (1 / 2) 1, phi i x ^ 2 :=
      setIntegral_ge_of_const_le_real (f := fun x => phi i x ^ 2)
        hc.measurableSet hc.measure_ne_top
        (phi_lower i) (hi.continuousOn.integrableOn_compact hc)
    _ ≤ ∫ x in Q, phi i x ^ 2 :=
      setIntegral_mono_set (intQ hi) (ae_of_all _ fun x => sq_nonneg (phi i x)) hs.eventuallyLE

-- On the horizontal diameter one can isolate the largest active slope.
lemma separate {ι : Type} (l : ι → ℕ) (hl : Function.Injective l)
    (s : Finset ι) (c : ι → ℝ) (hne : ∃ i ∈ s, c i ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 ∧ ∃ b : ℝ, -1 < b ∧ b < 1 ∧ b < slope (l i) ∧
      ∀ j ∈ s, j ≠ i → c j ≠ 0 → slope (l j) ≤ b := by
  classical
  let active := s.filter fun i => c i ≠ 0
  have ha : active.Nonempty := by
    obtain ⟨i, hi, h⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
  obtain ⟨i, hi, hmax⟩ := active.exists_max_image (fun j => slope (l j)) ha
  obtain ⟨his, hci⟩ := Finset.mem_filter.mp hi
  let v (j : ι) := if j = i then (-1 / 2 : ℝ) else slope (l j)
  obtain ⟨m, hm, hmmax⟩ := active.exists_max_image v ha
  have hb : v m < slope (l i) := by
    unfold v
    split_ifs with hmi
    · linarith [(slope_bounds (l i)).1]
    · exact lt_of_le_of_ne (hmax m hm) (fun he => hmi (hl (slope_inj he)))
  refine ⟨i, his, hci, v m, ?_, ?_, hb, ?_⟩
  · have hv := hmmax i hi
    have hv₀ : v i = -1 / 2 := if_pos (show i = i from rfl)
    rw [hv₀] at hv
    linarith
  · linarith [(slope_bounds (l i)).2]
  · intro j hj hji hcj
    have hv := hmmax j (Finset.mem_filter.mpr ⟨hj, hcj⟩)
    simpa only [v, if_neg hji] using hv

lemma coeff_zero {ι : Type} (l : ι → ℕ) (hl : Function.Injective l)
    (s : Finset ι) (c : ι → ℝ)
    (h : ∀ u : ℝ, -1 < u → u < 1 → ∑ j ∈ s, c j * phi (l j) (axis u) = 0) :
    ∀ j ∈ s, c j = 0 := by
  intro j hj
  by_contra hc
  obtain ⟨i, hi, hci, b, hb₁, hb₂, hb, hrest⟩ := separate l hl s c ⟨j, hj, hc⟩
  have hpos : 0 < phi (l i) (axis (-b)) := by
    rw [phi_axis, max_eq_left (by linarith : 0 ≤ -b + slope (l i))]
    exact div_pos (by linarith) (denom_pos _)
  have he := h (-b) (by linarith) (by linarith)
  rw [Finset.sum_eq_single_of_mem i hi] at he
  · exact mul_ne_zero hci hpos.ne' he
  · intro m hm hmi
    by_cases hcm : c m = 0
    · rw [hcm, zero_mul]
    · have hle : -b + slope (l m) ≤ 0 := by linarith [hrest m hm hmi hcm]
      rw [phi_axis, max_eq_right hle, zero_div, mul_zero]

lemma independent : LinearIndependent ℝ (fun (i : ℕ) (x : Q) => phi i x) := by
  apply linearIndependent_iff'.mpr
  intro s c h
  apply coeff_zero (fun i : ℕ => i) (by intro a b hab; exact hab) s c
  intro u hl hr
  let x : Q := ⟨axis u, U_sub (axis_mem hl hr)⟩
  have hx := congrFun h x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hx

-- The finite moment problem. We work with actual continuous functions.
def pairing (f g : Pt → ℝ) : ℝ := ∫ x in Q, f x * g x

lemma pairing_comm (f g : Pt → ℝ) : pairing f g = pairing g f := by
  unfold pairing
  simp only [mul_comm]

lemma pairing_self (f : Pt → ℝ) : pairing f f = ∫ x in Q, f x ^ 2 := by
  simp only [pairing, pow_two]

lemma cont_scale (a : ℝ) {f : Pt → ℝ} (hf : Continuous f) :
    Continuous (fun x => a * f x) := (continuous_const (y := a)).mul hf

lemma int_prod {f g : Pt → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => f x * g x) (volume.restrict Q) :=
  intQ (f := fun x => f x * g x) (hf.mul hg)

lemma pairing_scale (a : ℝ) (f g : Pt → ℝ) :
    pairing (fun x => a * f x) g = a * pairing f g := by
  simp only [pairing, mul_assoc, integral_const_mul]

lemma pairing_add {f g w : Pt → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) :
    pairing (fun x => f x + g x) w = pairing f w + pairing g w := by
  simp only [pairing, add_mul]
  exact integral_add (int_prod hf hw) (int_prod hg hw)

lemma pairing_sub {f g w : Pt → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) :
    pairing (fun x => f x - g x) w = pairing f w - pairing g w := by
  simp only [pairing, sub_mul]
  exact integral_sub (int_prod hf hw) (int_prod hg hw)

lemma zero_on_U {f : Pt → ℝ} (hf : Continuous f) (h : pairing f f = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hc : Continuous (fun x => f x * f x) := hf.mul hf
  have hae : (fun x => f x * f x) =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg (f := fun x => f x * f x)
      (fun x => mul_self_nonneg (f x)) (int_prod hf hf)).mp h
  have hu : (fun x => f x * f x) =ᵐ[volume.restrict U] 0 :=
    ae_restrict_of_ae_restrict_of_subset U_sub hae
  have hz : Continuous (0 : Pt → ℝ) := continuous_const
  have he := Measure.eqOn_open_of_ae_eq hu open_U hc.continuousOn hz.continuousOn
  intro x hx
  exact mul_self_eq_zero.mp (he hx)

def mix {n : ℕ} (c : Fin n → ℝ) (x : Pt) : ℝ :=
  ∑ i : Fin n, c i * phi i x

lemma cont_mix {n : ℕ} (c : Fin n → ℝ) : Continuous (mix c) :=
  continuous_finsetSum (f := fun (i : Fin n) (x : Pt) => c i * phi i x) Finset.univ
    (fun i _ => cont_scale (c i) (cont_phi i))

lemma mix_mem {n : ℕ} (c : Fin n → ℝ) :
    mix c ∈ Submodule.span ℝ (Set.range fun i : Fin n => phi i) := by
  have he : mix c = ∑ i : Fin n, c i • phi i := by
    funext x
    simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact (Submodule.span ℝ (Set.range fun i : Fin n => phi i)).sum_smul_mem c
    (t := Finset.univ) (f := fun i : Fin n => phi i)
    (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

lemma pairing_mix {n : ℕ} (c : Fin n → ℝ) {g : Pt → ℝ} (hg : Continuous g) :
    pairing (mix c) g = ∑ i : Fin n, c i * pairing (phi i) g := by
  have hi (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) :
      Integrable (fun x => c i * (phi i x * g x)) (volume.restrict Q) :=
    intQ (f := fun x => c i * (phi i x * g x)) (cont_scale (c i) ((cont_phi i).mul hg))
  simp only [pairing, mix, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (f := fun (i : Fin n) (x : Pt) => c i * (phi i x * g x)) hi]
  simp only [integral_const_mul]

def gram (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun c i := ∑ j : Fin n, c j * pairing (phi j) (phi i)
  map_add' c d := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma gram_apply {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    gram n c i = pairing (phi i) (mix c) := by
  exact (pairing_mix c (cont_phi i)).symm.trans (pairing_comm (mix c) (phi i))

lemma gram_zero {n : ℕ} (c : Fin n → ℝ) (h : gram n c = 0) :
    pairing (mix c) (mix c) = 0 := by
  rw [pairing_mix c (cont_mix c)]
  apply Finset.sum_eq_zero
  intro i _
  rw [← gram_apply, h, Pi.zero_apply, mul_zero]

lemma gram_inj (n : ℕ) : Function.Injective (gram n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c h
  have hu := zero_on_U (cont_mix c) (gram_zero c h)
  have hline : ∀ u : ℝ, -1 < u → u < 1 → mix c (axis u) = 0 :=
    fun _ hl hr => hu _ (axis_mem hl hr)
  funext i
  exact coeff_zero (@Fin.val n) Fin.val_injective Finset.univ c hline i (Finset.mem_univ i)

lemma moments (n : ℕ) :
    ∃ w ∈ Submodule.span ℝ (Set.range fun i : Fin n => phi i),
      Continuous w ∧ ∀ i : Fin n, pairing (phi i) w = phi i (axis 0) := by
  have hs : Function.Surjective (gram n) :=
    LinearMap.injective_iff_surjective.mp (gram_inj n)
  obtain ⟨c, hc⟩ := hs (fun i => phi i (axis 0))
  refine ⟨mix c, mix_mem c, cont_mix c, ?_⟩
  intro i
  rw [← gram_apply, hc]

-- A second difference of three unnormalized ridges.
def bump (r : ℝ) (x : Pt) : ℝ := hinge r x + hinge (-r) x - 2 * hinge 0 x

lemma cont_hinge (r : ℝ) : Continuous (hinge r) := by
  have hc (i : Fin 2) : Continuous (fun x : Pt => x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have h : Continuous (fun x : Pt => 1 + x 1) :=
    (continuous_const (y := (1 : ℝ))).add (hc 1)
  exact ((hc 0).add (cont_scale r h)).max (continuous_const (y := (0 : ℝ)))

lemma cont_bump (r : ℝ) : Continuous (bump r) :=
  ((cont_hinge r).add (cont_hinge (-r))).sub (cont_scale 2 (cont_hinge 0))

lemma moment_hinge {n : ℕ} {w : Pt → ℝ}
    (hm : ∀ i : Fin n, pairing (phi i) w = phi i (axis 0)) (i : ℕ) (hi : i < n) :
    pairing (hinge (slope i)) w = hinge (slope i) (axis 0) := by
  have he : hinge (slope i) = fun x => denom i * phi i x :=
    funext fun x => (scaled_phi i x).symm
  have h : pairing (phi i) w = phi i (axis 0) := hm ⟨i, hi⟩
  rw [he, pairing_scale, h]

lemma moment_bump (k : ℕ) {w : Pt → ℝ} (hw : Continuous w)
    (hm : ∀ i : Fin (2 * k + 3), pairing (phi i) w = phi i (axis 0)) :
    pairing (bump (rad k)) w = bump (rad k) (axis 0) := by
  have hp := moment_hinge hm (2 * k + 1) (by omega)
  have hn := moment_hinge hm (2 * k + 2) (by omega)
  have hz := moment_hinge hm 0 (by omega)
  rw [slope_plus] at hp
  rw [slope_minus] at hn
  rw [slope_zero] at hz
  have hs : Continuous (fun x => hinge (rad k) x + hinge (-rad k) x) :=
    (cont_hinge (rad k)).add (cont_hinge (-rad k))
  unfold bump
  rw [pairing_sub hs (cont_scale 2 (cont_hinge 0)) hw,
    pairing_add (cont_hinge (rad k)) (cont_hinge (-rad k)) hw, pairing_scale, hp, hn, hz]

def tent (z t : ℝ) : ℝ := max (z + t) 0 + max (z + -t) 0 - 2 * max z 0

lemma bump_eq (r : ℝ) (x : Pt) : bump r x = tent (x 0) (r * (1 + x 1)) := by
  unfold bump hinge tent
  rw [neg_mul, zero_mul, add_zero]

lemma tent_bounds (z t : ℝ) (ht : 0 ≤ t) : 0 ≤ tent z t ∧ tent z t ≤ t := by
  unfold tent
  by_cases h : 0 ≤ z
  · rw [max_eq_left (by linarith : 0 ≤ z + t), max_eq_left h]
    have hu : max (z + -t) 0 ≤ z := max_le (by linarith) h
    constructor
    · linarith [le_max_left (z + -t) 0]
    · linarith
  · rw [max_eq_right (by linarith : z + -t ≤ 0), max_eq_right (by linarith : z ≤ 0)]
    have hu : max (z + t) 0 ≤ t := max_le (by linarith) ht
    constructor
    · linarith [le_max_right (z + t) 0]
    · linarith

lemma tent_zero (z t : ℝ) (ht : 0 ≤ t) (hout : ¬ (-t ≤ z ∧ z ≤ t)) :
    tent z t = 0 := by
  unfold tent
  by_cases hl : -t ≤ z
  · have hr : ¬ z ≤ t := fun h => hout ⟨hl, h⟩
    rw [max_eq_left (by linarith : 0 ≤ z + t), max_eq_left (by linarith : 0 ≤ z + -t),
      max_eq_left (by linarith : 0 ≤ z)]
    ring
  · rw [max_eq_right (by linarith : z + t ≤ 0), max_eq_right (by linarith : z + -t ≤ 0),
      max_eq_right (by linarith : z ≤ 0)]
    ring

lemma bump_center (k : ℕ) : bump (rad k) (axis 0) = rad k := by
  rw [bump_eq]
  change tent 0 (rad k * (1 + 0)) = rad k
  rw [add_zero, mul_one]
  unfold tent
  simp only [max_def]
  split_ifs <;> linarith [rad_pos k]

def strip (k : ℕ) := rect (-(2 * rad k)) (2 * rad k)

lemma strip_sub (k : ℕ) : strip k ⊆ Q := by
  intro x hx
  exact ⟨⟨by linarith [hx.1.1, rad_le k], by linarith [hx.1.2, rad_le k]⟩, hx.2⟩

lemma width_bounds (k : ℕ) {x : Pt} (hx : x ∈ Q) :
    0 ≤ rad k * (1 + x 1) ∧ rad k * (1 + x 1) ≤ 2 * rad k := by
  constructor
  · exact mul_nonneg (rad_pos k).le (by linarith [hx.2.1])
  · linarith [mul_le_mul_of_nonneg_left hx.2.2 (rad_pos k).le]

lemma bump_bound (k : ℕ) (x : Pt) (hx : x ∈ strip k) :
    bump (rad k) x ^ 2 ≤ (2 * rad k) ^ 2 := by
  obtain ⟨hl, hr⟩ := width_bounds k (strip_sub k hx)
  obtain ⟨ha, hb⟩ := tent_bounds (x 0) _ hl
  rw [bump_eq]
  exact (sq_le_sq₀ ha (hl.trans hr)).mpr (hb.trans hr)

lemma bump_vanish (k : ℕ) (x : Pt) (hx : x ∈ Q \ strip k) :
    bump (rad k) x ^ 2 = 0 := by
  obtain ⟨hl, hr⟩ := width_bounds k hx.1
  rw [bump_eq, sq_eq_zero_iff]
  apply tent_zero _ _ hl
  intro h
  exact hx.2 ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hx.1.2⟩

lemma bump_energy (k : ℕ) : (∫ x in Q, bump (rad k) x ^ 2) ≤ 32 * rad k ^ 3 := by
  have h : -(2 * rad k) ≤ 2 * rad k := by linarith [rad_pos k]
  calc
    _ = ∫ x in strip k, bump (rad k) x ^ 2 :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun x => bump (rad k) x ^ 2)
        compact_Q.measurableSet (strip_sub k) (bump_vanish k)
    _ ≤ (2 * rad k - -(2 * rad k)) * 2 * (2 * rad k) ^ 2 :=
      upper_rect h (bump (rad k)) (bump_bound k)
    _ = _ := by ring

-- Integrate the square of w - a f, with a chosen after computing the moment.
lemma energy_test {f w : Pt → ℝ} (hf : Continuous f) (hw : Continuous w) (a : ℝ) :
    2 * a * pairing f w ≤ (∫ x in Q, w x ^ 2) + a ^ 2 * (∫ x in Q, f x ^ 2) := by
  let g (x : Pt) := w x - a * f x
  have hg : Continuous g := hw.sub (cont_scale a hf)
  have he (u : Pt → ℝ) (hu : Continuous u) :
      pairing g u = pairing w u - a * pairing f u := by
    unfold g
    rw [pairing_sub hw (cont_scale a hf) hu, pairing_scale]
  have h : 0 ≤ pairing g g := by
    unfold pairing
    exact integral_nonneg (fun x => mul_self_nonneg (g x))
  rw [he g hg, pairing_comm w g, pairing_comm f g, he w hw, he f hf,
    pairing_comm w f, pairing_self w, pairing_self f] at h
  linarith

lemma growth (k : ℕ) {w : Pt → ℝ} (hw : Continuous w)
    (hm : ∀ i : Fin (2 * k + 3), pairing (phi i) w = phi i (axis 0)) :
    level k ≤ ∫ x in Q, w x ^ 2 := by
  let a := level k / rad k
  have ha : a * rad k = level k := div_mul_cancel₀ _ (rad_pos k).ne'
  have ha₂ : a ^ 2 * (32 * rad k ^ 3) = level k := by
    calc
      _ = (a * rad k) * (32 * (a * rad k) * rad k) := by ring
      _ = _ := by rw [ha, rad_scale, mul_one]
  have he := energy_test (cont_bump (rad k)) hw a
  rw [moment_bump k hw hm, bump_center, mul_assoc, ha] at he
  have hb := mul_le_mul_of_nonneg_left (bump_energy k) (sq_nonneg a)
  rw [ha₂] at hb
  linarith

lemma exceeds (C : ℝ) : ∃ k : ℕ, C * (↑(2 * k + 3 : ℕ) : ℝ) < level k := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * C)
  refine ⟨k, ?_⟩
  have h : 0 < 2 * (k : ℝ) + 3 := by positivity
  unfold level
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_lt_mul_of_pos_right hk h, Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]

end
end Counterexample

open Counterexample

theorem main_false : ¬ (
    ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))), IsCompact Ω → ∀ p ∈ Ω,
    ∀ (ν : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ),
    (∀ i, ‖ν i‖ = 1) → Function.Injective ν → Function.Injective t →
    LinearIndependent ℝ (fun (i : ℕ) (x : Ω) => ridge (ν i) (t i) x) →
    ∀ m₀ m₁ : ℝ, 0 < m₀ →
    (∀ i, m₀ ≤ ∫ x in Ω, ridge (ν i) (t i) x ^ 2) →
    (∀ i, ∫ x in Ω, ridge (ν i) (t i) x ^ 2 ≤ m₁) →
    ∃ C : ℝ, ∀ n : ℕ, ∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin n => ridge (ν i) (t i)),
      (∀ i : Fin n, ∫ x in Ω, ridge (ν i) (t i) x * w x = ridge (ν i) (t i) p) →
      ∫ x in Ω, w x ^ 2 ≤ C * n) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 Q compact_Q (axis 0) center_mem dir offset dir_unit
    dir_inj offset_inj independent (1 / 64) 16 (by norm_num) norm_lower norm_upper
  obtain ⟨k, hk⟩ := exceeds C
  obtain ⟨w, hspan, hw, hm⟩ := moments (2 * k + 3)
  have hu : (∫ x in Q, w x ^ 2) ≤ C * (↑(2 * k + 3 : ℕ) : ℝ) :=
    hC (2 * k + 3) w hspan hm
  exact (not_le.mpr hk) ((growth k hw hm).trans hu)

end OMA.S_mo_481899_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481899_c2.main) := OMA.S_mo_481899_c2.main_false
