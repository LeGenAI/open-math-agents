import OMAStatements.S_mo_64509

namespace Sol

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_64509 (ClassPair Z upper slopeTest phaseTest torsionFree bundleTest)

noncomputable section


theorem Z_re (x : ClassPair) : (Z x).re = -(x.2 : ℝ) := rfl

theorem Z_im (x : ClassPair) : (Z x).im = (x.1 : ℝ) := rfl

theorem no_additive_slope :
    ¬ ∃ L : ClassPair →+ ℂ, ∀ x, 0 < x.1 → L x = (OMA.S_mo_64509.slope x : ℂ) := by
  rintro ⟨L, hL⟩
  have h1 := hL (1, 0) (by norm_num)
  have h2 := hL (1, 1) (by norm_num)
  have h3 := hL (2, 1) (by norm_num)
  have h4 : L (2, 1) = L (1, 0) + L (1, 1) := by
    rw [← map_add]
    rfl
  rw [h4, h1, h2] at h3
  norm_num [OMA.S_mo_64509.slope] at h3

theorem norm_le (x : ClassPair) : ‖((x.1 : ℝ), (x.2 : ℝ))‖ ≤ ‖Z x‖ := by
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · have h := Complex.abs_im_le_norm (Z x)
    rw [Z_im] at h
    exact (Real.norm_eq_abs _).trans_le h
  · have h := Complex.abs_re_le_norm (Z x)
    rw [Z_re, abs_neg] at h
    exact (Real.norm_eq_abs _).trans_le h

theorem arg_aux (a b : ℝ) (ha : 0 < a) :
    (⟨-b, a⟩ : ℂ).arg = Real.pi / 2 + Real.arctan (b / a) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = b / a := ⟨_, rfl⟩
  rw [← ht]
  have hb : t * a = b := by rw [ht, div_mul_cancel₀ b ha.ne']
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < a * Real.sqrt (1 + t ^ 2) := mul_pos ha hs
  have hθ : Real.pi / 2 + Real.arctan t ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have hpi := Real.pi_pos
    refine Set.mem_Ioc.mpr ⟨?_, ?_⟩ <;> linarith
  have hc : Real.cos (Real.pi / 2 + Real.arctan t) = -(t / Real.sqrt (1 + t ^ 2)) := by
    rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_arctan]
  have hsn : Real.sin (Real.pi / 2 + Real.arctan t) = 1 / Real.sqrt (1 + t ^ 2) := by
    rw [add_comm (Real.pi / 2), Real.sin_add_pi_div_two, Real.cos_arctan]
  have key : (⟨-b, a⟩ : ℂ) = ((a * Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) *
      (Complex.cos ((Real.pi / 2 + Real.arctan t : ℝ) : ℂ) +
        Complex.sin ((Real.pi / 2 + Real.arctan t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [mul_neg, mul_assoc, mul_div_cancel₀ t hs.ne', ← hb]
      ring
    · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
      rw [mul_assoc, mul_div_cancel₀ (1 : ℝ) hs.ne', mul_one]
  rw [key]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

theorem arg_Z (x : ClassPair) (hx : 0 < x.1) :
    (Z x).arg = Real.pi / 2 + Real.arctan (OMA.S_mo_64509.slope x) :=
  arg_aux (x.1 : ℝ) (x.2 : ℝ) (by exact_mod_cast hx)

theorem slope_lt_iff (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    OMA.S_mo_64509.slope x < OMA.S_mo_64509.slope y ↔ (Z x).arg < (Z y).arg := by
  rw [arg_Z x hx, arg_Z y hy, add_lt_add_iff_left]
  exact Real.arctan_strictMono.lt_iff_lt.symm

theorem slope_le_iff (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    OMA.S_mo_64509.slope x ≤ OMA.S_mo_64509.slope y ↔ (Z x).arg ≤ (Z y).arg := by
  rw [arg_Z x hx, arg_Z y hy, add_le_add_iff_left]
  exact Real.arctan_strictMono.le_iff_le.symm

theorem slope_lt_of_eq (x y : ClassPair) (h1 : x.1 = y.1) (hx : 0 < x.1) (h2 : x.2 < y.2) :
    OMA.S_mo_64509.slope x < OMA.S_mo_64509.slope y := by
  unfold OMA.S_mo_64509.slope
  rw [h1]
  have hy : (0 : ℝ) < (y.1 : ℝ) := by rw [← h1]; exact_mod_cast hx
  exact div_lt_div_of_pos_right (by exact_mod_cast h2) hy

theorem slope_le_of_eq (x y : ClassPair) (h1 : x.1 = y.1) (hx : 0 < x.1) (h2 : x.2 ≤ y.2) :
    OMA.S_mo_64509.slope x ≤ OMA.S_mo_64509.slope y := by
  unfold OMA.S_mo_64509.slope
  rw [h1]
  have hy : (0 : ℝ) < (y.1 : ℝ) := by rw [← h1]; exact_mod_cast hx
  exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hy.le


universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem no_upper_charge (cl : C → ClassPair) (h : ∃ X, ¬ IsZero X ∧ cl X = 0) :
    ¬ ∃ L : ClassPair →+ ℂ, ∀ X, ¬ IsZero X → upper (L (cl X)) := by
  rintro ⟨L, hL⟩
  obtain ⟨X, hX, h0⟩ := h
  have h1 := hL X hX
  rw [h0, map_zero] at h1
  unfold OMA.S_mo_64509.upper at h1
  simp at h1

theorem upper_Z (cl : C → ClassPair)
    (hpos : ∀ X : C, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2)) :
    ∀ X : C, ¬ IsZero X → upper (Z (cl X)) := by
  intro X hX
  unfold OMA.S_mo_64509.upper
  rw [Z_im, Z_re]
  rcases hpos X hX with h | ⟨h1, h2⟩
  · left
    exact_mod_cast h
  · right
    constructor
    · exact_mod_cast h1
    · have : (0 : ℝ) < ((cl X).2 : ℝ) := by exact_mod_cast h2
      linarith

theorem Z_add (cl : C → ClassPair)
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    {F E : C} (i : F ⟶ E) (hi : Mono i) :
    Z (cl E) = Z (cl F) + Z (cl (cokernel i)) := by
  rw [hadd i hi, map_add]

theorem rank_nonneg (cl : C → ClassPair) (hz : ∀ X : C, IsZero X → cl X = 0)
    (hpos : ∀ X : C, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2)) (X : C) :
    0 ≤ (cl X).1 ∧ ((cl X).1 = 0 → 0 ≤ (cl X).2) := by
  by_cases h : IsZero X
  · rw [hz X h]
    simp
  · rcases hpos X h with h1 | ⟨h1, h2⟩
    · exact ⟨h1.le, fun h0 => absurd h0 h1.ne'⟩
    · exact ⟨h1.ge, fun _ => h2.le⟩

theorem not_isZero_cokernel {F E : C} (i : F ⟶ E) (hi : Mono i) (hni : ¬ IsIso i) :
    ¬ IsZero (cokernel i) := by
  intro h
  haveI := hi
  haveI : Epi i := Preadditive.epi_of_isZero_cokernel i h
  exact hni (isIso_of_mono_of_epi i)

theorem class_kernel_of_epi (cl : C → ClassPair)
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    {E B : C} (p : E ⟶ B) (hp : Epi p) : cl E = cl (kernel p) + cl B := by
  haveI := hp
  have e : cokernel (kernel.ι p) ≅ B :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι p))
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))
  rw [hadd (kernel.ι p) inferInstance, hiso e]

theorem slope_phase (R : ℝ → ℝ → Prop)
    (hR : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (OMA.S_mo_64509.slope x) (OMA.S_mo_64509.slope y) ↔ R (Z x).arg (Z y).arg))
    (hlt : ∀ a b : ℝ, a < b → R a b)
    (cl : C → ClassPair) (hz : ∀ X : C, IsZero X → cl X = 0)
    (hpos : ∀ X : C, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (E : C) (hE : 0 < (cl E).1) (htf : torsionFree cl E) :
    slopeTest cl E R ↔ phaseTest cl E R := by
  constructor
  · intro hS F i hi hni hF
    have hFr : 0 < (cl F).1 := htf F i hi hF
    have hQ : ¬ IsZero (cokernel i) := not_isZero_cokernel i hi hni
    have h1 := hadd i hi
    refine (hR (cl F) (cl E) hFr hE).mp ?_
    rcases hpos _ hQ with hq | ⟨hq1, hq2⟩
    · refine hS F i hi hni hFr ?_
      rw [h1, Prod.fst_add]
      linarith
    · apply hlt
      refine slope_lt_of_eq _ _ ?_ hFr ?_
      · rw [h1, Prod.fst_add, hq1, add_zero]
      · rw [h1, Prod.snd_add]
        linarith
  · intro hP F i hi hni hF0 _
    have hF : ¬ IsZero F := by
      intro h
      rw [hz F h] at hF0
      simp at hF0
    exact (hR (cl F) (cl E) hF0 hE).mpr (hP F i hi hni hF)

theorem bundle_phase (R : ℝ → ℝ → Prop)
    (hR : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (OMA.S_mo_64509.slope x) (OMA.S_mo_64509.slope y) ↔ R (Z x).arg (Z y).arg))
    (hlt : ∀ a b : ℝ, a < b → R a b)
    (htrans : ∀ a b c : ℝ, a ≤ b → R b c → R a c)
    (cl : C → ClassPair) (hz : ∀ X : C, IsZero X → cl X = 0)
    (hpos : ∀ X : C, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (E : C) (hE : 0 < (cl E).1) (htf : torsionFree cl E)
    (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    (hdec : ∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B) :
    bundleTest cl E R ↔ phaseTest cl E R := by
  constructor
  · intro hB F i hi hni hF
    have hFr : 0 < (cl F).1 := htf F i hi hF
    have hQ : ¬ IsZero (cokernel i) := not_isZero_cokernel i hi hni
    have h1 := hadd i hi
    have hQnn := rank_nonneg cl hz hpos (cokernel i)
    refine (hR (cl F) (cl E) hFr hE).mp ?_
    by_cases hlt' : (cl F).1 < (cl E).1
    · obtain ⟨B, q, hq, hkq, hBtf⟩ := hdec (cokernel i)
      have hp : Epi (cokernel.π i ≫ q) := epi_comp' inferInstance hq
      have h2 := class_kernel_of_epi cl hadd hiso (cokernel.π i ≫ q) hp
      have h3 := class_kernel_of_epi cl hadd hiso q hq
      have hK : cl (kernel (cokernel.π i ≫ q)) = cl F + cl (kernel q) := by
        have h5 : cl (kernel (cokernel.π i ≫ q)) + cl B = (cl F + cl (kernel q)) + cl B := by
          rw [← h2, h1, h3, add_assoc]
        exact add_right_cancel h5
      have hkqnn := (rank_nonneg cl hz hpos (kernel q)).2 hkq
      have hKr : (cl (kernel (cokernel.π i ≫ q))).1 = (cl F).1 := by
        rw [hK, Prod.fst_add, hkq, add_zero]
      have hKd : (cl F).2 ≤ (cl (kernel (cokernel.π i ≫ q))).2 := by
        rw [hK, Prod.snd_add]
        linarith
      have hR' := hB B (cokernel.π i ≫ q) hp hBtf (by rw [hKr]; exact hFr)
        (by rw [hKr]; exact hlt')
      exact htrans _ _ _ (slope_le_of_eq _ _ hKr.symm hFr hKd) hR'
    · have hq0 : (cl (cokernel i)).1 = 0 := by
        rw [h1, Prod.fst_add] at hlt'
        have := hQnn.1
        omega
      rcases hpos _ hQ with hq | ⟨_, hq2⟩
      · omega
      · apply hlt
        refine slope_lt_of_eq _ _ ?_ hFr ?_
        · rw [h1, Prod.fst_add, hq0, add_zero]
        · rw [h1, Prod.snd_add]
          linarith
  · intro hP B p hp _ hK0 hKE
    have hKnz : ¬ IsZero (kernel p) := by
      intro h
      rw [hz _ h] at hK0
      simp at hK0
    have hni : ¬ IsIso (kernel.ι p) := by
      intro h
      haveI := h
      have h6 := hiso (asIso (kernel.ι p))
      rw [h6] at hKE
      exact lt_irrefl _ hKE
    exact (hR _ _ hK0 hE).mpr (hP (kernel p) (kernel.ι p) inferInstance hni hKnz)

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_64509.main := by
  intro C _ _
  refine ⟨Sol.no_additive_slope, Sol.norm_le, Sol.arg_Z,
    fun x y hx hy => ⟨Sol.slope_lt_iff x y hx hy, Sol.slope_le_iff x y hx hy⟩, ?_⟩
  intro cl
  refine ⟨Sol.no_upper_charge cl, ?_⟩
  intro hz hpos hadd
  refine ⟨Sol.upper_Z cl hpos, fun i hi => Sol.Z_add cl hadd i hi, ?_⟩
  intro E hE htf
  refine ⟨Sol.slope_phase (· < ·) (fun x y hx hy => Sol.slope_lt_iff x y hx hy)
      (fun a b h => h) cl hz hpos hadd E hE htf,
    Sol.slope_phase (· ≤ ·) (fun x y hx hy => Sol.slope_le_iff x y hx hy)
      (fun a b h => h.le) cl hz hpos hadd E hE htf, ?_⟩
  intro hiso hdec
  exact ⟨Sol.bundle_phase (· < ·) (fun x y hx hy => Sol.slope_lt_iff x y hx hy)
      (fun a b h => h) (fun a b c h1 h2 => lt_of_le_of_lt h1 h2)
      cl hz hpos hadd E hE htf hiso hdec,
    Sol.bundle_phase (· ≤ ·) (fun x y hx hy => Sol.slope_le_iff x y hx hy)
      (fun a b h => h.le) (fun a b c h1 h2 => le_trans h1 h2)
      cl hz hpos hadd E hE htf hiso hdec⟩
