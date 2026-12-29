import OMAStatements.S_mo_235694_c2

namespace OMA.S_mo_235694_c2

open Topology

/-- The real line with the discrete topology. -/
def DR : Type := ℝ

instance : TopologicalSpace DR := ⊥

instance : DiscreteTopology DR := ⟨rfl⟩

/-- A real number seen in the discrete line. -/
def ofR (r : ℝ) : DR := r

/-- A point of the discrete line seen as a real number. -/
def toR (s : DR) : ℝ := s

/-- Coordinates of an affine map: the slope in `ℝ`, the shift in the discrete line. -/
def coord (f : Aff) : ℝ × DR := (f.slope, ofR f.shift)

theorem coord_injective : Function.Injective coord := by
  rintro ⟨a, b, ha⟩ ⟨a', b', ha'⟩ h
  have h1 : a = a' := congrArg Prod.fst h
  have h2 : b = b' := congrArg (fun p : ℝ × DR => toR p.2) h
  subst h1
  subst h2
  rfl

theorem coord_isInducing : IsInducing coord := by
  constructor
  change _ = TopologicalSpace.induced coord
    (TopologicalSpace.induced Prod.fst inferInstance ⊓ TopologicalSpace.induced Prod.snd ⊥)
  rw [induced_inf, induced_compose, induced_compose]
  rfl

theorem coord_range : Set.range coord = {p : ℝ × DR | 0 < p.1} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact f.slope_pos
  · intro h
    exact ⟨⟨a, toR b, h⟩, rfl⟩

theorem coord_isOpenEmbedding : IsOpenEmbedding coord := by
  refine ⟨⟨coord_isInducing, coord_injective⟩, ?_⟩
  rw [coord_range]
  exact isOpen_lt continuous_const continuous_fst

theorem continuous_slope : Continuous fun x : Aff => x.slope :=
  continuous_fst.comp coord_isInducing.continuous

theorem continuous_ofR_shift : Continuous fun x : Aff => ofR x.shift :=
  continuous_snd.comp coord_isInducing.continuous

theorem continuous_left (g : Aff) : Continuous fun x : Aff => g * x := by
  rw [coord_isInducing.continuous_iff]
  change Continuous fun x : Aff => (g.slope * x.slope, ofR (g.slope * x.shift + g.shift))
  refine (continuous_const.mul continuous_slope).prodMk ?_
  have hd : Continuous fun s : DR => ofR (g.slope * toR s + g.shift) :=
    continuous_of_discreteTopology
  exact hd.comp continuous_ofR_shift

/-- The curve `t ↦ exp t * x + c` in `Aff`. -/
noncomputable def curve (c : ℝ) (t : ℝ) : Aff := ⟨Real.exp t, c, Real.exp_pos t⟩

theorem continuous_curve (c : ℝ) : Continuous (curve c) := by
  rw [coord_isInducing.continuous_iff]
  change Continuous fun t : ℝ => (Real.exp t, ofR c)
  exact Real.continuous_exp.prodMk continuous_const

theorem exp_one_ne_one : Real.exp 1 ≠ 1 := by
  have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  intro h
  linarith

/-- The translation by `1`. -/
def g0 : Aff := ⟨1, 1, one_pos⟩

theorem not_continuous_right : ¬ Continuous fun x : Aff => x * g0 := by
  intro h
  have hφ : Continuous fun t : ℝ => (coord (curve 0 t * g0)).2 :=
    continuous_snd.comp (coord_isInducing.continuous.comp (h.comp (continuous_curve 0)))
  have key := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hφ
    (x := 0) (y := 1)
  have h' : Real.exp 0 * 1 + 0 = Real.exp 1 * 1 + 0 := key
  rw [Real.exp_zero] at h'
  exact exp_one_ne_one (by linarith)

theorem not_continuous_inv : ¬ Continuous fun x : Aff => x⁻¹ := by
  intro h
  have hφ : Continuous fun t : ℝ => (coord (curve 1 t)⁻¹).2 :=
    continuous_snd.comp (coord_isInducing.continuous.comp (h.comp (continuous_curve 1)))
  have key := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hφ
    (x := 0) (y := 1)
  have h' : -((Real.exp 0)⁻¹ * 1) = -((Real.exp 1)⁻¹ * 1) := key
  rw [Real.exp_zero, inv_one, mul_one, mul_one, neg_inj] at h'
  apply exp_one_ne_one
  rw [← inv_inv (Real.exp 1), ← h', inv_one]

theorem main_proof :
    LocallyCompactSpace Aff ∧ T2Space Aff ∧ TopologicalSpace.MetrizableSpace Aff ∧
      (∀ g : Aff, Continuous fun x : Aff => g * x) ∧
      (∃ g : Aff, ¬ Continuous fun x : Aff => x * g) ∧
      ¬ Continuous fun x : Aff => x⁻¹ :=
  ⟨coord_isOpenEmbedding.locallyCompactSpace,
    coord_isOpenEmbedding.isEmbedding.t2Space,
    coord_isOpenEmbedding.isEmbedding.metrizableSpace,
    continuous_left, ⟨g0, not_continuous_right⟩, not_continuous_inv⟩

end OMA.S_mo_235694_c2

theorem OMA.solution : type_of% @OMA.S_mo_235694_c2.main := OMA.S_mo_235694_c2.main_proof
