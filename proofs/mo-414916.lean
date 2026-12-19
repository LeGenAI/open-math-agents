import OMAStatements.S_mo_414916

namespace Sol

open OMA.S_mo_414916

/-- Integer combinations of `1` and `τ` lie in the lattice. -/
theorem int_mem_lattice (τ : ℂ) (n m : ℤ) : ((n : ℂ) + (m : ℂ) * τ) ∈ lattice τ := by
  have h1 : (1 : ℂ) ∈ lattice τ := AddSubgroup.subset_closure (Set.mem_insert _ _)
  have h2 : τ ∈ lattice τ :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have a1 : (n : ℂ) ∈ lattice τ := by
    have := zsmul_mem h1 n
    simpa [zsmul_eq_mul] using this
  have a2 : (m : ℂ) * τ ∈ lattice τ := by
    have := zsmul_mem h2 m
    simpa [zsmul_eq_mul] using this
  exact add_mem a1 a2

/-- Real coordinates with respect to the basis `1, τ` of `ℂ` over `ℝ`. -/
theorem exists_coords (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    ∃ a b : ℝ, z = (a : ℂ) + (b : ℂ) * τ := by
  refine ⟨z.re - z.im / τ.im * τ.re, z.im / τ.im, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      add_zero, zero_add]
    rw [div_mul_cancel₀ _ hτ.ne']

/-- Every point of the torus has a representative in the fundamental parallelogram. -/
theorem mk_mem_fund (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    ∃ p ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1),
      (QuotientAddGroup.mk z : Torus τ) = QuotientAddGroup.mk ((p.1 : ℂ) + (p.2 : ℂ) * τ) := by
  obtain ⟨a, b, rfl⟩ := exists_coords τ hτ z
  refine ⟨(Int.fract a, Int.fract b), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  rw [QuotientAddGroup.eq_iff_sub_mem]
  convert int_mem_lattice τ ⌊a⌋ ⌊b⌋ using 1
  simp only [Int.fract]
  push_cast
  ring

/-- The lift of a holomorphic function on the torus has bounded range. -/
theorem bounded_range (τ : ℂ) (hτ : 0 < τ.im) (f : Torus τ → ℂ) (hf : IsHol τ f) :
    Bornology.IsBounded (Set.range (fun z : ℂ => f (QuotientAddGroup.mk z))) := by
  have hf' : Differentiable ℂ (fun z : ℂ => f (QuotientAddGroup.mk z)) := hf
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * τ
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK : IsCompact (φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hφ
  have hgK : IsCompact ((fun z : ℂ => f (QuotientAddGroup.mk z)) ''
      (φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) := hK.image hf'.continuous
  refine hgK.isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, hp, hpz⟩ := mk_mem_fund τ hτ z
  refine ⟨φ p, ⟨p, hp, rfl⟩, ?_⟩
  show f (QuotientAddGroup.mk ((p.1 : ℂ) + (p.2 : ℂ) * τ)) = f (QuotientAddGroup.mk z)
  rw [hpz]

/-- Liouville: every holomorphic function on the torus is constant. -/
theorem hol_const (τ : ℂ) (hτ : 0 < τ.im) (f : Torus τ → ℂ) (hf : IsHol τ f) (x : Torus τ) :
    f x = f 0 := by
  have hf' : Differentiable ℂ (fun z : ℂ => f (QuotientAddGroup.mk z)) := hf
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := hf'.apply_eq_apply_of_bounded (bounded_range τ hτ f hf) z 0
  simpa using h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  refine ⟨⟨fun _ => 0, show Differentiable ℂ (fun _ : ℂ => (0 : ℂ)) from differentiable_const _,
    ?_⟩, ?_⟩
  · intro g hg hg0
    refine ⟨fun _ => 0, show Differentiable ℂ (fun _ : ℂ => (0 : ℂ)) from differentiable_const _,
      ?_⟩
    funext x
    rw [Sol.hol_const τ hτ g hg x, hg0]
    simp
  · rintro ⟨F, hF, -, hd⟩
    apply hd
    have hc : (fun z : ℂ => F (QuotientAddGroup.mk z)) = fun _ => F 0 := by
      funext z
      exact Sol.hol_const τ hτ F hF _
    rw [hc]
    simp [deriv_const]
