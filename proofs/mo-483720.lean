import OMAStatements.S_mo_483720

namespace ResolventVariationalProof

open OMA.S_mo_483720
open scoped InnerProductSpace

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem energy_ge_norm_sq (H : E →ₗ.[ℂ] E)
    (hnonneg : ∀ x : H.domain, 0 ≤ (inner ℂ (x : E) (H x)).re)
    (x : H.domain) : ‖(x : E)‖ ^ 2 ≤ (inner ℂ (x : E) ((x : E) + H x)).re := by
  have hself : (inner ℂ (x : E) (x : E)).re = ‖(x : E)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (x : E)
  rw [inner_add_right (𝕜 := ℂ), Complex.add_re, hself]
  exact le_add_of_nonneg_right (hnonneg x)

private theorem shifted_inner_symm (H : E →ₗ.[ℂ] E)
    (hsymm : ∀ x y : H.domain, inner ℂ (H x) (y : E) = inner ℂ (x : E) (H y))
    (x z : H.domain) :
    inner ℂ (x : E) ((z : E) + H z) = inner ℂ ((x : E) + H x) (z : E) := by
  rw [inner_add_right (𝕜 := ℂ), inner_add_left (𝕜 := ℂ), hsymm x z]

private theorem resolvent_inner_pos (H : E →ₗ.[ℂ] E)
    (hnonneg : ∀ x : H.domain, 0 ≤ (inner ℂ (x : E) (H x)).re) (B : E →L[ℂ] E)
    (hB : ∀ v : E, ∃ hv : B v ∈ H.domain, B v + H ⟨B v, hv⟩ = v)
    {v : E} (hv : v ≠ 0) : 0 < (inner ℂ (B v) v).re := by
  obtain ⟨hdom, hsolve⟩ := hB v
  let b : H.domain := ⟨B v, hdom⟩
  have hb : (b : E) + H b = v := hsolve
  have hbne : (b : E) ≠ 0 := by
    intro hzero
    have hbzero : b = 0 := Subtype.ext hzero
    rw [hbzero, Submodule.coe_zero, H.map_zero, add_zero] at hb
    exact hv hb.symm
  have henergy := energy_ge_norm_sq H hnonneg b
  rw [hb] at henergy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hbne) 2) henergy

private theorem inner_project_left (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (x : E) (y : K) : inner ℂ (K.starProjection x) (y : E) = inner ℂ x (y : E) := by
  rw [K.inner_starProjection_left_eq_right x (y : E), K.starProjection_mem_subspace_eq_self y]

end

theorem main_proof : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →ₗ.[ℂ] E), Dense (H.domain : Set E) →
    (∀ x y : H.domain, inner ℂ (H x) (y : E) = inner ℂ (x : E) (H y)) →
    (∀ x : H.domain, 0 ≤ (inner ℂ (x : E) (H x)).re) →
    (∀ v : E, ∃ x : H.domain, (x : E) + H x = v) →
    ∀ (B : E →L[ℂ] E), (∀ v : E, ∃ hv : B v ∈ H.domain, B v + H ⟨B v, hv⟩ = v) →
    ∀ (K : Submodule ℂ E) [FiniteDimensional ℂ K],
    ∀ u ∈ K, ∃ y ∈ K,
      (∀ y' ∈ K, K.starProjection (B y') = u → y' = y) ∧
      K.starProjection (B y) = u ∧
      (∃ x : H.domain, K.starProjection (x : E) = u ∧
        (inner ℂ (x : E) ((x : E) + H x)).re = (inner ℂ u y).re) ∧
      (∀ x : H.domain, K.starProjection (x : E) = u →
        (inner ℂ u y).re ≤ (inner ℂ (x : E) ((x : E) + H x)).re) := by
  intro E _ _ _ H _hdense hsymm hnonneg _hsurj B hB K _ u hu
  let T : K →ₗ[ℂ] K :=
    K.orthogonalProjectionOnto.toLinearMap.comp (B.toLinearMap.comp K.subtype)
  have hT (v : K) : (T v : E) = K.starProjection (B (v : E)) := rfl
  have hinj : Function.Injective T := by
    refine (LinearMap.ker_eq_bot (f := T)).mp ((LinearMap.ker_eq_bot' (f := T)).mpr ?_)
    intro v hv
    have hproj : K.starProjection (B (v : E)) = 0 := by
      rw [← hT v]
      exact congrArg (fun w : K => (w : E)) hv
    apply Subtype.ext
    change (v : E) = 0
    by_contra hvne
    have hpos := resolvent_inner_pos H hnonneg B hB hvne
    rw [← inner_project_left K (B (v : E)) v, hproj, inner_zero_left, Complex.zero_re] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hsurj : Function.Surjective T := LinearMap.surjective_of_injective hinj
  obtain ⟨y, hy⟩ := hsurj ⟨u, hu⟩
  have hyP : K.starProjection (B (y : E)) = u := by rw [← hT y, hy]
  obtain ⟨hdom, hsolve⟩ := hB (y : E)
  let b : H.domain := ⟨B (y : E), hdom⟩
  have hbA : (b : E) + H b = (y : E) := hsolve
  have hbP : K.starProjection (b : E) = u := hyP
  have hbValue : (inner ℂ (b : E) ((b : E) + H b)).re = (inner ℂ u (y : E)).re := by
    rw [hbA, ← inner_project_left K (b : E) y, hbP]
  refine ⟨(y : E), y.property, ?_, hyP, ⟨b, hbP, hbValue⟩, ?_⟩
  · intro y' hy' hy'P
    let v : K := ⟨y', hy'⟩
    have hv : T v = T y := by
      apply Subtype.ext
      change (T v : E) = (T y : E)
      rw [hT v, hT y, hyP]
      exact hy'P
    exact congrArg (fun w : K => (w : E)) (hinj hv)
  · intro x hx
    let z : H.domain := x - b
    have hzP : K.starProjection (z : E) = 0 := by
      change K.starProjection ((x : E) - (b : E)) = 0
      rw [ContinuousLinearMap.map_sub K.starProjection, hx, hbP, sub_self]
    have hzy : inner ℂ (z : E) (y : E) = 0 := by
      rw [← inner_project_left K (z : E) y, hzP, inner_zero_left]
    have hcross_left : inner ℂ (z : E) ((b : E) + H b) = 0 := by
      rw [hbA]
      exact hzy
    have hcross_right : inner ℂ (b : E) ((z : E) + H z) = 0 := by
      rw [shifted_inner_symm H hsymm b z, hbA]
      exact (inner_eq_zero_symm (𝕜 := ℂ)).mp hzy
    have hsplit : x = z + b := (sub_add_cancel x b).symm
    have hsplitE : (x : E) = (z : E) + (b : E) :=
      congrArg (fun w : H.domain => (w : E)) hsplit
    have hsplitA : (x : E) + H x = ((z : E) + H z) + ((b : E) + H b) := calc
      _ = ((z + b : H.domain) : E) + H (z + b) :=
        congrArg (fun w : H.domain => (w : E) + H w) hsplit
      _ = _ := by
        rw [Submodule.coe_add, H.map_add]
        exact add_add_add_comm _ _ _ _
    have henergy : (inner ℂ (x : E) ((x : E) + H x)).re =
        (inner ℂ (z : E) ((z : E) + H z)).re + (inner ℂ (b : E) ((b : E) + H b)).re := by
      rw [hsplitA, hsplitE, inner_add_left (𝕜 := ℂ)]
      rw [inner_add_right (𝕜 := ℂ) (z : E) ((z : E) + H z) ((b : E) + H b),
        inner_add_right (𝕜 := ℂ) (b : E) ((z : E) + H z) ((b : E) + H b),
        hcross_left, hcross_right]
      simp only [add_zero, zero_add, Complex.add_re]
    rw [henergy, hbValue]
    exact le_add_of_nonneg_left (le_trans (sq_nonneg _) (energy_ge_norm_sq H hnonneg z))

end ResolventVariationalProof

theorem OMA.solution : type_of% @OMA.S_mo_483720.main := ResolventVariationalProof.main_proof
