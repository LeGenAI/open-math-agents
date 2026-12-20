import OMAStatements.S_mo_189050

open Filter Topology

namespace Sol

/-- Along a line through the origin on which `f₁ f₂` vanishes, the derivative
direction `L v` lies on a coordinate axis. -/
theorem key (f : ℂ × ℂ → ℂ × ℂ) (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hf0 : f 0 = 0)
    (hL : HasFDerivAt f L 0) (v : ℂ × ℂ)
    (hv : ∀ᶠ t : ℂ in 𝓝 0, (f (t • v)).1 * (f (t • v)).2 = 0) :
    (L v).1 * (L v).2 = 0 := by
  have hs : Tendsto (fun t : ℂ => t⁻¹ • f (t • v)) (𝓝[≠] 0) (𝓝 (L v)) := by
    refine ((hL.hasLineDerivAt v).tendsto_slope_zero).congr fun t => ?_
    simp [hf0]
  have h1 : Tendsto (fun t : ℂ => (t⁻¹ • f (t • v)).1 * (t⁻¹ • f (t • v)).2) (𝓝[≠] 0)
      (𝓝 ((L v).1 * (L v).2)) :=
    hs.fst_nhds.mul hs.snd_nhds
  have h2 : ∀ᶠ t : ℂ in 𝓝[≠] 0, (t⁻¹ • f (t • v)).1 * (t⁻¹ • f (t • v)).2 = 0 := by
    filter_upwards [hv.filter_mono nhdsWithin_le_nhds] with t ht
    have e : (t⁻¹ • f (t • v)).1 * (t⁻¹ • f (t • v)).2
        = t⁻¹ * t⁻¹ * ((f (t • v)).1 * (f (t • v)).2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, ht, mul_zero]
  have h3 : Tendsto (fun t : ℂ => (t⁻¹ • f (t • v)).1 * (t⁻¹ • f (t • v)).2) (𝓝[≠] 0)
      (𝓝 0) :=
    tendsto_const_nhds.congr' (h2.mono fun t ht => ht.symm)
  exact tendsto_nhds_unique h1 h3

/-- The final linear algebra: the images of `e₁`, `e₂`, `e₁ + e₂` all lie on the axes,
so the image of the map misses `(1, 1)`. -/
theorem alg (a1 a2 b1 b2 x y : ℂ) (ha : a1 * a2 = 0) (hb : b1 * b2 = 0)
    (hc : (a1 + b1) * (a2 + b2) = 0) (h1 : x * a1 + y * b1 = 1)
    (h2 : x * a2 + y * b2 = 1) : False := by
  have hcross : a1 * b2 + b1 * a2 = 0 := by linear_combination hc - ha - hb
  rcases mul_eq_zero.1 ha with ha' | ha'
  · rcases mul_eq_zero.1 hb with hb' | hb'
    · simp [ha', hb'] at h1
    · have h3 : b1 * a2 = 0 := by linear_combination hcross - b2 * ha'
      rcases mul_eq_zero.1 h3 with h | h
      · simp [ha', h] at h1
      · simp [h, hb'] at h2
  · rcases mul_eq_zero.1 hb with hb' | hb'
    · have h3 : a1 * b2 = 0 := by linear_combination hcross - a2 * hb'
      rcases mul_eq_zero.1 h3 with h | h
      · simp [h, hb'] at h1
      · simp [ha', h] at h2
    · simp [ha', hb'] at h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_189050.main := by
  rintro ⟨f, L, hf0, hL, hsurj, hev⟩
  have line : ∀ v : ℂ × ℂ, (∀ t : ℂ, OMA.S_mo_189050.boundary (t • v)) →
      (L v).1 * (L v).2 = 0 := by
    intro v hb
    apply Sol.key f L hf0 hL v
    have hcont : Continuous fun t : ℂ => t • v := by fun_prop
    have hc : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
      hcont.tendsto' 0 0 (by simp)
    filter_upwards [hc.eventually hev] with t ht
    exact ht (hb t)
  have hA := line (1, 0) (fun t => by simp [OMA.S_mo_189050.boundary])
  have hB := line (0, 1) (fun t => by simp [OMA.S_mo_189050.boundary])
  have hC := line (1, 1) (fun t => by simp [OMA.S_mo_189050.boundary])
  have hsum : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsum, Prod.fst_add, Prod.snd_add] at hC
  obtain ⟨p, hp⟩ := hsurj (1, 1)
  have hp' : p = p.1 • ((1 : ℂ), (0 : ℂ)) + p.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have hdec : L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
    conv_lhs => rw [hp']
    rw [map_add, map_smul, map_smul]
  rw [hdec] at hp
  have h1 : p.1 * (L (1, 0)).1 + p.2 * (L (0, 1)).1 = 1 := by
    simpa using congrArg Prod.fst hp
  have h2 : p.1 * (L (1, 0)).2 + p.2 * (L (0, 1)).2 = 1 := by
    simpa using congrArg Prod.snd hp
  exact Sol.alg (L (1, 0)).1 (L (1, 0)).2 (L (0, 1)).1 (L (0, 1)).2 p.1 p.2 hA hB hC h1 h2
