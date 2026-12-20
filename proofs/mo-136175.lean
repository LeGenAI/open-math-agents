import OMAStatements.S_mo_136175

namespace Sol

theorem inj_of_exact_zero {K V Y : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] (r : V →ₗ[K] Y)
    (h : Function.Exact (0 : K →ₗ[K] V) r) : Function.Injective r := by
  intro a b hab
  have h1 : r (a - b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ := (h (a - b)).1 h1
  have h2 : a - b = 0 := by
    rw [← hc]
    rfl
  exact sub_eq_zero.mp h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_136175.main := by
  refine ⟨?_, ?_⟩
  · intro k _ x y
    constructor
    · rintro ⟨u, z, h, hz, hu⟩
      subst hz
      subst hu
      have hxy : x * y = 0 := by simpa using h
      exact mul_eq_zero.mp hxy
    · intro h
      refine ⟨0, 0, ?_, rfl, rfl⟩
      rcases h with h | h <;> simp [h]
  · intro K V W _ _ _ _ _ q F G r δ h1 h2 h3 h4 hF hG
    have rinj : Function.Injective r := Sol.inj_of_exact_zero r h1
    have dinj : Function.Injective δ := Sol.inj_of_exact_zero δ h3
    have hFv : ∀ v, F v = v := fun v => rinj (hF v)
    have hGu : ∀ u, G u = u := fun u => dinj (hG u)
    obtain ⟨v, hv⟩ := (h2 (1, 1)).1 (by simp)
    obtain ⟨u, hu⟩ := (h4 1).1 (by simp)
    have hv0 : v ≠ 0 := by
      intro hv0
      rw [hv0, map_zero] at hv
      have h5 := congrArg Prod.fst hv
      simp at h5
    have hu0 : u ≠ 0 := by
      intro hu0
      rw [hu0, map_zero] at hu
      exact zero_ne_one hu
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hA, hB⟩ := hw
      have e1 := hA 0 v hv0 (by rw [hFv, zpow_zero, one_smul])
      have e2 := hB 0 u hu0 (by rw [hGu, zpow_zero, one_smul])
      omega
    · intro w hw
      obtain ⟨hA, hB⟩ := hw
      have e1 := hA 2 u hu0 (by rw [LinearMap.smul_apply, hGu])
      have e2 := hB (-2) v hv0 (by rw [LinearMap.smul_apply, hFv])
      omega
