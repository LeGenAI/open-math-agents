import OMAStatements.S_mo_266307

namespace Sol

open OMA.S_mo_266307

theorem mem_chart {K : Type} [Field K] (D E F : Poly K) (u v x y : K) :
    (u, v, x, y) ∈ chart D E F ↔ (u ≠ 0 ∧ disc D E F u v ≠ 0 ∧
      x^2 - u*y^2 + 2*valAt D u v*x + 2*valAt E u v*y + valAt F u v = 0) := Iff.rfl

theorem mem_source {K : Type} [Field K] (D E F : Poly K) (s v t : K) :
    (s, v, t) ∈ source D E F ↔ (s ≠ 0 ∧ disc D E F (s^2) v ≠ 0 ∧ t ≠ 0) := Iff.rfl

theorem param_eq {K : Type} [Field K] (D E F : Poly K) (s v t : K) :
    parametrization D E F (s, v, t) =
      (s^2, v, (t + disc D E F (s^2) v / s^2 / t)/2 - valAt D (s^2) v,
        (t - disc D E F (s^2) v / s^2 / t)/(2*s) + valAt E (s^2) v / s^2) := rfl

theorem alg_sub {K : Type} [Field K] [CharZero K] (s t a b c w : K) (hs : s ≠ 0) (ht : t ≠ 0)
    (hw : w = (s^2 * (a^2 - c) - b^2) / s^2 / t) :
    ((t + w)/2 - a)^2 - s^2 * ((t - w)/(2*s) + b/s^2)^2 + 2*a*((t + w)/2 - a)
      + 2*b*((t - w)/(2*s) + b/s^2) + c = 0 := by
  subst hw
  field_simp
  ring

theorem alg_sup {K : Type} [Field K] [CharZero K] (s x y a b c d t : K) (hs : s ≠ 0)
    (heq : x^2 - s^2*y^2 + 2*a*x + 2*b*y + c = 0)
    (hdd : d = s^2 * (a^2 - c) - b^2) (hd : d ≠ 0) (ht : t = x + a + s * (y - b / s^2)) :
    t ≠ 0 ∧ (t + d / s^2 / t)/2 - a = x ∧ (t - d / s^2 / t)/(2*s) + b/s^2 = y := by
  have hc : c = s^2*y^2 - x^2 - 2*a*x - 2*b*y := by linear_combination heq
  subst hc
  subst hdd
  subst ht
  have hXY : (x + a + s * (y - b / s^2)) * (x + a - s * (y - b / s^2))
      = (s^2 * (a^2 - (s^2*y^2 - x^2 - 2*a*x - 2*b*y)) - b^2) / s^2 := by
    field_simp
    ring
  have ht0 : x + a + s * (y - b / s^2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hXY
    exact hd ((div_eq_zero_iff.mp hXY.symm).resolve_right (pow_ne_zero 2 hs))
  have hw : (s^2 * (a^2 - (s^2*y^2 - x^2 - 2*a*x - 2*b*y)) - b^2) / s^2
      / (x + a + s * (y - b / s^2)) = x + a - s * (y - b / s^2) := by
    rw [← hXY, mul_div_cancel_left₀ _ ht0]
  refine ⟨ht0, ?_, ?_⟩
  · rw [hw]
    ring
  · rw [hw, show x + a + s * (y - b / s^2) - (x + a - s * (y - b / s^2))
        = (2 * s) * (y - b / s^2) by ring,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hs)]
    ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_266307.main := by
  intro K _ _ _ D E F hex
  have hsub : ∀ q ∈ OMA.S_mo_266307.source D E F,
      OMA.S_mo_266307.parametrization D E F q ∈ OMA.S_mo_266307.chart D E F := by
    intro q hq
    obtain ⟨s, v, t⟩ := q
    obtain ⟨hs, hd, ht⟩ := (Sol.mem_source D E F s v t).mp hq
    rw [Sol.param_eq, Sol.mem_chart]
    refine ⟨pow_ne_zero 2 hs, hd, ?_⟩
    exact Sol.alg_sub s t (OMA.S_mo_266307.valAt D (s^2) v) (OMA.S_mo_266307.valAt E (s^2) v)
      (OMA.S_mo_266307.valAt F (s^2) v) (OMA.S_mo_266307.disc D E F (s^2) v / s^2 / t) hs ht rfl
  have hsup : ∀ q ∈ OMA.S_mo_266307.chart D E F,
      q ∈ OMA.S_mo_266307.parametrization D E F '' OMA.S_mo_266307.source D E F := by
    intro q hq
    obtain ⟨u, v, x, y⟩ := q
    obtain ⟨hu, hd, heq⟩ := (Sol.mem_chart D E F u v x y).mp hq
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
    have hs : s ≠ 0 := by
      rintro rfl
      exact hu (by ring)
    obtain ⟨ht0, hx, hy⟩ := Sol.alg_sup s x y (OMA.S_mo_266307.valAt D (s^2) v)
      (OMA.S_mo_266307.valAt E (s^2) v) (OMA.S_mo_266307.valAt F (s^2) v)
      (OMA.S_mo_266307.disc D E F (s^2) v) _ hs heq rfl hd rfl
    refine ⟨(s, v, x + OMA.S_mo_266307.valAt D (s^2) v
      + s * (y - OMA.S_mo_266307.valAt E (s^2) v / s^2)),
      (Sol.mem_source D E F _ _ _).mpr ⟨hs, hd, ht0⟩, ?_⟩
    rw [Sol.param_eq]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext hx hy))
  refine ⟨Set.Subset.antisymm ?_ (fun q hq => hsup q hq), ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hsub q hq
  · obtain ⟨u, v, hu, hd⟩ := hex
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
    have hs : s ≠ 0 := by
      rintro rfl
      exact hu (by ring)
    exact ⟨_, hsub (s, v, 1) ((Sol.mem_source D E F s v 1).mpr ⟨hs, hd, one_ne_zero⟩)⟩
