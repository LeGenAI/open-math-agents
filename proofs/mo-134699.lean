import OMAStatements.S_mo_134699

namespace Sol

open OMA.S_mo_134699

variable {K ι : Type} [Field K] [Fintype ι]

theorem three_term {x d : ι → K} {P : ι → ι → K} (hP : equations x d P) (k i j : ι) :
    x k * P i j = x i * P k j - x j * P k i := by
  obtain ⟨_, h2, h3, _⟩ := hP
  linear_combination h3 i j k - x i * h2 j k + x j * h2 i k

theorem eq_wedge {x d : ι → K} {P : ι → ι → K} (k : ι) (hk : x k ≠ 0)
    (hP : equations x d P) :
    tangent d (fun j => P k j / x k) ∧ P = wedge x (fun j => P k j / x k) := by
  refine ⟨?_, ?_⟩
  · show ∑ j, d j * (P k j / x k) = 0
    have h4 : ∑ j, d j * P k j = 0 := hP.2.2.2 k
    have e : ∑ j, d j * (P k j / x k) = (x k)⁻¹ * ∑ j, d j * P k j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, h4, mul_zero]
  · funext i j
    have h := three_term hP k i j
    show P i j = x i * (P k j / x k) - x j * (P k i / x k)
    rw [show x i * (P k j / x k) - x j * (P k i / x k) =
        (x i * P k j - x j * P k i) / x k by ring, eq_div_iff hk]
    linear_combination h

theorem wedge_eq {x d v : ι → K} (hx : tangent d x) (hv : tangent d v) :
    equations x d (wedge x v) := by
  have hx' : ∑ j, d j * x j = 0 := hx
  have hv' : ∑ j, d j * v j = 0 := hv
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_, fun i => ?_⟩
  · show x i * v i - x i * v i = 0
    ring
  · show x i * v j - x j * v i = -(x j * v i - x i * v j)
    ring
  · show x i * (x j * v k - x k * v j) - x j * (x i * v k - x k * v i) +
        x k * (x i * v j - x j * v i) = 0
    ring
  · show ∑ j, d j * (x i * v j - x j * v i) = 0
    have e : ∑ j, d j * (x i * v j - x j * v i) =
        x i * ∑ j, d j * v j - v i * ∑ j, d j * x j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, hv', hx']
    ring

theorem wedge_inj {x : ι → K} (k : ι) (hk : x k ≠ 0) (v u : ι → K) :
    wedge x v = wedge x u ↔ ∃ r : K, ∀ j, v j = u j + r * x j := by
  constructor
  · intro h
    refine ⟨(v k - u k) / x k, fun j => ?_⟩
    have e : x k * v j - x j * v k = x k * u j - x j * u k :=
      congrFun (congrFun h k) j
    have e2 : (v k - u k) / x k * x j = v j - u j := by
      rw [div_mul_eq_mul_div, div_eq_iff hk]
      linear_combination -e
    rw [e2]
    ring
  · rintro ⟨r, hr⟩
    funext i j
    show x i * v j - x j * v i = x i * u j - x j * u i
    rw [hr i, hr j]
    ring

theorem chart_props {x d : ι → K} {P : ι → ι → K} (k : ι) (hk : x k ≠ 0)
    (hP : equations x d P) :
    tangent d (chart x P k) ∧ chart x P k k = 0 ∧
      (∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i)) ∧
      (∀ i j, x i ≠ 0 → chart x P i j =
        x k * (x i * chart x P k j - x j * chart x P k i) / x i ^ 2) := by
  have key : ∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i) := by
    intro i j
    have h := three_term hP k i j
    show P i j = x k * (x i * (P k j / x k ^ 2) - x j * (P k i / x k ^ 2))
    rw [show x k * (x i * (P k j / x k ^ 2) - x j * (P k i / x k ^ 2)) =
        (x i * P k j - x j * P k i) * x k / x k ^ 2 by ring,
      eq_div_iff (pow_ne_zero 2 hk)]
    linear_combination x k * h
  refine ⟨?_, ?_, key, ?_⟩
  · show ∑ j, d j * (P k j / x k ^ 2) = 0
    have h4 : ∑ j, d j * P k j = 0 := hP.2.2.2 k
    have e : ∑ j, d j * (P k j / x k ^ 2) = (x k ^ 2)⁻¹ * ∑ j, d j * P k j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, h4, mul_zero]
  · show P k k / x k ^ 2 = 0
    rw [hP.1 k, zero_div]
  · intro i j _
    show P i j / x i ^ 2 = _
    rw [← key i j]

theorem quad_add (x : ι → K) (c c' : Coeff ι K) (i j : ι) :
    quad x (c + c') i j = quad x c i j + quad x c' i j := by
  simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem quad_smul (x : ι → K) (r : K) (c : Coeff ι K) (i j : ι) :
    quad x (r • c) i j = r * quad x c i j := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem quad_zero (x : ι → K) (i j : ι) : quad x (0 : Coeff ι K) i j = 0 := by
  simp [quad]

theorem equations_zero (x d : ι → K) : equations x d (fun _ _ => (0 : K)) := by
  refine ⟨fun _ => rfl, fun _ _ => ?_, fun _ _ _ => ?_, fun _ => ?_⟩
  · simp
  · simp
  · simp

theorem equations_add {x d : ι → K} {P Q : ι → ι → K} (hP : equations x d P)
    (hQ : equations x d Q) : equations x d (fun i j => P i j + Q i j) := by
  obtain ⟨p1, p2, p3, p4⟩ := hP
  obtain ⟨q1, q2, q3, q4⟩ := hQ
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_, fun i => ?_⟩
  · show P i i + Q i i = 0
    rw [p1, q1, add_zero]
  · show P i j + Q i j = -(P j i + Q j i)
    linear_combination p2 i j + q2 i j
  · show x i * (P j k + Q j k) - x j * (P i k + Q i k) + x k * (P i j + Q i j) = 0
    linear_combination p3 i j k + q3 i j k
  · show ∑ j, d j * (P i j + Q i j) = 0
    have e : ∑ j, d j * (P i j + Q i j) = ∑ j, d j * P i j + ∑ j, d j * Q i j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, p4 i, q4 i, add_zero]

theorem equations_smul {x d : ι → K} {P : ι → ι → K} (r : K) (hP : equations x d P) :
    equations x d (fun i j => r * P i j) := by
  obtain ⟨p1, p2, p3, p4⟩ := hP
  refine ⟨fun i => ?_, fun i j => ?_, fun i j k => ?_, fun i => ?_⟩
  · show r * P i i = 0
    rw [p1, mul_zero]
  · show r * P i j = -(r * P j i)
    linear_combination r * p2 i j
  · show x i * (r * P j k) - x j * (r * P i k) + x k * (r * P i j) = 0
    linear_combination r * p3 i j k
  · show ∑ j, d j * (r * P i j) = 0
    have e : ∑ j, d j * (r * P i j) = r * ∑ j, d j * P i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, p4 i, mul_zero]

/-- The coefficient vectors whose quadrics solve every system. -/
noncomputable def solSpace (S : Type) (x d : S → ι → K) : Submodule K (Coeff ι K) where
  carrier := {c | ∀ s, equations (x s) (d s) (quad (x s) c)}
  add_mem' := by
    intro c c' hc hc' s
    have e : quad (x s) (c + c') = fun i j => quad (x s) c i j + quad (x s) c' i j := by
      funext i j
      exact quad_add _ _ _ _ _
    show equations (x s) (d s) (quad (x s) (c + c'))
    rw [e]
    exact equations_add (hc s) (hc' s)
  zero_mem' := by
    intro s
    have e : quad (x s) (0 : Coeff ι K) = fun _ _ => (0 : K) := by
      funext i j
      exact quad_zero _ _ _
    show equations (x s) (d s) (quad (x s) 0)
    rw [e]
    exact equations_zero _ _
  smul_mem' := by
    intro r c hc s
    have e : quad (x s) (r • c) = fun i j => r * quad (x s) c i j := by
      funext i j
      exact quad_smul _ _ _ _ _
    show equations (x s) (d s) (quad (x s) (r • c))
    rw [e]
    exact equations_smul r (hc s)

theorem mem_solSpace (S : Type) (x d : S → ι → K) (c : Coeff ι K) :
    c ∈ solSpace S x d ↔ ∀ s, equations (x s) (d s) (quad (x s) c) :=
  Iff.rfl

theorem part2 (S : Type) (x d : S → ι → K) :
    ∃ (n : ℕ) (gen : (Fin n → K) →ₗ[K] Coeff ι K),
      ∀ c, (∀ s, equations (x s) (d s) (quad (x s) c)) ↔ ∃ a, gen a = c := by
  let b := Module.finBasis K (solSpace S x d)
  refine ⟨_, (solSpace S x d).subtype.comp b.equivFun.symm.toLinearMap,
    fun c => ⟨fun hc => ?_, ?_⟩⟩
  · refine ⟨b.equivFun ⟨c, (mem_solSpace S x d c).2 hc⟩, ?_⟩
    simp
  · rintro ⟨a, rfl⟩
    rw [← mem_solSpace]
    exact Submodule.coe_mem (b.equivFun.symm a)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_134699.main := by
  intro K ι _ _
  refine ⟨fun x d hx k hk => ⟨fun P => ⟨fun hP => ?_, ?_⟩, Sol.wedge_inj k hk,
    fun P hP => Sol.chart_props k hk hP⟩, fun S x d => Sol.part2 S x d⟩
  · exact ⟨_, (Sol.eq_wedge k hk hP).1, (Sol.eq_wedge k hk hP).2⟩
  · rintro ⟨v, hv, rfl⟩
    exact Sol.wedge_eq hx hv
