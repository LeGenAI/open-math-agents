import OMAStatements.S_mo_336044

namespace Sol
open Lean.Grind

theorem ne_zero_of_mul_eq_one {K : Type} [Field K] {a b : K} (h : a * b = 1) : a ≠ 0 := by
  intro ha
  rw [ha, Semiring.zero_mul] at h
  exact Field.zero_ne_one h

theorem inv_of_mul_eq_one {K : Type} [Field K] {a b : K} (h : a * b = 1) : b = a⁻¹ := by
  apply Field.eq_inv_of_mul_eq_one
  rw [CommSemiring.mul_comm]
  exact h

end Sol

open Lean.Grind in
theorem OMA.solution : type_of% @OMA.S_mo_336044.main := by
  refine ⟨?_, ?_⟩
  · intro R S K _ _ _ u v
    constructor
    · intro x x' y y' hxx hyy
      have hx : u.r x * u.r x' = 1 := by rw [← u.mul, hxx, u.one]
      have hy : v.r y * v.r y' = 1 := by rw [← v.mul, hyy, v.one]
      have hy0 : v.r y ≠ 0 := Sol.ne_zero_of_mul_eq_one hy
      have hx' : u.r x' = (u.r x)⁻¹ := Sol.inv_of_mul_eq_one hx
      have hy' : v.r y' = (v.r y)⁻¹ := Sol.inv_of_mul_eq_one hy
      constructor
      · intro h
        have h1 : u.r x = v.r y := (Field.eq_inv_of_mul_eq_one h).trans (Field.inv_inv _)
        exact ⟨h1, by rw [hx', hy', h1]⟩
      · rintro ⟨h1, -⟩
        rw [h1]
        exact Field.mul_inv_cancel hy0
    · intro t ht
      obtain ⟨x, x', hxx, hxt⟩ := u.lift t ht
      refine ⟨x, x', 1, 1, hxx, Semiring.mul_one _, ?_⟩
      rw [hxt, v.one, Field.inv_one, Semiring.mul_one]
  · intro A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ _ _ _ _ _ _ a a' b₀ b₁ b₂ c₀ c₁ i j k p q r
      hk0 hrj hja hb2 hqb0 hc1 hqsub hb1sub hb1b0 hp hqi hjinj hb2ex hc1ex x hx
    have h1 : b₂ (j x) = 0 := by rw [hb2, hx, hk0]
    obtain ⟨t, ht⟩ := hb2ex (j x) h1
    have h2 : c₁ (q t) = 0 := by rw [hc1, ht, hrj]
    obtain ⟨w, hw⟩ := hc1ex (q t) h2
    obtain ⟨y0, hy0⟩ := hp w
    have h3 : q (b₀ y0) = q t := by rw [hqb0, hy0, hw]
    have h4 : q (t - b₀ y0) = 0 := by rw [hqsub, h3, AddCommGroup.sub_self]
    obtain ⟨s, hs⟩ := hqi _ h4
    refine ⟨s, hjinj _ _ ?_⟩
    rw [hja, hs, hb1sub, hb1b0, ht]
    exact AddCommGroup.sub_eq_iff.mpr (AddCommMonoid.add_zero _).symm
