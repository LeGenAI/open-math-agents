import OMAStatements.S_mo_353925
import Mathlib

namespace Sol

open MvPolynomial OMA.S_mo_353925

/-- In a finite-dimensional subspace `W`, finitely many members of a family of subspaces,
at most `finrank W` of them, already cut out the same intersection with `W`. -/
theorem sel {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (T : ι → Submodule K V) :
    ∀ (k : ℕ) (W : Submodule K V), FiniteDimensional K W → Module.finrank K W ≤ k →
      ∃ s : Finset ι, s.card ≤ Module.finrank K W ∧
        ∀ v ∈ W, (∀ i ∈ s, v ∈ T i) → ∀ i, v ∈ T i := by
  classical
  intro k
  induction k with
  | zero =>
    intro W hW hk
    by_cases h : ∀ i, W ≤ T i
    · exact ⟨∅, by simp, fun v hv _ i => h i hv⟩
    · push_neg at h
      obtain ⟨i₀, hi₀⟩ := h
      have hlt : W ⊓ T i₀ < W := inf_lt_left.mpr hi₀
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  | succ k ih =>
    intro W hW hk
    by_cases h : ∀ i, W ≤ T i
    · exact ⟨∅, by simp, fun v hv _ i => h i hv⟩
    · push_neg at h
      obtain ⟨i₀, hi₀⟩ := h
      have hlt : W ⊓ T i₀ < W := inf_lt_left.mpr hi₀
      have hfr := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨s, hs, hsv⟩ := ih (W ⊓ T i₀) inferInstance (by omega)
      refine ⟨insert i₀ s, ?_, ?_⟩
      · calc (insert i₀ s).card ≤ s.card + 1 := Finset.card_insert_le _ _
          _ ≤ Module.finrank K W := by omega
      · intro v hv hvs i
        have h1 : v ∈ T i₀ := hvs i₀ (Finset.mem_insert_self _ _)
        exact hsv v (Submodule.mem_inf.mpr ⟨hv, h1⟩)
          (fun j hj => hvs j (Finset.mem_insert_of_mem hj)) i

theorem eval_moment {n : ℕ} (A : Mat n) (z : Coord n → ℂ) :
    aeval z (moment A) = ∑ i, ∑ j, z (Sum.inr i) * A i j * z (Sum.inl j) := by
  simp [moment]

theorem conormal_vanish {n : ℕ} {U : Type} (Y : U → Mat n) (z : Coord n → ℂ)
    (hz : z ∈ conormal Y) : ∀ p ∈ J Y, aeval z p = 0 := by
  have hz' : ∀ u, (∑ i, ∑ j, z (Sum.inr i) * Y u i j * z (Sum.inl j)) = 0 := hz
  have hle : J Y ≤ RingHom.ker (aeval z : P n →ₐ[ℂ] ℂ) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    show moment (Y u) ∈ RingHom.ker (aeval z : P n →ₐ[ℂ] ℂ)
    rw [RingHom.mem_ker, eval_moment]
    exact hz' u
  intro p hp
  exact RingHom.mem_ker.mp (hle hp)

/-- Points of the conormal variety see exactly the radical of `J` (Nullstellensatz). -/
theorem vanish_iff {n : ℕ} {U : Type} (Y : U → Mat n) (q : P n) :
    (∀ z ∈ conormal Y, aeval z q = 0) ↔ q ∈ (J Y).radical := by
  constructor
  · intro h
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (J Y),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    apply h x
    show ∀ u, (∑ i, ∑ j, x (Sum.inr i) * Y u i j * x (Sum.inl j)) = 0
    intro u
    have hmem : moment (Y u) ∈ J Y :=
      Ideal.subset_span (s := Set.range fun u => moment (Y u)) (Set.mem_range_self u)
    have h2 := hx _ hmem
    rwa [eval_moment] at h2
  · intro hq z hz
    rw [Ideal.mem_radical_iff] at hq
    obtain ⟨m, hm⟩ := hq
    have h0 := conormal_vanish Y z hz _ hm
    rw [map_pow] at h0
    exact eq_zero_of_pow_eq_zero h0

theorem nil_iff {n : ℕ} {U : Type} (Y : U → Mat n) (q : P n) :
    IsNilpotent (proj Y q) ↔ q ∈ (J Y).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact hm
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hm

theorem reduced_iff {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n) :
    IsReduced (reduction R Y) ↔
      ∀ q ∈ (⨅ g, fixed R Y g), q ∈ (J Y).radical → q ∈ J Y := by
  have hinj : Function.Injective (reduction R Y).val := fun a b h => Subtype.ext h
  constructor
  · intro hred q hqF hqrad
    have hmem : proj Y q ∈ reduction R Y := Subalgebra.mem_map.mpr ⟨q, hqF, rfl⟩
    have hx : IsNilpotent (⟨proj Y q, hmem⟩ : reduction R Y) :=
      (IsNilpotent.map_iff hinj).mp ((nil_iff Y q).mpr hqrad)
    have hx0 := hred.eq_zero _ hx
    have h1 : proj Y q = 0 := congrArg Subtype.val hx0
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
  · intro h
    refine ⟨fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := x
    obtain ⟨q, hqF, rfl⟩ := Subalgebra.mem_map.mp hy
    have hn : IsNilpotent (proj Y q) := (IsNilpotent.map_iff hinj).mpr hx
    have hqJ := h q hqF ((nil_iff Y q).mp hn)
    apply Subtype.ext
    show proj Y q = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hqJ

theorem mainthm {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n) :
    IsReduced (reduction R Y) ↔ ∀ d : ℕ, ∃ s : Finset (G ⊕ ↥(conormal Y)),
      s.card ≤ Module.finrank ℂ (restrictTotalDegree (Coord n) ℂ d) ∧
      ∀ p : P n, p.totalDegree ≤ d → (∀ i ∈ s, p ∈ test R Y i) → p ∈ J Y := by
  rw [reduced_iff]
  constructor
  · intro h d
    obtain ⟨s, hs, hsv⟩ :=
      sel (test R Y) _ (restrictTotalDegree (Coord n) ℂ d) inferInstance le_rfl
    refine ⟨s, hs, fun p hp hps => ?_⟩
    have hall := hsv p ((mem_restrictTotalDegree _ _ _).mpr hp) hps
    apply h p
    · rw [Algebra.mem_iInf]
      intro g
      exact (Subalgebra.mem_toSubmodule _).mp (hall (Sum.inl g))
    · rw [← vanish_iff]
      intro z hz
      exact LinearMap.mem_ker.mp (hall (Sum.inr ⟨z, hz⟩))
  · intro h q hqF hqrad
    obtain ⟨s, _, hsv⟩ := h q.totalDegree
    apply hsv q le_rfl
    rintro (g | ⟨z, hz⟩) _
    · exact (Subalgebra.mem_toSubmodule _).mpr (Algebra.mem_iInf.mp hqF g)
    · exact LinearMap.mem_ker.mpr ((vanish_iff Y q).mpr hqrad z hz)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_353925.main := by
  intro n G U _ R Y
  exact Sol.mainthm R Y
