import OMAStatements.S_mo_247389
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

namespace Sol

open IsLocalRing

theorem part1 (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) :
    IsArtinianRing (R ⧸ (maximalIdeal R) ^ (n + 1)) ∧
      IsLocalRing (R ⧸ (maximalIdeal R) ^ (n + 1)) := by
  have hne : (maximalIdeal R) ^ (n + 1) ≠ ⊤ := by
    intro h
    apply (maximalIdeal.isMaximal R).ne_top
    rw [eq_top_iff, ← h]
    exact Ideal.pow_le_self (Nat.succ_ne_zero n)
  have hnt : Nontrivial (R ⧸ (maximalIdeal R) ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hloc : IsLocalRing (R ⧸ (maximalIdeal R) ^ (n + 1)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine ⟨?_, hloc⟩
  rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
  refine ⟨n + 1, ?_⟩
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk ((maximalIdeal R) ^ (n + 1)))
    Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.zero_eq_bot]
  exact (Ideal.map_eq_bot_iff_le_ker _).mpr Ideal.mk_ker.ge

theorem part2 (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    ∃ n, (maximalIdeal A) ^ (n + 1) = ⊥ := by
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp ‹_›
  refine ⟨n, ?_⟩
  rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]

theorem part3 (k R A : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [CommRing A] [Algebra k A] [IsLocalRing A] (n : ℕ)
    (hA : (maximalIdeal A) ^ (n + 1) = ⊥) (f : R →ₐ[k] A) :
    Ideal.map f (maximalIdeal R) ≤ maximalIdeal A ↔
      ∃! g : (R ⧸ (maximalIdeal R) ^ (n + 1)) →ₐ[k] A,
        g.comp (Ideal.Quotient.mkₐ k ((maximalIdeal R) ^ (n + 1))) = f := by
  constructor
  · intro hf
    have hker : ∀ a : R, a ∈ (maximalIdeal R) ^ (n + 1) → f a = 0 := by
      intro a ha
      have h1 : f a ∈ Ideal.map f ((maximalIdeal R) ^ (n + 1)) := Ideal.mem_map_of_mem f ha
      rw [Ideal.map_pow] at h1
      have h2 : (Ideal.map f (maximalIdeal R)) ^ (n + 1) ≤ (maximalIdeal A) ^ (n + 1) :=
        Ideal.pow_right_mono hf (n + 1)
      have h3 := h2 h1
      rw [hA] at h3
      exact Ideal.mem_bot.mp h3
    refine ⟨Ideal.Quotient.liftₐ _ f hker, Ideal.Quotient.liftₐ_comp _ f hker, ?_⟩
    intro g' hg'
    apply Ideal.Quotient.algHom_ext k
    rw [hg', Ideal.Quotient.liftₐ_comp]
  · rintro ⟨g, hg, -⟩
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    have hmem : x ^ (n + 1) ∈ (maximalIdeal R) ^ (n + 1) := Ideal.pow_mem_pow hx (n + 1)
    have hq : Ideal.Quotient.mkₐ k ((maximalIdeal R) ^ (n + 1)) (x ^ (n + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have h0 : f (x ^ (n + 1)) = 0 := by
      rw [← AlgHom.congr_fun hg (x ^ (n + 1)), AlgHom.comp_apply, hq, map_zero]
    have h1 : (f x) ^ (n + 1) = 0 := (map_pow f x (n + 1)).symm.trans h0
    have h2 : (f x) ^ (n + 1) ∈ maximalIdeal A := by
      rw [h1]
      exact Ideal.zero_mem _
    exact (maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem (n + 1) h2

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨fun n => Sol.part1 R n, fun A _ _ _ => Sol.part2 A, ?_, ?_⟩
  · intro A _ _ _ n hA f
    exact Sol.part3 k R A n hA f
  · intro A B _ _ _ _ u n m h g
    exact AlgHom.ext fun _ => rfl
