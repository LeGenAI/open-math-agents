import OMAStatements.S_mo_248241
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.LinearCombination

namespace Sol

open OMA.S_mo_248241

/-- Ring homomorphisms out of `K(t)` are determined by their values on constants and on `t`. -/
theorem rf_hom_ext {K : Type} [Field K] {L : Type} [Field L] (f g : RatFunc K →+* L)
    (hC : ∀ c : K, f (rfC K c) = g (rfC K c)) (hX : f (rfX K) = g (rfX K)) : f = g := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext
  · intro c
    exact hC c
  · exact hX

theorem rfX_ne_C {K : Type} [Field K] (c : K) : rfX K ≠ RatFunc.C c := by
  intro h
  apply Polynomial.X_ne_C c
  apply RatFunc.algebraMap_injective K
  rw [RatFunc.algebraMap_C]
  exact h

theorem transc_X {K : Type} [Field K] : Transcendental K (rfX K) :=
  RatFunc.transcendental_of_ne_C (rfX K) (fun ⟨c, hc⟩ => rfX_ne_C c hc)

theorem transc_negInvX {K : Type} [Field K] : Transcendental K (-(rfX K)⁻¹) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  apply rfX_ne_C (-c⁻¹)
  have h1 : rfX K = -(-(rfX K)⁻¹)⁻¹ := by rw [inv_neg, inv_inv, neg_neg]
  rw [h1, hc, map_neg, map_inv₀]

/-- Evaluation with conjugated coefficients at a transcendental element is injective. -/
theorem twist_inj {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) :
    Function.Injective (Polynomial.eval₂RingHom ((rfC K).comp conj) y) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [Polynomial.coe_eval₂RingHom] at hp
  have h1 : Polynomial.aeval y (p.map conj) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  have h2 : p.map conj = 0 := by
    by_contra hne
    exact hy ⟨_, hne, h1⟩
  exact (Polynomial.map_eq_zero conj).mp h2

/-- The semilinear map of `K(t)` acting by `conj` on constants and sending `t` to `y`. -/
noncomputable def twist {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom ((rfC K).comp conj) y)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (twist_inj conj y hy))

theorem twist_alg {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) (p : Polynomial K) :
    twist conj y hy (algebraMap (Polynomial K) (RatFunc K) p) =
      Polynomial.eval₂ ((rfC K).comp conj) y p := by
  unfold twist
  rw [RatFunc.liftRingHom_algebraMap, Polynomial.coe_eval₂RingHom]

theorem twist_C {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) (c : K) : twist conj y hy (rfC K c) = rfC K (conj c) := by
  have h := twist_alg conj y hy (Polynomial.C c)
  rw [Polynomial.eval₂_C] at h
  exact h

theorem twist_X {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) : twist conj y hy (rfX K) = y := by
  have h := twist_alg conj y hy Polynomial.X
  rw [Polynomial.eval₂_X] at h
  exact h

theorem twist_div {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) (f g : Polynomial K) :
    twist conj y hy (algebraMap (Polynomial K) (RatFunc K) f /
        algebraMap (Polynomial K) (RatFunc K) g) =
      Polynomial.eval₂ ((rfC K).comp conj) y f / Polynomial.eval₂ ((rfC K).comp conj) y g := by
  rw [map_div₀, twist_alg, twist_alg]

theorem twist_invol {K : Type} [Field K] (conj : K →+* K) (hc : ∀ c : K, conj (conj c) = c)
    (y : RatFunc K) (hy : Transcendental K y) (hyy : twist conj y hy y = rfX K)
    (r : RatFunc K) : twist conj y hy (twist conj y hy r) = r := by
  have h : (twist conj y hy).comp (twist conj y hy) = RingHom.id (RatFunc K) := by
    apply rf_hom_ext
    · intro c
      rw [RingHom.comp_apply, twist_C, twist_C, hc, RingHom.id_apply]
    · rw [RingHom.comp_apply, twist_X, hyy, RingHom.id_apply]
  exact RingHom.congr_fun h r

theorem twist_unique {K : Type} [Field K] (conj : K →+* K) (y : RatFunc K)
    (hy : Transcendental K y) (τ : RatFunc K →+* RatFunc K)
    (hτC : ∀ c : K, τ (rfC K c) = rfC K (conj c)) (hτX : τ (rfX K) = y) :
    τ = twist conj y hy := by
  apply rf_hom_ext
  · intro c
    rw [hτC, twist_C]
  · rw [hτX, twist_X]

/-- Galois descent for an involution with an eigenvector `i`, `i * i = -1`, `σ i = -i`. -/
theorem descent {F : Type} [Field F] (σ : F →+* F) (hσ : ∀ r, σ (σ r) = r) (i : F)
    (hi : i * i = -1) (hσi : σ i = -i) (h2 : (2 : F) ≠ 0) (r : F) :
    ∃ r₁ r₂ : F, σ r₁ = r₁ ∧ σ r₂ = r₂ ∧ r = r₁ + i * r₂ ∧
      ∀ s₁ s₂ : F, σ s₁ = s₁ → σ s₂ = s₂ → r = s₁ + i * s₂ → s₁ = r₁ ∧ s₂ = r₂ := by
  have h2i : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨(r + σ r) / 2, -(i * (r - σ r)) / 2, ?_, ?_, ?_, ?_⟩
  · rw [map_div₀, map_add, hσ, map_ofNat]
    ring
  · rw [map_div₀, map_neg, map_mul, map_sub, hσ, hσi, map_ofNat]
    ring
  · linear_combination (-r) * h2i + ((r - σ r) * (2 : F)⁻¹) * hi
  · intro s₁ s₂ hs₁ hs₂ hr
    have hσr : σ r = s₁ - i * s₂ := by
      rw [hr, map_add, map_mul, hs₁, hs₂, hσi]
      ring
    constructor
    · linear_combination (-(2 : F)⁻¹) * hr - (2 : F)⁻¹ * hσr - s₁ * h2i
    · linear_combination (i * (2 : F)⁻¹) * hr - (i * (2 : F)⁻¹) * hσr - s₂ * h2i +
        (2 * (2 : F)⁻¹ * s₂) * hi

/-- The invariant generators `X`, `Y` of the twisted function field. -/
theorem xy_ids {F : Type} [Field F] (σ : F →+* F) (t i T : F) (ht : t ≠ 0) (h2 : (2 : F) ≠ 0)
    (hT : T = 2) (hi : i * i = -1) (hσt : σ t = -t⁻¹) (hσi : σ i = -i) :
    σ ((t - t⁻¹) / T) = (t - t⁻¹) / T ∧
    σ (i * (t + t⁻¹) / T) = i * (t + t⁻¹) / T ∧
    (t - t⁻¹) / T * ((t - t⁻¹) / T) + i * (t + t⁻¹) / T * (i * (t + t⁻¹) / T) + 1 = 0 ∧
    (t - t⁻¹) / T - i * (i * (t + t⁻¹) / T) = t ∧
    (t - t⁻¹) / T + i * (i * (t + t⁻¹) / T) = σ t := by
  subst hT
  have h2i : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_div₀, map_sub, map_inv₀, hσt, map_ofNat, inv_neg, inv_inv]
    ring
  · rw [map_div₀, map_mul, map_add, map_inv₀, hσt, hσi, map_ofNat, inv_neg, inv_inv]
    ring
  · linear_combination ((2 : F)⁻¹ ^ 2 * (t + t⁻¹) ^ 2) * hi - 4 * (2 : F)⁻¹ ^ 2 * htu -
      (2 * (2 : F)⁻¹ + 1) * h2i
  · linear_combination t * h2i - ((t + t⁻¹) * (2 : F)⁻¹) * hi
  · rw [hσt]
    linear_combination (-t⁻¹) * h2i + ((t + t⁻¹) * (2 : F)⁻¹) * hi

theorem X_mul_X_ne {K : Type} [Field K] : rfX K * rfX K ≠ -1 := by
  intro h
  have h0 : rfX K * rfX K + 1 = 0 := by linear_combination h
  have h1 : algebraMap (Polynomial K) (RatFunc K) (Polynomial.X * Polynomial.X + 1) =
      algebraMap (Polynomial K) (RatFunc K) 0 := by
    rw [map_add, map_mul, map_one, map_zero]
    exact h0
  have h2 := congrArg (fun p => Polynomial.coeff p 0) (RatFunc.algebraMap_injective K h1)
  simp at h2

/-- The Mobius cocycle `[[0,-1],[1,0]]` is not a coboundary. -/
theorem mat_part {K : Type} [Field K] (conj : K →+* K) (hc : ∀ c : K, conj (conj c) = c)
    (I : K) (hI : I * I = -1) (hcI : conj I = -I)
    (hsq : ∀ a b : K, conj a = a → conj b = b → a * a + b * b ≠ -1) :
    matMul2 ((0, -1), (1, 0)) (matConj2 conj ((0, -1), (1, 0))) = ((-1, 0), (0, -1)) ∧
    ¬ ∃ (A : (K × K) × (K × K)) (lam : K),
      A.1.1 * A.2.2 - A.1.2 * A.2.1 ≠ 0 ∧ lam ≠ 0 ∧
      matMul2 A ((0, -1), (1, 0)) = matScale2 lam (matConj2 conj A) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply hsq 1 0 (map_one conj) (map_zero conj)
    linear_combination h
  have h2i : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
  constructor
  · simp [matMul2, matConj2]
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, lam, hdet, hlam, hA⟩
    have e1 : b = lam * conj a := by
      have := congrArg (fun M => M.1.1) hA
      simpa [matMul2, matScale2, matConj2] using this
    have e2 : -a = lam * conj b := by
      have := congrArg (fun M => M.1.2) hA
      simpa [matMul2, matScale2, matConj2] using this
    have e3 : d = lam * conj c := by
      have := congrArg (fun M => M.2.1) hA
      simpa [matMul2, matScale2, matConj2] using this
    have e4 : -c = lam * conj d := by
      have := congrArg (fun M => M.2.2) hA
      simpa [matMul2, matScale2, matConj2] using this
    have hb : conj b = conj lam * a := by rw [e1, map_mul, hc]
    have hd : conj d = conj lam * c := by rw [e3, map_mul, hc]
    have ha : (lam * conj lam + 1) * a = 0 := by linear_combination (-1 : K) * e2 - lam * hb
    have hcc : (lam * conj lam + 1) * c = 0 := by linear_combination (-1 : K) * e4 - lam * hd
    have hN : lam * conj lam = -1 := by
      by_contra hne
      have hne' : lam * conj lam + 1 ≠ 0 := fun h => hne (by linear_combination h)
      have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left hne'
      have hc0 : c = 0 := (mul_eq_zero.mp hcc).resolve_left hne'
      apply hdet
      simp [ha0, hc0]
    apply hsq ((lam + conj lam) / 2) (-(I * (lam - conj lam)) / 2)
    · rw [map_div₀, map_add, hc, map_ofNat]
      ring
    · rw [map_div₀, map_neg, map_mul, map_sub, hc, hcI, map_ofNat]
      ring
    · linear_combination ((2 : K)⁻¹ ^ 2 * (lam - conj lam) ^ 2) * hI +
        (lam * conj lam * (2 * (2 : K)⁻¹ + 1)) * h2i + hN

end Sol

open OMA.S_mo_248241 in
theorem OMA.solution : type_of% @OMA.S_mo_248241.main := by
  intro K _ conj I hc hI hcI hsq
  have h2K : (2 : K) ≠ 0 := by
    intro h
    apply hsq 1 0 (map_one conj) (map_zero conj)
    linear_combination h
  have hT : rfC K 2 = 2 := map_ofNat _ 2
  have h2 : (2 : RatFunc K) ≠ 0 := by
    rw [← hT]
    exact (map_ne_zero _).mpr h2K
  have hi : rfC K I * rfC K I = -1 := by
    rw [← map_mul, hI, map_neg, map_one]
  have ht : rfX K ≠ 0 := RatFunc.X_ne_zero
  refine ⟨?_, ?_, Sol.mat_part conj hc I hI hcI hsq⟩
  · have hy : Transcendental K (-(rfX K)⁻¹) := Sol.transc_negInvX
    have hC := Sol.twist_C conj (-(rfX K)⁻¹) hy
    have hX := Sol.twist_X conj (-(rfX K)⁻¹) hy
    have hyy : Sol.twist conj (-(rfX K)⁻¹) hy (-(rfX K)⁻¹) = rfX K := by
      rw [map_neg, map_inv₀, hX, inv_neg, inv_inv, neg_neg]
    have hinv := Sol.twist_invol conj hc (-(rfX K)⁻¹) hy hyy
    have hσi : Sol.twist conj (-(rfX K)⁻¹) hy (rfC K I) = -(rfC K I) := by
      rw [hC, hcI, map_neg]
    refine ⟨Sol.twist conj (-(rfX K)⁻¹) hy, hC, hX, ?_, hinv, ?_, ?_, ?_, ?_⟩
    · rw [hX, mul_neg, mul_inv_cancel₀ ht]
    · intro f g _
      exact Sol.twist_div conj _ hy f g
    · intro τ hτC hτX
      exact Sol.twist_unique conj _ hy τ hτC hτX
    · intro r
      exact Sol.descent _ hinv (rfC K I) hi hσi h2 r
    · exact Sol.xy_ids _ (rfX K) (rfC K I) (rfC K 2) ht h2 hT hi hX hσi
  · have hy : Transcendental K (rfX K) := Sol.transc_X
    have hX := Sol.twist_X conj (rfX K) hy
    refine ⟨Sol.twist conj (rfX K) hy, Sol.twist_C conj (rfX K) hy, hX,
      Sol.twist_invol conj hc (rfX K) hy hX, ?_⟩
    rw [hX]
    exact Sol.X_mul_X_ne
