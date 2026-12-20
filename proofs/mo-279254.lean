import OMAStatements.S_mo_279254
import Mathlib.Data.Finsupp.Encodable

namespace Sol

open OMA.S_mo_279254 MvPolynomial

/-- The polynomial ring. -/
abbrev Pol (k : Type*) [Field k] (d : ℕ) := MvPolynomial (Fin d) k

/-- The rational function field. -/
abbrev Fr (k : Type*) [Field k] (d : ℕ) := FractionRing (MvPolynomial (Fin d) k)

section General

variable {k : Type*} [Field k] {d : ℕ}

theorem embInj : Function.Injective (algebraMap (Pol k d) (Fr k d)) :=
  IsFractionRing.injective (Pol k d) (Fr k d)

theorem coordNe (i : Fin d) : coordGen k i ≠ 0 :=
  (map_ne_zero_iff _ embInj).2 (X_ne_zero i)

theorem crExt {σ τ : CremonaGroup k d} (h : ∀ i, σ (coordGen k i) = τ (coordGen k i)) :
    σ = τ := by
  have h1 : (σ : Fr k d →ₐ[k] Fr k d).comp (IsScalarTower.toAlgHom k (Pol k d) (Fr k d)) =
      (τ : Fr k d →ₐ[k] Fr k d).comp (IsScalarTower.toAlgHom k (Pol k d) (Fr k d)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa using h i
  have h2 : (σ : Fr k d →+* Fr k d) = (τ : Fr k d →+* Fr k d) := by
    apply IsFractionRing.ringHom_ext (A := Pol k d)
    intro p
    simpa using AlgHom.congr_fun h1 p
  ext z
  exact RingHom.congr_fun h2 z

theorem aevalEmbComp (P : Pol k d →ₐ[k] Pol k d) (p : Pol k d) :
    aeval (fun i => algebraMap (Pol k d) (Fr k d) (P (X i))) p =
      algebraMap (Pol k d) (Fr k d) (P p) := by
  have : (aeval (fun i => algebraMap (Pol k d) (Fr k d) (P (X i))) : Pol k d →ₐ[k] Fr k d) =
      (IsScalarTower.toAlgHom k (Pol k d) (Fr k d)).comp P := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun this p

theorem aevalEmb (p : Pol k d) :
    aeval (fun i => coordGen k i) p = algebraMap (Pol k d) (Fr k d) p := by
  have : (aeval (fun i => coordGen k i) : Pol k d →ₐ[k] Fr k d) =
      IsScalarTower.toAlgHom k (Pol k d) (Fr k d) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact AlgHom.congr_fun this p

theorem injOfLeft (P : Pol k d →ₐ[k] Pol k d) (c : Fin d → Fr k d)
    (hc : ∀ i, aeval c (P (X i)) = coordGen k i) :
    Function.Injective
      (aeval (fun i => algebraMap (Pol k d) (Fr k d) (P (X i))) : Pol k d →ₐ[k] Fr k d) := by
  have hcP : ∀ p, aeval c (P p) = algebraMap (Pol k d) (Fr k d) p := by
    have : (aeval c).comp P = IsScalarTower.toAlgHom k (Pol k d) (Fr k d) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hc i
    intro p
    exact AlgHom.congr_fun this p
  intro p q hpq
  rw [aevalEmbComp, aevalEmbComp] at hpq
  have h2 := embInj hpq
  apply embInj
  rw [← hcP p, ← hcP q, h2]

/-- Extension of an injective substitution to the fraction field. -/
noncomputable def lam (a : Fin d → Fr k d)
    (ha : Function.Injective (aeval a : Pol k d →ₐ[k] Fr k d)) : Fr k d →ₐ[k] Fr k d :=
  IsFractionRing.liftAlgHom ha

theorem lamAlg (a : Fin d → Fr k d) (ha : Function.Injective (aeval a : Pol k d →ₐ[k] Fr k d))
    (p : Pol k d) : lam a ha (algebraMap (Pol k d) (Fr k d) p) = aeval a p := by
  simp [lam]

theorem lamX (a : Fin d → Fr k d) (ha : Function.Injective (aeval a : Pol k d →ₐ[k] Fr k d))
    (i : Fin d) : lam a ha (coordGen k i) = a i :=
  (lamAlg a ha (X i)).trans (aeval_X a i)

theorem lamP {P : Pol k d →ₐ[k] Pol k d}
    (ha : Function.Injective
      (aeval (fun i => algebraMap (Pol k d) (Fr k d) (P (X i))) : Pol k d →ₐ[k] Fr k d))
    (p : Pol k d) :
    lam _ ha (algebraMap (Pol k d) (Fr k d) p) = algebraMap (Pol k d) (Fr k d) (P p) := by
  rw [lamAlg, aevalEmbComp]

theorem lamPX {P : Pol k d →ₐ[k] Pol k d}
    (ha : Function.Injective
      (aeval (fun i => algebraMap (Pol k d) (Fr k d) (P (X i))) : Pol k d →ₐ[k] Fr k d))
    (i : Fin d) : lam _ ha (coordGen k i) = algebraMap (Pol k d) (Fr k d) (P (X i)) :=
  lamP ha (X i)

theorem lamSurj (a : Fin d → Fr k d) (ha : Function.Injective (aeval a : Pol k d →ₐ[k] Fr k d))
    (b : Fin d → Fr k d) (hb : ∀ i, lam a ha (b i) = coordGen k i) :
    Function.Surjective (lam a ha) := by
  have hcomp : ∀ p : Pol k d, lam a ha (aeval b p) = algebraMap (Pol k d) (Fr k d) p := by
    have : (lam a ha).comp (aeval b) = IsScalarTower.toAlgHom k (Pol k d) (Fr k d) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hb i
    intro p
    exact AlgHom.congr_fun this p
  intro z
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Pol k d) z
  exact ⟨aeval b p / aeval b q, by rw [map_div₀, hcomp, hcomp]⟩

/-- A Cremona transformation from an injective substitution with an inverse substitution. -/
noncomputable def cr (a : Fin d → Fr k d)
    (ha : Function.Injective (aeval a : Pol k d →ₐ[k] Fr k d))
    (b : Fin d → Fr k d) (hb : ∀ i, lam a ha (b i) = coordGen k i) : CremonaGroup k d :=
  AlgEquiv.ofBijective (lam a ha) ⟨(lam a ha : Fr k d →+* Fr k d).injective, lamSurj a ha b hb⟩

theorem crApply (a : Fin d → Fr k d) (ha : Function.Injective (aeval a : Pol k d →ₐ[k] Fr k d))
    (b : Fin d → Fr k d) (hb : ∀ i, lam a ha (b i) = coordGen k i) (z : Fr k d) :
    cr a ha b hb z = lam a ha z := rfl

/-! The standard involution -/

theorem aevalMono (f : Fin d → Fr k d) (m : Fin d →₀ ℕ) (c : k) :
    aeval f (monomial m c) = algebraMap k (Fr k d) c * ∏ i, f i ^ m i := by
  rw [aeval_monomial, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

theorem reflMono (N m : Fin d →₀ ℕ) (hle : m ≤ N) (c : k) :
    algebraMap (Pol k d) (Fr k d) (monomial N 1) *
        aeval (fun i => (coordGen k i)⁻¹) (monomial m c) =
      algebraMap (Pol k d) (Fr k d) (monomial (N - m) c) := by
  rw [← aevalEmb, ← aevalEmb, aevalMono, aevalMono, aevalMono, map_one, one_mul, mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [inv_pow, Finsupp.tsub_apply, pow_sub₀ _ (coordNe i) (Finsupp.le_def.1 hle i)]

theorem invInj :
    Function.Injective (aeval (fun i => (coordGen k i)⁻¹) : Pol k d →ₐ[k] Fr k d) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨N, hN⟩ : ∃ N : Fin d →₀ ℕ, ∀ m ∈ p.support, m ≤ N :=
    ⟨∑ n ∈ p.support, n, fun m hm =>
      Finset.single_le_sum (f := fun n => n) (fun _ _ => zero_le) hm⟩
  have e0 : aeval (fun i => (coordGen k i)⁻¹) p =
      ∑ m ∈ p.support, aeval (fun i => (coordGen k i)⁻¹) (monomial m (MvPolynomial.coeff m p)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum _ _ _
  have e1 : algebraMap (Pol k d) (Fr k d) (monomial N 1) * aeval (fun i => (coordGen k i)⁻¹) p =
      algebraMap (Pol k d) (Fr k d)
        (∑ m ∈ p.support, monomial (N - m) (MvPolynomial.coeff m p)) := by
    rw [e0, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl (fun m hm => reflMono N m (hN m hm) (MvPolynomial.coeff m p))
  rw [hp, mul_zero] at e1
  have e2 : ∑ m ∈ p.support, monomial (N - m) (MvPolynomial.coeff m p) = (0 : Pol k d) :=
    embInj (e1.symm.trans (map_zero _).symm)
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_zero]
  by_contra hm
  have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.2 hm
  have e3 := congrArg (MvPolynomial.coeff (N - m)) e2
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single m] at e3
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at e3
    exact hm e3
  · intro b hb hbm
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hbm
    rw [← tsub_tsub_cancel_of_le (hN b hb), heq, tsub_tsub_cancel_of_le (hN m hmem)]
  · intro h
    exact absurd hmem h

/-- The standard Cremona involution `Xᵢ ↦ Xᵢ⁻¹`. -/
noncomputable def invEl : CremonaGroup k d :=
  cr (fun i => (coordGen k i)⁻¹) invInj (fun i => (coordGen k i)⁻¹)
    (fun i => by rw [map_inv₀, lamX, inv_inv])

theorem invElX (i : Fin d) : (invEl : CremonaGroup k d) (coordGen k i) = (coordGen k i)⁻¹ := by
  rw [invEl, crApply]
  exact lamX _ _ i

theorem part1 (hd : 1 ≤ d) :
    ∃ σ : CremonaGroup k d,
      σ ≠ 1 ∧ σ * σ = 1 ∧ ∀ i : Fin d, σ (coordGen k i) = (coordGen k i)⁻¹ := by
  refine ⟨invEl, ?_, ?_, invElX⟩
  · intro h
    have h0 := invElX (k := k) (⟨0, hd⟩ : Fin d)
    rw [h, AlgEquiv.one_apply] at h0
    have h1 : coordGen k (⟨0, hd⟩ : Fin d) * coordGen k ⟨0, hd⟩ = 1 :=
      calc coordGen k (⟨0, hd⟩ : Fin d) * coordGen k ⟨0, hd⟩
          = coordGen k ⟨0, hd⟩ * (coordGen k ⟨0, hd⟩)⁻¹ := congrArg (coordGen k ⟨0, hd⟩ * ·) h0
        _ = 1 := mul_inv_cancel₀ (coordNe _)
    have h2 : (X ⟨0, hd⟩ * X ⟨0, hd⟩ : Pol k d) = 1 :=
      embInj (by rw [map_mul, map_one]; exact h1)
    have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) h2
    simp at h3
  · apply crExt
    intro i
    rw [AlgEquiv.mul_apply, invElX, map_inv₀, invElX, inv_inv, AlgEquiv.one_apply]

/-! Shears `X i0 ↦ X i0 + g` -/

/-- The polynomial shear. -/
noncomputable def sh (i0 : Fin d) (g : Pol k d) : Pol k d →ₐ[k] Pol k d :=
  aeval (Function.update (fun i => (X i : Pol k d)) i0 (X i0 + g))

theorem shXself (i0 : Fin d) (g : Pol k d) : sh i0 g (X i0) = X i0 + g := by
  simp [sh]

theorem shXne {i0 i : Fin d} (h : i ≠ i0) (g : Pol k d) : sh i0 g (X i) = X i := by
  simp [sh, Function.update_of_ne h]

/-- `g` is fixed by all shears in direction `i0`. -/
def Fx (i0 : Fin d) (g : Pol k d) : Prop := ∀ h, sh i0 h g = g

theorem shInv (i0 : Fin d) (g : Pol k d) (hg : Fx i0 g) (i : Fin d) :
    sh i0 (-g) (sh i0 g (X i)) = X i := by
  by_cases hi : i = i0
  · rw [hi, shXself i0 g, map_add, shXself i0 (-g), hg (-g)]
    ring
  · rw [shXne hi, shXne hi]

theorem shInv' (i0 : Fin d) (g : Pol k d) (hg : Fx i0 g) (i : Fin d) :
    sh i0 g (sh i0 (-g) (X i)) = X i := by
  by_cases hi : i = i0
  · rw [hi, shXself i0 (-g), map_add, shXself i0 g, map_neg, hg g]
    ring
  · rw [shXne hi, shXne hi]

theorem shComp {i0 : Fin d} {g h : Pol k d} (hh : Fx i0 h) (p : Pol k d) :
    sh i0 g (sh i0 h p) = sh i0 (h + g) p := by
  have : (sh i0 g).comp (sh i0 h) = sh i0 (h + g) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    by_cases hi : i = i0
    · rw [hi, shXself i0 h, map_add, shXself i0 g, hh g, shXself i0 (h + g)]
      ring
    · rw [shXne hi h, shXne hi g, shXne hi (h + g)]
  exact AlgHom.congr_fun this p

theorem shZero (i0 : Fin d) (p : Pol k d) : sh i0 0 p = p := by
  have : sh i0 (0 : Pol k d) = AlgHom.id k (Pol k d) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.id_apply]
    by_cases hi : i = i0
    · rw [hi, shXself, add_zero]
    · rw [shXne hi]
  exact AlgHom.congr_fun this p

/-- A Cremona transformation from a polynomial automorphism. -/
noncomputable def crP (P Q : Pol k d →ₐ[k] Pol k d) (hQP : ∀ i, Q (P (X i)) = X i)
    (hPQ : ∀ i, P (Q (X i)) = X i) : CremonaGroup k d :=
  cr (fun i => algebraMap (Pol k d) (Fr k d) (P (X i)))
    (injOfLeft P (fun i => algebraMap (Pol k d) (Fr k d) (Q (X i)))
      (fun i => by rw [aevalEmbComp, hQP]))
    (fun i => algebraMap (Pol k d) (Fr k d) (Q (X i)))
    (fun i => by rw [lamP, hPQ])

theorem crPAlg (P Q : Pol k d →ₐ[k] Pol k d) (hQP : ∀ i, Q (P (X i)) = X i)
    (hPQ : ∀ i, P (Q (X i)) = X i) (p : Pol k d) :
    crP P Q hQP hPQ (algebraMap (Pol k d) (Fr k d) p) = algebraMap (Pol k d) (Fr k d) (P p) := by
  unfold crP
  rw [crApply, lamP]

/-- The shear as a Cremona transformation. -/
noncomputable def shc (i0 : Fin d) (g : Pol k d) (hg : Fx i0 g) : CremonaGroup k d :=
  crP (sh i0 g) (sh i0 (-g)) (shInv i0 g hg) (shInv' i0 g hg)

theorem shcAlg (i0 : Fin d) (g : Pol k d) (hg : Fx i0 g) (p : Pol k d) :
    shc i0 g hg (algebraMap (Pol k d) (Fr k d) p) = algebraMap (Pol k d) (Fr k d) (sh i0 g p) := by
  unfold shc
  exact crPAlg _ _ _ _ p

theorem FxC (i0 : Fin d) (c : k) : Fx i0 (C c : Pol k d) := by
  intro h
  unfold sh
  rw [aeval_C, MvPolynomial.algebraMap_eq]

theorem FxOne (i0 : Fin d) : Fx i0 (1 : Pol k d) := fun h => map_one _

/-- The polynomial `f(X i1)`. -/
noncomputable def gpol (i1 : Fin d) (f : Polynomial k) : Pol k d :=
  Polynomial.aeval (X i1 : Pol k d) f

theorem FxGpol {i0 i1 : Fin d} (h : i1 ≠ i0) (f : Polynomial k) : Fx i0 (gpol i1 f) := by
  intro g
  rw [gpol, ← Polynomial.aeval_algHom_apply, shXne h]

theorem gpolAdd (i1 : Fin d) (f1 f2 : Polynomial k) :
    gpol (k := k) (d := d) i1 (f1 + f2) = gpol i1 f1 + gpol i1 f2 := by
  simp only [gpol, map_add]

theorem gpolZero (i1 : Fin d) : gpol (k := k) (d := d) i1 0 = 0 := by
  simp only [gpol, map_zero]

theorem gpolInj (i1 : Fin d) : Function.Injective (gpol (k := k) (d := d) i1) := by
  have key : ∀ f : Polynomial k,
      aeval (fun i : Fin d => if i = i1 then (Polynomial.X : Polynomial k) else 0)
        (gpol i1 f) = f := by
    intro f
    rw [gpol, ← Polynomial.aeval_algHom_apply]
    simp [Polynomial.aeval_X_left_apply]
  intro f1 f2 heq
  calc f1 = aeval (fun i : Fin d => if i = i1 then (Polynomial.X : Polynomial k) else 0)
        (gpol i1 f1) := (key f1).symm
    _ = aeval (fun i : Fin d => if i = i1 then (Polynomial.X : Polynomial k) else 0)
        (gpol i1 f2) := by rw [heq]
    _ = f2 := key f2

/-- de Jonquières shears `X i0 ↦ X i0 + f(X i1)`. -/
noncomputable def phiE {i0 i1 : Fin d} (h : i1 ≠ i0) (f : Polynomial k) : CremonaGroup k d :=
  shc i0 (gpol i1 f) (FxGpol h f)

theorem phiEAlg {i0 i1 : Fin d} (h : i1 ≠ i0) (f : Polynomial k) (p : Pol k d) :
    phiE h f (algebraMap (Pol k d) (Fr k d) p) =
      algebraMap (Pol k d) (Fr k d) (sh i0 (gpol i1 f) p) :=
  shcAlg _ _ _ p

theorem phiEAdd {i0 i1 : Fin d} (h : i1 ≠ i0) (f1 f2 : Polynomial k) :
    phiE h (f1 + f2) = phiE h f1 * phiE h f2 := by
  apply crExt
  intro i
  rw [AlgEquiv.mul_apply]
  show phiE h (f1 + f2) (algebraMap (Pol k d) (Fr k d) (X i)) =
    phiE h f1 (phiE h f2 (algebraMap (Pol k d) (Fr k d) (X i)))
  rw [phiEAlg, phiEAlg, phiEAlg, shComp (FxGpol h f2), gpolAdd, add_comm (gpol i1 f1)]

theorem phiEZero {i0 i1 : Fin d} (h : i1 ≠ i0) : phiE (k := k) h 0 = 1 := by
  apply crExt
  intro i
  show phiE h 0 (algebraMap (Pol k d) (Fr k d) (X i)) =
    (1 : CremonaGroup k d) (algebraMap (Pol k d) (Fr k d) (X i))
  rw [phiEAlg, AlgEquiv.one_apply, gpolZero, shZero]

theorem phiEInj {i0 i1 : Fin d} (h : i1 ≠ i0) : Function.Injective (phiE (k := k) h) := by
  intro f1 f2 heq
  have e := DFunLike.congr_fun heq (algebraMap (Pol k d) (Fr k d) (X i0))
  rw [phiEAlg, phiEAlg, shXself, shXself] at e
  exact gpolInj i1 (add_left_cancel (embInj e))

/-- The de Jonquières homomorphism. -/
noncomputable def phiHom {i0 i1 : Fin d} (h : i1 ≠ i0) :
    Multiplicative (Polynomial k) →* CremonaGroup k d where
  toFun f := phiE h (Multiplicative.toAdd f)
  map_one' := by
    simp only [toAdd_one]
    exact phiEZero h
  map_mul' f1 f2 := by
    simp only [toAdd_mul]
    exact phiEAdd h _ _

theorem phiHomApply {i0 i1 : Fin d} (h : i1 ≠ i0) (f : Multiplicative (Polynomial k)) :
    phiHom h f = phiE h (Multiplicative.toAdd f) := rfl

theorem phiHomInj {i0 i1 : Fin d} (h : i1 ≠ i0) : Function.Injective (phiHom (k := k) h) := by
  intro f1 f2 heq
  rw [phiHomApply, phiHomApply] at heq
  exact Multiplicative.toAdd.injective (phiEInj h heq)

/-! The monomial shear `X i0 ↦ X i0 X i1` -/

/-- The polynomial endomorphism `X i0 ↦ X i0 * X i1`. -/
noncomputable def msh (i0 i1 : Fin d) : Pol k d →ₐ[k] Pol k d :=
  aeval (Function.update (fun i => (X i : Pol k d)) i0 (X i0 * X i1))

theorem mshXself (i0 i1 : Fin d) : msh (k := k) i0 i1 (X i0) = X i0 * X i1 := by
  simp [msh]

theorem mshXne {i0 i : Fin d} (i1 : Fin d) (h : i ≠ i0) : msh (k := k) i0 i1 (X i) = X i := by
  simp [msh, Function.update_of_ne h]

/-- The inverse substitution `X i0 ↦ X i0 / X i1`. -/
noncomputable def mc (k : Type*) [Field k] {d : ℕ} (i0 i1 : Fin d) : Fin d → Fr k d :=
  Function.update (fun i => coordGen k i) i0 (coordGen k i0 / coordGen k i1)

theorem mcSelf (i0 i1 : Fin d) : mc k i0 i1 i0 = coordGen k i0 / coordGen k i1 :=
  Function.update_self _ _ _

theorem mcNe {i0 i : Fin d} (i1 : Fin d) (h : i ≠ i0) : mc k i0 i1 i = coordGen k i :=
  Function.update_of_ne h _ _

theorem mshLeft {i0 i1 : Fin d} (h : i1 ≠ i0) (i : Fin d) :
    aeval (mc k i0 i1) (msh (k := k) i0 i1 (X i)) = coordGen k i := by
  by_cases hi : i = i0
  · rw [hi, mshXself, map_mul, aeval_X, aeval_X, mc, Function.update_self,
      Function.update_of_ne h, div_mul_cancel₀ _ (coordNe i1)]
  · rw [mshXne i1 hi, aeval_X, mc, Function.update_of_ne hi]

/-- The monomial shear as a Cremona transformation. -/
noncomputable def alphaE {i0 i1 : Fin d} (h : i1 ≠ i0) : CremonaGroup k d :=
  cr _ (injOfLeft (msh (k := k) i0 i1) (mc k i0 i1) (mshLeft h)) (mc k i0 i1) (fun i => by
    by_cases hi : i = i0
    · rw [hi, mcSelf, map_div₀, lamPX, lamPX, mshXself, mshXne i1 h, map_mul,
        mul_div_cancel_right₀ _
          (coordNe i1 : algebraMap (Pol k d) (Fr k d) (X i1) ≠ 0)]
    · rw [mcNe i1 hi, lamPX, mshXne i1 hi])

theorem alphaAlg {i0 i1 : Fin d} (h : i1 ≠ i0) (p : Pol k d) :
    alphaE h (algebraMap (Pol k d) (Fr k d) p) = algebraMap (Pol k d) (Fr k d) (msh i0 i1 p) := by
  unfold alphaE
  rw [crApply]
  exact lamP _ p

theorem alphaX0 {i0 i1 : Fin d} (h : i1 ≠ i0) :
    alphaE h (coordGen k i0) = coordGen k i0 * coordGen k i1 := by
  have := alphaAlg (k := k) h (X i0)
  rw [mshXself, map_mul] at this
  exact this

theorem alphaX1 {i0 i1 : Fin d} (h : i1 ≠ i0) : alphaE h (coordGen k i1) = coordGen k i1 := by
  have := alphaAlg (k := k) h (X i1)
  rw [mshXne i1 h] at this
  exact this

theorem alphaPow {i0 i1 : Fin d} (h : i1 ≠ i0) (m : ℕ) :
    (alphaE (k := k) h ^ m) (coordGen k i0) = coordGen k i0 * coordGen k i1 ^ m ∧
      (alphaE (k := k) h ^ m) (coordGen k i1) = coordGen k i1 := by
  induction m with
  | zero => simp only [pow_zero, AlgEquiv.one_apply, mul_one, and_self]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [pow_succ (alphaE h) n, AlgEquiv.mul_apply, alphaX0, map_mul, h1, h2,
        pow_succ (coordGen k i1) n, mul_assoc]
    · rw [pow_succ (alphaE h) n, AlgEquiv.mul_apply, alphaX1, h2]

theorem alphaPowNe {i0 i1 : Fin d} (h : i1 ≠ i0) (m : ℕ) (hm : m ≠ 0) :
    alphaE (k := k) h ^ m ≠ 1 := by
  intro heq
  have e := (alphaPow (k := k) h m).1
  rw [heq, AlgEquiv.one_apply] at e
  have e2 : coordGen k i1 ^ m = 1 :=
    mul_left_cancel₀ (coordNe i0) (e.symm.trans (mul_one _).symm)
  have e3 : (X i1 ^ m : Pol k d) = 1 := embInj (by rw [map_pow, map_one]; exact e2)
  have e4 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) e3
  simp [hm] at e4

theorem alphaBetaNe {i0 i1 : Fin d} (h : i1 ≠ i0) :
    alphaE (k := k) h * shc i0 1 (FxOne i0) ≠ shc i0 1 (FxOne i0) * alphaE h := by
  intro hc
  have e := DFunLike.congr_fun hc (algebraMap (Pol k d) (Fr k d) (X i0))
  simp only [AlgEquiv.mul_apply, shcAlg, alphaAlg] at e
  have e2 := embInj e
  simp only [shXself, map_add, map_one, mshXself, map_mul, shXne h] at e2
  have e3 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) e2
  simp at e3

theorem part2 (hd : 2 ≤ d) :
    (∃ φ : Multiplicative (Polynomial k) →* CremonaGroup k d,
        Function.Injective φ ∧
        (∀ p : ℕ, CharP k p → ∀ f : Multiplicative (Polynomial k), φ f ^ p = 1) ∧
        (CharZero k →
          ∀ f : Multiplicative (Polynomial k), f ≠ 1 → ∀ m : ℕ, m ≠ 0 → φ f ^ m ≠ 1)) ∧
      Infinite (CremonaGroup k d) ∧
      ∃ α β : CremonaGroup k d,
        (∀ m : ℕ, m ≠ 0 → α ^ m ≠ 1) ∧ α * β ≠ β * α := by
  have h : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne one_ne_zero
  refine ⟨⟨phiHom h, phiHomInj h, ?_, ?_⟩, ?_, alphaE h, shc ⟨0, by omega⟩ 1 (FxOne _),
    alphaPowNe h, alphaBetaNe h⟩
  · intro p hp f
    haveI := hp
    rw [← map_pow]
    have hf : f ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← Polynomial.C_eq_natCast, CharP.cast_eq_zero k p,
        map_zero, zero_mul]
    rw [hf, map_one]
  · intro hc f hf m hm heq
    haveI := hc
    rw [← map_pow] at heq
    have h2 : f ^ m = 1 := phiHomInj h (heq.trans (map_one _).symm)
    apply hf
    apply Multiplicative.toAdd.injective
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at h3
    rw [toAdd_one]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (Polynomial.C_eq_zero.1 h4) (Nat.cast_ne_zero.2 hm)
    · exact h4
  · exact Infinite.of_injective (fun f : Polynomial k => phiHom h (Multiplicative.ofAdd f))
      ((phiHomInj h).comp Multiplicative.ofAdd.injective)

/-! Cardinality -/

/-- Translations `X i0 ↦ X i0 + c`. -/
noncomputable def tr (i0 : Fin d) (c : k) : CremonaGroup k d := shc i0 (C c) (FxC i0 c)

theorem trInj (i0 : Fin d) : Function.Injective (tr (k := k) i0) := by
  intro c1 c2 heq
  have e := DFunLike.congr_fun heq (algebraMap (Pol k d) (Fr k d) (X i0))
  unfold tr at e
  rw [shcAlg, shcAlg, shXself, shXself] at e
  exact MvPolynomial.C_injective (Fin d) k (add_left_cancel (embInj e))

theorem countablePart (hk : Countable k) : Countable (CremonaGroup k d) := by
  haveI := hk
  haveI : Countable (Pol k d) :=
    Function.Surjective.countable
      (f := fun c : (Fin d →₀ ℕ) →₀ k => (AddMonoidAlgebra.ofCoeff c : Pol k d))
      (fun p => ⟨AddMonoidAlgebra.coeff p, rfl⟩)
  haveI : Countable (Fr k d) :=
    Function.Surjective.countable (f := fun pq : Pol k d × Pol k d =>
      algebraMap (Pol k d) (Fr k d) pq.1 / algebraMap (Pol k d) (Fr k d) pq.2)
      (fun z => by
        obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective (Pol k d) z
        exact ⟨(x, y), hxy⟩)
  exact Function.Injective.countable
    (f := fun σ : CremonaGroup k d => fun i => σ (coordGen k i))
    (fun σ τ hστ => crExt (fun i => congrFun hστ i))

theorem part3 :
    (Countable k → Countable (CremonaGroup k d)) ∧
      (1 ≤ d → ∃ ι : k → CremonaGroup k d, Function.Injective ι) ∧
      (1 ≤ d → ¬ Countable k → ¬ Countable (CremonaGroup k d)) := by
  refine ⟨countablePart, fun hd => ⟨tr ⟨0, hd⟩, trInj _⟩, ?_⟩
  intro hd hk hc
  exact hk ((trInj (k := k) (⟨0, hd⟩ : Fin d)).countable)

end General

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_279254.main :=
  ⟨fun k _ d hd => Sol.part1 (k := k) hd, fun k _ d hd => Sol.part2 (k := k) hd,
    fun k _ d => Sol.part3 (k := k) (d := d)⟩
