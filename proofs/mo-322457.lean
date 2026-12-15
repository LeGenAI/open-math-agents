import OMAStatements.S_mo_322457

namespace DualRootProof

open OMA.S_mo_322457
open Polynomial

section FirstOrder

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

lemma expand_at (F : R[X]) (x d : A) (hd : d ^ 2 = 0) :
    aeval (x + d) F = aeval x F + aeval x (derivative F) * d := by
  have step (G : R[X])
      (hG : aeval (x + d) G = aeval x G + aeval x (derivative G) * d) :
      aeval (x + d) (G * X) = aeval x (G * X) + aeval x (derivative (G * X)) * d := by
    simp only [derivative_mul, derivative_X, map_add, map_mul, map_one, aeval_X, hG]
    let u := aeval x G
    let v := aeval x (derivative G)
    change (u + v * d) * (x + d) = u * x + (v * x + u * 1) * d
    calc
      _ = u * x + (v * x + u * 1) * d + v * d ^ 2 := by ring
      _ = _ := by rw [hd, mul_zero, add_zero]
  induction F using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, derivative_C, map_zero, zero_mul, add_zero]
  | add f g hf hg =>
    simp only [derivative_add, map_add, hf, hg]
    ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    exact step _ ih

lemma unique_lift (F : R[X]) (hF : F.Separable) (x y : A)
    (hx : aeval x F = 0) (hy : aeval y F = 0) (hs : (y - x) ^ 2 = 0) :
    y = x := by
  have h := expand_at F x (y - x) hs
  rw [show x + (y - x) = y by ring, hy, hx, zero_add] at h
  obtain ⟨a, b, hab⟩ := (separable_def' F).mp hF
  have hb := congrArg (aeval x : R[X] →ₐ[R] A) hab
  rw [map_add, map_mul, map_mul, hx, mul_zero, zero_add, map_one] at hb
  apply sub_eq_zero.mp
  calc
    y - x = (aeval x b * aeval x (derivative F)) * (y - x) := by rw [hb, one_mul]
    _ = 0 := by rw [mul_assoc, ← h, mul_zero]

end FirstOrder

section Reduction

variable {K : Type} [Field K]

noncomputable abbrev thick (P : K[X]) : (DualNumber K)[X] :=
  P.map (algebraMap K (DualNumber K))

lemma reduce_of (P : K[X]) (c : DualNumber K) :
    reduceModEps P (AdjoinRoot.of (thick P) c) = AdjoinRoot.of P c.fst := by
  unfold reduceModEps
  rw [AdjoinRoot.lift_of] <;> rfl

lemma reduce_eps (P : K[X]) :
    reduceModEps P (AdjoinRoot.of (thick P) DualNumber.eps) = 0 := by
  rw [reduce_of, DualNumber.fst_eps, map_zero]

lemma reduce_root (P : K[X]) :
    reduceModEps P (AdjoinRoot.root (thick P)) = AdjoinRoot.root P := by
  unfold reduceModEps
  rw [AdjoinRoot.lift_root]

-- Every homomorphism killing the image of ε factors through reduction.
lemma factor_reduce (P : K[X]) {S : Type} [CommRing S]
    (q : AdjoinRoot (thick P) →+* S)
    (hq : q (AdjoinRoot.of (thick P) DualNumber.eps) = 0) :
    ∃ g : AdjoinRoot P →+* S, q = g.comp (reduceModEps P) := by
  let i := algebraMap K (DualNumber K)
  let s := AdjoinRoot.map i P (thick P) dvd_rfl
  refine ⟨q.comp s, ?_⟩
  apply AdjoinRoot.ringHom_ext
  · apply DualNumber.ringHom_ext
    · apply RingHom.ext
      intro a
      change q (AdjoinRoot.of (thick P) (i a)) =
        q (s (reduceModEps P (AdjoinRoot.of (thick P) (i a))))
      rw [reduce_of]
      change q (AdjoinRoot.of (thick P) (i a)) = q (s (AdjoinRoot.of P a))
      exact congrArg q (AdjoinRoot.map_of i P (thick P) dvd_rfl a).symm
    · change q (AdjoinRoot.of (thick P) DualNumber.eps) =
        q (s (reduceModEps P (AdjoinRoot.of (thick P) DualNumber.eps)))
      rw [hq, reduce_eps, map_zero, map_zero]
  · change q (AdjoinRoot.root (thick P)) =
      q (s (reduceModEps P (AdjoinRoot.root (thick P))))
    rw [reduce_root]
    exact congrArg q (AdjoinRoot.map_root i P (thick P) dvd_rfl).symm

lemma eps_square (F : (DualNumber K)[X]) :
    (AdjoinRoot.of F DualNumber.eps) ^ 2 = 0 := by
  rw [← map_pow, DualNumber.eps_pow_two, map_zero]

lemma square_of_same_reduction (P : K[X]) (x y : AdjoinRoot (thick P))
    (h : reduceModEps P y = reduceModEps P x) : (y - x) ^ 2 = 0 := by
  let e := AdjoinRoot.of (thick P) DualNumber.eps
  let I : Ideal (AdjoinRoot (thick P)) := Ideal.span {e}
  have he : Ideal.Quotient.mk I e = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  obtain ⟨g, hg⟩ := factor_reduce P (Ideal.Quotient.mk I) he
  have hq : Ideal.Quotient.mk I y = Ideal.Quotient.mk I x := by
    rw [hg, RingHom.comp_apply, RingHom.comp_apply, h]
  have hd : e ∣ y - x := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
  obtain ⟨t, ht⟩ := hd
  have he2 : e ^ 2 = 0 := eps_square (thick P)
  rw [ht, mul_pow, he2, zero_mul]

end Reduction

section Translation

variable {R : Type} [CommRing R]

lemma root_zero (F : R[X]) : aeval (AdjoinRoot.root F) F = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

lemma shift_hom (F : R[X]) (hF : derivative F = 0)
    (d : AdjoinRoot F) (hd : d ^ 2 = 0) :
    ∃ f : AdjoinRoot F →ₐ[R] AdjoinRoot F,
      f (AdjoinRoot.root F) = AdjoinRoot.root F + d := by
  let i := Algebra.ofId R (AdjoinRoot F)
  have hz : F.eval₂ i.toRingHom (AdjoinRoot.root F + d) = 0 := by
    change aeval (AdjoinRoot.root F + d) F = 0
    rw [expand_at F _ d hd, root_zero, hF, map_zero, zero_mul, add_zero]
  exact ⟨AdjoinRoot.liftAlgHom F i (AdjoinRoot.root F + d) hz,
    AdjoinRoot.liftAlgHom_root F i (AdjoinRoot.root F + d) hz⟩

lemma fixes_base (F : R[X]) (f : AdjoinRoot F →ₐ[R] AdjoinRoot F) (b : R) :
    f (AdjoinRoot.of F b) = AdjoinRoot.of F b :=
  f.commutes b

lemma shift_equiv (F : R[X]) (hF : derivative F = 0) (b : R)
    (hb : (AdjoinRoot.of F b) ^ 2 = 0) :
    ∃ ψ : AdjoinRoot F ≃ₐ[R] AdjoinRoot F,
      ψ (AdjoinRoot.root F) = AdjoinRoot.root F + AdjoinRoot.of F b := by
  obtain ⟨f, hf⟩ := shift_hom F hF (AdjoinRoot.of F b) hb
  obtain ⟨g, hg⟩ := shift_hom F hF (-(AdjoinRoot.of F b)) (by rw [neg_sq, hb])
  have hfg : f.comp g = AlgHom.id R (AdjoinRoot F) := by
    apply AdjoinRoot.algHom_ext
    change f (g (AdjoinRoot.root F)) = AdjoinRoot.root F
    rw [hg, map_add, map_neg, fixes_base F f b, hf]
    ring
  have hgf : g.comp f = AlgHom.id R (AdjoinRoot F) := by
    apply AdjoinRoot.algHom_ext
    change g (f (AdjoinRoot.root F)) = AdjoinRoot.root F
    rw [hf, map_add, fixes_base F g b, hg]
    ring
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf⟩

end Translation

section DualTranslation

variable {K : Type} [Field K]

lemma shift_reduces (P : K[X])
    (ψ : AdjoinRoot (thick P) ≃ₐ[DualNumber K] AdjoinRoot (thick P))
    (hψ : ψ (AdjoinRoot.root (thick P)) =
      AdjoinRoot.root (thick P) + AdjoinRoot.of (thick P) DualNumber.eps) :
    ∀ z, reduceModEps P (ψ z) = reduceModEps P z := by
  have h : (reduceModEps P).comp ψ.toAlgHom.toRingHom = reduceModEps P := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro c
      change reduceModEps P (ψ (AdjoinRoot.of (thick P) c)) =
        reduceModEps P (AdjoinRoot.of (thick P) c)
      exact congrArg (reduceModEps P) (ψ.commutes c)
    · change reduceModEps P (ψ (AdjoinRoot.root (thick P))) =
        reduceModEps P (AdjoinRoot.root (thick P))
      rw [hψ, map_add, reduce_eps, add_zero]
  exact fun z => RingHom.congr_fun h z

lemma eps_survives (F : (DualNumber K)[X]) (hm : F.Monic) (hn : 0 < F.natDegree) :
    AdjoinRoot.of F DualNumber.eps ≠ 0 := by
  have he : (DualNumber.eps : DualNumber K) ≠ 0 := by
    intro h
    have hs := congrArg (fun z : DualNumber K => z.snd) h
    exact one_ne_zero (show (1 : K) = 0 from hs)
  change AdjoinRoot.mk F (C (DualNumber.eps : DualNumber K)) ≠ 0
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hm (C_ne_zero.mpr he)
  rw [natDegree_C]
  exact hn

lemma prime_relation (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) :
    let F := thick (X ^ p - C a)
    derivative F = 0 ∧ F.Monic ∧ 0 < F.natDegree := by
  have hp : Nat.Prime p := Fact.out
  have hd : derivative (X ^ p - C a) = 0 := by
    rw [derivative_sub, derivative_X_pow, derivative_C, CharP.cast_eq_zero K p,
      C_0, zero_mul, sub_self]
  dsimp only [thick]
  constructor
  · rw [derivative_map, hd, Polynomial.map_zero]
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    refine ⟨monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    rw [natDegree_X_pow_sub_C]
    exact hp.pos

end DualTranslation

theorem main_proof :
    (∀ (K : Type) [Field K] (P : K[X]), P.Separable →
      ∀ φ : AdjoinRoot (P.map (algebraMap K (DualNumber K))) →ₐ[DualNumber K]
            AdjoinRoot (P.map (algebraMap K (DualNumber K))),
        (∀ z, reduceModEps P (φ z) = reduceModEps P z) →
        φ = AlgHom.id (DualNumber K) _) ∧
    (∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K),
      let Q : K[X] := X ^ p - C a
      ∃ ψ : AdjoinRoot (Q.map (algebraMap K (DualNumber K))) ≃ₐ[DualNumber K]
            AdjoinRoot (Q.map (algebraMap K (DualNumber K))),
        (∀ z, reduceModEps Q (ψ z) = reduceModEps Q z) ∧
        ψ ≠ AlgEquiv.refl) := by
  constructor
  · intro K _ P hP φ hφ
    apply AdjoinRoot.algHom_ext
    let x := AdjoinRoot.root (thick P)
    change φ x = x
    exact unique_lift (thick P) (hP.map (f := algebraMap K (DualNumber K)))
      x (φ x) (root_zero (thick P)) (AdjoinRoot.aeval_algHom_eq_zero (thick P) φ)
      (square_of_same_reduction P x (φ x) (hφ x))
  · intro K _ p _ _ a
    let Q : K[X] := X ^ p - C a
    obtain ⟨hd, hm, hn⟩ := prime_relation p a
    obtain ⟨ψ, hψ⟩ := shift_equiv (thick Q) hd DualNumber.eps (eps_square (thick Q))
    refine ⟨ψ, shift_reduces Q ψ hψ, ?_⟩
    intro h
    rw [h] at hψ
    apply eps_survives (thick Q) hm hn
    exact add_eq_left.mp hψ.symm

end DualRootProof

theorem OMA.solution : type_of% @OMA.S_mo_322457.main := DualRootProof.main_proof
