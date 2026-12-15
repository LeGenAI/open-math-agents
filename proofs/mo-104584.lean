import OMAStatements.S_mo_104584

namespace TorsorFieldProof

open OMA.S_mo_104584
open Polynomial

section Division

variable {R : Type} [CommRing R] [IsDomain R]

lemma cancelLeading {p q : R[X]} (hq : 0 < q.natDegree)
    (hle : q.natDegree ≤ p.natDegree) :
    ∃ u : R[X], (C q.leadingCoeff * p - q * u).natDegree < p.natDegree := by
  have hp := ne_zero_of_natDegree_gt (lt_of_lt_of_le hq hle)
  have hq0 := ne_zero_of_natDegree_gt hq
  have hc := leadingCoeff_ne_zero.mpr hq0
  let u : R[X] := C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)
  have hu : u ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ X_ne_zero)
  have hl : C q.leadingCoeff * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hp
  have hr : q * u ≠ 0 := mul_ne_zero hq0 hu
  have he : (C q.leadingCoeff * p).degree = (q * u).degree := by
    rw [degree_eq_natDegree hl, degree_eq_natDegree hr, natDegree_C_mul hc,
      natDegree_mul hq0 hu]
    dsimp only [u]
    rw [natDegree_C_mul_X_pow _ _ (leadingCoeff_ne_zero.mpr hp), Nat.add_sub_of_le hle]
  have hlc : (C q.leadingCoeff * p).leadingCoeff = (q * u).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul]
    dsimp only [u]
    rw [leadingCoeff_C_mul_X_pow]
  refine ⟨u, ?_⟩
  by_cases hz : C q.leadingCoeff * p - q * u = 0
  · rw [hz, natDegree_zero]
    exact lt_of_lt_of_le hq hle
  have h := natDegree_lt_natDegree hz (degree_sub_lt_left he hl hlc)
  rwa [natDegree_C_mul hc] at h

-- Division over a domain, with a power of the leading coefficient as multiplier.
lemma scaledDivision (p q : R[X]) (hq : 0 < q.natDegree) :
    ∃ (n : ℕ) (u r : R[X]), C q.leadingCoeff ^ n * p = q * u + r ∧
      r.natDegree < q.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h N ih =>
    by_cases h : p.natDegree < q.natDegree
    · exact ⟨0, 0, p, by rw [pow_zero, one_mul, mul_zero, zero_add], h⟩
    obtain ⟨v, hv⟩ := cancelLeading hq (le_of_not_gt h)
    obtain ⟨m, u, r, he, hr⟩ := ih (p := C q.leadingCoeff * p - q * v) _ (hv.trans_eq hn) rfl
    refine ⟨m + 1, u + C q.leadingCoeff ^ m * v, r, ?_, hr⟩
    calc
      _ = C q.leadingCoeff ^ m * (C q.leadingCoeff * p - q * v) +
            q * (C q.leadingCoeff ^ m * v) := by rw [pow_succ]; ring
      _ = _ := by rw [he]; ring

lemma leastDegree (P : R[X] → Prop) (h : ∃ p, P p) :
    ∃ p, P p ∧ ∀ q, P q → p.natDegree ≤ q.natDegree := by
  let s : Set R[X] := {p | P p}
  have hs : s.Nonempty := h
  exact ⟨Function.argminOn natDegree s hs, Function.argminOn_mem natDegree s hs,
    fun _ hq => Function.argminOn_le natDegree s hq⟩

end Division

section Evaluation

variable {R F : Type} [CommRing R] [IsDomain R] [Field F]
variable (f : R[X] →+* F)

lemma constantNonzero (hf : Function.Injective (fun a : R => f (C a)))
    {a : R} (ha : a ≠ 0) : f (C a) ≠ 0 := by
  intro h
  apply ha
  apply hf
  change f (C a) = f (C 0)
  simp only [h, map_zero]

-- If the evaluation has a kernel, every nonzero value divides a nonzero constant
-- inside its image. Minimize degree among all polynomial multiples modulo the kernel.
lemma constantMultiple (hf : Function.Injective (fun a : R => f (C a)))
    {p : R[X]} (hp : p ≠ 0) (hpz : f p = 0)
    (hmin : ∀ v : R[X], v ≠ 0 ∧ f v = 0 → p.natDegree ≤ v.natDegree)
    {d : R[X]} (hd : f d ≠ 0) :
    ∃ (c : R) (w : R[X]), c ≠ 0 ∧ f (C c) = f d * f w := by
  have hd0 : d ≠ 0 := fun h => hd (by rw [h, map_zero])
  let P := fun v : R[X] => v ≠ 0 ∧ ∃ w : R[X], f v = f d * f w
  have hdP : P d := ⟨hd0, 1, by rw [map_one, mul_one]⟩
  obtain ⟨q, ⟨hq, w, hw⟩, hleast⟩ := leastDegree P ⟨d, hdP⟩
  by_cases hqdeg : q.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hqdeg
    have hc : q.coeff 0 ≠ 0 := fun h => hq (he.trans (by rw [h, map_zero]))
    refine ⟨q.coeff 0, w, hc, ?_⟩
    exact (congrArg f he).symm.trans hw
  have hpos := Nat.pos_of_ne_zero hqdeg
  have divAll : ∀ v : R[X], P v → ∃ (n : ℕ) (u : R[X]), C q.leadingCoeff ^ n * v = q * u := by
    rintro v ⟨_, b, hb⟩
    obtain ⟨n, u, r, he, hr⟩ := scaledDivision v q hpos
    have hr0 : r = 0 := by
      by_contra hne
      apply (not_le_of_gt hr)
      refine hleast r ⟨hne, C q.leadingCoeff ^ n * b - w * u, ?_⟩
      have er : r = C q.leadingCoeff ^ n * v - q * u := by
        rw [he, add_comm, add_sub_cancel_right]
      simp only [er, map_sub, map_mul, hb, hw]
      ring
    exact ⟨n, u, by rwa [hr0, add_zero] at he⟩
  obtain ⟨n, u, hu⟩ := divAll d hdP
  have hqf : f q ≠ 0 := by
    intro hz
    have h := congrArg f hu
    rw [map_mul, map_pow, map_mul, hz, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ (constantNonzero f hf (leadingCoeff_ne_zero.mpr hq))) hd h
  obtain ⟨m, v, hv⟩ := divAll p ⟨hp, 0, by rw [hpz, map_zero, mul_zero]⟩
  have hvz : f v = 0 := by
    have h := congrArg f hv
    rw [map_mul, hpz, mul_zero, map_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hqf
  have hc : q.leadingCoeff ^ m ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)
  rw [← map_pow (C : R →+* R[X])] at hv
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hv
    exact mul_ne_zero (C_ne_zero.mpr hc) hp hv
  have he := congrArg natDegree hv
  rw [natDegree_C_mul hc, natDegree_mul hq hv0] at he
  have hle := hmin v ⟨hv0, hvz⟩
  omega

-- For a relation of least degree, the remainder of any relation of smaller
-- degree is zero. This lets divisibility of constants descend after scaling.
lemma descendConstant {p : R[X]} (hpz : f p = 0) (hpos : 0 < p.natDegree)
    (hmin : ∀ v : R[X], v ≠ 0 ∧ f v = 0 → p.natDegree ≤ v.natDegree)
    (a c : R) (b : R[X]) (h : f (C c) = f (C a) * f b) :
    ∃ m : ℕ, a ∣ p.leadingCoeff ^ m * c := by
  obtain ⟨m, u, r, he, hr⟩ := scaledDivision b p hpos
  have her : f (C p.leadingCoeff) ^ m * f b = f r := by
    have ht := congrArg f he
    rw [map_mul, map_pow, map_add, map_mul, hpz, zero_mul, zero_add] at ht
    exact ht
  have heq : C (p.leadingCoeff ^ m * c) - C a * r = 0 := by
    by_contra hn
    have hz : f (C (p.leadingCoeff ^ m * c) - C a * r) = 0 := by
      simp only [map_sub, map_mul, map_pow, h, ← her]
      ring
    have hle := hmin _ ⟨hn, hz⟩
    have hlt : (C (p.leadingCoeff ^ m * c) - C a * r).natDegree < p.natDegree := by
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      rw [natDegree_C]
      exact max_lt_iff.mpr ⟨hpos, lt_of_le_of_lt (natDegree_C_mul_le a r) hr⟩
    exact (not_le_of_gt hlt) hle
  have hl := congrArg leadingCoeff (sub_eq_zero.mp heq)
  rw [leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C] at hl
  exact ⟨m, r.leadingCoeff, hl⟩

lemma descendPowers (hf : Function.Injective (fun a : R => f (C a)))
    (d : R[X]) (hd : f d ≠ 0) :
    ∃ e : R, e ≠ 0 ∧ ∀ (a : R) (n : ℕ) (b : R[X]),
      f d ^ n = f (C a) * f b → ∃ m : ℕ, a ∣ e ^ m := by
  by_cases hker : ∃ p : R[X], p ≠ 0 ∧ f p = 0
  · obtain ⟨p, ⟨hp, hpz⟩, hmin⟩ := leastDegree (fun p : R[X] => p ≠ 0 ∧ f p = 0) hker
    have hpos : 0 < p.natDegree := by
      apply Nat.pos_of_ne_zero
      intro hz
      have he := eq_C_of_natDegree_eq_zero hz
      have hc : p.coeff 0 ≠ 0 := fun h => hp (he.trans (by rw [h, map_zero]))
      exact constantNonzero f hf hc ((congrArg f he).symm.trans hpz)
    obtain ⟨c, w, hc, hw⟩ := constantMultiple f hf hp hpz hmin hd
    refine ⟨p.leadingCoeff * c, mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hc, ?_⟩
    intro a n b hb
    have h : f (C (c ^ n)) = f (C a) * f (b * w ^ n) := by
      simp only [map_pow, map_mul, hw, mul_pow, hb, mul_assoc]
    obtain ⟨m, v, hv⟩ := descendConstant f hpz hpos hmin a (c ^ n) (b * w ^ n) h
    refine ⟨m + n, v * p.leadingCoeff ^ n * c ^ m, ?_⟩
    calc
      _ = (p.leadingCoeff ^ m * c ^ n) * p.leadingCoeff ^ n * c ^ m := by
        rw [mul_pow, pow_add, pow_add]
        ring
      _ = _ := by rw [hv]; ring
  · have hd0 : d ≠ 0 := fun h => hd (by rw [h, map_zero])
    refine ⟨d.leadingCoeff, leadingCoeff_ne_zero.mpr hd0, ?_⟩
    intro a n b hb
    have he : d ^ n - C a * b = 0 := by
      by_contra hn
      exact hker ⟨_, hn, by rw [map_sub, map_pow, map_mul, hb, sub_self]⟩
    have hl := congrArg leadingCoeff (sub_eq_zero.mp he)
    rw [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C] at hl
    exact ⟨n, b.leadingCoeff, hl⟩

end Evaluation

section Subalgebras

variable {k F : Type} [Field k] [Field F] [Algebra k F]

-- Every nonzero element of S divides some power of a fixed nonzero d in A.
def HasDenominator (S A : Subalgebra k F) : Prop :=
  ∃ d : F, d ∈ A ∧ d ≠ 0 ∧ ∀ a : F, a ∈ S → a ≠ 0 →
    ∃ (n : ℕ) (b : F), b ∈ A ∧ d ^ n = a * b

lemma removeGenerator (S B : Subalgebra k F) (hSB : S ≤ B) (t : F)
    (h : HasDenominator S ((Algebra.adjoin B {t}).restrictScalars k)) :
    HasDenominator S B := by
  obtain ⟨d, hd, hd0, hdiv⟩ := h
  let f : B[X] →+* F := (aeval t : B[X] →ₐ[B] F).toRingHom
  have hC (a : B) : f (C a) = (a : F) := aeval_C t a
  have hf : Function.Injective (fun a : B => f (C a)) := by
    intro a b hab
    exact Subtype.ext ((hC a).symm.trans (hab.trans (hC b)))
  change d ∈ Algebra.adjoin B {t} at hd
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval B t hd
  change f q = d at hq
  obtain ⟨e, he, hediv⟩ := descendPowers f hf q (by rw [hq]; exact hd0)
  refine ⟨(e : F), e.property, mt (Subalgebra.coe_eq_zero B).mp he, ?_⟩
  intro a ha ha0
  let a' : B := ⟨a, hSB ha⟩
  obtain ⟨n, b, hb, heq⟩ := hdiv a ha ha0
  change b ∈ Algebra.adjoin B {t} at hb
  obtain ⟨v, hv⟩ := Algebra.adjoin_mem_exists_aeval B t hb
  change f v = b at hv
  have hval : f q ^ n = f (C a') * f v := by
    rw [hq, hC, hv]
    exact heq
  obtain ⟨m, z, hz⟩ := hediv a' n v hval
  refine ⟨m, (z : F), z.property, ?_⟩
  calc
    (e : F) ^ m = ((e ^ m : B) : F) := (Subalgebra.coe_pow B e m).symm
    _ = a * (z : F) := congrArg (fun y : B => (y : F)) hz

lemma removeGenerators (x : F) (s : Finset F) :
    HasDenominator (Algebra.adjoin k {x}) (Algebra.adjoin k ({x} ∪ (s : Set F))) →
      HasDenominator (Algebra.adjoin k {x}) (Algebra.adjoin k {x}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.union_empty]
    exact fun h => h
  | insert t s _ ih =>
    rw [Finset.coe_insert, Set.union_insert, ← Set.union_singleton,
      Algebra.adjoin_union_eq_adjoin_adjoin]
    intro h
    exact ih (removeGenerator _ _ (Algebra.adjoin_mono Set.subset_union_left) t h)

lemma algebraicOfDenominator (x : F)
    (h : HasDenominator (Algebra.adjoin k {x}) (Algebra.adjoin k {x})) :
    IsAlgebraic k x := by
  by_contra htr
  have hinj : Function.Injective (aeval x : k[X] →ₐ[k] F) :=
    transcendental_iff_injective.mp htr
  obtain ⟨d, hd, hd0, hdiv⟩ := h
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval k x hd
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hq
    exact hd0 hq.symm
  let p : k[X] := q * X + C 1
  have hp : 0 < p.natDegree := by
    dsimp only [p]
    rw [natDegree_add_C, natDegree_mul_X hq0]
    exact Nat.succ_pos _
  have hp0 : aeval x p ≠ 0 := by
    intro hz
    exact ne_zero_of_natDegree_gt hp
      (hinj (hz.trans (map_zero (aeval x : k[X] →ₐ[k] F)).symm))
  have hmem : aeval x p ∈ Algebra.adjoin k {x} := aeval_mem_adjoin_singleton k x
  obtain ⟨n, b, hb, he⟩ := hdiv _ hmem hp0
  obtain ⟨r, hr⟩ := Algebra.adjoin_mem_exists_aeval k x hb
  have hdvd : p ∣ q ^ n := by
    refine ⟨r, hinj ?_⟩
    rw [map_pow, map_mul, hq, hr]
    exact he
  have hcop : IsCoprime p q := by
    refine ⟨1, -X, ?_⟩
    dsimp only [p]
    rw [map_one]
    ring
  have hcopPow : IsCoprime p (q ^ n) := hcop.pow_right
  exact not_isUnit_of_natDegree_pos p hp (hcopPow.isUnit_of_dvd hdvd)

lemma algebraicOfFinitelyGenerated (A : Subalgebra k F) (hfg : A.FG) (hfield : IsField A)
    {x : F} (hx : x ∈ A) : IsAlgebraic k x := by
  obtain ⟨s, hs⟩ := hfg
  have he : Algebra.adjoin k ({x} ∪ (s : Set F)) = A := by
    apply Algebra.adjoin_eq_of_le
    · apply Set.union_subset (Set.singleton_subset_iff.mpr hx)
      rw [← hs]
      exact Algebra.subset_adjoin
    · rw [← hs]
      exact Algebra.adjoin_mono Set.subset_union_right
  apply algebraicOfDenominator x
  apply removeGenerators x s
  rw [he]
  refine ⟨1, A.one_mem, one_ne_zero, ?_⟩
  intro a ha ha0
  let a' : A := ⟨a, Algebra.adjoin_singleton_le hx ha⟩
  have ha' : a' ≠ 0 := fun h => ha0 ((Subalgebra.coe_eq_zero A).mpr h)
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel ha'
  refine ⟨0, (b : F), b.property, ?_⟩
  rw [pow_zero]
  exact congrArg (fun z : A => (z : F)) hb.symm

lemma fieldOfFaithfullyFlat (A : Subalgebra k F) (h : Module.FaithfullyFlat A F) :
    IsField A := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have ha0 : (a : F) ≠ 0 := mt (Subalgebra.coe_eq_zero A).mp ha
  have htop : Ideal.span ({a} : Set A) • (⊤ : Submodule A F) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have hy : a • ((a : F)⁻¹ * y) ∈ Ideal.span ({a} : Set A) • (⊤ : Submodule A F) :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top
    change (a : F) * ((a : F)⁻¹ * y) ∈ Ideal.span ({a} : Set A) • (⊤ : Submodule A F) at hy
    rwa [mul_inv_cancel_left₀ ha0] at hy
  have hI := ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top A F).mp h).2 _ htop
  exact (Ideal.span_singleton_eq_top.mp hI).exists_right_inv

end Subalgebras

theorem main_proof :
    ∀ (k F ι : Type) [Field k] [Field F] [Algebra k F] (A : ι → Subalgebra k F),
      (∀ i, (A i).FG) →
      (∀ i, Module.FaithfullyFlat (A i) F) →
      (∀ x : F, ∃ i, x ∈ A i) →
      (∀ i, IsField (A i)) ∧ Algebra.IsAlgebraic k F := by
  intro k F ι _ _ _ A hfg hflat hcover
  have fields : ∀ i, IsField (A i) := fun i => fieldOfFaithfullyFlat (A i) (hflat i)
  refine ⟨fields, ⟨?_⟩⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact algebraicOfFinitelyGenerated (A i) (hfg i) (fields i) hi

end TorsorFieldProof

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := TorsorFieldProof.main_proof
