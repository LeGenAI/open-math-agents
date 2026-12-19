import OMAStatements.S_mo_352276
import Mathlib.RingTheory.Finiteness.Ideal

namespace Sol

universe u v w

/-- Part 1: membership in every prime is membership in the nilradical. -/
theorem part1 {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] (I : Ideal B) (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → I ≤ p.comap φ.toRingHom) ↔
      I ≤ (nilradical A).comap φ.toRingHom := by
  constructor
  · intro h x hx
    rw [Ideal.mem_comap, mem_nilradical, nilpotent_iff_mem_prime]
    intro p hp
    exact h p hp hx
  · intro h p hp x hx
    have hx' := h hx
    rw [Ideal.mem_comap, mem_nilradical, nilpotent_iff_mem_prime] at hx'
    exact hx' p hp

/-- Elements of `I` become nilpotent under `ψ ∘ mk`. -/
theorem nilp {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] (I : Ideal B) (n : ℕ) (ψ : (B ⧸ I ^ (n + 1)) →ₐ[R] A)
    (x : B) (hx : x ∈ I) :
    IsNilpotent ((ψ.comp (Ideal.Quotient.mkₐ R (I ^ (n + 1)))) x) := by
  refine ⟨n + 1, ?_⟩
  have h0 : Ideal.Quotient.mkₐ R (I ^ (n + 1)) (x ^ (n + 1)) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hx (n + 1)
  rw [← map_pow, AlgHom.comp_apply, h0, map_zero]

/-- A nilpotent bound on the image of `I` kills a power of `I`. -/
theorem pow_le_ker {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] (I : Ideal B) (K : Ideal A) (φ : B →ₐ[R] A)
    (hI : I ≤ K.comap φ.toRingHom) (N : ℕ) (hK : K ^ N ≤ ⊥) :
    ∃ n : ℕ, I ^ (n + 1) ≤ RingHom.ker φ.toRingHom := by
  refine ⟨N, ?_⟩
  intro x hx
  rw [RingHom.mem_ker]
  have hmap : Ideal.map φ.toRingHom (I ^ (N + 1)) ≤ ⊥ := by
    rw [Ideal.map_pow]
    calc Ideal.map φ.toRingHom I ^ (N + 1) ≤ Ideal.map φ.toRingHom I ^ N :=
          Ideal.pow_le_pow_right (Nat.le_succ N)
      _ ≤ K ^ N := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hI) N
      _ ≤ ⊥ := hK
  exact Ideal.mem_bot.1 (hmap (Ideal.mem_map_of_mem φ.toRingHom hx))

/-- Generic comparison of the colimit with a subtype of `B →ₐ[R] A`. -/
theorem exists_equiv {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B]
    [Algebra R B] [CommRing A] [Algebra R A] (ε : B →ₐ[R] R) (P : (B →ₐ[R] A) → Prop)
    (h1 : ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
      P (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))))
    (h2 : ∀ φ : B →ₐ[R] A, P φ →
      ∃ n : ℕ, RingHom.ker ε.toRingHom ^ (n + 1) ≤ RingHom.ker φ.toRingHom) :
    ∃ e : OMA.S_mo_352276.FormalCompPt R B ε A ≃ {φ : B →ₐ[R] A // P φ},
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (OMA.S_mo_352276.formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  let f : OMA.S_mo_352276.FormalCompPt R B ε A → {φ : B →ₐ[R] A // P φ} :=
    Quotient.lift
      (fun x : OMA.S_mo_352276.InfinitesimalPt R B ε A =>
        (⟨x.2.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (x.1 + 1))), h1 x.1 x.2⟩ :
          {φ : B →ₐ[R] A // P φ}))
      (fun x y hxy => Subtype.ext hxy)
  have hinj : Function.Injective f := by
    intro q1 q2 h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q1
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q2
    exact Quotient.sound (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    rintro ⟨φ, hφ⟩
    obtain ⟨n, hn⟩ := h2 φ hφ
    refine ⟨Quotient.mk (OMA.S_mo_352276.formalCompSetoid R B ε A)
      ⟨n, Ideal.Quotient.liftₐ (RingHom.ker ε.toRingHom ^ (n + 1)) φ
        (fun a ha => RingHom.mem_ker.1 (hn ha))⟩, ?_⟩
    apply Subtype.ext
    exact Ideal.Quotient.liftₐ_comp (RingHom.ker ε.toRingHom ^ (n + 1)) φ
      (fun a ha => RingHom.mem_ker.1 (hn ha))
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun n ψ => rfl⟩

/-- Part 2. -/
theorem part2 {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] (ε : B →ₐ[R] R)
    (h : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A)) :
    ∃ e : OMA.S_mo_352276.FormalCompPt R B ε A ≃ OMA.S_mo_352276.SetTheoreticPt R B ε A,
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (OMA.S_mo_352276.formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  refine exists_equiv ε
    (fun φ => ∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ?_ ?_
  · intro n ψ
    refine (part1 (RingHom.ker ε.toRingHom) _).2 ?_
    intro x hx
    exact mem_nilradical.2 (nilp (RingHom.ker ε.toRingHom) n ψ x hx)
  · intro φ hφ
    have hφ' := (part1 (RingHom.ker ε.toRingHom) φ).1 hφ
    rcases h with hFG | hN
    · have hFG' : (Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom)).FG := hFG.map φ.toRingHom
      have hK : Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom) ≤ (0 : Ideal A).radical :=
        Ideal.map_le_iff_le_comap.2 hφ'
      obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hK hFG'
      exact pow_le_ker (RingHom.ker ε.toRingHom) (Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom))
        φ Ideal.le_comap_map N (hN.trans Ideal.zero_eq_bot.le)
    · obtain ⟨N, hN⟩ := hN
      exact pow_le_ker (RingHom.ker ε.toRingHom) (nilradical A) φ hφ' N
        (le_of_eq (hN.trans Ideal.zero_eq_bot))

/-- Part 3: naturality in `A`. -/
theorem part3 {R : Type u} {B : Type v} {A A' : Type w} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
    (f : A →ₐ[R] A') (φ : OMA.S_mo_352276.SetTheoreticPt R B ε A) :
    ∀ p : Ideal A', p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap (f.comp φ.1).toRingHom := by
  intro p hp x hx
  have hp' : (p.comap f.toRingHom).IsPrime := hp.comap f.toRingHom
  exact φ.2 (p.comap f.toRingHom) hp' hx

/-- Part 4: the fibre over the reduced section. -/
theorem part4 {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] (ε : B →ₐ[R] R) (J : Ideal A) (φ : B →ₐ[R] A) :
    (Ideal.Quotient.mkₐ R J).comp φ =
        (Ideal.Quotient.mkₐ R J).comp ((Algebra.ofId R A).comp ε) ↔
      RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom := by
  constructor
  · intro h x hx
    have hx' : ε x = 0 := RingHom.mem_ker.1 hx
    have hc := AlgHom.congr_fun h x
    simp only [AlgHom.comp_apply, hx', map_zero] at hc
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hc
    exact hc
  · intro h
    ext b
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply]
    rw [Ideal.Quotient.eq]
    have hb : b - algebraMap R B (ε b) ∈ RingHom.ker ε.toRingHom := by
      rw [RingHom.mem_ker]
      show ε (b - algebraMap R B (ε b)) = 0
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    have hb' : φ (b - algebraMap R B (ε b)) ∈ J := h hb
    rw [map_sub, AlgHom.commutes] at hb'
    exact hb'

/-- Part 5: nilpotent `J` containing the nilradical. -/
theorem part5 {R : Type u} {B : Type v} {A : Type w} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] (ε : B →ₐ[R] R) (J : Ideal A) (hJ : IsNilpotent J)
    (hle : nilradical A ≤ J) :
    ∃ eJ : OMA.S_mo_352276.FormalCompPt R B ε A ≃
        { φ : B →ₐ[R] A // RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom },
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (eJ (Quotient.mk (OMA.S_mo_352276.formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  refine exists_equiv ε (fun φ => RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom) ?_ ?_
  · intro n ψ x hx
    exact hle (mem_nilradical.2 (nilp (RingHom.ker ε.toRingHom) n ψ x hx))
  · intro φ hφ
    obtain ⟨N, hN⟩ := hJ
    exact pow_le_ker (RingHom.ker ε.toRingHom) J φ hφ N (le_of_eq (hN.trans Ideal.zero_eq_bot))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_352276.main := by
  intro R B _ _ _ ε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ φ
    exact Sol.part1 (RingHom.ker ε.toRingHom) φ
  · intro A _ _ h
    exact Sol.part2 ε h
  · intro A A' _ _ _ _ f φ
    exact Sol.part3 ε f φ
  · intro A _ _ J φ
    exact Sol.part4 ε J φ
  · intro A _ _ J hJ hle
    exact Sol.part5 ε J hJ hle
