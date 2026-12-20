import OMAStatements.S_mo_80608

namespace Sol

open Module

theorem mem_sec {k K I : Type} [Field k] [Field K] [Algebra k K]
    (A : I → Subalgebra k K) (h : I → K) (m : ℕ) (y : K) :
    y ∈ OMA.S_mo_80608.sec A h m ↔ ∀ i, h i ^ m * y ∈ A i := by
  unfold OMA.S_mo_80608.sec
  simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mulLeft_apply,
    Subalgebra.mem_toSubmodule]

theorem mem_forms {k K I : Type} [Field k] [Field K] [Algebra k K]
    (A : I → Subalgebra k K) (h : I → K) (m : ℕ) (ω : KaehlerDifferential k K) :
    ω ∈ OMA.S_mo_80608.forms A h m ↔ ∀ i, (h i ^ m) • ω ∈ OMA.S_mo_80608.loc (A i) := by
  unfold OMA.S_mo_80608.forms
  simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply]

theorem D_mem_loc {k K : Type} [Field k] [Field K] [Algebra k K]
    (B : Subalgebra k K) (f : K) (hf : f ∈ B) :
    KaehlerDifferential.D k K f ∈ OMA.S_mo_80608.loc B := by
  unfold OMA.S_mo_80608.loc
  rw [Submodule.restrictScalars_mem]
  exact Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩

theorem der_pow_zero {k K : Type} [Field k] [Field K] [Algebra k K] {M : Type*}
    [AddCommMonoid M] [Module K M] [Module k M] (D : Derivation k K M) (a : K) (N : ℕ)
    (hN : (N : K) = 0) : D (a ^ N) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, hN, zero_smul]

theorem natcast_ne {K : Type} [Field K] (p : ℕ) [CharP K p] (m : ℕ) (h0 : 0 < m) (hm : m < p) :
    (m : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

theorem der_mul_pow {k K : Type} [Field k] [Field K] [Algebra k K] (δ : Derivation k K K)
    (x c : K) (hx : δ x = 1) (hc : δ c = 0) (m : ℕ) :
    δ (c * x ^ m) = (m : K) * c * x ^ (m - 1) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, hc, hx]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one]
  ring

/-- Frobenius preserves linear independence over a perfect field. -/
theorem L_frob {k K : Type} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
    [CharP k p] [CharP K p] [PerfectRing k p] {d : ℕ} (v : Fin d → K)
    (hv : LinearIndependent k v) : LinearIndependent k (fun l => v l ^ p) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let c : Fin d → k := fun l => (frobeniusEquiv k p).symm (g l)
  have hcg : ∀ l, c l ^ p = g l := fun l => frobeniusEquiv_symm_pow_p k p (g l)
  have hsum : (∑ l, c l • v l) ^ p = 0 := by
    rw [sum_pow_char p]
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [smul_pow, hcg]
  have h0 : ∑ l, c l • v l = 0 := (pow_eq_zero_iff hp0).mp hsum
  intro l
  rw [← hcg l, hv c h0 l, zero_pow hp0]

/-- Powers of a coordinate are independent over the constants, below degree `p`. -/
theorem L_poly {k K : Type} [Field k] [Field K] [Algebra k K] (p : ℕ) [CharP K p]
    (δ : Derivation k K K) (x : K) (hx : δ x = 1) :
    ∀ d : ℕ, d < p → ∀ a : Fin d → K, (∀ j, δ (a j) = 0) →
      ∑ j : Fin d, a j * x ^ (j : ℕ) = 0 → ∀ j, a j = 0 := by
  intro d
  induction d with
  | zero =>
    intro _ a _ _ j
    exact j.elim0
  | succ d ih =>
    intro hd a ha hsum
    have hder : ∑ j : Fin (d + 1), ((j : ℕ) : K) * a j * x ^ ((j : ℕ) - 1) = 0 := by
      have h := congrArg δ hsum
      rw [map_sum, map_zero] at h
      rw [← h]
      exact Finset.sum_congr rfl (fun j _ => (der_mul_pow δ x (a j) hx (ha j) j).symm)
    rw [Fin.sum_univ_succ] at hder
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ,
      Nat.add_sub_cancel] at hder
    have hsucc : ∀ j : Fin d, a j.succ = 0 := by
      have hall := ih (by omega) (fun j => (((j : ℕ) + 1 : ℕ) : K) * a j.succ) ?_ ?_
      · intro j
        have h1 := hall j
        have hne : (((j : ℕ) + 1 : ℕ) : K) ≠ 0 :=
          natcast_ne p _ (by omega) (by have := j.isLt; omega)
        exact (mul_eq_zero.mp h1).resolve_left hne
      · intro j
        rw [Derivation.leibniz, ha, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
      · refine Eq.trans ?_ hder
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast
        ring
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · rw [Fin.sum_univ_succ] at hsum
      simp only [hsucc, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
        mul_one] at hsum
      exact hsum
    · exact hsucc i

theorem part1 {k K I : Type} [Field k] [Field K] [Algebra k K]
    (A : I → Subalgebra k K) (h : I → K) (N : ℕ) (hN : (N : K) = 0) :
    ∀ w ∈ LinearMap.range (OMA.S_mo_80608.diff A h N), ∀ i, ∃ f ∈ A i,
      h i ^ N • w = KaehlerDifferential.D k K f := by
  intro w hw i
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hw
  refine ⟨h i ^ N * (y : K), (mem_sec A h N y).mp y.2 i, ?_⟩
  show h i ^ N • KaehlerDifferential.D k K (y : K) = KaehlerDifferential.D k K (h i ^ N * y)
  rw [Derivation.leibniz, der_pow_zero _ _ N hN, smul_zero, add_zero]

theorem part3 {k K I : Type} [Field k] [Field K] [Algebra k K]
    (A : I → Subalgebra k K) (h : I → K) (N : ℕ) (hN : (N : K) = 0)
    (hforms : FiniteDimensional k (OMA.S_mo_80608.forms A h N)) :
    finrank k (LinearMap.range (OMA.S_mo_80608.diff A h N)) ≤
      finrank k (OMA.S_mo_80608.forms A h N) := by
  apply Submodule.finrank_mono
  intro w hw
  rw [mem_forms]
  intro i
  obtain ⟨f, hf, he⟩ := part1 A h N hN w hw i
  rw [he]
  exact D_mem_loc (A i) f hf

theorem part4 {k K I : Type} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p]
    (A : I → Subalgebra k K) (h : I → K) (n : ℕ)
    (hfin : ∀ m, FiniteDimensional k (OMA.S_mo_80608.sec A h m)) :
    finrank k (LinearMap.range (OMA.S_mo_80608.diff A h (p * (n + 1)))) +
        finrank k (OMA.S_mo_80608.sec A h (n + 1)) ≤
      finrank k (OMA.S_mo_80608.sec A h (p * (n + 1))) := by
  haveI := hfin (p * (n + 1))
  haveI := hfin (n + 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_80608.diff A h (p * (n + 1)))
  have hker : finrank k (OMA.S_mo_80608.sec A h (n + 1)) ≤
      finrank k (LinearMap.ker (OMA.S_mo_80608.diff A h (p * (n + 1)))) := by
    let b := Module.finBasis k (OMA.S_mo_80608.sec A h (n + 1))
    let c : Fin (finrank k (OMA.S_mo_80608.sec A h (n + 1))) → K :=
      fun l => ((b l : OMA.S_mo_80608.sec A h (n + 1)) : K)
    have hc : LinearIndependent k c :=
      b.linearIndependent.map' (OMA.S_mo_80608.sec A h (n + 1)).subtype (by simp)
    have hcp := L_frob p c hc
    have hmem : ∀ l, c l ^ p ∈ OMA.S_mo_80608.sec A h (p * (n + 1)) := by
      intro l
      rw [mem_sec]
      intro i
      have h1 := (mem_sec A h (n + 1) (c l)).mp (b l).2 i
      have e : h i ^ (p * (n + 1)) * c l ^ p = (h i ^ (n + 1) * c l) ^ p := by
        rw [mul_pow, ← pow_mul, mul_comm (n + 1) p]
      rw [e]
      exact pow_mem h1 p
    have hker_mem : ∀ l, (⟨c l ^ p, hmem l⟩ : OMA.S_mo_80608.sec A h (p * (n + 1))) ∈
        LinearMap.ker (OMA.S_mo_80608.diff A h (p * (n + 1))) := by
      intro l
      rw [LinearMap.mem_ker]
      show KaehlerDifferential.D k K (c l ^ p) = 0
      exact der_pow_zero _ _ p (CharP.cast_eq_zero K p)
    let e : Fin (finrank k (OMA.S_mo_80608.sec A h (n + 1))) →
        LinearMap.ker (OMA.S_mo_80608.diff A h (p * (n + 1))) :=
      fun l => ⟨⟨c l ^ p, hmem l⟩, hker_mem l⟩
    have he : LinearIndependent k e := by
      have hfun : ⇑((OMA.S_mo_80608.sec A h (p * (n + 1))).subtype.comp
          (LinearMap.ker (OMA.S_mo_80608.diff A h (p * (n + 1)))).subtype) ∘ e =
          fun l => c l ^ p := by
        funext l
        rfl
      apply LinearIndependent.of_comp ((OMA.S_mo_80608.sec A h (p * (n + 1))).subtype.comp
          (LinearMap.ker (OMA.S_mo_80608.diff A h (p * (n + 1)))).subtype)
      rw [hfun]
      exact hcp
    have := he.fintype_card_le_finrank
    simpa using this
  omega

theorem part2 {k K I : Type} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p]
    (A : I → Subalgebra k K) (h : I → K) (hA : ∀ i, h i ∈ A i)
    (x : K) (hx : x ∈ OMA.S_mo_80608.sec A h 1) (δ : Derivation k K K) (hδ : δ x = 1)
    (n : ℕ) (hfin : ∀ m, FiniteDimensional k (OMA.S_mo_80608.sec A h m)) :
    (p - 1) * finrank k (OMA.S_mo_80608.sec A h n) ≤
      finrank k (LinearMap.range (OMA.S_mo_80608.diff A h (p * (n + 1)))) := by
  haveI := hfin (p * (n + 1))
  haveI := hfin n
  have hp2 := (Fact.out : p.Prime).two_le
  let b := Module.finBasis k (OMA.S_mo_80608.sec A h n)
  let c : Fin (finrank k (OMA.S_mo_80608.sec A h n)) → K :=
    fun l => ((b l : OMA.S_mo_80608.sec A h n) : K)
  have hc : LinearIndependent k c :=
    b.linearIndependent.map' (OMA.S_mo_80608.sec A h n).subtype (by simp)
  have hcp := L_frob p c hc
  have hmem : ∀ (j : Fin (p - 1)) (l : Fin (finrank k (OMA.S_mo_80608.sec A h n))),
      x ^ ((j : ℕ) + 1) * c l ^ p ∈ OMA.S_mo_80608.sec A h (p * (n + 1)) := by
    intro j l
    rw [mem_sec]
    intro i
    have h1 := (mem_sec A h 1 x).mp hx i
    have h2 := (mem_sec A h n (c l)).mp (b l).2 i
    have hj : (j : ℕ) + 1 ≤ p := by have := j.isLt; omega
    have hexp : p * (n + 1) = (p - ((j : ℕ) + 1)) + ((j : ℕ) + 1) + n * p := by
      rw [Nat.sub_add_cancel hj]
      ring
    have e : h i ^ (p * (n + 1)) * (x ^ ((j : ℕ) + 1) * c l ^ p) =
        h i ^ (p - ((j : ℕ) + 1)) * (h i ^ 1 * x) ^ ((j : ℕ) + 1) * (h i ^ n * c l) ^ p := by
      rw [hexp]
      ring
    rw [e]
    exact mul_mem (mul_mem (pow_mem (hA i) _) (pow_mem h1 _)) (pow_mem h2 _)
  let v : Fin (p - 1) × Fin (finrank k (OMA.S_mo_80608.sec A h n)) →
      LinearMap.range (OMA.S_mo_80608.diff A h (p * (n + 1))) :=
    fun jl => ⟨KaehlerDifferential.D k K (x ^ ((jl.1 : ℕ) + 1) * c jl.2 ^ p),
      LinearMap.mem_range.mpr ⟨⟨_, hmem jl.1 jl.2⟩, rfl⟩⟩
  have hv : LinearIndependent k v := by
    let ψ : KaehlerDifferential k K →ₗ[k] K := (δ.liftKaehlerDifferential).restrictScalars k
    have hfun : ⇑(ψ.comp (LinearMap.range (OMA.S_mo_80608.diff A h (p * (n + 1)))).subtype) ∘ v =
        fun jl => (((jl.1 : ℕ) + 1 : ℕ) : K) * c jl.2 ^ p * x ^ (jl.1 : ℕ) := by
      funext jl
      show δ.liftKaehlerDifferential
          (KaehlerDifferential.D k K (x ^ ((jl.1 : ℕ) + 1) * c jl.2 ^ p)) = _
      rw [Derivation.liftKaehlerDifferential_comp_D, mul_comm (x ^ _),
        der_mul_pow δ x _ hδ (der_pow_zero δ _ p (CharP.cast_eq_zero K p)), Nat.add_sub_cancel]
    apply LinearIndependent.of_comp
      (ψ.comp (LinearMap.range (OMA.S_mo_80608.diff A h (p * (n + 1)))).subtype)
    rw [hfun, Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_prod_type] at hg
    have hg' : ∑ j : Fin (p - 1),
        ((((j : ℕ) + 1 : ℕ) : K) * ∑ l, g (j, l) • c l ^ p) * x ^ (j : ℕ) = 0 := by
      refine Eq.trans ?_ hg
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Algebra.smul_def]
      ring
    have hzero := L_poly p δ x hδ (p - 1) (by omega)
      (fun j => (((j : ℕ) + 1 : ℕ) : K) * ∑ l, g (j, l) • c l ^ p) ?_ hg'
    · rintro ⟨j, l⟩
      have h1 := hzero j
      have hne : (((j : ℕ) + 1 : ℕ) : K) ≠ 0 :=
        natcast_ne p _ (by omega) (by have := j.isLt; omega)
      have h2 : ∑ l, g (j, l) • c l ^ p = 0 := (mul_eq_zero.mp h1).resolve_left hne
      exact (Fintype.linearIndependent_iff.mp hcp) (fun l => g (j, l)) h2 l
    · intro j
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, map_sum,
        Finset.sum_eq_zero (fun l _ => ?_), smul_zero]
      rw [Derivation.map_smul, der_pow_zero δ _ p (CharP.cast_eq_zero K p), smul_zero]
  have := hv.fintype_card_le_finrank
  simpa [Fintype.card_prod, Fintype.card_fin] using this

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_80608.main := by
  intro k K I _ _ _ p _ _ _ _ A h hA x hx δ hδ n hfin hforms
  have hN : ((p * (n + 1) : ℕ) : K) = 0 := by
    rw [Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul]
  exact ⟨Sol.part1 A h (p * (n + 1)) hN, Sol.part2 p A h hA x hx δ hδ n hfin,
    Sol.part3 A h (p * (n + 1)) hN hforms, Sol.part4 p A h n hfin⟩
