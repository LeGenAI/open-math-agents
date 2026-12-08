import OMAStatements.S_mo_129277

namespace ConjugateGradientProof

open OMA.S_mo_129277
open Matrix

private theorem energy_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have ht : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  simpa only [ht] using Matrix.dotProduct_transpose_mulVec A u v

private theorem energy_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (u : Fin n → ℝ) :
    0 ≤ u ⬝ᵥ (A *ᵥ u) := by
  simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg u

private theorem generator_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) {j k : ℕ} (hj : j < k) :
    (fun w : Fin n → ℝ => A *ᵥ w)^[j] v ∈ krylov A v k :=
  Submodule.subset_span ⟨j, hj, rfl⟩

private theorem krylov_le_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (k : ℕ) :
    krylov A v k ≤ krylov A v (k + 1) := by
  unfold krylov
  apply Submodule.span_mono
  rintro _ ⟨j, hj, rfl⟩
  change j < k at hj
  exact ⟨j, show j < k + 1 by omega, rfl⟩

private theorem mulVec_mem_krylov_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (k : ℕ) {z : Fin n → ℝ} (hz : z ∈ krylov A v k) :
    A *ᵥ z ∈ krylov A v (k + 1) := by
  have hle : krylov A v k ≤ (krylov A v (k + 1)).comap A.mulVecLin := by
    unfold krylov
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j < k at hj
    change A *ᵥ ((fun w : Fin n → ℝ => A *ᵥ w)^[j] v) ∈ krylov A v (k + 1)
    exact Submodule.subset_span
      ⟨j.succ, Nat.succ_lt_succ hj,
        Function.iterate_succ_apply' (fun w : Fin n → ℝ => A *ᵥ w) j v⟩
  exact hle hz

private theorem krylov_succ_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (k : ℕ) {U : Submodule ℝ (Fin n → ℝ)}
    (hK : krylov A v k ≤ U)
    (hq : (fun w : Fin n → ℝ => A *ᵥ w)^[k] v ∈ U) :
    krylov A v (k + 1) ≤ U := by
  unfold krylov
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  change j < k + 1 at hj
  by_cases hj' : j < k
  · exact hK (generator_mem A v hj')
  · have he : j = k := by omega
    subst j
    exact hq

private theorem krylov_succ_decompose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (k : ℕ) {p z : Fin n → ℝ}
    (hp : p ∈ krylov A v (k + 1)) (hp' : p ∉ krylov A v k)
    (hz : z ∈ krylov A v (k + 1)) :
    ∃ u ∈ krylov A v k, ∃ t : ℝ, u + t • p = z := by
  let K := krylov A v k
  let q := (fun w : Fin n → ℝ => A *ᵥ w)^[k] v
  have hq : q ∈ K ⊔ Submodule.span ℝ {q} :=
    (le_sup_right : Submodule.span ℝ {q} ≤ K ⊔ Submodule.span ℝ {q})
      (Submodule.mem_span_singleton_self q)
  have hpq : p ∈ K ⊔ Submodule.span ℝ {q} :=
    krylov_succ_le A v k le_sup_left hq hp
  obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hpq
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
  have hp_eq : u + a • q = p := by rw [ha, he]
  have ha0 : a ≠ 0 := by
    intro ha0
    apply hp'
    have hu_eq : u = p := by simpa only [ha0, zero_smul, add_zero] using hp_eq
    rwa [hu_eq] at hu
  let U : Submodule ℝ (Fin n → ℝ) := K ⊔ Submodule.span ℝ {p}
  have hU : K ≤ U := le_sup_left
  have hpU : p ∈ U :=
    (le_sup_right : Submodule.span ℝ {p} ≤ U) (Submodule.mem_span_singleton_self p)
  have haq : a • q ∈ U := by
    have heq : p - u = a • q := by rw [← hp_eq]; abel
    rw [← heq]
    exact U.sub_mem hpU (hU hu)
  have hqU : q ∈ U := by
    have hm := U.smul_mem a⁻¹ haq
    rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at hm
  have hzU : z ∈ U := krylov_succ_le A v k hU hqU hz
  obtain ⟨u', hu', w', hw', he'⟩ := Submodule.mem_sup.mp hzU
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw'
  exact ⟨u', hu', t, by rw [ht, he']⟩

private structure CGInvariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (k : ℕ) (x r p : Fin n → ℝ) : Prop where
  iterate_mem : x - x0 ∈ krylov A (b - A *ᵥ x0) k
  residual_eq : r = b - A *ᵥ x
  residual_mem : r ∈ krylov A (b - A *ᵥ x0) (k + 1)
  residual_orthogonal : ∀ z ∈ krylov A (b - A *ᵥ x0) k, r ⬝ᵥ z = 0
  direction_sub_mem : p - r ∈ krylov A (b - A *ᵥ x0) k
  direction_orthogonal : ∀ z ∈ krylov A (b - A *ᵥ x0) k, p ⬝ᵥ (A *ᵥ z) = 0

private theorem cg_step_invariant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b x0 x r p : Fin n → ℝ} {k : ℕ}
    (h : CGInvariant A b x0 k x r p) :
    CGInvariant A b x0 (k + 1) (cgStep A (x, r, p)).1
      (cgStep A (x, r, p)).2.1 (cgStep A (x, r, p)).2.2 := by
  classical
  let v := b - A *ᵥ x0
  let K := krylov A v k
  let L := krylov A v (k + 1)
  have hKL : K ≤ L := krylov_le_succ A v k
  by_cases hr : r = 0
  · have hstep : cgStep A (x, r, p) = (x, 0, 0) := by
      simp only [cgStep, hr, zero_dotProduct, zero_div, zero_smul, add_zero, sub_zero]
    rw [hstep]
    refine ⟨hKL h.iterate_mem, hr.symm.trans h.residual_eq, Submodule.zero_mem _,
      fun z _ => zero_dotProduct z, ?_, fun z _ => zero_dotProduct (A *ᵥ z)⟩
    change (0 : Fin n → ℝ) - 0 ∈ L
    rw [sub_zero]
    exact L.zero_mem
  have hp : p ∈ L := by
    have hm := L.add_mem (hKL h.direction_sub_mem) h.residual_mem
    have he : p - r + r = p := by abel
    rwa [he] at hm
  have hp' : p ∉ K := by
    intro hpk
    have hm := K.sub_mem hpk h.direction_sub_mem
    have hrK : r ∈ K := by
      have he : p - (p - r) = r := by abel
      rwa [he] at hm
    exact hr (dotProduct_self_eq_zero.mp (h.residual_orthogonal r hrK))
  have hp0 : p ≠ 0 := by
    intro he
    apply hp'
    rw [he]
    exact K.zero_mem
  have hrr : (r ⬝ᵥ r) ≠ 0 := fun he => hr (dotProduct_self_eq_zero.mp he)
  have hpp : (p ⬝ᵥ (A *ᵥ p)) ≠ 0 := by
    have hpos : 0 < p ⬝ᵥ (A *ᵥ p) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hp0
    exact ne_of_gt hpos
  let a : ℝ := (r ⬝ᵥ r) / (p ⬝ᵥ (A *ᵥ p))
  let r' := r - a • (A *ᵥ p)
  let c : ℝ := (r' ⬝ᵥ r') / (r ⬝ᵥ r)
  change CGInvariant A b x0 (k + 1) (x + a • p) r' (r' + c • p)
  have ha0 : a ≠ 0 := div_ne_zero hrr hpp
  have ha_mul : a * (p ⬝ᵥ (A *ᵥ p)) = r ⬝ᵥ r := div_mul_cancel₀ _ hpp
  have hrp : r ⬝ᵥ p = r ⬝ᵥ r := by
    have he := h.residual_orthogonal (p - r) h.direction_sub_mem
    rw [dotProduct_sub] at he
    exact sub_eq_zero.mp he
  have hr'p : r' ⬝ᵥ p = 0 := by
    dsimp only [r']
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ p) p,
      ha_mul, hrp, sub_self]
  have hres : ∀ z ∈ L, r' ⬝ᵥ z = 0 := by
    intro z hz
    obtain ⟨u, hu, t, rfl⟩ := krylov_succ_decompose A v k hp hp' hz
    have hr'u : r' ⬝ᵥ u = 0 := by
      dsimp only [r']
      rw [sub_dotProduct, smul_dotProduct, h.residual_orthogonal u hu,
        dotProduct_comm (A *ᵥ p) u, energy_symm hA u p,
        h.direction_orthogonal u hu, smul_zero, sub_zero]
    rw [dotProduct_add, dotProduct_smul, hr'u, hr'p, smul_zero, add_zero]
  have hdir_p : (r' + c • p) ⬝ᵥ (A *ᵥ p) = 0 := by
    have hcross : r' ⬝ᵥ r' = -(a * (r' ⬝ᵥ (A *ᵥ p))) := by
      calc
        r' ⬝ᵥ r' = r' ⬝ᵥ (r - a • (A *ᵥ p)) := rfl
        _ = _ := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
            hres r h.residual_mem, zero_sub]
    have hc_mul : c * (r ⬝ᵥ r) = r' ⬝ᵥ r' := div_mul_cancel₀ _ hrr
    have hc : a * (c * (p ⬝ᵥ (A *ᵥ p))) = r' ⬝ᵥ r' := by
      calc
        _ = c * (a * (p ⬝ᵥ (A *ᵥ p))) := by ring
        _ = _ := by rw [ha_mul, hc_mul]
    apply eq_zero_of_ne_zero_of_mul_left_eq_zero ha0
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, hc, hcross, add_neg_cancel]
  refine ⟨?_, ?_, ?_, hres, ?_, ?_⟩
  · have he : x + a • p - x0 = (x - x0) + a • p := by abel
    rw [he]
    exact L.add_mem (hKL h.iterate_mem) (L.smul_mem a hp)
  · change r - a • (A *ᵥ p) = b - A *ᵥ (x + a • p)
    rw [h.residual_eq, mulVec_add, mulVec_smul]
    abel
  · let M := krylov A v (k + 1 + 1)
    change r - a • (A *ᵥ p) ∈ M
    exact M.sub_mem (krylov_le_succ A v (k + 1) h.residual_mem)
      (M.smul_mem a (mulVec_mem_krylov_succ A v (k + 1) hp))
  · have he : r' + c • p - r' = c • p := by abel
    rw [he]
    exact L.smul_mem c hp
  · intro z hz
    obtain ⟨u, hu, t, rfl⟩ := krylov_succ_decompose A v k hp hp' hz
    have hdir_u : (r' + c • p) ⬝ᵥ (A *ᵥ u) = 0 := by
      rw [add_dotProduct, smul_dotProduct, hres (A *ᵥ u) (mulVec_mem_krylov_succ A v k hu),
        h.direction_orthogonal u hu, smul_zero, add_zero]
    rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
      hdir_u, hdir_p, smul_zero, add_zero]

private theorem cg_invariant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x0 : Fin n → ℝ) (k : ℕ) :
    CGInvariant A b x0 k (cgState A b x0 k).1
      (cgState A b x0 k).2.1 (cgState A b x0 k).2.2 := by
  induction k with
  | zero =>
    let v := b - A *ᵥ x0
    change CGInvariant A b x0 0 x0 v v
    have hv : v ∈ krylov A v (0 + 1) :=
      generator_mem A v (show 0 < 0 + 1 by decide)
    have hK : krylov A v 0 = ⊥ := by
      have he : Set.Iio (0 : ℕ) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun j hj => Nat.not_lt_zero j hj)
      rw [krylov, he, Set.image_empty, Submodule.span_empty]
    refine ⟨?_, rfl, hv, ?_, ?_, ?_⟩
    · rw [sub_self]
      exact Submodule.zero_mem _
    · intro z hz
      change z ∈ krylov A v 0 at hz
      rw [hK, Submodule.mem_bot] at hz
      rw [hz, dotProduct_zero]
    · rw [sub_self]
      exact Submodule.zero_mem _
    · intro z hz
      change z ∈ krylov A v 0 at hz
      rw [hK, Submodule.mem_bot] at hz
      rw [hz, mulVec_zero, dotProduct_zero]
  | succ k ih =>
    have hstep : cgState A b x0 k.succ = cgStep A (cgState A b x0 k) :=
      Function.iterate_succ_apply' (cgStep A) k (x0, b - A *ᵥ x0, b - A *ᵥ x0)
    rw [hstep]
    exact cg_step_invariant hA ih

private theorem energy_min {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b x0 xs x y : Fin n → ℝ} (hxs : A *ᵥ xs = b) (K : Submodule ℝ (Fin n → ℝ))
    (hx : x - x0 ∈ K) (hy : y - x0 ∈ K)
    (horth : ∀ z ∈ K, (b - A *ᵥ x) ⬝ᵥ z = 0) :
    (xs - x) ⬝ᵥ (A *ᵥ (xs - x)) ≤ (xs - y) ⬝ᵥ (A *ᵥ (xs - y)) := by
  let e := xs - x
  let d := x - y
  have hd : d ∈ K := by
    have hm := K.sub_mem hx hy
    have he : (x - x0) - (y - x0) = d := by dsimp only [d]; abel
    rwa [he] at hm
  have hAe : A *ᵥ e = b - A *ᵥ x := by
    dsimp only [e]
    rw [mulVec_sub, hxs]
  have hde : d ⬝ᵥ (A *ᵥ e) = 0 := by
    rw [hAe, dotProduct_comm d (b - A *ᵥ x)]
    exact horth d hd
  have hed : e ⬝ᵥ (A *ᵥ d) = 0 := (energy_symm hA e d).trans hde
  have he : xs - y = e + d := by dsimp only [e, d]; abel
  change e ⬝ᵥ (A *ᵥ e) ≤ (xs - y) ⬝ᵥ (A *ᵥ (xs - y))
  simp only [he, mulVec_add, add_dotProduct, dotProduct_add, hde, hed, zero_add, add_zero]
  linarith only [energy_nonneg hA d]

private theorem residual_min_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (K : Submodule ℝ (Fin n → ℝ)) :
    ∃ g : Fin n → ℝ, g - x0 ∈ K ∧
      ∀ y : Fin n → ℝ, y - x0 ∈ K →
        (b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y) := by
  let F : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp A.mulVecLin
  let U := K.map F
  letI : CompleteSpace U := FiniteDimensional.complete ℝ U
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (b - A *ᵥ x0)
  have hv : U.starProjection v ∈ K.map F := U.starProjection_apply_mem v
  obtain ⟨d, hd, hdF⟩ := Submodule.mem_map.mp hv
  refine ⟨x0 + d, ?_, ?_⟩
  · have he : x0 + d - x0 = d := by abel
    rwa [he]
  intro y hy
  let u := b - A *ᵥ (x0 + d)
  let w := A *ᵥ (y - x0 - d)
  have hw : F (y - x0 - d) ∈ U := Submodule.mem_map_of_mem (K.sub_mem hy hd)
  have horth := Submodule.starProjection_inner_eq_zero (K := U) v _ hw
  rw [← hdF] at horth
  change inner ℝ (WithLp.toLp 2 (b - A *ᵥ x0) - WithLp.toLp 2 (A *ᵥ d))
    (WithLp.toLp 2 w) = 0 at horth
  rw [← WithLp.toLp_sub, EuclideanSpace.inner_toLp_toLp, star_trivial] at horth
  have hu : b - A *ᵥ x0 - A *ᵥ d = u := by
    dsimp only [u]
    rw [mulVec_add]
    abel
  rw [hu] at horth
  have horth' : u ⬝ᵥ w = 0 := (dotProduct_comm u w).trans horth
  have hyres : b - A *ᵥ y = u - w := by
    dsimp only [u, w]
    rw [mulVec_add, mulVec_sub, mulVec_sub]
    abel
  change u ⬝ᵥ u ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)
  simp only [hyres, sub_dotProduct, dotProduct_sub, horth', horth,
    sub_zero, zero_sub, sub_neg_eq_add]
  have hw0 : 0 ≤ w ⬝ᵥ w := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg w
  linarith only [hw0]

theorem main_proof : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ (b x0 xs : Fin n → ℝ), A *ᵥ xs = b → ∀ k : ℕ,
      ((cgState A b x0 k).1 - x0 ∈ krylov A (b - A *ᵥ x0) k) ∧
      (∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
        (xs - (cgState A b x0 k).1) ⬝ᵥ (A *ᵥ (xs - (cgState A b x0 k).1)) ≤
          (xs - y) ⬝ᵥ (A *ᵥ (xs - y))) ∧
      (∃ g : Fin n → ℝ, g - x0 ∈ krylov A (b - A *ᵥ x0) k ∧
        ∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
          (b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)) ∧
      (∀ g : Fin n → ℝ, g - x0 ∈ krylov A (b - A *ᵥ x0) k →
        (∀ y : Fin n → ℝ, y - x0 ∈ krylov A (b - A *ᵥ x0) k →
          (b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤ (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y)) →
        ((b - A *ᵥ g) ⬝ᵥ (b - A *ᵥ g) ≤
            (b - A *ᵥ (cgState A b x0 k).1) ⬝ᵥ (b - A *ᵥ (cgState A b x0 k).1)) ∧
        ((xs - (cgState A b x0 k).1) ⬝ᵥ (A *ᵥ (xs - (cgState A b x0 k).1)) ≤
            (xs - g) ⬝ᵥ (A *ᵥ (xs - g)))) := by
  intro n A hA b x0 xs hxs k
  let s := cgState A b x0 k
  let K := krylov A (b - A *ᵥ x0) k
  have hinv : CGInvariant A b x0 k s.1 s.2.1 s.2.2 := cg_invariant hA b x0 k
  have hx : s.1 - x0 ∈ K := hinv.iterate_mem
  have horth : ∀ z ∈ K, (b - A *ᵥ s.1) ⬝ᵥ z = 0 := by
    intro z hz
    rw [← hinv.residual_eq]
    exact hinv.residual_orthogonal z hz
  have hmin : ∀ y : Fin n → ℝ, y - x0 ∈ K →
      (xs - s.1) ⬝ᵥ (A *ᵥ (xs - s.1)) ≤ (xs - y) ⬝ᵥ (A *ᵥ (xs - y)) := by
    intro y hy
    exact energy_min hA hxs K hx hy horth
  exact ⟨hx, hmin, residual_min_exists A b x0 K, fun g hg hgmin =>
    ⟨hgmin s.1 hx, hmin g hg⟩⟩

end ConjugateGradientProof

theorem OMA.solution : type_of% @OMA.S_mo_129277.main := ConjugateGradientProof.main_proof
