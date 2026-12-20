import OMAStatements.S_mo_186556
import Mathlib

namespace Sol

open OMA.S_mo_186556

variable {K A G : Type} [Field K] [CommRing A] [Algebra K A] [CommRing G] [Algebra K G]
variable {m : Ideal A} {q : K}

/-- On `m ^ j` the dilation acts as `q ^ j` modulo `m ^ (j + 1)`. -/
theorem L1 (D : Dilation m q) (j : ℕ) : ∀ x ∈ m ^ j, D.d x - q ^ j • x ∈ m ^ (j + 1) := by
  induction j with
  | zero =>
    intro x _
    simpa using D.fixed x
  | succ j ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      have hu := ih y hy
      have hv := D.tangent z hz
      have key : D.d (y * z) - q ^ (j + 1) • (y * z) =
          (algebraMap K A q) ^ j * (y * (D.d z - q • z))
            + (algebraMap K A q) * ((D.d y - q ^ j • y) * z)
            + (D.d y - q ^ j • y) * (D.d z - q • z) := by
        rw [map_mul]
        simp only [Algebra.smul_def, map_pow]
        ring
      rw [key]
      have h1 : y * (D.d z - q • z) ∈ m ^ (j + 1 + 1) := by
        have := Ideal.mul_mem_mul hy hv
        rw [← pow_add] at this
        exact this
      have h2 : (D.d y - q ^ j • y) * z ∈ m ^ (j + 1 + 1) := by
        have := Ideal.mul_mem_mul hu hz
        rw [← pow_succ] at this
        exact this
      have h3 : (D.d y - q ^ j • y) * (D.d z - q • z) ∈ m ^ (j + 1 + 1) := by
        have := Ideal.mul_mem_mul hu hv
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
        (Ideal.mul_mem_left _ _ h2)) h3
    · intro x y hx hy
      have e : D.d (x + y) - q ^ (j + 1) • (x + y) =
          (D.d x - q ^ (j + 1) • x) + (D.d y - q ^ (j + 1) • y) := by
        rw [map_add, smul_add]
        abel
      rw [e]
      exact Ideal.add_mem _ hx hy

/-- An eigenvector of weight `i` in `m ^ j` with `j ≠ i` lies in `m ^ (j + 1)`. -/
theorem L2 (D : Dilation m q) {i j : ℕ} (hij : j ≠ i) {x : A} (hx : D.d x = q ^ i • x)
    (hm : x ∈ m ^ j) : x ∈ m ^ (j + 1) := by
  have h1 := L1 D j x hm
  rw [hx, ← sub_smul] at h1
  have hc : q ^ i - q ^ j ≠ 0 := sub_ne_zero.2 (fun h => hij (D.distinct h).symm)
  have h2 := Submodule.smul_of_tower_mem (m ^ (j + 1)) (q ^ i - q ^ j)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2

theorem L3 (D : Dilation m q) {i : ℕ} {x : A} (hx : D.d x = q ^ i • x) : x ∈ m ^ i := by
  have key : ∀ j, j ≤ i → x ∈ m ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ j ih =>
      intro hj
      exact L2 D (by omega) hx (ih (by omega))
  exact key i le_rfl

theorem L4 (D : Dilation m q) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) {i : ℕ} {x : A}
    (hx : D.d x = q ^ i • x) (hm : x ∈ m ^ (i + 1)) : x = 0 := by
  apply hsep
  intro n
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    by_cases hn : n = i
    · rw [hn]
      exact hm
    · exact L2 D hn hx ih

theorem G1 (D : Dilation m q) (x : A) (n : ℕ) (h : ∀ k < n, D.parts x k = 0) :
    x - D.parts x n ∈ m ^ (n + 1) := by
  have hmem : ∀ k ∈ (D.parts x).support, k ≠ n → D.parts x k ∈ m ^ (n + 1) := by
    intro k _ hkn
    rcases Nat.lt_or_gt_of_ne hkn with hlt | hgt
    · rw [h k hlt]
      exact Submodule.zero_mem _
    · exact Ideal.pow_le_pow_right hgt (L3 D (D.eigen x k))
  have hx := D.expand x
  by_cases hn : n ∈ (D.parts x).support
  · rw [← Finset.add_sum_erase _ _ hn] at hx
    have e : x - D.parts x n = ∑ k ∈ (D.parts x).support.erase n, D.parts x k := by
      rw [sub_eq_iff_eq_add']
      exact hx.symm
    rw [e]
    exact sum_mem (fun k hk => hmem k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
  · rw [Finsupp.notMem_support_iff.1 hn, sub_zero, ← hx]
    exact sum_mem (fun k hk => hmem k hk (fun e => hn (e ▸ hk)))

theorem L5 (D : Dilation m q) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (n : ℕ) :
    ∀ x ∈ m ^ n, ∀ k < n, D.parts x k = 0 := by
  induction n with
  | zero =>
    intro x _ k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro x hx k hk
    have hx' : x ∈ m ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hx
    have hlow := ih x hx'
    by_cases hkn : k < n
    · exact hlow k hkn
    · have hk' : k = n := by omega
      rw [hk']
      have h1 := G1 D x n hlow
      have h2 : D.parts x n ∈ m ^ (n + 1) := by
        have := Ideal.sub_mem _ hx h1
        rwa [sub_sub_cancel] at this
      exact L4 D hsep (D.eigen x n) h2

theorem parts_mul (D : Dilation m q) (x y : A) : D.parts (x * y) =
    ∑ i ∈ (D.parts x).support, ∑ j ∈ (D.parts y).support,
      Finsupp.single (i + j) (D.parts x i * D.parts y j) := by
  conv_lhs => rw [← D.expand x, ← D.expand y]
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  apply D.purePart
  rw [map_mul, D.eigen, D.eigen, smul_mul_smul_comm, ← pow_add]

theorem parts_one (D : Dilation m q) : D.parts 1 = Finsupp.single 0 1 :=
  D.purePart 0 1 (by rw [map_one, pow_zero, one_smul])

section Cone

variable {a : A →ₐ[K] K} {b : G →ₐ[K] K}

noncomputable def eL (D : Dilation m q) (C : ConeRing m a b) : A →ₗ[K] G :=
  (Finsupp.lsum K C.s) ∘ₗ D.parts

theorem eL_apply (D : Dilation m q) (C : ConeRing m a b) (x : A) :
    eL D C x = ∑ i ∈ (D.parts x).support, C.s i (D.parts x i) := rfl

theorem eL_homog (D : Dilation m q) (C : ConeRing m a b) {i : ℕ} {y : A}
    (hy : D.d y = q ^ i • y) : eL D C y = C.s i y := by
  simp only [eL, LinearMap.comp_apply, D.purePart i y hy, Finsupp.lsum_single]

theorem eL_one (D : Dilation m q) (C : ConeRing m a b) : eL D C 1 = 1 := by
  simp only [eL, LinearMap.comp_apply, parts_one D, Finsupp.lsum_single]
  exact C.unit

theorem eL_mul (D : Dilation m q) (C : ConeRing m a b) (x y : A) :
    eL D C (x * y) = eL D C x * eL D C y := by
  have e1 : eL D C (x * y) = Finsupp.lsum K C.s (D.parts (x * y)) := rfl
  rw [e1, parts_mul D x y, map_sum]
  simp only [map_sum, Finsupp.lsum_single]
  rw [eL_apply, eL_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  exact C.product i j _ _ (L3 D (D.eigen x i)) (L3 D (D.eigen y j))

theorem eL_inj (D : Dilation m q) (C : ConeRing m a b)
    (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (x : A) (h : eL D C x = 0) : x = 0 := by
  rw [eL_apply] at h
  have hz := C.direct (D.parts x).support (D.parts x) (fun i _ => L3 D (D.eigen x i)) h
  have hX : ∀ i ∈ (D.parts x).support, D.parts x i = 0 := by
    intro i hi
    have h1 := (C.ker i (D.parts x i) (L3 D (D.eigen x i))).1 (hz i hi)
    exact L4 D hsep (D.eigen x i) h1
  rw [← D.expand x]
  exact Finset.sum_eq_zero hX

theorem eL_surj (D : Dilation m q) (C : ConeRing m a b)
    (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (g : G) : ∃ x, eL D C x = g := by
  obtain ⟨t, v, hv, hg⟩ := C.span g
  refine ⟨∑ i ∈ t, D.parts (v i) i, ?_⟩
  rw [map_sum, ← hg]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [eL_homog D C (D.eigen (v i) i)]
  have h1 : v i - D.parts (v i) i ∈ m ^ (i + 1) :=
    G1 D (v i) i (L5 D hsep i (v i) (hv i hi))
  have h2 : v i - D.parts (v i) i ∈ m ^ i :=
    Ideal.sub_mem _ (hv i hi) (L3 D (D.eigen (v i) i))
  have h3 := (C.ker i _ h2).2 h1
  rw [map_sub, sub_eq_zero] at h3
  exact h3.symm

theorem eL_vertex (D : Dilation m q) (C : ConeRing m a b) (ha : ∀ x, x ∈ m ↔ a x = 0)
    (x : A) : b (eL D C x) = a x := by
  rw [eL_apply, map_sum]
  conv_rhs => rw [← D.expand x]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases i with
  | zero => exact C.vertex _
  | succ i =>
    have hm : D.parts x (i + 1) ∈ m ^ (i + 1) := L3 D (D.eigen x (i + 1))
    rw [C.positive i _ hm]
    have hm1 : D.parts x (i + 1) ∈ m := Ideal.pow_le_self (Nat.succ_ne_zero i) hm
    exact ((ha _).1 hm1).symm

end Cone

theorem final (a : A →ₐ[K] K) (b : G →ₐ[K] K) (m : Ideal A) (ha : ∀ x, x ∈ m ↔ a x = 0)
    (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (q : K) (D : Dilation m q)
    (C : ConeRing m a b) : ∃ e : A ≃ₐ[K] G, ∀ x, b (e x) = a x := by
  let E : A →ₐ[K] G := AlgHom.ofLinearMap (eL D C) (eL_one D C) (eL_mul D C)
  have hinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact eL_inj D C hsep x hx
  have hsurj : Function.Surjective E := fun g => eL_surj D C hsep g
  exact ⟨AlgEquiv.ofBijective E ⟨hinj, hsurj⟩, fun x => eL_vertex D C ha x⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_186556.main :=
  fun a b m ha hsep q D C => Sol.final a b m ha hsep q D C
