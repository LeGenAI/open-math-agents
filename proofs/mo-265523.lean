import OMAStatements.S_mo_265523
import Mathlib

namespace Sol

open OMA.S_mo_265523

noncomputable section

section General

variable {R E : Type} [CommRing R] [Ring E] [Algebra R E]

theorem d_one (D : S1DGA R E) : D.d 1 = 0 := by
  have h := D.d_leibniz 1 1
  simp only [mul_one, one_mul, D.ε_one] at h
  exact left_eq_add.mp h

theorem iota_one (D : S1DGA R E) : D.ι 1 = 0 := by
  have h := D.ι_leibniz 1 1
  simp only [mul_one, one_mul, D.ε_one] at h
  exact left_eq_add.mp h

theorem pow_props (D : S1DGA R E) (C : S1Connection D) (k : ℕ) :
    D.ε ((D.d C.θ) ^ k) = (D.d C.θ) ^ k ∧ D.ι ((D.d C.θ) ^ k) = 0 ∧
      D.d ((D.d C.θ) ^ k) = 0 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_zero, D.ε_one]
    · rw [pow_zero, iota_one D]
    · rw [pow_zero, d_one D]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hεΩ : D.ε (D.d C.θ) = D.d C.θ := by rw [D.ε_d, C.ε_θ, map_neg, neg_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, D.ε_mul, h1, hεΩ]
    · rw [pow_succ, D.ι_leibniz, h2, h1, C.ι_curv, zero_mul, mul_zero, add_zero]
    · rw [pow_succ, D.d_leibniz, h3, h1, D.d_sq, zero_mul, mul_zero, add_zero]

theorem iota_T (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (e : E) :
    D.ι ((D.d C.θ) ^ k * e - (D.d C.θ) ^ k * C.θ * D.ι e) = 0 := by
  obtain ⟨h1, h2, _⟩ := pow_props D C k
  simp only [map_sub, D.ι_leibniz, D.ε_mul, h1, h2, C.ι_θ, C.ε_θ, D.ι_sq]
  noncomm_ring

theorem d_T (D : S1DGA R E) (C : S1Connection D) (k : ℕ) (e : E)
    (he : D.d (D.ι e) + D.ι (D.d e) = 0) :
    D.d ((D.d C.θ) ^ k * e - (D.d C.θ) ^ k * C.θ * D.ι e) =
      ((D.d C.θ) ^ k * D.d e - (D.d C.θ) ^ k * C.θ * D.ι (D.d e)) -
        (D.d C.θ) ^ (k + 1) * D.ι e := by
  have hde : D.d (D.ι e) = -D.ι (D.d e) := eq_neg_of_add_eq_zero_left he
  obtain ⟨h1, _, h3⟩ := pow_props D C k
  simp only [map_sub, D.d_leibniz, D.ε_mul, h1, h3, C.ε_θ, hde, pow_succ]
  noncomm_ring

theorem cw_apply (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E) :
    chernWeilMap D C N f =
      ∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k)) :=
  rfl

theorem cd_apply (D : S1DGA R E) (N : ℕ) (f : Fin (N + 1) → E) (k : Fin (N + 1)) :
    cartanDiff D N f k =
      if h : k.val = 0 then D.d (f k) else D.d (f k) - D.ι (f ⟨k.val - 1, by omega⟩) :=
  rfl

theorem lie_apply (D : S1DGA R E) (x : E) : lieDeriv D x = D.d (D.ι x) + D.ι (D.d x) :=
  rfl

theorem iota_cw (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (g : Fin (N + 1) → E) :
    D.ι (chernWeilMap D C N g) = 0 := by
  rw [cw_apply, map_sum]
  exact Finset.sum_eq_zero (fun k _ => iota_T D C k.val (g k))

theorem term_dS (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E)
    (k : Fin (N + 1)) :
    (D.d C.θ) ^ k.val * cartanDiff D N f k -
        (D.d C.θ) ^ k.val * C.θ * D.ι (cartanDiff D N f k) =
      ((D.d C.θ) ^ k.val * D.d (f k) - (D.d C.θ) ^ k.val * C.θ * D.ι (D.d (f k))) -
        (if h : k.val = 0 then (0 : E) else
          (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)) := by
  rw [cd_apply]
  split_ifs with h
  · rw [sub_zero]
  · rw [map_sub, D.ι_sq, sub_zero, mul_sub]
    abel

theorem shiftG (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E) :
    ∑ k : Fin (N + 1), (if h : k.val = 0 then (0 : E) else
        (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)) =
      ∑ i : Fin N, (D.d C.θ) ^ ((Fin.castSucc i).val + 1) * D.ι (f (Fin.castSucc i)) := by
  rw [Fin.sum_univ_succ]
  have h0 : (0 : Fin (N + 1)).val = 0 := rfl
  rw [dif_pos h0, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : ¬ ((Fin.succ i).val = 0) := fun h => Nat.succ_ne_zero _ h
  rw [dif_neg hi]
  rfl

theorem d_cw (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E)
    (hinv : ∀ k, D.d (D.ι (f k)) + D.ι (D.d (f k)) = 0)
    (hN : (D.d C.θ) ^ (N + 1) = 0) :
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  have hL : D.d (chernWeilMap D C N f) =
      ∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * D.d (f k) -
          (D.d C.θ) ^ k.val * C.θ * D.ι (D.d (f k))) -
        ∑ k : Fin (N + 1), (D.d C.θ) ^ (k.val + 1) * D.ι (f k) := by
    rw [cw_apply, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => d_T D C k.val (f k) (hinv k))
  have hR : chernWeilMap D C N (cartanDiff D N f) =
      ∑ k : Fin (N + 1), ((D.d C.θ) ^ k.val * D.d (f k) -
          (D.d C.θ) ^ k.val * C.θ * D.ι (D.d (f k))) -
        ∑ k : Fin (N + 1), (if h : k.val = 0 then (0 : E) else
          (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)) := by
    rw [cw_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_dS D C N f k)
  have hS : ∑ k : Fin (N + 1), (D.d C.θ) ^ (k.val + 1) * D.ι (f k) =
      ∑ i : Fin N, (D.d C.θ) ^ ((Fin.castSucc i).val + 1) * D.ι (f (Fin.castSucc i)) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, hN, zero_mul, add_zero]
  rw [hL, hR, hS, shiftG D C N f]

theorem dS_sq (D : S1DGA R E) (N : ℕ) (f : Fin (N + 1) → E)
    (hinv : ∀ k, D.d (D.ι (f k)) + D.ι (D.d (f k)) = 0) :
    cartanDiff D N (cartanDiff D N f) = 0 := by
  have key : ∀ k, D.d (D.ι (f k)) = -D.ι (D.d (f k)) :=
    fun k => eq_neg_of_add_eq_zero_left (hinv k)
  funext k
  simp only [cd_apply, Pi.zero_apply]
  split_ifs <;> simp only [map_sub, D.d_sq, D.ι_sq, key] <;> abel

theorem cd_zero (D : S1DGA R E) (N : ℕ) (f : Fin (N + 1) → E)
    (hd : ∀ k, D.d (f k) = 0) (hi : ∀ k, D.ι (f k) = 0) : cartanDiff D N f = 0 := by
  funext k
  rw [cd_apply, Pi.zero_apply]
  split_ifs
  · exact hd k
  · rw [hd k, hi, sub_zero]

theorem inv_of_A (D : S1DGA R E) (A : Submodule R E) (hA : A ≤ invSubmodule D) {N : ℕ}
    (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
    ∀ k, D.d (D.ι (f k)) + D.ι (D.d (f k)) = 0 := by
  intro k
  have h := LinearMap.mem_ker.mp (hA (hf k))
  rw [lie_apply] at h
  exact h

theorem cw_basic (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E)
    (hinv : ∀ k, D.d (D.ι (f k)) + D.ι (D.d (f k)) = 0)
    (hN : (D.d C.θ) ^ (N + 1) = 0) :
    chernWeilMap D C N f ∈ basicSubmodule D := by
  refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (iota_cw D C N f),
    LinearMap.mem_ker.mpr ?_⟩
  rw [lie_apply, iota_cw, map_zero, d_cw D C N f hinv hN, iota_cw, add_zero]

theorem cw_memZ (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (A : Submodule R E)
    (hA : A ≤ invSubmodule D) (hN : (D.d C.θ) ^ (N + 1) = 0) (f : Fin (N + 1) → E)
    (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N)) :
    chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d := by
  obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
  have hfA : ∀ k, f k ∈ A := fun k => (Submodule.mem_pi.mp hf1) k (Set.mem_univ k)
  have hinv := inv_of_A D A hA f hfA
  refine Submodule.mem_inf.mpr ⟨cw_basic D C N f hinv hN, LinearMap.mem_ker.mpr ?_⟩
  rw [d_cw D C N f hinv hN, LinearMap.mem_ker.mp hf2, map_zero]

theorem exists_HPhi (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (A : Submodule R E)
    (hA : A ≤ invSubmodule D) (hN : (D.d C.θ) ^ (N + 1) = 0) :
    ∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
      ∀ (f : Fin (N + 1) → E)
        (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
        (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
          Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩ := by
  let φ : ↥(Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N)) →ₗ[R]
      ↥(basicSubmodule D ⊓ LinearMap.ker D.d) :=
    LinearMap.codRestrict (basicSubmodule D ⊓ LinearMap.ker D.d)
      ((chernWeilMap D C N).comp
        (Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N)).subtype)
      (fun z => cw_memZ D C N A hA hN z.1 z.2)
  refine ⟨Submodule.mapQ
    ((LinearMap.range ((cartanDiff D N).domRestrict
      (Submodule.pi Set.univ (fun _ => A)))).comap
        (Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N)).subtype)
    ((LinearMap.range (D.d.domRestrict (basicSubmodule D))).comap
        (basicSubmodule D ⊓ LinearMap.ker D.d).subtype) φ ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hz)
    have hy' : cartanDiff D N y.1 = z.1 := hy
    have hyA : ∀ k, y.1 k ∈ A := fun k => (Submodule.mem_pi.mp y.2) k (Set.mem_univ k)
    have hinv := inv_of_A D A hA y.1 hyA
    refine Submodule.mem_comap.mpr (Submodule.mem_comap.mpr (LinearMap.mem_range.mpr
      ⟨⟨chernWeilMap D C N y.1, cw_basic D C N y.1 hinv hN⟩, ?_⟩))
    show D.d (chernWeilMap D C N y.1) = chernWeilMap D C N z.1
    rw [d_cw D C N y.1 hinv hN, hy']
  · intro f hf hΦ
    first
    | rfl
    | (rw [Submodule.mapQ_apply]; rfl)
    | rw [Submodule.mapQ_apply]

end General

theorem part1 : ∀ (R E : Type) [CommRing R] [Ring E] [Algebra R E]
        (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (A : Submodule R E),
      A ≤ invSubmodule D →
      (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) →
      (D.d C.θ) ^ (N + 1) = 0 →
      (∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) →
        cartanDiff D N (cartanDiff D N f) = 0 ∧
        chernWeilMap D C N f ∈ basicSubmodule D ∧
        D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f)) ∧
      (∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
        ∀ (f : Fin (N + 1) → E)
          (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
          (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
          HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
            Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩) := by
  intro R E _ _ _ D C N A hA _ hN
  refine ⟨fun f hf => ?_, exists_HPhi D C N A hA hN⟩
  have hinv := inv_of_A D A hA f hf
  exact ⟨dS_sq D N f hinv, cw_basic D C N f hinv hN, d_cw D C N f hinv hN⟩

section Model

variable (K : Type) [Field K]

def iotaL : DualNumber (DualNumber K) →ₗ[K] DualNumber (DualNumber K) where
  toFun e := TrivSqZeroExt.inl e.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def epsL : DualNumber (DualNumber K) →ₗ[K] DualNumber (DualNumber K) where
  toFun e := TrivSqZeroExt.inl e.fst + TrivSqZeroExt.inr (-e.snd)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

def dL (w : DualNumber K) : DualNumber (DualNumber K) →ₗ[K] DualNumber (DualNumber K) where
  toFun e := TrivSqZeroExt.inl (w * e.snd)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

theorem iotaL_apply (e : DualNumber (DualNumber K)) :
    iotaL K e = TrivSqZeroExt.inl e.snd := rfl

theorem epsL_apply (e : DualNumber (DualNumber K)) :
    epsL K e = TrivSqZeroExt.inl e.fst + TrivSqZeroExt.inr (-e.snd) := rfl

theorem dL_apply (w : DualNumber K) (e : DualNumber (DualNumber K)) :
    dL K w e = TrivSqZeroExt.inl (w * e.snd) := rfl

def mkD (w : DualNumber K) : S1DGA K (DualNumber (DualNumber K)) where
  d := dL K w
  ι := iotaL K
  ε := epsL K
  d_sq x := by ext <;> simp [dL_apply]
  ι_sq x := by ext <;> simp [iotaL_apply]
  ε_invol x := by ext <;> simp [epsL_apply]
  ε_mul x y := by ext <;> simp [epsL_apply] <;> ring
  ε_one := by ext <;> simp [epsL_apply]
  ε_d x := by ext <;> simp [epsL_apply, dL_apply] <;> ring
  ε_ι x := by ext <;> simp [epsL_apply, iotaL_apply] <;> ring
  d_leibniz x y := by ext <;> simp [epsL_apply, dL_apply] <;> ring
  ι_leibniz x y := by ext <;> simp [epsL_apply, iotaL_apply] <;> ring

theorem mkD_d (w : DualNumber K) : (mkD K w).d = dL K w := rfl

theorem mkD_iota (w : DualNumber K) : (mkD K w).ι = iotaL K := rfl

theorem mkD_eps (w : DualNumber K) : (mkD K w).ε = epsL K := rfl

def mkC (w : DualNumber K) : S1Connection (mkD K w) where
  θ := TrivSqZeroExt.inr 1
  ε_θ := by rw [mkD_eps]; ext <;> simp [epsL_apply]
  ι_θ := by rw [mkD_iota]; ext <;> simp [iotaL_apply]
  ι_curv := by rw [mkD_iota, mkD_d]; ext <;> simp [iotaL_apply, dL_apply]

theorem mkC_theta (w : DualNumber K) : (mkC K w).θ = TrivSqZeroExt.inr 1 := rfl

theorem curv_eq (w : DualNumber K) : (mkD K w).d (mkC K w).θ = TrivSqZeroExt.inl w := by
  rw [mkD_d, mkC_theta, dL_apply]
  ext <;> simp

theorem curv_sq (w : DualNumber K) (hw : w * w = 0) :
    ((mkD K w).d (mkC K w).θ) ^ 2 = 0 := by
  rw [curv_eq]
  ext <;> simp [pow_two, hw]

theorem curv_cube (w : DualNumber K) (hw : w * w = 0) :
    ((mkD K w).d (mkC K w).θ) ^ 3 = 0 := by
  rw [pow_succ, curv_sq K w hw, zero_mul]

def Aset : Submodule K (DualNumber (DualNumber K)) := Submodule.span K {1}

theorem memA {a : DualNumber (DualNumber K)} (ha : a ∈ Aset K) :
    a.snd = 0 ∧ a.fst.snd = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨by simp, by simp⟩

theorem d_of_snd (w : DualNumber K) {e : DualNumber (DualNumber K)} (he : e.snd = 0) :
    (mkD K w).d e = 0 := by
  rw [mkD_d, dL_apply, he, mul_zero, TrivSqZeroExt.inl_zero]

theorem iota_of_snd (w : DualNumber K) {e : DualNumber (DualNumber K)} (he : e.snd = 0) :
    (mkD K w).ι e = 0 := by
  rw [mkD_iota, iotaL_apply, he, TrivSqZeroExt.inl_zero]

theorem snd_of_iota (w : DualNumber K) {e : DualNumber (DualNumber K)}
    (h : (mkD K w).ι e = 0) : e.snd = 0 := by
  have h2 := congrArg TrivSqZeroExt.fst h
  rw [mkD_iota, iotaL_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero] at h2
  exact h2

theorem memZb (w : DualNumber K) {e : DualNumber (DualNumber K)} (he : e.snd = 0) :
    e ∈ basicSubmodule (mkD K w) ⊓ LinearMap.ker (mkD K w).d := by
  have h1 := iota_of_snd K w he
  have h2 := d_of_snd K w he
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr h1,
    LinearMap.mem_ker.mpr ?_⟩, LinearMap.mem_ker.mpr h2⟩
  rw [lie_apply, h1, h2, map_zero, map_zero, add_zero]

theorem A_inv (w : DualNumber K) : Aset K ≤ invSubmodule (mkD K w) := by
  intro a ha
  have hs := (memA K ha).1
  refine LinearMap.mem_ker.mpr ?_
  rw [lie_apply, iota_of_snd K w hs, d_of_snd K w hs, map_zero, map_zero, add_zero]

theorem A_cl (w : DualNumber K) :
    ∀ a ∈ Aset K, (mkD K w).d a ∈ Aset K ∧ (mkD K w).ι a ∈ Aset K := by
  intro a ha
  rw [d_of_snd K w (memA K ha).1, iota_of_snd K w (memA K ha).1]
  exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

theorem cd_zero_A (w : DualNumber K) (N : ℕ) (f : Fin (N + 1) → DualNumber (DualNumber K))
    (hf : ∀ k, f k ∈ Aset K) : cartanDiff (mkD K w) N f = 0 :=
  cd_zero (mkD K w) N f (fun k => d_of_snd K w (memA K (hf k)).1)
    (fun k => iota_of_snd K w (memA K (hf k)).1)

theorem cw3 {R E : Type} [CommRing R] [Ring E] [Algebra R E] (D : S1DGA R E)
    (C : S1Connection D) (g : Fin 3 → E) (hg : ∀ k, D.ι (g k) = 0) :
    chernWeilMap D C 2 g = g 0 + D.d C.θ * g 1 + D.d C.θ ^ 2 * g 2 := by
  rw [cw_apply, Fin.sum_univ_three]
  simp [hg]

def gvec (c : Fin 3 → K) : Fin 3 → DualNumber (DualNumber K) :=
  fun k => c k • (1 : DualNumber (DualNumber K))

theorem gvec_A (c : Fin 3 → K) (k : Fin 3) : gvec K c k ∈ Aset K :=
  Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem gvec_Z (w : DualNumber K) (c : Fin 3 → K) :
    gvec K c ∈ Submodule.pi Set.univ (fun _ => Aset K) ⊓
      LinearMap.ker (cartanDiff (mkD K w) 2) :=
  Submodule.mem_inf.mpr ⟨Submodule.mem_pi.mpr (fun k _ => gvec_A K c k),
    LinearMap.mem_ker.mpr (cd_zero_A K w 2 (gvec K c) (gvec_A K c))⟩

theorem noninj (w : DualNumber K) (hw : w * w = 0)
    (HΦ : CartanCohomology (mkD K w) 2 (Aset K) →ₗ[K] BasicCohomology (mkD K w))
    (hHΦ : ∀ (f : Fin 3 → DualNumber (DualNumber K))
      (hf : f ∈ Submodule.pi Set.univ (fun _ => Aset K) ⊓
        LinearMap.ker (cartanDiff (mkD K w) 2))
      (hΦ : chernWeilMap (mkD K w) (mkC K w) 2 f ∈
        basicSubmodule (mkD K w) ⊓ LinearMap.ker (mkD K w).d),
      HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
        Submodule.Quotient.mk ⟨chernWeilMap (mkD K w) (mkC K w) 2 f, hΦ⟩) :
    ¬ Function.Injective HΦ := by
  intro hinj
  have hg := gvec_Z K w ![0, 0, 1]
  have hΦ0 : chernWeilMap (mkD K w) (mkC K w) 2 (gvec K ![0, 0, 1]) = 0 := by
    rw [cw3 (mkD K w) (mkC K w) (gvec K ![0, 0, 1])
        (fun k => iota_of_snd K w (memA K (gvec_A K _ k)).1),
      curv_sq K w hw]
    simp [gvec]
  have hmem : chernWeilMap (mkD K w) (mkC K w) 2 (gvec K ![0, 0, 1]) ∈
      basicSubmodule (mkD K w) ⊓ LinearMap.ker (mkD K w).d := by
    rw [hΦ0]
    exact Submodule.zero_mem _
  have h1 : HΦ (Submodule.Quotient.mk ⟨gvec K ![0, 0, 1], hg⟩) = HΦ 0 := by
    rw [hHΦ _ hg hmem, map_zero]
    have h0 : (⟨chernWeilMap (mkD K w) (mkC K w) 2 (gvec K ![0, 0, 1]), hmem⟩ :
        ↥(basicSubmodule (mkD K w) ⊓ LinearMap.ker (mkD K w).d)) = 0 := Subtype.ext hΦ0
    rw [h0, Submodule.Quotient.mk_zero]
  have h2 := hinj h1
  rw [Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp h2)
  have hy' : cartanDiff (mkD K w) 2 y.1 = gvec K ![0, 0, 1] := hy
  have hyA : ∀ k, y.1 k ∈ Aset K := fun k => (Submodule.mem_pi.mp y.2) k (Set.mem_univ k)
  rw [cd_zero_A K w 2 y.1 hyA] at hy'
  have h3 : (0 : DualNumber (DualNumber K)) = gvec K ![0, 0, 1] (2 : Fin 3) := congrFun hy' 2
  have h4 := congrArg (fun e : DualNumber (DualNumber K) => e.fst.fst) h3
  simp [gvec] at h4

theorem nonsurj2
    (HΦ : CartanCohomology (mkD K 0) 2 (Aset K) →ₗ[K] BasicCohomology (mkD K 0))
    (hHΦ : ∀ (f : Fin 3 → DualNumber (DualNumber K))
      (hf : f ∈ Submodule.pi Set.univ (fun _ => Aset K) ⊓
        LinearMap.ker (cartanDiff (mkD K 0) 2))
      (hΦ : chernWeilMap (mkD K 0) (mkC K 0) 2 f ∈
        basicSubmodule (mkD K 0) ⊓ LinearMap.ker (mkD K 0).d),
      HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
        Submodule.Quotient.mk ⟨chernWeilMap (mkD K 0) (mkC K 0) 2 f, hΦ⟩) :
    ¬ Function.Surjective HΦ := by
  intro hs
  have hXs : (TrivSqZeroExt.inl (DualNumber.eps : DualNumber K) :
      DualNumber (DualNumber K)).snd = 0 := rfl
  obtain ⟨q, hq⟩ := hs (Submodule.Quotient.mk ⟨TrivSqZeroExt.inl DualNumber.eps, memZb K 0 hXs⟩)
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hgA : ∀ k, g k ∈ Aset K :=
    fun k => (Submodule.mem_pi.mp (Submodule.mem_inf.mp hg).1) k (Set.mem_univ k)
  have hmem := cw_memZ (mkD K 0) (mkC K 0) 2 (Aset K) (A_inv K 0)
    (curv_cube K 0 (mul_zero 0)) g hg
  rw [hHΦ g hg hmem, Submodule.Quotient.eq] at hq
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hq)
  have hy' : (mkD K 0).d y.1 =
      chernWeilMap (mkD K 0) (mkC K 0) 2 g - TrivSqZeroExt.inl DualNumber.eps := hy
  have hd0 : (mkD K 0).d y.1 = 0 := by
    rw [mkD_d, dL_apply, zero_mul, TrivSqZeroExt.inl_zero]
  have hΦg : chernWeilMap (mkD K 0) (mkC K 0) 2 g = g 0 := by
    rw [cw3 (mkD K 0) (mkC K 0) g (fun k => iota_of_snd K 0 (memA K (hgA k)).1),
      curv_sq K 0 (mul_zero 0), curv_eq]
    simp
  rw [hd0, hΦg] at hy'
  have h4 := congrArg (fun e : DualNumber (DualNumber K) => e.fst.snd) hy'
  simp [(memA K (hgA 0)).2] at h4

theorem surj3
    (HΦ : CartanCohomology (mkD K DualNumber.eps) 2 (Aset K) →ₗ[K]
      BasicCohomology (mkD K DualNumber.eps))
    (hHΦ : ∀ (f : Fin 3 → DualNumber (DualNumber K))
      (hf : f ∈ Submodule.pi Set.univ (fun _ => Aset K) ⊓
        LinearMap.ker (cartanDiff (mkD K DualNumber.eps) 2))
      (hΦ : chernWeilMap (mkD K DualNumber.eps) (mkC K DualNumber.eps) 2 f ∈
        basicSubmodule (mkD K DualNumber.eps) ⊓ LinearMap.ker (mkD K DualNumber.eps).d),
      HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
        Submodule.Quotient.mk ⟨chernWeilMap (mkD K DualNumber.eps) (mkC K DualNumber.eps) 2 f,
          hΦ⟩) :
    Function.Surjective HΦ := by
  intro q
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hzs : z.snd = 0 := snd_of_iota K DualNumber.eps
    (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp hz).1).1)
  have hg := gvec_Z K DualNumber.eps ![z.fst.fst, z.fst.snd, 0]
  have hΦg : chernWeilMap (mkD K DualNumber.eps) (mkC K DualNumber.eps) 2
      (gvec K ![z.fst.fst, z.fst.snd, 0]) = z := by
    rw [cw3 (mkD K DualNumber.eps) (mkC K DualNumber.eps) (gvec K ![z.fst.fst, z.fst.snd, 0])
      (fun k => iota_of_snd K _ (memA K (gvec_A K _ k)).1),
      curv_sq K _ DualNumber.eps_mul_eps, curv_eq]
    ext <;> simp [gvec, hzs]
  have hmem : chernWeilMap (mkD K DualNumber.eps) (mkC K DualNumber.eps) 2
      (gvec K ![z.fst.fst, z.fst.snd, 0]) ∈
      basicSubmodule (mkD K DualNumber.eps) ⊓ LinearMap.ker (mkD K DualNumber.eps).d := by
    rw [hΦg]
    exact hz
  refine ⟨Submodule.Quotient.mk ⟨gvec K ![z.fst.fst, z.fst.snd, 0], hg⟩, ?_⟩
  rw [hHΦ _ hg hmem]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hΦg)

end Model

theorem part2 : ∀ (K : Type) [Field K],
      ∃ (E : Type) (instR : Ring E) (instA : Algebra K E)
        (D : @S1DGA K E _ instR instA) (C : S1Connection D) (A : Submodule K E),
        A ≤ invSubmodule D ∧
        (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) ∧
        (D.d C.θ) ^ 3 = 0 ∧
        ∃ HΦ : CartanCohomology D 2 A →ₗ[K] BasicCohomology D,
          (∀ (f : Fin 3 → E)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D 2))
            (hΦ : chernWeilMap D C 2 f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap D C 2 f, hΦ⟩) ∧
          ¬ Function.Surjective HΦ ∧
          ¬ Function.Injective HΦ := by
  intro K _
  obtain ⟨HΦ, hHΦ⟩ := exists_HPhi (mkD K 0) (mkC K 0) 2 (Aset K) (A_inv K 0)
    (curv_cube K 0 (mul_zero 0))
  exact ⟨DualNumber (DualNumber K), _, _, mkD K 0, mkC K 0, Aset K, A_inv K 0, A_cl K 0,
    curv_cube K 0 (mul_zero 0), HΦ, hHΦ, nonsurj2 K HΦ hHΦ, noninj K 0 (mul_zero 0) HΦ hHΦ⟩

theorem part3 : ∀ (K : Type) [Field K],
      ∃ (E : Type) (instR : Ring E) (instA : Algebra K E)
        (D : @S1DGA K E _ instR instA) (C : S1Connection D) (A : Submodule K E),
        A ≤ invSubmodule D ∧
        (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) ∧
        (D.d C.θ) ^ 3 = 0 ∧
        ∃ HΦ : CartanCohomology D 2 A →ₗ[K] BasicCohomology D,
          (∀ (f : Fin 3 → E)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D 2))
            (hΦ : chernWeilMap D C 2 f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap D C 2 f, hΦ⟩) ∧
          Function.Surjective HΦ ∧
          ¬ Function.Injective HΦ := by
  intro K _
  obtain ⟨HΦ, hHΦ⟩ := exists_HPhi (mkD K DualNumber.eps) (mkC K DualNumber.eps) 2 (Aset K)
    (A_inv K _) (curv_cube K _ DualNumber.eps_mul_eps)
  exact ⟨DualNumber (DualNumber K), _, _, mkD K DualNumber.eps, mkC K DualNumber.eps, Aset K,
    A_inv K _, A_cl K _, curv_cube K _ DualNumber.eps_mul_eps, HΦ, hHΦ, surj3 K HΦ hHΦ,
    noninj K _ DualNumber.eps_mul_eps HΦ hHΦ⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_265523.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3⟩
