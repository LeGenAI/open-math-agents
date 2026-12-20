import OMAStatements.S_mo_135173
import Mathlib

namespace Sol

open OMA.S_mo_135173

theorem finSum_eq {K : Type*} [AddCommMonoid K] :
    ∀ (n : ℕ) (f : Fin n → K), finSum f = ∑ i, f i := by
  intro n
  induction n with
  | zero => intro f; simp [finSum]
  | succ n ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem S3 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : α → α → α → M) :
    ∑ a, ∑ b, ∑ d, F a b d = ∑ b, ∑ d, ∑ a, F a b d := by
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

theorem cyc3 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : α → α → α → M) :
    ∑ a, ∑ b, ∑ d, F a b d = ∑ a, ∑ b, ∑ d, F b d a :=
  (S3 (fun a b d => F b d a)).symm

theorem fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

section Gen

variable {K : Type*} [CommRing K] {n : ℕ}

def br (c : Fin n → Fin n → Fin n → K) (x y : Fin n → K) (t : Fin n) : K :=
  ∑ a, ∑ b, x a * y b * c a b t

def U (c : Fin n → Fin n → Fin n → K) (t a b d : Fin n) : K :=
  ∑ p, c a b p * c p d t

theorem glAct_eq (g ginv : Fin n → Fin n → K) (c : Fin n → Fin n → Fin n → K)
    (i j k : Fin n) :
    glAct g ginv c i j k = ∑ t, br c (g i) (g j) t * ginv t k := by
  simp only [glAct, finSum_eq, br, Finset.sum_mul]
  exact cyc3 (fun p q t => g i p * g j q * c p q t * ginv t k)

theorem br_swap (c : Fin n → Fin n → Fin n → K) (hc : IsAlt c) (x y : Fin n → K)
    (t : Fin n) : br c x y t + br c y x t = 0 := by
  have e : ∑ a, ∑ b, y a * x b * c a b t = ∑ a, ∑ b, y b * x a * c b a t :=
    Finset.sum_comm
  unfold br
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  linear_combination x a * y b * hc.2 a b t

theorem sw (v : Fin n → K) (w : Fin n → Fin n → K) (u : Fin n → K) :
    ∑ r, v r * ∑ s, w r s * u s = ∑ s, (∑ r, v r * w r s) * u s := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
  ring

theorem br_lin (c : Fin n → Fin n → Fin n → K) (v : Fin n → K) (w : Fin n → Fin n → K)
    (a y : Fin n → K) (s : Fin n) (h : ∀ p, ∑ r, v r * w r p = a p) :
    ∑ r, v r * br c (w r) y s = br c a y s := by
  have h' : br c a y s = br c (fun p => ∑ r, v r * w r p) y s := by
    simp only [h]
  rw [h']
  simp only [br, Finset.mul_sum, Finset.sum_mul]
  rw [S3]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun r _ => ?_)))
  ring

theorem contr (g ginv : Fin n → Fin n → K) (hinv : matMul ginv g = matId)
    (a : Fin n → K) (p : Fin n) :
    ∑ r, (∑ t, a t * ginv t r) * g r p = a p := by
  have hδ : ∀ t, ∑ r, ginv t r * g r p = if t = p then 1 else 0 := by
    intro t
    have h := congrFun (congrFun hinv t) p
    simp only [matMul, matId, finSum_eq] at h
    exact h
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hδ]
  simp

theorem L2 (c : Fin n → Fin n → Fin n → K) (g ginv : Fin n → Fin n → K)
    (hinv : matMul ginv g = matId) (a y : Fin n → K) (m : Fin n) :
    ∑ r, (∑ t, a t * ginv t r) * ∑ s, br c (g r) y s * ginv s m =
      ∑ s, br c a y s * ginv s m := by
  rw [sw]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [br_lin c (fun r => ∑ t, a t * ginv t r) g a y s (contr g ginv hinv a)]

theorem TL (c : Fin n → Fin n → Fin n → K) (x y z : Fin n → K) (t : Fin n) :
    br c (br c x y) z t = ∑ d, ∑ a, ∑ b, x a * y b * z d * U c t a b d := by
  simp only [br, U, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [S3]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun p _ => ?_)))
  ring

theorem L3 (c : Fin n → Fin n → Fin n → K) (hc : ∀ i j l m, jacobi c i j l m = 0)
    (x y z : Fin n → K) (t : Fin n) :
    br c (br c x y) z t + br c (br c y z) x t + br c (br c z x) y t = 0 := by
  rw [TL, TL, TL]
  have e2 : ∑ d, ∑ a, ∑ b, y a * z b * x d * U c t a b d =
      ∑ d, ∑ a, ∑ b, x a * y b * z d * U c t b d a := by
    rw [cyc3]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl
      (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)))
    ring
  have e3 : ∑ d, ∑ a, ∑ b, z a * x b * y d * U c t a b d =
      ∑ d, ∑ a, ∑ b, x a * y b * z d * U c t d a b := by
    rw [cyc3, cyc3]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl
      (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)))
    ring
  rw [e2, e3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun d _ => Finset.sum_eq_zero (fun a _ =>
    Finset.sum_eq_zero (fun b _ => ?_)))
  have hj : U c t a b d + U c t b d a + U c t d a b = 0 := by
    have := hc a b d t
    simpa only [jacobi, finSum_eq, Finset.sum_add_distrib, U] using this
  linear_combination x a * y b * z d * hj

theorem glAct_jac (c : Fin n → Fin n → Fin n → K) (hc : ∀ i j l m, jacobi c i j l m = 0)
    (g ginv : Fin n → Fin n → K) (hinv : matMul ginv g = matId) (i j l m : Fin n) :
    jacobi (glAct g ginv c) i j l m = 0 := by
  simp only [jacobi, finSum_eq, Finset.sum_add_distrib, glAct_eq]
  rw [L2 c g ginv hinv, L2 c g ginv hinv, L2 c g ginv hinv]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  linear_combination ginv s m * L3 c hc (g i) (g j) (g l) s

theorem AS (L R Y : Fin n → Fin n → K) (h : ∀ r s, L r s = R s r + Y r s - Y s r) :
    ∑ r, ∑ s, L r s = ∑ s, ∑ r, R s r := by
  have e1 : ∑ r, ∑ s, R s r = ∑ s, ∑ r, R s r := Finset.sum_comm
  have e2 : ∑ r, ∑ s, Y s r = ∑ r, ∑ s, Y r s := Finset.sum_comm
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2]
  ring

theorem cocycle_id (c : Fin n → Fin n → Fin n → K) (φ : Fin n → Fin n → K)
    (i j l m : Fin n) :
    ceTwoCoboundary c (ceCoboundary c φ) i j l m =
      ∑ s, (φ i s * jacobi c s j l m + φ j s * jacobi c i s l m +
        φ l s * jacobi c i j s m - jacobi c i j l s * φ s m) := by
  simp only [ceTwoCoboundary, ceCoboundary, jacobi, finSum_eq, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine AS _ _ (fun r s => c i j r * φ r s * c s l m + c j l r * φ r s * c s i m +
    c l i r * φ r s * c s j m) ?_
  intro r s
  try dsimp only
  ring

theorem cob_alt (c : Fin n → Fin n → Fin n → K) (hc : IsAlt c) (φ : Fin n → Fin n → K) :
    IsAlt (ceCoboundary c φ) := by
  refine ⟨fun i k => ?_, fun i j k => ?_⟩
  · simp only [ceCoboundary, finSum_eq]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    linear_combination φ i r * hc.2 r i k - φ r k * hc.1 i r
  · simp only [ceCoboundary, finSum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    linear_combination φ i r * hc.2 r j k + φ j r * hc.2 i r k - φ r k * hc.2 i j r

end Gen

theorem br_self {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    (c : Fin n → Fin n → Fin n → K) (hc : IsAlt c) (x : Fin n → K) (t : Fin n) :
    br c x x t = 0 := by
  have h := br_swap c hc x x t
  have h' : (2 : K) * br c x x t = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact absurd h'' h2
  · exact h''

theorem glAct_alt {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    (c : Fin n → Fin n → Fin n → K) (hc : IsAlt c) (g ginv : Fin n → Fin n → K) :
    IsAlt (glAct g ginv c) := by
  refine ⟨fun i k => ?_, fun i j k => ?_⟩
  · rw [glAct_eq]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [br_self h2 c hc, zero_mul]
  · rw [glAct_eq, glAct_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    linear_combination ginv t k * br_swap c hc (g i) (g j) t

theorem part1 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (n : ℕ) (c : Fin n → Fin n → Fin n → K), IsLieLaw c →
        (∀ g ginv, matMul g ginv = matId → matMul ginv g = matId →
          IsLieLaw (glAct g ginv c)) ∧
        (∀ φ, IsTwoCocycle c (ceCoboundary c φ)) := by
  intro K _ h2 n c hc
  refine ⟨fun g ginv _ hinv => ⟨glAct_alt h2 c hc.1 g ginv, glAct_jac c hc.2 g ginv hinv⟩,
    fun φ => ⟨cob_alt c hc.1 φ, fun i j l m => ?_⟩⟩
  rw [cocycle_id]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  simp [hc.2]

theorem s000 {K : Type*} [CommRing K] : so3Law (K := K) 0 0 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s001 {K : Type*} [CommRing K] : so3Law (K := K) 0 0 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s002 {K : Type*} [CommRing K] : so3Law (K := K) 0 0 2 = 0 := by
  first | rfl | simp [so3Law]

theorem s010 {K : Type*} [CommRing K] : so3Law (K := K) 0 1 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s011 {K : Type*} [CommRing K] : so3Law (K := K) 0 1 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s012 {K : Type*} [CommRing K] : so3Law (K := K) 0 1 2 = 1 := by
  first | rfl | simp [so3Law]

theorem s020 {K : Type*} [CommRing K] : so3Law (K := K) 0 2 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s021 {K : Type*} [CommRing K] : so3Law (K := K) 0 2 1 = -1 := by
  first | rfl | simp [so3Law]

theorem s022 {K : Type*} [CommRing K] : so3Law (K := K) 0 2 2 = 0 := by
  first | rfl | simp [so3Law]

theorem s100 {K : Type*} [CommRing K] : so3Law (K := K) 1 0 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s101 {K : Type*} [CommRing K] : so3Law (K := K) 1 0 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s102 {K : Type*} [CommRing K] : so3Law (K := K) 1 0 2 = -1 := by
  first | rfl | simp [so3Law]

theorem s110 {K : Type*} [CommRing K] : so3Law (K := K) 1 1 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s111 {K : Type*} [CommRing K] : so3Law (K := K) 1 1 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s112 {K : Type*} [CommRing K] : so3Law (K := K) 1 1 2 = 0 := by
  first | rfl | simp [so3Law]

theorem s120 {K : Type*} [CommRing K] : so3Law (K := K) 1 2 0 = 1 := by
  first | rfl | simp [so3Law]

theorem s121 {K : Type*} [CommRing K] : so3Law (K := K) 1 2 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s122 {K : Type*} [CommRing K] : so3Law (K := K) 1 2 2 = 0 := by
  first | rfl | simp [so3Law]

theorem s200 {K : Type*} [CommRing K] : so3Law (K := K) 2 0 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s201 {K : Type*} [CommRing K] : so3Law (K := K) 2 0 1 = 1 := by
  first | rfl | simp [so3Law]

theorem s202 {K : Type*} [CommRing K] : so3Law (K := K) 2 0 2 = 0 := by
  first | rfl | simp [so3Law]

theorem s210 {K : Type*} [CommRing K] : so3Law (K := K) 2 1 0 = -1 := by
  first | rfl | simp [so3Law]

theorem s211 {K : Type*} [CommRing K] : so3Law (K := K) 2 1 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s212 {K : Type*} [CommRing K] : so3Law (K := K) 2 1 2 = 0 := by
  first | rfl | simp [so3Law]

theorem s220 {K : Type*} [CommRing K] : so3Law (K := K) 2 2 0 = 0 := by
  first | rfl | simp [so3Law]

theorem s221 {K : Type*} [CommRing K] : so3Law (K := K) 2 2 1 = 0 := by
  first | rfl | simp [so3Law]

theorem s222 {K : Type*} [CommRing K] : so3Law (K := K) 2 2 2 = 0 := by
  first | rfl | simp [so3Law]

theorem fin3_forall {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h => fin3 h.1 h.2.1 h.2.2⟩

theorem so3_alt {K : Type*} [CommRing K] : IsAlt (so3Law (K := K)) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [fin3_forall, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222] <;> norm_num

theorem so3_jac {K : Type*} [CommRing K] :
    ∀ i j l m : Fin 3, jacobi (so3Law (K := K)) i j l m = 0 := by
  simp only [fin3_forall, jacobi, finSum_eq, Fin.sum_univ_three, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222]
  norm_num

theorem f01 : (((0 : Fin 3) = 1) ↔ False) := by decide

theorem f02 : (((0 : Fin 3) = 2) ↔ False) := by decide

theorem f10 : (((1 : Fin 3) = 0) ↔ False) := by decide

theorem f12 : (((1 : Fin 3) = 2) ↔ False) := by decide

theorem f20 : (((2 : Fin 3) = 0) ↔ False) := by decide

theorem f21 : (((2 : Fin 3) = 1) ↔ False) := by decide

theorem so3_kill {K : Type*} [CommRing K] :
    ∀ i j : Fin 3,
      OMA.S_mo_135173.killingForm (so3Law (K := K)) i j = if i = j then (-2 : K) else 0 := by
  simp only [fin3_forall, OMA.S_mo_135173.killingForm, finSum_eq, Fin.sum_univ_three, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222, f01, f02, f10, f12, f20, f21]
  norm_num

theorem so3_cob {K : Type*} [CommRing K] (φ : Fin 3 → Fin 3 → K) :
    ceCoboundary so3Law φ 0 1 0 = -φ 0 2 - φ 2 0 ∧
    ceCoboundary so3Law φ 0 1 1 = -φ 1 2 - φ 2 1 ∧
    ceCoboundary so3Law φ 0 1 2 = φ 0 0 + φ 1 1 - φ 2 2 ∧
    ceCoboundary so3Law φ 1 2 0 = -φ 0 0 + φ 1 1 + φ 2 2 ∧
    ceCoboundary so3Law φ 1 2 1 = -φ 0 1 - φ 1 0 ∧
    ceCoboundary so3Law φ 1 2 2 = -φ 0 2 - φ 2 0 ∧
    ceCoboundary so3Law φ 2 0 0 = -φ 0 1 - φ 1 0 ∧
    ceCoboundary so3Law φ 2 0 1 = φ 0 0 - φ 1 1 + φ 2 2 ∧
    ceCoboundary so3Law φ 2 0 2 = -φ 1 2 - φ 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ceCoboundary, finSum_eq, Fin.sum_univ_three, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222] <;> ring

theorem eq_of_alt3 {K : Type*} [CommRing K] (u v : Fin 3 → Fin 3 → Fin 3 → K)
    (hu : IsAlt u) (hv : IsAlt v) (h01 : ∀ k, u 0 1 k = v 0 1 k)
    (h12 : ∀ k, u 1 2 k = v 1 2 k) (h20 : ∀ k, u 2 0 k = v 2 0 k) : u = v := by
  have h10 : ∀ k, u 1 0 k = v 1 0 k := fun k => by
    linear_combination hu.2 0 1 k - hv.2 0 1 k - h01 k
  have h21 : ∀ k, u 2 1 k = v 2 1 k := fun k => by
    linear_combination hu.2 1 2 k - hv.2 1 2 k - h12 k
  have h02 : ∀ k, u 0 2 k = v 0 2 k := fun k => by
    linear_combination hu.2 2 0 k - hv.2 2 0 k - h20 k
  have hd : ∀ i k, u i i k = v i i k := fun i k => by rw [hu.1, hv.1]
  funext i j k
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ k
    | exact h01 k
    | exact h02 k
    | exact h10 k
    | exact h12 k
    | exact h20 k
    | exact h21 k

def Phi {K : Type*} [Field K] (ω : Fin 3 → Fin 3 → Fin 3 → K) : Fin 3 → Fin 3 → K :=
  ![![(2 : K)⁻¹ * (ω 0 1 2 + ω 2 0 1), -ω 1 2 1, -ω 0 1 0],
    ![0, (2 : K)⁻¹ * (ω 0 1 2 + ω 1 2 0), -ω 0 1 1],
    ![0, 0, (2 : K)⁻¹ * (ω 1 2 0 + ω 2 0 1)]]

theorem so3_rigid {K : Type*} [Field K] (h2K : (2 : K) ≠ 0) :
    IsInfinitesimallyRigid (so3Law (K := K)) := by
  intro ω hω
  obtain ⟨⟨h1, h2⟩, h3⟩ := hω
  have r10 : ∀ k, ω 1 0 k = -ω 0 1 k := fun k => by linear_combination h2 1 0 k
  have r21 : ∀ k, ω 2 1 k = -ω 1 2 k := fun k => by linear_combination h2 2 1 k
  have r02 : ∀ k, ω 0 2 k = -ω 2 0 k := fun k => by linear_combination h2 0 2 k
  have c0 : ω 0 1 1 = ω 2 0 2 := by
    have h := h3 0 1 2 0
    simp only [ceTwoCoboundary, finSum_eq, Fin.sum_univ_three, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222,
      h1, r10, r21, r02] at h
    first | linear_combination h | linear_combination -h
  have c1 : ω 1 2 2 = ω 0 1 0 := by
    have h := h3 0 1 2 1
    simp only [ceTwoCoboundary, finSum_eq, Fin.sum_univ_three, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222,
      h1, r10, r21, r02] at h
    first | linear_combination h | linear_combination -h
  have c2 : ω 2 0 0 = ω 1 2 1 := by
    have h := h3 0 1 2 2
    simp only [ceTwoCoboundary, finSum_eq, Fin.sum_univ_three, s000, s001, s002, s010, s011, s012, s020, s021, s022, s100, s101, s102, s110, s111, s112, s120, s121, s122, s200, s201, s202, s210, s211, s212, s220, s221, s222,
      h1, r10, r21, r02] at h
    first | linear_combination h | linear_combination -h
  have hh : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2K
  have p00 : Phi ω 0 0 = (2 : K)⁻¹ * (ω 0 1 2 + ω 2 0 1) := rfl
  have p01 : Phi ω 0 1 = -ω 1 2 1 := rfl
  have p02 : Phi ω 0 2 = -ω 0 1 0 := rfl
  have p10 : Phi ω 1 0 = 0 := rfl
  have p11 : Phi ω 1 1 = (2 : K)⁻¹ * (ω 0 1 2 + ω 1 2 0) := rfl
  have p12 : Phi ω 1 2 = -ω 0 1 1 := rfl
  have p20 : Phi ω 2 0 = 0 := rfl
  have p21 : Phi ω 2 1 = 0 := rfl
  have p22 : Phi ω 2 2 = (2 : K)⁻¹ * (ω 1 2 0 + ω 2 0 1) := rfl
  obtain ⟨e010, e011, e012, e120, e121, e122, e200, e201, e202⟩ := so3_cob (Phi ω)
  refine ⟨Phi ω, eq_of_alt3 (ceCoboundary so3Law (Phi ω)) ω (cob_alt _ so3_alt _) ⟨h1, h2⟩
    (fin3 ?_ ?_ ?_) (fin3 ?_ ?_ ?_) (fin3 ?_ ?_ ?_)⟩
  · rw [e010, p02, p20]; ring
  · rw [e011, p12, p21]; ring
  · rw [e012, p00, p11, p22]; linear_combination ω 0 1 2 * hh
  · rw [e120, p00, p11, p22]; linear_combination ω 1 2 0 * hh
  · rw [e121, p01, p10]; ring
  · rw [e122, p02, p20]; linear_combination -c1
  · rw [e200, p01, p10]; linear_combination -c2
  · rw [e201, p00, p11, p22]; linear_combination ω 2 0 1 * hh
  · rw [e202, p12, p21]; linear_combination c0

theorem part2 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      IsLieLaw (so3Law (K := K)) ∧
      (∀ i j : Fin 3, OMA.S_mo_135173.killingForm (so3Law (K := K)) i j = if i = j then (-2 : K) else 0) ∧
      IsInfinitesimallyRigid (so3Law (K := K)) := by
  intro K _ h2
  exact ⟨⟨so3_alt, so3_jac⟩, so3_kill, so3_rigid h2⟩

theorem part3a : ∀ (X I : Type) (IsOpen : (X → Prop) → Prop) (m : ℕ) (C : Fin m → X → Prop)
        (O : I → X → Prop),
        (∀ x, ∃ k, C k x) →
        (∀ k U V, IsOpen U → IsOpen V →
          (∃ x, C k x ∧ U x) → (∃ x, C k x ∧ V x) → ∃ x, C k x ∧ U x ∧ V x) →
        (∀ a, (∃ x, O a x) ∧ IsOpen (O a)) →
        (∀ a b x, O a x → O b x → a = b) →
        ∃ f : I → Fin m, Function.Injective f := by
  intro X I IsOpen m C O hcov hirr hO hdisj
  choose x hx using fun a => (hO a).1
  choose k hk using fun a => hcov (x a)
  refine ⟨k, fun a b hab => ?_⟩
  have hb : C (k a) (x b) := by rw [hab]; exact hk b
  obtain ⟨y, _, hya, hyb⟩ :=
    hirr (k a) (O a) (O b) (hO a).2 (hO b).2 ⟨x a, hk a, hx a⟩ ⟨x b, hb, hx b⟩
  exact hdisj a b y hya hyb

theorem part3b : ∀ (I : ℕ → Type) (m : ℕ → ℕ),
        (∀ n, ∃ f : I n → Fin (m n), Function.Injective f) →
        ∃ g : (n : ℕ) × I n → ℕ, Function.Injective g := by
  intro I m h
  have : ∀ n, Countable (I n) := fun n => by
    obtain ⟨f, hf⟩ := h n
    exact hf.countable
  exact Countable.exists_injective_nat _

theorem part4 : ∃ enc :
        (ssIdx : ℕ) × (r : ℕ) × (centerKernel : List (List (ℕ × ℕ) × ℕ)) ×
        (d : ℕ) × (Fin d → Fin d → Fin d) × (Fin d → ℕ) × (Fin d → Fin d → ℕ) → ℕ,
      Function.Injective enc :=
  Countable.exists_injective_nat _

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_135173.main :=
  ⟨Sol.part1, Sol.part2, ⟨Sol.part3a, Sol.part3b⟩, Sol.part4⟩
