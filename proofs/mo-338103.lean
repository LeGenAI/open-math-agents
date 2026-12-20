import OMAStatements.S_mo_338103
import Mathlib

namespace Sol

open OMA.S_mo_338103 Module

/-! The path projective -/

theorem decomp (x : ℂ × ℂ) : x = x.1 • a + x.2 • b := by
  refine Prod.ext ?_ ?_ <;> simp [a, b]

theorem determined {V : Type} [AddCommGroup V] [Module ℂ V] (u v : V)
    (h1 : ℂ × ℂ →ₗ[ℂ] V) (ha : h1 a = u) (hb : h1 b = v) (x : ℂ × ℂ) :
    h1 x = x.1 • u + x.2 • v := by
  rw [congrArg h1 (decomp x), map_add, map_smul, map_smul, ha, hb]

theorem pathProj : PathProjective := by
  refine ⟨by simp [A, a], by simp [B, b], by simp [A, B, a, b], by simp [A, b], ?_⟩
  intro V W _ _ _ _ f g u v hu hv huv
  refine ⟨(LinearMap.coprod (LinearMap.toSpanSingleton ℂ V u) (LinearMap.toSpanSingleton ℂ V v),
      LinearMap.toSpanSingleton ℂ W (f v)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [a]
  · simp [b]
  · intro x
    simp [A, hu]
  · intro x
    simp [B, hv, huv]
  · rintro ⟨h1, h2⟩ ⟨ha, hb, hA, -⟩
    change h1 a = u at ha
    change h1 b = v at hb
    change ∀ x, f (h1 x) = h2 (A x) at hA
    have e1 : ∀ x, h1 x = x.1 • u + x.2 • v := determined u v h1 ha hb
    refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun z => ?_)
    · show h1 x = LinearMap.coprod (LinearMap.toSpanSingleton ℂ V u)
        (LinearMap.toSpanSingleton ℂ V v) x
      rw [e1]
      simp
    · have hz := hA (0, z)
      rw [e1] at hz
      simp only [A, LinearMap.snd_apply, zero_smul, zero_add, map_smul] at hz
      show h2 z = LinearMap.toSpanSingleton ℂ W (f v) z
      rw [← hz]
      simp

/-! The covers -/

theorem row_apply (t : ℂ) (x : ℂ × ℂ) : row t x = x.1 + t * x.2 := by
  simp [row, A, B]

theorem col_apply (t z : ℂ) : col t z = (-t * z, z) := by
  simp [col]

theorem cover (t : ℂ) : Cover t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [row_apply]
    simp [a]
  · rw [row_apply]
    simp [b]
  · intro y
    exact ⟨(y, 0), by rw [row_apply]; simp⟩
  · intro z w h
    rw [col_apply, col_apply] at h
    exact (Prod.mk.inj h).2
  · intro x
    rw [row_apply]
    constructor
    · intro hx
      refine ⟨x.2, ?_⟩
      rw [col_apply]
      refine Prod.ext ?_ rfl
      show -t * x.2 = x.1
      linear_combination -hx
    · rintro ⟨z, rfl⟩
      rw [col_apply]
      show -t * z + t * z = 0
      ring
  · intro z
    rw [col_apply]
    exact ⟨by simp [A], by simp [B]⟩

/-! Thin morphisms -/

theorem thin (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ) (hT : ThinHom s t h j) :
    (h = 0 ∧ j = 0) ∨
      (s = t ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x = x * c ∧ j x = x * c) := by
  obtain ⟨hjh, hst⟩ := hT
  have hlin : ∀ x, h x = x * h 1 := by
    intro x
    have e := map_smul h x (1 : ℂ)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at e
    exact e
  have hj : ∀ x, j x = x * h 1 := fun x => (hjh x).trans (hlin x)
  by_cases hc : h 1 = 0
  · left
    refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
    · show h x = 0
      rw [hlin, hc, mul_zero]
    · show j x = 0
      rw [hj, hc, mul_zero]
  · right
    have h1 := hst 1
    rw [mul_one, hj] at h1
    exact ⟨mul_right_cancel₀ hc h1, h 1, hc, fun x => ⟨hlin x, hj x⟩⟩

/-! Three steps -/

section Steps

variable {X Y : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

theorem sub_Y0 (S : Step X Y) : Subsingleton (Y 0) := by
  constructor
  intro y y'
  refine S.inj 0 ?_
  rw [S.first _ (S.zero 0 y), S.first _ (S.zero 0 y')]

theorem sub_P0 (S : Step X Y) (hX : Subsingleton (X 0)) : Subsingleton (S.P 0) := by
  constructor
  intro p q
  exact (S.first p (@Subsingleton.elim _ hX _ _)).trans
    (S.first q (@Subsingleton.elim _ hX _ _)).symm

theorem sub_Psucc (S : Step X Y) (i : ℕ) (hX : Subsingleton (X (i + 1)))
    (hP : Subsingleton (S.P i)) : Subsingleton (S.P (i + 1)) := by
  constructor
  intro p q
  obtain ⟨u, v, hp⟩ := S.radical i p (@Subsingleton.elim _ hX _ _)
  obtain ⟨u', v', hq⟩ := S.radical i q (@Subsingleton.elim _ hX _ _)
  rw [hp, hq, @Subsingleton.elim _ hP u u', @Subsingleton.elim _ hP v v']

theorem sub_Ysucc (S : Step X Y) (i : ℕ) (hP : Subsingleton (S.P i)) :
    Subsingleton (Y (i + 1)) := by
  constructor
  intro y y'
  obtain ⟨u, v, hp⟩ := S.radical i _ (S.zero (i + 1) y)
  obtain ⟨u', v', hq⟩ := S.radical i _ (S.zero (i + 1) y')
  refine S.inj (i + 1) ?_
  rw [hp, hq, @Subsingleton.elim _ hP u u', @Subsingleton.elim _ hP v v']

theorem sub_Yi (S : Step X Y) (i : ℕ) (hP : Subsingleton (S.P i)) : Subsingleton (Y i) := by
  constructor
  intro y y'
  exact S.inj i (@Subsingleton.elim _ hP _ _)

end Steps

theorem chain {X Y Z W : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
    (S1 : Step X Y) (S2 : Step Y Z) (S3 : Step Z W) : Starts W 3 := by
  have hY0 : Subsingleton (Y 0) := sub_Y0 S1
  have hP20 : Subsingleton (S2.P 0) := sub_P0 S2 hY0
  have hZ0 : Subsingleton (Z 0) := sub_Y0 S2
  have hZ1 : Subsingleton (Z (0 + 1)) := sub_Ysucc S2 0 hP20
  have hP30 : Subsingleton (S3.P 0) := sub_P0 S3 hZ0
  have hP31 : Subsingleton (S3.P (0 + 1)) := sub_Psucc S3 0 hZ1 hP30
  have hW0 : Subsingleton (W 0) := sub_Yi S3 0 hP30
  have hW1 : Subsingleton (W 1) := sub_Yi S3 (0 + 1) hP31
  have hW2 : Subsingleton (W 2) := sub_Ysucc S3 (0 + 1) hP31
  intro i hi
  match i, hi with
  | 0, _ => exact hW0
  | 1, _ => exact hW1
  | 2, _ => exact hW2
  | n + 3, h => exact absurd h (by omega)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_338103.main := by
  refine ⟨Sol.pathProj, fun t => ⟨Sol.cover t, Sol.cover (-t), neg_neg t⟩, Sol.thin, ?_⟩
  intro X Y Z W _ _ _ _ _ _ S1 S2 S3
  exact ⟨Sol.chain S1 S2 S3, ⟨(Module.finBasis ℂ (W 3)).equivFun⟩⟩
