import OMAStatements.S_mo_339935
import Mathlib

open scoped RealInnerProductSpace

namespace Sol

open OMA.S_mo_339935

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem anti (c : Cross E) (x y : E) : c.m x y = -c.m y x := by
  have h := c.alt (x + y)
  simp only [map_add, LinearMap.add_apply, c.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem inner_m_left (c : Cross E) (x y : E) : ⟪c.m x y, x⟫ = 0 := by
  have h1 := c.cyc x y x
  have h2 : c.m y x = -c.m x y := anti c y x
  rw [h2, inner_neg_right] at h1
  have h3 : ⟪x, c.m x y⟫ = ⟪c.m x y, x⟫ := real_inner_comm _ _
  linarith

theorem inner_m_right (c : Cross E) (x y : E) : ⟪c.m x y, y⟫ = 0 := by
  have h1 := c.cyc x y y
  rw [c.alt, inner_zero_right] at h1
  exact h1

theorem cyc2 (c : Cross E) (a b d : E) : ⟪c.m a b, d⟫ = ⟪c.m d a, b⟫ := by
  rw [c.cyc d a b]
  exact real_inner_comm _ _

theorem pgram (c : Cross E) (x y z : E) :
    ⟪c.m x y, c.m x z⟫ = ⟪x, x⟫ * ⟪y, z⟫ - ⟪x, y⟫ * ⟪x, z⟫ := by
  have h := c.gram x (y + z)
  have hy := c.gram x y
  have hz := c.gram x z
  have e1 : ⟪c.m x z, c.m x y⟫ = ⟪c.m x y, c.m x z⟫ := real_inner_comm _ _
  have e2 : ⟪z, y⟫ = ⟪y, z⟫ := real_inner_comm _ _
  simp only [map_add, inner_add_left, inner_add_right] at h
  linear_combination (h - hy - hz) / 2 - e1 / 2 + ⟪x, x⟫ / 2 * e2

theorem dbl (c : Cross E) (x y : E) : c.m x (c.m x y) = ⟪x, y⟫ • x - ⟪x, x⟫ • y := by
  apply ext_inner_right ℝ
  intro z
  rw [anti c x (c.m x y), inner_neg_left, c.cyc (c.m x y) x z, pgram, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

theorem inner_proj (g p q r w : E) :
    ⟪g, w - (⟪p, w⟫ • p + ⟪q, w⟫ • q + ⟪r, w⟫ • r)⟫ =
      ⟪g, w⟫ - (⟪p, w⟫ * ⟪g, p⟫ + ⟪q, w⟫ * ⟪g, q⟫ + ⟪r, w⟫ * ⟪g, r⟫) := by
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]

theorem span7 [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) (B : Fin 7 → E)
    (h0 : ∀ i, B i ≠ 0) (ho : ∀ i j : Fin 7, i < j → ⟪B i, B j⟫ = 0) (v : E)
    (hv : ∀ i, ⟪B i, v⟫ = 0) : v = 0 := by
  have hpair : Pairwise fun i j => ⟪B i, B j⟫ = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ho i j h
    · have h' := ho j i h
      rw [real_inner_comm] at h'
      exact h'
  have hli : LinearIndependent ℝ B := linearIndependent_of_ne_zero_of_inner_eq_zero h0 hpair
  have hcard : Fintype.card (Fin 7) = Module.finrank ℝ E := by rw [Fintype.card_fin, hE]
  apply InnerProductSpace.ext_inner_left_basis (basisOfLinearIndependentOfCardEqFinrank hli hcard)
  intro i
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, hv i, inner_zero_right]

theorem span7' [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7)
    (b0 b1 b2 b3 b4 b5 b6 v : E)
    (n0 : b0 ≠ 0) (n1 : b1 ≠ 0) (n2 : b2 ≠ 0) (n3 : b3 ≠ 0) (n4 : b4 ≠ 0) (n5 : b5 ≠ 0)
    (n6 : b6 ≠ 0)
    (o01 : ⟪b0, b1⟫ = 0) (o02 : ⟪b0, b2⟫ = 0) (o03 : ⟪b0, b3⟫ = 0) (o04 : ⟪b0, b4⟫ = 0)
    (o05 : ⟪b0, b5⟫ = 0) (o06 : ⟪b0, b6⟫ = 0)
    (o12 : ⟪b1, b2⟫ = 0) (o13 : ⟪b1, b3⟫ = 0) (o14 : ⟪b1, b4⟫ = 0) (o15 : ⟪b1, b5⟫ = 0)
    (o16 : ⟪b1, b6⟫ = 0)
    (o23 : ⟪b2, b3⟫ = 0) (o24 : ⟪b2, b4⟫ = 0) (o25 : ⟪b2, b5⟫ = 0) (o26 : ⟪b2, b6⟫ = 0)
    (o34 : ⟪b3, b4⟫ = 0) (o35 : ⟪b3, b5⟫ = 0) (o36 : ⟪b3, b6⟫ = 0)
    (o45 : ⟪b4, b5⟫ = 0) (o46 : ⟪b4, b6⟫ = 0)
    (o56 : ⟪b5, b6⟫ = 0)
    (v0 : ⟪b0, v⟫ = 0) (v1 : ⟪b1, v⟫ = 0) (v2 : ⟪b2, v⟫ = 0) (v3 : ⟪b3, v⟫ = 0)
    (v4 : ⟪b4, v⟫ = 0) (v5 : ⟪b5, v⟫ = 0) (v6 : ⟪b6, v⟫ = 0) : v = 0 := by
  refine span7 hE ![b0, b1, b2, b3, b4, b5, b6] ?_ ?_ v ?_
  · intro i
    fin_cases i <;> simp [n0, n1, n2, n3, n4, n5, n6]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [o01, o02, o03, o04, o05, o06, o12, o13, o14, o15, o16, o23, o24, o25, o26,
        o34, o35, o36, o45, o46, o56] at hij ⊢
  · intro i
    fin_cases i <;> simp [v0, v1, v2, v3, v4, v5, v6]

theorem closure2 (c : Cross E) (K : Submodule ℝ E) (h1 : ∀ a ∈ K, ∀ b ∈ K, c.m a b ∈ K) :
    ∀ a ∈ K, ∀ b ∈ Kᗮ, c.m a b ∈ Kᗮ := by
  intro a ha b hb
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [← c.cyc w a b]
  exact Submodule.inner_right_of_mem_orthogonal (h1 w hw a ha) hb

theorem refl_gtwo (c : Cross E) (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (h1 : ∀ a ∈ K, ∀ b ∈ K, c.m a b ∈ K)
    (h2 : ∀ a ∈ K, ∀ b ∈ Kᗮ, c.m a b ∈ Kᗮ)
    (h4 : ∀ a ∈ Kᗮ, ∀ b ∈ Kᗮ, c.m a b ∈ K) : Gtwo c K.reflection := by
  intro u v
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) u
  obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
  have h3 : c.m u2 v1 ∈ Kᗮ := by
    rw [anti c u2 v1]
    exact Submodule.neg_mem _ (h2 v1 hv1 u2 hu2)
  have r1 : K.reflection u1 = u1 := Submodule.reflection_mem_subspace_eq_self hu1
  have r2 : K.reflection u2 = -u2 :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hu2
  have s1 : K.reflection v1 = v1 := Submodule.reflection_mem_subspace_eq_self hv1
  have s2 : K.reflection v2 = -v2 :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hv2
  have t11 : K.reflection (c.m u1 v1) = c.m u1 v1 :=
    Submodule.reflection_mem_subspace_eq_self (h1 u1 hu1 v1 hv1)
  have t12 : K.reflection (c.m u1 v2) = -c.m u1 v2 :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (h2 u1 hu1 v2 hv2)
  have t21 : K.reflection (c.m u2 v1) = -c.m u2 v1 :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg h3
  have t22 : K.reflection (c.m u2 v2) = c.m u2 v2 :=
    Submodule.reflection_mem_subspace_eq_self (h4 u2 hu2 v2 hv2)
  have lhs : K.reflection (c.m (u1 + u2) (v1 + v2)) =
      c.m u1 v1 - c.m u1 v2 - c.m u2 v1 + c.m u2 v2 := by
    simp only [map_add, LinearMap.add_apply, t11, t12, t21, t22]
    abel
  have rhs : c.m (K.reflection (u1 + u2)) (K.reflection (v1 + v2)) =
      c.m u1 v1 - c.m u1 v2 - c.m u2 v1 + c.m u2 v2 := by
    simp only [map_add, r1, r2, s1, s2, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
    abel
  rw [lhs, rhs]

theorem assoc_refl [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) (c : Cross E)
    (p q r : E) (hpp : ⟪p, p⟫ = 1) (hqq : ⟪q, q⟫ = 1) (hpq : ⟪p, q⟫ = 0) (hr : c.m p q = r)
    (K : Submodule ℝ E) (hK : K = Submodule.span ℝ ({p, q, r} : Set E)) :
    Gtwo c K.reflection := by
  have hqp : ⟪q, p⟫ = 0 := by rw [real_inner_comm]; exact hpq
  have hrr : ⟪r, r⟫ = 1 := by rw [← hr, c.gram, hpp, hqq, hpq]; norm_num
  have hpr : ⟪p, r⟫ = 0 := by rw [← hr, real_inner_comm]; exact inner_m_left c p q
  have hqr : ⟪q, r⟫ = 0 := by rw [← hr, real_inner_comm]; exact inner_m_right c p q
  have hrp : ⟪r, p⟫ = 0 := by rw [real_inner_comm]; exact hpr
  have hrq : ⟪r, q⟫ = 0 := by rw [real_inner_comm]; exact hqr
  have mqp : c.m q p = -r := by rw [anti c q p, hr]
  have mpr : c.m p r = -q := by
    rw [← hr, dbl, hpq, hpp, zero_smul, one_smul, zero_sub]
  have mrp : c.m r p = q := by rw [anti c r p, mpr, neg_neg]
  have mqr : c.m q r = p := by
    rw [← hr, anti c p q, map_neg, dbl, hqp, hqq, zero_smul, one_smul, zero_sub, neg_neg]
  have mrq : c.m r q = -p := by rw [anti c r q, mqr]
  have hpK : p ∈ K := by rw [hK]; exact Submodule.subset_span (by simp)
  have hqK : q ∈ K := by rw [hK]; exact Submodule.subset_span (by simp)
  have hrK : r ∈ K := by rw [hK]; exact Submodule.subset_span (by simp)
  have le3 : ∀ S : Submodule ℝ E, p ∈ S → q ∈ S → r ∈ S → K ≤ S := by
    intro S h1 h2 h3
    rw [hK, Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨h1, h2, h3⟩
  have row : ∀ g : E, c.m g p ∈ K → c.m g q ∈ K → c.m g r ∈ K → ∀ b ∈ K, c.m g b ∈ K := by
    intro g h1 h2 h3 b hb
    exact Submodule.mem_comap.mp (le3 (K.comap (c.m g)) (Submodule.mem_comap.mpr h1)
      (Submodule.mem_comap.mpr h2) (Submodule.mem_comap.mpr h3) hb)
  have rp := row p (by rw [c.alt]; exact K.zero_mem) (by rw [hr]; exact hrK)
    (by rw [mpr]; exact K.neg_mem hqK)
  have rq := row q (by rw [mqp]; exact K.neg_mem hrK) (by rw [c.alt]; exact K.zero_mem)
    (by rw [mqr]; exact hpK)
  have rr := row r (by rw [mrp]; exact hqK) (by rw [mrq]; exact K.neg_mem hpK)
    (by rw [c.alt]; exact K.zero_mem)
  have cl1 : ∀ a ∈ K, ∀ b ∈ K, c.m a b ∈ K := by
    intro a ha b hb
    have h := le3 (K.comap (c.m.flip b))
      (Submodule.mem_comap.mpr (by rw [LinearMap.flip_apply]; exact rp b hb))
      (Submodule.mem_comap.mpr (by rw [LinearMap.flip_apply]; exact rq b hb))
      (Submodule.mem_comap.mpr (by rw [LinearMap.flip_apply]; exact rr b hb)) ha
    rw [Submodule.mem_comap, LinearMap.flip_apply] at h
    exact h
  have cl2 := closure2 c K cl1
  have cl4 : ∀ a ∈ Kᗮ, ∀ b ∈ Kᗮ, c.m a b ∈ K := by
    intro a ha b hb
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, LinearMap.zero_apply]
      exact K.zero_mem
    have hpa : ⟪p, a⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hpK ha
    have hqa : ⟪q, a⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hqK ha
    have hra : ⟪r, a⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hrK ha
    have hpb : ⟪p, b⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hpK hb
    have hqb : ⟪q, b⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hqK hb
    have hrb : ⟪r, b⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hrK hb
    have hap : ⟪a, p⟫ = 0 := by rw [real_inner_comm]; exact hpa
    have haq : ⟪a, q⟫ = 0 := by rw [real_inner_comm]; exact hqa
    have har : ⟪a, r⟫ = 0 := by rw [real_inner_comm]; exact hra
    have hP := cl2 p hpK a ha
    have hQ := cl2 q hqK a ha
    have hR := cl2 r hrK a ha
    have haa : ⟪a, a⟫ ≠ 0 := fun h => ha0 (inner_self_eq_zero.mp h)
    have nz : ∀ g : E, ⟪g, g⟫ = 1 → ⟪g, a⟫ = 0 → c.m g a ≠ 0 := by
      intro g hg hga h0
      have h := c.gram g a
      rw [h0, inner_zero_left, hg, hga] at h
      exact haa (by linear_combination -h)
    have oo : ∀ g k : E, ⟪g, k⟫ = 0 → ⟪g, a⟫ = 0 → ⟪k, a⟫ = 0 →
        ⟪c.m g a, c.m k a⟫ = 0 := by
      intro g k hgk hga hka
      rw [anti c g a, anti c k a, inner_neg_left, inner_neg_right, neg_neg, pgram,
        real_inner_comm g a, real_inner_comm k a, hgk, hga, hka]
      ring
    have ow : ∀ g : E, ⟪g, a⟫ = 0 → ⟪g, b⟫ = 0 → ⟪c.m g a, c.m a b⟫ = 0 := by
      intro g hga hgb
      rw [anti c g a, inner_neg_left, pgram, hgb, real_inner_comm g a, hga]
      ring
    have hab : ⟪a, c.m a b⟫ = 0 := by rw [real_inner_comm]; exact inner_m_left c a b
    have haP : ⟪a, c.m p a⟫ = 0 := by rw [real_inner_comm]; exact inner_m_right c p a
    have haQ : ⟪a, c.m q a⟫ = 0 := by rw [real_inner_comm]; exact inner_m_right c q a
    have haR : ⟪a, c.m r a⟫ = 0 := by rw [real_inner_comm]; exact inner_m_right c r a
    have np : p ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hpp
      exact zero_ne_one hpp
    have nq : q ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hqq
      exact zero_ne_one hqq
    have nr : r ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hrr
      exact zero_ne_one hrr
    have key := span7' hE p q r a (c.m p a) (c.m q a) (c.m r a)
      (c.m a b - (⟪p, c.m a b⟫ • p + ⟪q, c.m a b⟫ • q + ⟪r, c.m a b⟫ • r))
      np nq nr ha0 (nz p hpp hpa) (nz q hqq hqa) (nz r hrr hra)
      hpq hpr hpa (Submodule.inner_right_of_mem_orthogonal hpK hP)
      (Submodule.inner_right_of_mem_orthogonal hpK hQ)
      (Submodule.inner_right_of_mem_orthogonal hpK hR)
      hqr hqa (Submodule.inner_right_of_mem_orthogonal hqK hP)
      (Submodule.inner_right_of_mem_orthogonal hqK hQ)
      (Submodule.inner_right_of_mem_orthogonal hqK hR)
      hra (Submodule.inner_right_of_mem_orthogonal hrK hP)
      (Submodule.inner_right_of_mem_orthogonal hrK hQ)
      (Submodule.inner_right_of_mem_orthogonal hrK hR)
      haP haQ haR
      (oo p q hpq hpa hqa) (oo p r hpr hpa hra) (oo q r hqr hqa hra)
      (by rw [inner_proj, hpp, hpq, hpr]; ring)
      (by rw [inner_proj, hqp, hqq, hqr]; ring)
      (by rw [inner_proj, hrp, hrq, hrr]; ring)
      (by rw [inner_proj, hab, hap, haq, har]; ring)
      (by rw [inner_proj, ow p hpa hpb, Submodule.inner_left_of_mem_orthogonal hpK hP,
            Submodule.inner_left_of_mem_orthogonal hqK hP,
            Submodule.inner_left_of_mem_orthogonal hrK hP]; ring)
      (by rw [inner_proj, ow q hqa hqb, Submodule.inner_left_of_mem_orthogonal hpK hQ,
            Submodule.inner_left_of_mem_orthogonal hqK hQ,
            Submodule.inner_left_of_mem_orthogonal hrK hQ]; ring)
      (by rw [inner_proj, ow r hra hrb, Submodule.inner_left_of_mem_orthogonal hpK hR,
            Submodule.inner_left_of_mem_orthogonal hqK hR,
            Submodule.inner_left_of_mem_orthogonal hrK hR]; ring)
    rw [sub_eq_zero.mp key]
    exact K.add_mem (K.add_mem (K.smul_mem _ hpK) (K.smul_mem _ hqK)) (K.smul_mem _ hrK)
  exact refl_gtwo c K cl1 cl2 cl4

theorem exists_perp [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) (a b d : E) :
    ∃ q : E, ‖q‖ = 1 ∧ ⟪a, q⟫ = 0 ∧ ⟪b, q⟫ = 0 ∧ ⟪d, q⟫ = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ E, S = Submodule.span ℝ (Set.range ![a, b, d]) :=
    ⟨_, rfl⟩
  have h1 : Module.finrank ℝ S ≤ 3 := by
    have h := finrank_range_le_card (R := ℝ) ![a, b, d]
    rw [hS]
    simpa [Set.finrank] using h
  have h2 := Submodule.finrank_add_finrank_orthogonal S
  have h3 : Sᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have ha : a ∈ S := by
    rw [hS]; exact Submodule.subset_span (Set.mem_range.mpr ⟨0, by simp⟩)
  have hb : b ∈ S := by
    rw [hS]; exact Submodule.subset_span (Set.mem_range.mpr ⟨1, by simp⟩)
  have hd : d ∈ S := by
    rw [hS]; exact Submodule.subset_span (Set.mem_range.mpr ⟨2, by simp⟩)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal ha hv, mul_zero]
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hb hv, mul_zero]
  · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hd hv, mul_zero]

theorem mem_orth3 (p q r v : E) (hp : ⟪p, v⟫ = 0) (hq : ⟪q, v⟫ = 0) (hr : ⟪r, v⟫ = 0) :
    v ∈ (Submodule.span ℝ ({p, q, r} : Set E))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hle : Submodule.span ℝ ({p, q, r} : Set E) ≤ (Submodule.span ℝ ({v} : Set E))ᗮ := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨?_, ?_, ?_⟩
    · show p ∈ (Submodule.span ℝ ({v} : Set E))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact hp
    · show q ∈ (Submodule.span ℝ ({v} : Set E))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact hq
    · show r ∈ (Submodule.span ℝ ({v} : Set E))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact hr
  have h := hle hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at h
  exact h

theorem part_a [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) (c : Cross E)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ F : E ≃ₗᵢ[ℝ] E, Gtwo c F ∧ F x = y := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  obtain ⟨p, q, hpp, hqq, hpq, ⟨t, ht⟩, h1, h2, h3⟩ : ∃ p q : E, ⟪p, p⟫ = 1 ∧ ⟪q, q⟫ = 1 ∧
      ⟪p, q⟫ = 0 ∧ (∃ t : ℝ, x + y = t • p) ∧ ⟪p, x - y⟫ = 0 ∧ ⟪q, x - y⟫ = 0 ∧
      ⟪c.m p q, x - y⟫ = 0 := by
    by_cases hs : x + y = 0
    · have hyx : y = -x := by
        rw [← sub_eq_zero, sub_neg_eq_add, add_comm]
        exact hs
      obtain ⟨p, hp1, hpx, -, -⟩ := exists_perp hE x x x
      obtain ⟨q, hq1, hqx, hqp, hqxp⟩ := exists_perp hE x p (c.m x p)
      refine ⟨p, q, ?_, ?_, hqp, ⟨0, by rw [hs, zero_smul]⟩, ?_, ?_, ?_⟩
      · rw [real_inner_self_eq_norm_sq, hp1]; norm_num
      · rw [real_inner_self_eq_norm_sq, hq1]; norm_num
      · rw [hyx, inner_sub_right, inner_neg_right, real_inner_comm, hpx]; ring
      · rw [hyx, inner_sub_right, inner_neg_right, real_inner_comm, hqx]; ring
      · rw [hyx, inner_sub_right, inner_neg_right, cyc2 c p q x, hqxp]; ring
    · have hn : ‖x + y‖ ≠ 0 := norm_ne_zero_iff.mpr hs
      obtain ⟨q, hq1, hq1', hq2, hq3⟩ := exists_perp hE (x + y) (x - y) (c.m x y)
      have f1 : ⟪c.m x q, y⟫ = 0 := by
        rw [cyc2 c x q y, anti c y x, inner_neg_left, hq3, neg_zero]
      have f2 : ⟪c.m y q, x⟫ = 0 := by rw [cyc2 c y q x, hq3]
      refine ⟨‖x + y‖⁻¹ • (x + y), q, ?_, ?_, ?_, ⟨‖x + y‖, ?_⟩, ?_, ?_, ?_⟩
      · rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
        norm_num
      · rw [real_inner_self_eq_norm_sq, hq1]; norm_num
      · rw [real_inner_smul_left, hq1', mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      · rw [real_inner_smul_left, inner_sub_right, inner_add_left, inner_add_left, hxx, hyy,
          real_inner_comm x y]
        ring
      · rw [real_inner_comm]; exact hq2
      · simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, map_add,
          LinearMap.add_apply, inner_add_left, inner_sub_right, f1, f2, inner_m_left c x q,
          inner_m_left c y q]
        ring
  have hK := assoc_refl hE c p q (c.m p q) hpp hqq hpq rfl
    (Submodule.span ℝ ({p, q, c.m p q} : Set E)) rfl
  refine ⟨_, hK, ?_⟩
  have hm1 : x + y ∈ Submodule.span ℝ ({p, q, c.m p q} : Set E) := by
    rw [ht]
    exact Submodule.smul_mem _ t (Submodule.subset_span (by simp))
  have hm2 : x - y ∈ (Submodule.span ℝ ({p, q, c.m p q} : Set E))ᗮ :=
    mem_orth3 p q (c.m p q) (x - y) h1 h2 h3
  have e1 := Submodule.reflection_mem_subspace_eq_self hm1
  have e2 := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hm2
  have hx' : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by module
  calc (Submodule.span ℝ ({p, q, c.m p q} : Set E)).reflection x
      = (Submodule.span ℝ ({p, q, c.m p q} : Set E)).reflection
          ((1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y)) := by rw [hx']
    _ = y := by
      rw [map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, e1, e2]
      module

theorem part_c (c : Cross E) (x : E) (F : E ≃ₗᵢ[ℝ] E) (hx : ⟪x, x⟫ = 1) (hF : F x = x) :
    Gtwo c F ↔ PlaneStructure c x F := by
  constructor
  · intro h
    have h' : ∀ u v, F (c.m u v) = c.m (F u) (F v) := h
    unfold PlaneStructure
    refine ⟨fun v _ => ?_, fun u v w _ _ _ => ?_⟩
    · rw [h' x v, hF]
    · rw [← h' u v, LinearIsometryEquiv.inner_map_map]
  · intro h
    unfold PlaneStructure at h
    obtain ⟨h1, h2⟩ := h
    have perp : ∀ u : E, ⟪x, u - ⟪x, u⟫ • x⟫ = 0 := fun u => by
      rw [inner_sub_right, real_inner_smul_right, hx, mul_one, sub_self]
    have key0 : ∀ u' v' w' : E, ⟪x, u'⟫ = 0 → ⟪x, v'⟫ = 0 → ⟪x, w'⟫ = 0 → ∀ a b d : ℝ,
        ⟪c.m (F (u' + a • x)) (F (v' + b • x)), F (w' + d • x)⟫ =
          ⟪c.m (u' + a • x) (v' + b • x), w' + d • x⟫ := by
      intro u' v' w' hu hv hw a b d
      have e1 : ⟪c.m (F u') (F v'), F w'⟫ = ⟪c.m u' v', w'⟫ := h2 u' v' w' hu hv hw
      have e3 : ⟪c.m x (F v'), F w'⟫ = ⟪c.m x v', w'⟫ := by
        rw [← h1 v' hv, LinearIsometryEquiv.inner_map_map]
      have e2 : ⟪c.m (F u') x, F w'⟫ = ⟪c.m u' x, w'⟫ := by
        rw [anti c (F u') x, anti c u' x, inner_neg_left, inner_neg_left, ← h1 u' hu,
          LinearIsometryEquiv.inner_map_map]
      have e4 : ⟪c.m (F u') (F v'), x⟫ = ⟪c.m u' v', x⟫ := by
        rw [cyc2 c (F u') (F v') x, cyc2 c u' v' x, ← h1 u' hu,
          LinearIsometryEquiv.inner_map_map]
      simp only [map_add, LinearIsometryEquiv.map_smul, map_smul, hF, LinearMap.add_apply,
        LinearMap.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, c.alt, inner_zero_left, inner_zero_right, smul_zero, add_zero,
        zero_add, mul_zero, zero_mul, e1, e2, e3, e4, inner_m_left c, inner_m_right c]
      try ring
    have key : ∀ u v w : E, ⟪c.m (F u) (F v), F w⟫ = ⟪c.m u v, w⟫ := by
      intro u v w
      have h := key0 _ _ _ (perp u) (perp v) (perp w) ⟪x, u⟫ ⟪x, v⟫ ⟪x, w⟫
      simpa only [sub_add_cancel] using h
    intro u v
    apply ext_inner_right ℝ
    intro z
    obtain ⟨w, rfl⟩ := F.surjective z
    rw [LinearIsometryEquiv.inner_map_map, key]

theorem gtwo_symm (c : Cross E) (G : E ≃ₗᵢ[ℝ] E) (hG : Gtwo c G) : Gtwo c G.symm := by
  have hG' : ∀ u v, G (c.m u v) = c.m (G u) (G v) := hG
  intro u v
  apply G.injective
  rw [hG']
  simp only [LinearIsometryEquiv.apply_symm_apply]

theorem part_d (c : Cross E) (x : E) (hx : ⟪x, x⟫ = 1) (F G : E ≃ₗᵢ[ℝ] E) (hF : Gtwo c F)
    (hG : Gtwo c G) :
    F x = G x ↔ ∃ H : E ≃ₗᵢ[ℝ] E, H x = x ∧ PlaneStructure c x H ∧ H.trans G = F := by
  constructor
  · intro h
    have hH : (F.trans G.symm) x = x := by
      rw [LinearIsometryEquiv.trans_apply, h, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨F.trans G.symm, hH, (part_c c x _ hx hH).1 ?_, ?_⟩
    · have hF' : ∀ u v, F (c.m u v) = c.m (F u) (F v) := hF
      have hGs : ∀ u v, G.symm (c.m u v) = c.m (G.symm u) (G.symm v) := gtwo_symm c G hG
      intro u v
      simp only [LinearIsometryEquiv.trans_apply, hF', hGs]
    · ext v
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨H, hH, -, rfl⟩
    rw [LinearIsometryEquiv.trans_apply, hH]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_339935.main := by
  intro E _ _ _ hE c x hx
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  refine ⟨fun y hy => Sol.part_a hE c x y hx hy, fun y hxy => ⟨?_, ?_⟩,
    fun F hF => Sol.part_c c x F hxx hF, fun F G hF hG => Sol.part_d c x hxx F G hF hG⟩
  · rw [real_inner_comm]
    exact Sol.inner_m_left c x y
  · rw [Sol.dbl, hxy, hxx, zero_smul, one_smul, zero_sub]
