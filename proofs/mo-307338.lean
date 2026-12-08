import OMAStatements.S_mo_307338

namespace ScutoidCornerCutProof

open OMA.S_mo_307338 Finset

/-- AM-GM in the form used here: positive numbers with product `c ^ D` have sum at least `D * c`,
with equality only when every number equals `c`. -/
theorem amgm {D : ℕ} (hD : 0 < D) (y : Fin D → ℝ) (hy : ∀ i, 0 < y i) (c : ℝ) (hc : 0 < c)
    (hprod : ∏ i, y i = c ^ D) :
    (D : ℝ) * c ≤ ∑ i, y i ∧ (∑ i, y i = D * c → ∀ i, y i = c) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set z : Fin D → ℝ := fun i => y i / c with hzdef
  set w : Fin D → ℝ := fun _ => 1 / (D : ℝ) with hwdef
  have hz : ∀ i ∈ (univ : Finset (Fin D)), 0 ≤ z i := fun i _ => div_nonneg (hy i).le hc.le
  have hw : ∀ i ∈ (univ : Finset (Fin D)), 0 < w i := fun _ _ => by positivity
  have hw' : ∑ i, w i = 1 := by
    simp only [hwdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hzprod : ∏ i, z i = 1 := by
    simp only [hzdef, Finset.prod_div_distrib, hprod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact div_self (pow_ne_zero _ hc.ne')
  have hgeom : ∏ i, z i ^ w i = 1 := by
    rw [Real.finsetProd_rpow univ z hz (1 / (D : ℝ)), hzprod, Real.one_rpow]
  have hsum : ∑ i, w i * z i = (∑ i, y i) / (D * c) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hwdef, hzdef]
    field_simp
  have hle := Real.geom_mean_le_arith_mean_weighted univ w z (fun i hi => (hw i hi).le) hw' hz
  rw [hgeom, hsum, le_div_iff₀ (by positivity), one_mul] at hle
  refine ⟨hle, fun heq i => ?_⟩
  have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ w z hw hw' hz).mp
    (by rw [hgeom, hsum, heq, div_self (by positivity)])
  have hpow : z i ^ D = 1 := by
    have hc' : ∏ j, z j = ∏ _j : Fin D, z i :=
      Finset.prod_congr rfl fun j _ => hall j (mem_univ j) i (mem_univ i)
    rw [hc', Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hzprod
    exact hzprod
  have hzi : z i = 1 := (pow_eq_one_iff_of_nonneg (hz i (mem_univ i)) hD.ne').mp hpow
  simp only [hzdef] at hzi
  exact (div_eq_one_iff_eq hc.ne').mp hzi

theorem areaSq_const (n : ℕ) (r : ℝ) :
    areaSq (fun _ : Fin (n + 3) => r) = ((n + 3 : ℕ) : ℝ) * (r ^ (n + 2)) ^ 2 := by
  unfold areaSq
  simp [Finset.prod_const, Finset.card_erase_of_mem, Finset.sum_const]

theorem main_proof : ∀ (n : ℕ) (a : Fin (n + 3) → ℝ), (∀ i, 0 < a i ∧ a i < 1) →
    ∀ (r : ℝ), 0 < r → r < 1 → (∏ i, a i) = r ^ (n + 3) →
    (∀ x, clipped n a 0 x ↔ base n x ∧ 1 ≤ ∑ i, x i / a i.castSucc) ∧
    (∀ x, clipped n a 1 x ↔ base n x) ∧
    (¬ clipped n a 0 0) ∧ clipped n a 1 0 ∧
    areaSq (fun _ : Fin (n + 3) => r) ≤ areaSq a ∧
    (areaSq (fun _ : Fin (n + 3) => r) = areaSq a ↔ ∀ i, a i = r) := by
  intro n a ha r hr _hr1 hP
  have hlast : 1 ≤ 1 / a (Fin.last (n + 2)) :=
    one_le_one_div (ha _).1 (ha _).2.le
  have hsum_nonneg : ∀ x, base n x → 0 ≤ ∑ i, x i / a i.castSucc := fun x hx =>
    Finset.sum_nonneg fun i _ => div_nonneg (hx.1 i).1 (ha _).1.le
  -- the products of all intercepts but one
  set q : Fin (n + 3) → ℝ := fun i => ∏ j ∈ univ.erase i, a j with hqdef
  have hq_pos : ∀ i, 0 < q i := fun i => Finset.prod_pos fun j _ => (ha j).1
  have hqa : ∀ i, q i * a i = r ^ (n + 3) := fun i => by
    rw [hqdef]; dsimp only; rw [Finset.prod_erase_mul _ _ (mem_univ i), hP]
  have hprod_q : ∏ i, q i = (r ^ (n + 3)) ^ (n + 2) := by
    have h1 : (∏ i, q i) * r ^ (n + 3) = (r ^ (n + 3)) ^ (n + 3) := by
      rw [← hP, ← Finset.prod_mul_distrib, hP]
      rw [Finset.prod_congr rfl fun i _ => hqa i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hr3 : r ^ (n + 3) ≠ 0 := pow_ne_zero _ hr.ne'
    have h2 : (r ^ (n + 3)) ^ (n + 3) = (r ^ (n + 3)) ^ (n + 2) * r ^ (n + 3) := pow_succ _ _
    exact mul_right_cancel₀ hr3 (h1.trans h2)
  have hy_prod : ∏ i, q i ^ 2 = ((r ^ (n + 2)) ^ 2) ^ (n + 3) := by
    rw [Finset.prod_pow, hprod_q, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hA : areaSq a = ∑ i, q i ^ 2 := rfl
  have hc : 0 < (r ^ (n + 2)) ^ 2 := by positivity
  obtain ⟨hle, heq⟩ := amgm (D := n + 3) (by omega) (fun i => q i ^ 2)
    (fun i => pow_pos (hq_pos i) 2) _ hc hy_prod
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [clipped]
  · intro x
    constructor
    · exact fun h => h.1
    · intro hx
      exact ⟨hx, zero_le_one, le_rfl, by linarith [hsum_nonneg x hx]⟩
  · simp [clipped]
  · refine ⟨⟨fun i => ⟨le_rfl, zero_le_one⟩, by norm_num⟩, zero_le_one, le_rfl, ?_⟩
    simpa using hlast
  · rw [areaSq_const, hA]
    exact hle
  · constructor
    · intro h
      rw [areaSq_const, hA] at h
      have hall := heq h.symm
      intro i
      have hqi : q i = r ^ (n + 2) :=
        (pow_left_inj₀ (hq_pos i).le (by positivity) two_ne_zero).mp (hall i)
      have h3 := hqa i
      have hr3 : r ^ (n + 3) = r ^ (n + 2) * r := by ring
      rw [hqi, hr3] at h3
      exact mul_left_cancel₀ (pow_ne_zero _ hr.ne') h3
    · intro h
      have : a = fun _ => r := funext h
      rw [this]

end ScutoidCornerCutProof

theorem OMA.solution : type_of% @OMA.S_mo_307338.main := ScutoidCornerCutProof.main_proof
