import OMAStatements.S_mo_243658

namespace BoundedKazhdanProductsProof

open OMA.S_mo_243658
open scoped BigOperators

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem action_mul_apply (π : G →* (V ≃ₗᵢ[ℂ] V)) (a b : G) (v : V) :
    π (a * b) v = π a (π b v) := by
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

private theorem displacement_le_of_fixed (π : G →* (V ≃ₗᵢ[ℂ] V)) (v w : V) (g : G)
    (hw : π g w = w) : ‖π g v - v‖ ≤ 2 * ‖v - w‖ := by
  have hsplit : π g v - v = π g (v - w) + (w - v) := by
    rw [LinearIsometryEquiv.map_sub, hw, sub_add_sub_cancel]
  calc
    ‖π g v - v‖ ≤ ‖π g (v - w)‖ + ‖w - v‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ = 2 * ‖v - w‖ := by
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev w v, two_mul]

private theorem displacement_mul_le (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (a b : G) :
    ‖π (a * b) v - v‖ ≤ ‖π b v - v‖ + ‖π a v - v‖ := by
  have hsplit : π (a * b) v - v = π a (π b v - v) + (π a v - v) := by
    rw [action_mul_apply, LinearIsometryEquiv.map_sub, sub_add_sub_cancel]
  calc
    ‖π (a * b) v - v‖ ≤ ‖π a (π b v - v)‖ + ‖π a v - v‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ = ‖π b v - v‖ + ‖π a v - v‖ := by
      rw [LinearIsometryEquiv.norm_map]

private theorem displacement_prod_le (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (B : ℝ)
    (l : List G) (hl : ∀ a ∈ l, ‖π a v - v‖ ≤ B) :
    ‖π l.prod v - v‖ ≤ (l.length : ℝ) * B := by
  induction l with
  | nil =>
    simp only [List.prod_nil, map_one, LinearIsometryEquiv.coe_one, id_eq, sub_self,
      norm_zero, List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons a l ih =>
    have ha : ‖π a v - v‖ ≤ B := hl a List.mem_cons_self
    have ht : ‖π l.prod v - v‖ ≤ (l.length : ℝ) * B :=
      ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    calc
      ‖π (a :: l).prod v - v‖ ≤ ‖π l.prod v - v‖ + ‖π a v - v‖ := by
        simpa only [List.prod_cons] using displacement_mul_le π v a l.prod
      _ ≤ (l.length : ℝ) * B + B := add_le_add ht ha
      _ = ((a :: l).length : ℝ) * B := by
        change (l.length : ℝ) * B + B = (Nat.succ l.length : ℝ) * B
        rw [Nat.cast_succ, add_mul, one_mul]

private theorem exists_fixed_of_uniform_bound [Fintype G] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) :
    ∃ w : V, (∀ g : G, π g w = w) ∧
      ∀ B : ℝ, (∀ g : G, ‖π g v - v‖ ≤ B) → ‖v - w‖ ≤ B := by
  let c : ℂ := (Fintype.card G : ℂ)
  let w : V := c⁻¹ • (∑ g : G, π g v)
  refine ⟨w, ?_, ?_⟩
  · intro k
    change π k (c⁻¹ • (∑ g : G, π g v)) = c⁻¹ • (∑ g : G, π g v)
    calc
      π k (c⁻¹ • (∑ g : G, π g v)) = c⁻¹ • (∑ g : G, π k (π g v)) := by
        rw [LinearIsometryEquiv.map_smul]
        exact congrArg (fun x : V => c⁻¹ • x)
          (map_sum (π k) (fun g : G => π g v) Finset.univ)
      _ = c⁻¹ • (∑ g : G, π (k * g) v) := by
        simp only [action_mul_apply]
      _ = c⁻¹ • (∑ g : G, π g v) := by
        simpa only [Equiv.coe_mulLeft] using
          congrArg (fun x : V => c⁻¹ • x) (Equiv.sum_comp (Equiv.mulLeft k) (fun g : G => π g v))
  · intro B hB
    have : Nonempty G := ⟨1⟩
    have hcard : 0 < Fintype.card G := Fintype.card_pos
    have hc : c ≠ 0 := by
      change (Fintype.card G : ℂ) ≠ 0
      exact Nat.cast_ne_zero.mpr hcard.ne'
    have hcardR : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
    have hscale : 0 ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsumConst : (∑ _g : G, v) = c • v := by
      simp only [Finset.sum_const, Finset.card_univ, c, Nat.cast_smul_eq_nsmul]
    have hdiff : v - w = c⁻¹ • (∑ g : G, (v - π g v)) := by
      rw [Finset.sum_sub_distrib, hsumConst, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hsum : (∑ g : G, ‖v - π g v‖) ≤ (Fintype.card G : ℝ) * B := by
      have hterm (g : G) : ‖v - π g v‖ ≤ B := by
        rw [norm_sub_rev v (π g v)]
        exact hB g
      simpa only [Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul (Finset.univ : Finset G) (fun g => ‖v - π g v‖) B
          (fun g _ => hterm g)
    calc
      ‖v - w‖ = (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, (v - π g v)‖ := by
        simp only [hdiff, norm_smul, norm_inv, c, Complex.norm_natCast]
      _ ≤ (Fintype.card G : ℝ)⁻¹ * (∑ g : G, ‖v - π g v‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ (fun g : G => v - π g v)) hscale
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum hscale
      _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hcardR, one_mul]

theorem main_proof : ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (_hn : 0 < n) (H : Fin n → Subgroup G)
    (S : ∀ i, Set (H i)) (ε : ℝ) (_hε : 0 < ε),
    (∀ i, IsKazhdan (H i) (S i) ε) →
    (∀ g : G, ∃ h : ∀ i, H i, g = (List.ofFn fun i => (h i : G)).prod) →
    IsKazhdan G (⋃ i, (fun s : H i => (s : G)) '' S i) (ε / (2 * n)) := by
  intro G _ _ n hn H S ε hε hKazhdan hprod
  unfold IsKazhdan
  intro V _ _ π v
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨w, hwFixed, hwBound⟩ := exists_fixed_of_uniform_bound π v
  refine ⟨w, hwFixed, ?_⟩
  intro δ hδ
  have htwo : (0 : ℝ) < 2 := two_pos
  have hsubgroup (i : Fin n) (a : H i) : ‖π (a : G) v - v‖ ≤ 2 * (δ / ε) := by
    have hi := hKazhdan i
    unfold IsKazhdan at hi
    obtain ⟨u, huFixed, huBound⟩ := hi V (π.comp (H i).subtype) v
    have haFixed : π (a : G) u = u := huFixed a
    have hδi : ∀ s ∈ S i, ‖(π.comp (H i).subtype) s v - v‖ ≤ δ := by
      intro s hs
      change ‖π (s : G) v - v‖ ≤ δ
      exact hδ (s : G)
        (Set.mem_iUnion_of_mem i (Set.mem_image_of_mem (fun t : H i => (t : G)) hs))
    have huDist : ‖v - u‖ ≤ δ / ε := (le_div_iff₀' hε).2 (huBound δ hδi)
    exact (displacement_le_of_fixed π v u (a : G) haFixed).trans
      (mul_le_mul_of_nonneg_left huDist htwo.le)
  have hgroup : ∀ g : G, ‖π g v - v‖ ≤ (2 * (n : ℝ)) * (δ / ε) := by
    intro g
    obtain ⟨h, hg⟩ := hprod g
    let factors : Fin n → G := fun i => (h i : G)
    have hlist : ∀ a ∈ List.ofFn factors, ‖π a v - v‖ ≤ 2 * (δ / ε) :=
      (List.forall_mem_ofFn_iff (f := factors)).2 (fun i => hsubgroup i (h i))
    have hbound : ‖π g v - v‖ ≤ (n : ℝ) * (2 * (δ / ε)) := by
      rw [hg]
      simpa only [List.length_ofFn] using
        displacement_prod_le π v (2 * (δ / ε)) (List.ofFn factors) hlist
    simpa only [← mul_assoc, mul_comm (n : ℝ) 2] using hbound
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (2 : ℝ) * (n : ℝ) := mul_pos htwo hnR
  suffices hfinal : ε / ((2 : ℝ) * (n : ℝ)) * ‖v - w‖ ≤ δ by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hfinal
  calc
    ε / (2 * (n : ℝ)) * ‖v - w‖ ≤ ε / (2 * (n : ℝ)) * ((2 * (n : ℝ)) * (δ / ε)) :=
      mul_le_mul_of_nonneg_left (hwBound _ hgroup) (div_nonneg hε.le hden.le)
    _ = δ := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden.ne', ← mul_div_assoc, mul_div_cancel_left₀ _ hε.ne']

end BoundedKazhdanProductsProof

theorem OMA.solution : type_of% @OMA.S_mo_243658.main := BoundedKazhdanProductsProof.main_proof
