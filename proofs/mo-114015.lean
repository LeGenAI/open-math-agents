import OMAStatements.S_mo_114015

namespace CoxeterDivDiffProof

open OMA.S_mo_114015

private noncomputable def lagrange (S : Finset ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ) : ℚ :=
  ∑ k ∈ S, f (x k) / ∏ j ∈ S.erase k, (x k - x j)

private def shift (x : ℕ → ℚ) : ℕ → ℚ :=
  fun n => x (n + 1)

private def eZero : ℕ ↪ ℕ :=
  ⟨fun k => k + 1, by
    intro a b h
    dsimp only at h
    omega⟩

private noncomputable def eOne : ℕ ↪ ℕ :=
  ⟨fun k => Equiv.swap (0 : ℕ) 1 (k + 1), by
    intro a b h
    dsimp only at h
    have h' := (Equiv.swap (0 : ℕ) 1).injective h
    omega⟩

private lemma eZero_apply (k : ℕ) : eZero k = k + 1 := rfl

private lemma eOne_apply (k : ℕ) : eOne k = Equiv.swap (0 : ℕ) 1 (k + 1) := rfl

private lemma rat_mul_div_mul_left (c u v : ℚ) (hu : u ≠ 0) :
    u * (c / (u * v)) = c / v := by
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, div_zero]
  · have huv : u * v ≠ 0 := mul_ne_zero hu hv
    apply mul_right_cancel₀ hv
    have h1 : u * (c / (u * v)) * v = c / (u * v) * (u * v) := by ring
    rw [h1, div_mul_cancel₀ _ huv, div_mul_cancel₀ _ hv]

private lemma rat_mul_div_neg_mul_left (c u v : ℚ) (hu : u ≠ 0) :
    u * (c / (-u * v)) = -(c / v) := by
  have h1 : u * (c / (-u * v)) = -((-u) * (c / (-u * v))) := by ring
  rw [h1, rat_mul_div_mul_left c (-u) v (neg_ne_zero.mpr hu)]

private lemma rat_div_mul_sub_div_mul (c u v w : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) :
    c / (u * w) - c / (v * w) = (v - u) * (c / (u * v * w)) := by
  by_cases hw : w = 0
  · subst hw
    simp only [mul_zero, div_zero, sub_self]
  · have huw : u * w ≠ 0 := mul_ne_zero hu hw
    have hvw : v * w ≠ 0 := mul_ne_zero hv hw
    have huvw : u * v * w ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) hw
    apply mul_right_cancel₀ huvw
    have h1 : c / (u * w) * (u * v * w) = c * v := by
      have h1' : c / (u * w) * (u * v * w) = c / (u * w) * (u * w) * v := by ring
      rw [h1', div_mul_cancel₀ _ huw]
    have h2 : c / (v * w) * (u * v * w) = c * u := by
      have h2' : c / (v * w) * (u * v * w) = c / (v * w) * (v * w) * u := by ring
      rw [h2', div_mul_cancel₀ _ hvw]
    have h3 : (v - u) * (c / (u * v * w)) * (u * v * w) = (v - u) * c := by
      rw [mul_assoc, div_mul_cancel₀ _ huvw]
    rw [sub_mul, h1, h2, h3]
    ring

private lemma map_erase_eq (S : Finset ℕ) (e : ℕ ↪ ℕ) (k : ℕ) :
    (S.map e).erase (e k) = (S.erase k).map e := by
  ext b
  simp only [Finset.mem_erase, Finset.mem_map]
  constructor
  · rintro ⟨hb, a, ha, rfl⟩
    refine ⟨a, ⟨?_, ha⟩, rfl⟩
    intro hak
    rw [hak] at hb
    exact hb rfl
  · rintro ⟨a, ⟨hak, ha⟩, rfl⟩
    refine ⟨?_, a, ha, rfl⟩
    intro heq
    exact hak (e.injective heq)

private lemma lagrange_map (S : Finset ℕ) (e : ℕ ↪ ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ) :
    lagrange (S.map e) f x = lagrange S f (fun k => x (e k)) := by
  unfold lagrange
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_erase_eq, Finset.prod_map]

private lemma lagrange_sub_eq_mul (R : Finset ℕ) (a b : ℕ)
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (f : ℚ → ℚ) (x : ℕ → ℚ) (hx : Set.InjOn x (R : Set ℕ)) :
    lagrange (R.erase b) f x - lagrange (R.erase a) f x = (x a - x b) * lagrange R f x := by
  let T : Finset ℕ := (R.erase a).erase b
  have hT_comm : (R.erase b).erase a = T := by
    ext k
    simp only [T, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  have ha_eb : a ∈ R.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hb_ea : b ∈ R.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hxab : x a - x b ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab (hx (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h))
  have hRb : lagrange (R.erase b) f x =
      f (x a) / ∏ j ∈ T, (x a - x j) +
      ∑ k ∈ T, f (x k) / ∏ j ∈ (R.erase b).erase k, (x k - x j) := by
    unfold lagrange
    rw [← Finset.add_sum_erase _ _ ha_eb, hT_comm]
  have hRa : lagrange (R.erase a) f x =
      f (x b) / ∏ j ∈ T, (x b - x j) +
      ∑ k ∈ T, f (x k) / ∏ j ∈ (R.erase a).erase k, (x k - x j) := by
    unfold lagrange
    exact (Finset.add_sum_erase _ _ hb_ea).symm
  have hR : lagrange R f x =
      f (x a) / ∏ j ∈ R.erase a, (x a - x j) +
      (f (x b) / ∏ j ∈ R.erase b, (x b - x j) +
       ∑ k ∈ T, f (x k) / ∏ j ∈ R.erase k, (x k - x j)) := by
    unfold lagrange
    rw [← Finset.add_sum_erase _ _ ha]
    congr 1
    exact (Finset.add_sum_erase _ _ hb_ea).symm
  have hterm_a : (x a - x b) * (f (x a) / ∏ j ∈ R.erase a, (x a - x j)) =
      f (x a) / ∏ j ∈ T, (x a - x j) := by
    rw [← Finset.mul_prod_erase _ _ hb_ea]
    exact rat_mul_div_mul_left _ _ _ hxab
  have hterm_b : (x a - x b) * (f (x b) / ∏ j ∈ R.erase b, (x b - x j)) =
      -(f (x b) / ∏ j ∈ T, (x b - x j)) := by
    rw [← Finset.mul_prod_erase _ _ ha_eb, hT_comm]
    have hneg : x b - x a = -(x a - x b) := by ring
    rw [hneg]
    exact rat_mul_div_neg_mul_left _ _ _ hxab
  have hterm_T :
      ∑ k ∈ T, f (x k) / ∏ j ∈ (R.erase b).erase k, (x k - x j) -
      ∑ k ∈ T, f (x k) / ∏ j ∈ (R.erase a).erase k, (x k - x j) =
      (x a - x b) * ∑ k ∈ T, f (x k) / ∏ j ∈ R.erase k, (x k - x j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkR : k ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    have ha_ek : a ∈ R.erase k := Finset.mem_erase.mpr ⟨hka.symm, ha⟩
    have ha_ebk : a ∈ (R.erase b).erase k := Finset.mem_erase.mpr ⟨hka.symm, ha_eb⟩
    have hb_eak : b ∈ (R.erase a).erase k := Finset.mem_erase.mpr ⟨hkb.symm, hb_ea⟩
    have hb_eka : b ∈ (R.erase k).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hkb.symm, hb⟩⟩
    have h1 : ((R.erase b).erase k).erase a = T.erase k := by
      ext j
      simp only [T, Finset.mem_erase]
      exact ⟨fun ⟨hja, hjk, hjb, hjR⟩ => ⟨hjk, hjb, hja, hjR⟩,
             fun ⟨hjk, hjb, hja, hjR⟩ => ⟨hja, hjk, hjb, hjR⟩⟩
    have h2 : ((R.erase a).erase k).erase b = T.erase k := by
      ext j
      simp only [T, Finset.mem_erase]
      exact ⟨fun ⟨hjb, hjk, hja, hjR⟩ => ⟨hjk, hjb, hja, hjR⟩,
             fun ⟨hjk, hjb, hja, hjR⟩ => ⟨hjb, hjk, hja, hjR⟩⟩
    have h3 : ((R.erase k).erase a).erase b = T.erase k := by
      ext j
      simp only [T, Finset.mem_erase]
      exact ⟨fun ⟨hjb, hja, hjk, hjR⟩ => ⟨hjk, hjb, hja, hjR⟩,
             fun ⟨hjk, hjb, hja, hjR⟩ => ⟨hjb, hja, hjk, hjR⟩⟩
    have hp_eb : ∏ j ∈ (R.erase b).erase k, (x k - x j) =
        (x k - x a) * ∏ j ∈ T.erase k, (x k - x j) := by
      rw [← Finset.mul_prod_erase _ _ ha_ebk, h1]
    have hp_ea : ∏ j ∈ (R.erase a).erase k, (x k - x j) =
        (x k - x b) * ∏ j ∈ T.erase k, (x k - x j) := by
      rw [← Finset.mul_prod_erase _ _ hb_eak, h2]
    have hp_R : ∏ j ∈ R.erase k, (x k - x j) =
        (x k - x a) * (x k - x b) * ∏ j ∈ T.erase k, (x k - x j) := by
      rw [← Finset.mul_prod_erase _ _ ha_ek, ← Finset.mul_prod_erase _ _ hb_eka, h3, ← mul_assoc]
    have hxka : x k - x a ≠ 0 :=
      sub_ne_zero.mpr (fun h => hka (hx (Finset.mem_coe.mpr hkR) (Finset.mem_coe.mpr ha) h))
    have hxkb : x k - x b ≠ 0 :=
      sub_ne_zero.mpr (fun h => hkb (hx (Finset.mem_coe.mpr hkR) (Finset.mem_coe.mpr hb) h))
    have hdiff : x a - x b = (x k - x b) - (x k - x a) := by ring
    rw [hp_eb, hp_ea, hp_R, hdiff]
    exact rat_div_mul_sub_div_mul (f (x k)) (x k - x a) (x k - x b)
      (∏ j ∈ T.erase k, (x k - x j)) hxka hxkb
  rw [hRb, hRa, hR, mul_add, mul_add, hterm_a, hterm_b, ← hterm_T]
  ring

private lemma lagrange_div_diff (R : Finset ℕ) (a b : ℕ)
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (f : ℚ → ℚ) (x : ℕ → ℚ) (hx : Set.InjOn x (R : Set ℕ)) :
    (lagrange (R.erase a) f x - lagrange (R.erase b) f x) / (x a - x b) = -lagrange R f x := by
  have hxab : x a - x b ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab (hx (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h))
  have hmul := lagrange_sub_eq_mul R a b ha hb hab f x hx
  apply mul_right_cancel₀ hxab
  rw [div_mul_cancel₀ _ hxab]
  have hneg : lagrange (R.erase a) f x - lagrange (R.erase b) f x =
      -(lagrange (R.erase b) f x - lagrange (R.erase a) f x) := by ring
  rw [hneg, hmul]
  ring

private lemma swap_succ (i n : ℕ) :
    Equiv.swap (i + 1) (i + 1 + 1) (n + 1) = Equiv.swap i (i + 1) n + 1 := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  by_cases h1 : n = i
  · subst h1
    rw [if_pos rfl, if_pos rfl]
  · have h1' : n + 1 ≠ i + 1 := by omega
    rw [if_neg h1', if_neg h1]
    by_cases h2 : n = i + 1
    · subst h2
      rw [if_pos rfl, if_pos rfl]
    · have h2' : n + 1 ≠ i + 1 + 1 := by omega
      rw [if_neg h2', if_neg h2]

private lemma swap_zero_one_one : Equiv.swap (0 : ℕ) 1 1 = 0 := by
  rw [Equiv.swap_apply_def]
  have h : (1 : ℕ) ≠ 0 := by omega
  rw [if_neg h, if_pos rfl]

private lemma swap_zero_one_of_ge_two (n : ℕ) (hn : 2 ≤ n) :
    Equiv.swap (0 : ℕ) 1 n = n := by
  rw [Equiv.swap_apply_def]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  rw [if_neg h0, if_neg h1]

private lemma divDiff_shift (i : ℕ) (G : (ℕ → ℚ) → ℚ) (x : ℕ → ℚ) :
    divDiff (i + 1) (fun y => G (shift y)) x = divDiff i G (shift x) := by
  unfold divDiff shift
  have hcomp : (fun n => (x ∘ Equiv.swap (i + 1) (i + 1 + 1)) (n + 1)) =
      (fun n => x (n + 1)) ∘ Equiv.swap i (i + 1) := by
    funext n
    simp only [Function.comp_apply, swap_succ]
  beta_reduce
  rw [hcomp]

private lemma foldr_divDiff_map_succ (l : List ℕ) (G : (ℕ → ℚ) → ℚ) :
    (l.map (· + 1)).foldr (fun i H => divDiff i H) (fun y => G (shift y)) =
      fun y => (l.foldr (fun i H => divDiff i H) G) (shift y) := by
  induction l with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    funext x
    exact divDiff_shift i _ x

private lemma list_range_succ_eq_cons_map (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_nil]
  | succ m ih =>
    calc List.range (m + 1 + 1)
        = List.range (m + 1) ++ [m + 1] := by rw [List.range_succ]
      _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
      _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := by rw [List.cons_append]
      _ = 0 :: (List.range m ++ [m]).map (· + 1) := by
          rw [List.map_append, List.map_cons, List.map_nil]
      _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [List.range_succ]

private lemma coxeterOp_succ_apply (m : ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ) :
    coxeterOp (m + 1) (fun y => f (y (m + 1))) x =
      (coxeterOp m (fun y => f (y m)) (shift x) -
       coxeterOp m (fun y => f (y m)) (shift (x ∘ Equiv.swap 0 1))) /
      (x 0 - x 1) := by
  have h1 : coxeterOp (m + 1) (fun y => f (y (m + 1))) =
      divDiff 0 (fun y => coxeterOp m (fun z => f (z m)) (shift y)) := by
    unfold coxeterOp
    rw [list_range_succ_eq_cons_map, List.foldr_cons]
    exact congrArg (divDiff 0) (foldr_divDiff_map_succ (List.range m) (fun z => f (z m)))
  calc coxeterOp (m + 1) (fun y => f (y (m + 1))) x
      = divDiff 0 (fun y => coxeterOp m (fun z => f (z m)) (shift y)) x := congrFun h1 x
    _ = (coxeterOp m (fun y => f (y m)) (shift x) -
         coxeterOp m (fun y => f (y m)) (shift (x ∘ Equiv.swap 0 1))) /
        (x 0 - x 1) := rfl

private lemma map_eZero_range (m : ℕ) :
    (Finset.range (m + 1)).map eZero = (Finset.range (m + 2)).erase 0 := by
  ext n
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_range, eZero_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn0, hn⟩
    exact ⟨n - 1, by omega, by omega⟩

private lemma map_eOne_range (m : ℕ) :
    (Finset.range (m + 1)).map eOne = (Finset.range (m + 2)).erase 1 := by
  ext n
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_range, eOne_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [Nat.zero_add, swap_zero_one_one]
      exact ⟨by omega, by omega⟩
    · rw [swap_zero_one_of_ge_two (k + 1) (by omega)]
      exact ⟨by omega, by omega⟩
  · rintro ⟨hn1, hn⟩
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, by omega, swap_zero_one_one⟩
    · refine ⟨n - 1, by omega, ?_⟩
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub]
      exact swap_zero_one_of_ge_two n (by omega)

private lemma injOn_comp_embedding {S R : Finset ℕ} {e : ℕ ↪ ℕ} {x : ℕ → ℚ}
    (hsub : S.map e ⊆ R) (hx : Set.InjOn x (R : Set ℕ)) :
    Set.InjOn (fun k => x (e k)) (S : Set ℕ) := by
  intro a ha b hb hab
  have ha' : e a ∈ (R : Set ℕ) :=
    Finset.mem_coe.mpr (hsub (Finset.mem_map.mpr ⟨a, Finset.mem_coe.mp ha, rfl⟩))
  have hb' : e b ∈ (R : Set ℕ) :=
    Finset.mem_coe.mpr (hsub (Finset.mem_map.mpr ⟨b, Finset.mem_coe.mp hb, rfl⟩))
  exact e.injective (hx ha' hb' hab)

private lemma main_lagrange (m : ℕ) :
    ∀ (f : ℚ → ℚ) (x : ℕ → ℚ), Set.InjOn x (Finset.range (m + 1) : Set ℕ) →
      coxeterOp m (fun y => f (y m)) x =
        (-1) ^ m * lagrange (Finset.range (m + 1)) f x := by
  induction m with
  | zero =>
    intro f x _
    unfold coxeterOp lagrange
    simp only [List.range_zero, List.foldr_nil, pow_zero, one_mul, Nat.zero_add,
      Finset.range_one, Finset.sum_singleton, Finset.erase_singleton,
      Finset.prod_empty, div_one]
  | succ m ih =>
    intro f x hx
    change Set.InjOn x (Finset.range (m + 2) : Set ℕ) at hx
    change coxeterOp (m + 1) (fun y => f (y (m + 1))) x =
      (-1) ^ (m + 1) * lagrange (Finset.range (m + 2)) f x
    rw [coxeterOp_succ_apply]
    have hsub0 : (Finset.range (m + 1)).map eZero ⊆ Finset.range (m + 2) := by
      rw [map_eZero_range]
      intro k hk
      exact (Finset.mem_erase.mp hk).2
    have hsub1 : (Finset.range (m + 1)).map eOne ⊆ Finset.range (m + 2) := by
      rw [map_eOne_range]
      intro k hk
      exact (Finset.mem_erase.mp hk).2
    have hx0 : Set.InjOn (shift x) (Finset.range (m + 1) : Set ℕ) :=
      injOn_comp_embedding hsub0 hx
    have hx1 : Set.InjOn (shift (x ∘ Equiv.swap 0 1)) (Finset.range (m + 1) : Set ℕ) :=
      injOn_comp_embedding hsub1 hx
    have h0 : coxeterOp m (fun y => f (y m)) (shift x) =
        (-1) ^ m * lagrange ((Finset.range (m + 2)).erase 0) f x := by
      calc coxeterOp m (fun y => f (y m)) (shift x)
          = (-1) ^ m * lagrange (Finset.range (m + 1)) f (shift x) := ih f (shift x) hx0
        _ = (-1) ^ m * lagrange (Finset.range (m + 1)) f (fun k => x (eZero k)) := rfl
        _ = (-1) ^ m * lagrange ((Finset.range (m + 1)).map eZero) f x := by
              rw [lagrange_map]
        _ = (-1) ^ m * lagrange ((Finset.range (m + 2)).erase 0) f x := by
              rw [map_eZero_range]
    have h1 : coxeterOp m (fun y => f (y m)) (shift (x ∘ Equiv.swap 0 1)) =
        (-1) ^ m * lagrange ((Finset.range (m + 2)).erase 1) f x := by
      calc coxeterOp m (fun y => f (y m)) (shift (x ∘ Equiv.swap 0 1))
          = (-1) ^ m * lagrange (Finset.range (m + 1)) f (shift (x ∘ Equiv.swap 0 1)) :=
              ih f (shift (x ∘ Equiv.swap 0 1)) hx1
        _ = (-1) ^ m * lagrange (Finset.range (m + 1)) f (fun k => x (eOne k)) := rfl
        _ = (-1) ^ m * lagrange ((Finset.range (m + 1)).map eOne) f x := by
              rw [lagrange_map]
        _ = (-1) ^ m * lagrange ((Finset.range (m + 2)).erase 1) f x := by
              rw [map_eOne_range]
    rw [h0, h1]
    have hfact :
        ((-1 : ℚ) ^ m * lagrange ((Finset.range (m + 2)).erase 0) f x -
         (-1 : ℚ) ^ m * lagrange ((Finset.range (m + 2)).erase 1) f x) / (x 0 - x 1) =
        (-1 : ℚ) ^ m *
          ((lagrange ((Finset.range (m + 2)).erase 0) f x -
            lagrange ((Finset.range (m + 2)).erase 1) f x) / (x 0 - x 1)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hfact]
    have h0mem : 0 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    have h01 : (0 : ℕ) ≠ 1 := by omega
    rw [lagrange_div_diff (Finset.range (m + 2)) 0 1 h0mem h1mem h01 f x hx]
    rw [pow_succ]
    ring

theorem main_proof : ∀ (m : ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ), Set.InjOn x (Finset.range (m + 1) : Set ℕ) →
    coxeterOp m (fun y => f (y m)) x =
      (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
        f (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j) :=
  main_lagrange

end CoxeterDivDiffProof

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := CoxeterDivDiffProof.main_proof
