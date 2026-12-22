import OMAStatements.S_mo_168141
import Mathlib

namespace Sol

open OMA.S_mo_168141 hiding Part
open OMA.S_mo_168141 renaming Part → YPart

-- Section: Sums over `Fin r`

theorem finSumNat_eq : ∀ {r : Nat} (f : Fin r → Nat), finSumNat f = ∑ i, f i
  | 0, f => by simp [finSumNat]
  | r + 1, f => by
      show finSumNat (fun i : Fin r => f i.castSucc) + f (Fin.last r) = _
      rw [finSumNat_eq, Fin.sum_univ_castSucc]

theorem finSumNat_le {r : Nat} (f g : Fin r → Nat) (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  rw [finSumNat_eq, finSumNat_eq]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem finSumNat_eq_of_le {r : Nat} (f g : Fin r → Nat) (h : ∀ i, f i ≤ g i)
    (hs : finSumNat f = finSumNat g) : ∀ i, f i = g i := by
  rw [finSumNat_eq, finSumNat_eq] at hs
  intro i
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp hs i (Finset.mem_univ i)

theorem cs_le_succ {r : Nat} (t : Fin r) : (Fin.castSucc t).val ≤ (Fin.succ t).val :=
  Nat.le_succ t.val

theorem cs_lt_succ {r : Nat} (t : Fin r) : (Fin.castSucc t).val < (Fin.succ t).val :=
  Nat.lt_succ_self t.val

-- Section: `sumRange`

theorem rec_eq (g : Nat → Nat) (lo : Nat) : ∀ n : Nat,
    (Nat.rec (g lo) (fun d acc => acc + g (lo + d + 1)) n : Nat) =
      ∑ d ∈ Finset.range (n + 1), g (lo + d)
  | 0 => by
      show g lo = _
      simp
  | n + 1 => by
      have ih := rec_eq g lo n
      calc (Nat.rec (g lo) (fun d acc => acc + g (lo + d + 1)) (n + 1) : Nat)
          = (Nat.rec (g lo) (fun d acc => acc + g (lo + d + 1)) n : Nat) + g (lo + (n + 1)) := rfl
        _ = _ := by rw [Finset.sum_range_succ _ (n + 1), ih]

theorem sumRange_eq (lo hi : Nat) (g : Nat → Nat) :
    sumRange lo hi g = if lo ≤ hi then ∑ d ∈ Finset.range (hi - lo + 1), g (lo + d) else 0 := by
  unfold sumRange
  split_ifs
  · exact rec_eq g lo (hi - lo)
  · rfl

theorem sumRange_pos (lo hi : Nat) (g : Nat → Nat) :
    0 < sumRange lo hi g ↔ ∃ v, lo ≤ v ∧ v ≤ hi ∧ 0 < g v := by
  rw [sumRange_eq]
  split_ifs with hle
  · rw [Finset.sum_pos_iff]
    constructor
    · rintro ⟨d, hd, hpos⟩
      rw [Finset.mem_range] at hd
      exact ⟨lo + d, Nat.le_add_right lo d, by omega, hpos⟩
    · rintro ⟨v, h1, h2, hpos⟩
      refine ⟨v - lo, Finset.mem_range.mpr (by omega), ?_⟩
      have hv : lo + (v - lo) = v := by omega
      rw [hv]
      exact hpos
  · constructor
    · intro h
      exact absurd h (Nat.lt_irrefl 0)
    · rintro ⟨v, h1, h2, -⟩
      omega

theorem sumRange_single (lo hi c : Nat) (g : Nat → Nat) (hg : ∀ v, v ≠ c → g v = 0) :
    sumRange lo hi g = if lo ≤ c ∧ c ≤ hi then g c else 0 := by
  rw [sumRange_eq]
  by_cases hc : lo ≤ c ∧ c ≤ hi
  · obtain ⟨h1, h2⟩ := hc
    rw [if_pos (Nat.le_trans h1 h2), if_pos (And.intro h1 h2)]
    rw [Finset.sum_eq_single (c - lo)]
    · have hv : lo + (c - lo) = c := by omega
      rw [hv]
    · intro d _ hd
      apply hg
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hc]
    split_ifs with hle
    · apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_range] at hd
      apply hg
      intro h
      exact hc ⟨by omega, by omega⟩
    · rfl

-- Section: Pieri multiplicities

theorem addBox_eq {r : Nat} (μ : Fin r → Nat) (i j : Fin r) :
    addBox r μ i j = μ j + if j = i then 1 else 0 := by
  unfold addBox
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem sum_addBox {r : Nat} (μ : Fin r → Nat) (i : Fin r) :
    finSumNat (addBox r μ i) = finSumNat μ + 1 := by
  rw [finSumNat_eq, finSumNat_eq]
  simp [addBox_eq, Finset.sum_add_distrib]

theorem pieri_imp {r k : Nat} : ∀ (s : Nat) (μ ν : Fin r → Nat),
    0 < pieriMult r k s μ ν → (∀ i, μ i ≤ ν i) ∧ finSumNat ν = finSumNat μ + s
  | 0, μ, ν, h => by
      simp only [pieriMult] at h
      split_ifs at h with hd
      · have he : ∀ i, μ i = ν i := by simpa using hd
        have hμν : μ = ν := funext he
        subst hμν
        exact ⟨fun i => Nat.le_refl _, rfl⟩
      · exact absurd h (Nat.lt_irrefl 0)
  | s + 1, μ, ν, h => by
      simp only [pieriMult] at h
      rw [finSumNat_eq, Finset.sum_pos_iff] at h
      obtain ⟨i, -, hi⟩ := h
      split_ifs at hi with hc
      · obtain ⟨h1, h2⟩ := pieri_imp s (addBox r μ i) ν hi
        refine ⟨fun j => Nat.le_trans ?_ (h1 j), ?_⟩
        · rw [addBox_eq]
          exact Nat.le_add_right _ _
        · rw [h2, sum_addBox]
          omega
      · exact absurd hi (Nat.lt_irrefl 0)

theorem pieri_of {r k : Nat} (ν : YPart r k) : ∀ (s : Nat) (μ : Fin r → Nat),
    (∀ i, μ i ≤ ν.row i) → finSumNat ν.row = finSumNat μ + s → 0 < pieriMult r k s μ ν.row
  | 0, μ, hle, hsum => by
      have heq : ∀ i, μ i = ν.row i :=
        finSumNat_eq_of_le μ ν.row hle (by omega)
      simp only [pieriMult]
      split_ifs with hd
      · exact Nat.one_pos
      · exfalso
        apply hd
        simpa using heq
  | s + 1, μ, hle, hsum => by
      have hex : ∃ n, ∃ h : n < r, μ ⟨n, h⟩ < ν.row ⟨n, h⟩ := by
        apply Classical.byContradiction
        intro hne
        have hall : ∀ i : Fin r, ν.row i ≤ μ i := by
          intro i
          apply Nat.not_lt.mp
          intro hlt
          exact hne ⟨i.val, i.isLt, hlt⟩
        have := finSumNat_le ν.row μ hall
        omega
      have hmin : ∃ i : Fin r, μ i < ν.row i ∧ ∀ j : Fin r, j.val < i.val → ν.row j ≤ μ j := by
        classical
        obtain ⟨hn, hlt⟩ := Nat.find_spec hex
        refine ⟨⟨Nat.find hex, hn⟩, hlt, fun j hj => ?_⟩
        apply Nat.not_lt.mp
        intro hlt'
        exact Nat.find_min hex hj ⟨j.isLt, hlt'⟩
      obtain ⟨i, hlt, hmin⟩ := hmin
      have hcan : canAddBox r k μ i = true := by
        unfold canAddBox
        rw [Bool.and_eq_true]
        refine ⟨decide_eq_true (Nat.le_trans (Nat.succ_le_of_lt hlt) (ν.bound i)), ?_⟩
        split_ifs with h0
        · apply decide_eq_true
          have hp : i.val - 1 < r := by omega
          have h1 := hmin ⟨i.val - 1, hp⟩ (show i.val - 1 < i.val by omega)
          have h2 := ν.anti ⟨i.val - 1, hp⟩ i (show i.val - 1 ≤ i.val by omega)
          exact Nat.le_trans (Nat.le_trans (Nat.succ_le_of_lt hlt) h2) h1
        · rfl
      have hpos : 0 < pieriMult r k s (addBox r μ i) ν.row := by
        apply pieri_of ν s
        · intro j
          rw [addBox_eq]
          by_cases hj : j = i
          · subst hj
            rw [if_pos rfl]
            exact hlt
          · rw [if_neg hj, Nat.add_zero]
            exact hle j
        · rw [sum_addBox]
          omega
      simp only [pieriMult]
      rw [finSumNat_eq, Finset.sum_pos_iff]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [if_pos hcan]
      exact hpos

theorem part2 (r k s : Nat) (μ ν : YPart r k) :
    0 < pieriMult r k s μ.row ν.row ↔ Contains μ ν ∧ partWeight ν = partWeight μ + s :=
  ⟨fun h => pieri_imp s μ.row ν.row h, fun h => pieri_of ν s μ.row h.1 h.2⟩

-- Section: Branching coefficients

def InBox {r kY : Nat} (lam : YPart (r + 1) kY) (kX rem : Nat) (μ ν : Fin r → Nat) : Prop :=
  (∀ t : Fin r, rem ≤ t.val → ν t = μ t) ∧
    (∀ t : Fin r, t.val < rem → lam.row t.succ ≤ ν t ∧ ν t ≤ min (lam.row t.castSucc) kX)

theorem inBox_zero {r kY : Nat} (lam : YPart (r + 1) kY) (kX : Nat) (μ ν : Fin r → Nat) :
    InBox lam kX 0 μ ν ↔ ν = μ := by
  constructor
  · rintro ⟨h1, -⟩
    funext t
    exact h1 t (Nat.zero_le _)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩

theorem inBox_succ {r kY : Nat} (lam : YPart (r + 1) kY) (kX j : Nat) (hj : j + 1 ≤ r)
    (μ ν : Fin r → Nat) :
    InBox lam kX (j + 1) μ ν ↔ ∃ v, lam.row ⟨j + 1, Nat.succ_lt_succ hj⟩ ≤ v ∧
      v ≤ min (lam.row ⟨j, Nat.lt_succ_of_lt hj⟩) kX ∧
      InBox lam kX j (fun t => if t.val = j then v else μ t) ν := by
  have hjr : j < r := hj
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hlo, hhi⟩ := h2 ⟨j, hjr⟩ (Nat.lt_succ_self j)
    refine ⟨ν ⟨j, hjr⟩, hlo, hhi, fun t ht => ?_, fun t ht => h2 t (by omega)⟩
    by_cases htj : t.val = j
    · have hteq : t = ⟨j, hjr⟩ := Fin.ext htj
      subst hteq
      exact (if_pos rfl).symm
    · exact (h1 t (by omega)).trans (if_neg htj).symm
  · rintro ⟨v, hlo, hhi, h1, h2⟩
    refine ⟨fun t ht => (h1 t (by omega)).trans (if_neg (by omega)), fun t ht => ?_⟩
    by_cases htj : t.val = j
    · have hteq : t = ⟨j, hjr⟩ := Fin.ext htj
      subst hteq
      have hv : ν ⟨j, hjr⟩ = v := (h1 ⟨j, hjr⟩ (Nat.le_refl j)).trans (if_pos rfl)
      rw [hv]
      exact ⟨hlo, hhi⟩
    · exact h2 t (by omega)

theorem aux_zero {r kX kY d : Nat} (lam : YPart (r + 1) kY) (lam' : YPart r kX) (h : 0 ≤ r)
    (μ : Fin r → Nat) :
    branchCoeffAux r kX kY d lam lam' 0 h μ =
      if finSumNat μ ≤ partWeight lam then
        d ^ (partWeight lam - finSumNat μ) *
          pieriMult r kX (partWeight lam - finSumNat μ) μ lam'.row
      else 0 := rfl

theorem aux_succ {r kX kY d : Nat} (lam : YPart (r + 1) kY) (lam' : YPart r kX) (j : Nat)
    (hj : j + 1 ≤ r) (μ : Fin r → Nat) :
    branchCoeffAux r kX kY d lam lam' (j + 1) hj μ =
      sumRange (lam.row ⟨j + 1, Nat.succ_lt_succ hj⟩) (min (lam.row ⟨j, Nat.lt_succ_of_lt hj⟩) kX)
        (fun v => branchCoeffAux r kX kY d lam lam' j (Nat.le_of_lt hj)
          (fun t => if t.val = j then v else μ t)) := rfl

theorem aux_pos {r kX kY d : Nat} (lam : YPart (r + 1) kY) (lam' : YPart r kX) :
    ∀ (rem : Nat) (h : rem ≤ r) (μ : Fin r → Nat),
      0 < branchCoeffAux r kX kY d lam lam' rem h μ ↔
        ∃ ν, InBox lam kX rem μ ν ∧ 0 < branchCoeffAux r kX kY d lam lam' 0 (Nat.zero_le r) ν
  | 0, h, μ => by
      constructor
      · intro hp
        exact ⟨μ, (inBox_zero lam kX μ μ).mpr rfl, hp⟩
      · rintro ⟨ν, hb, hp⟩
        rw [(inBox_zero lam kX μ ν).mp hb] at hp
        exact hp
  | j + 1, hj, μ => by
      rw [aux_succ, sumRange_pos]
      constructor
      · rintro ⟨v, hlo, hhi, hp⟩
        obtain ⟨ν, hb, hpν⟩ := (aux_pos lam lam' j (Nat.le_of_lt hj) _).mp hp
        exact ⟨ν, (inBox_succ lam kX j hj μ ν).mpr ⟨v, hlo, hhi, hb⟩, hpν⟩
      · rintro ⟨ν, hb, hpν⟩
        obtain ⟨v, hlo, hhi, hb'⟩ := (inBox_succ lam kX j hj μ ν).mp hb
        exact ⟨v, hlo, hhi, (aux_pos lam lam' j (Nat.le_of_lt hj) _).mpr ⟨ν, hb', hpν⟩⟩

theorem aux_val0 {r kX kY : Nat} (lam : YPart (r + 1) kY) (lam' : YPart r kX) :
    ∀ (rem : Nat) (h : rem ≤ r) (μ : Fin r → Nat),
      ((InBox lam kX rem μ lam'.row ∧ partWeight lam' = partWeight lam) →
          branchCoeffAux r kX kY 0 lam lam' rem h μ = 1) ∧
      (¬ (InBox lam kX rem μ lam'.row ∧ partWeight lam' = partWeight lam) →
          branchCoeffAux r kX kY 0 lam lam' rem h μ = 0)
  | 0, h, μ => by
      rw [aux_zero]
      constructor
      · rintro ⟨hb, hw⟩
        have hμ : lam'.row = μ := (inBox_zero lam kX μ lam'.row).mp hb
        subst hμ
        have hw' : finSumNat lam'.row = partWeight lam := hw
        rw [hw', if_pos (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.one_mul]
        simp only [pieriMult]
        split_ifs with hd
        · rfl
        · exfalso
          apply hd
          simp
      · intro hn
        split_ifs with hle
        · by_cases hz : partWeight lam - finSumNat μ = 0
          · rw [hz, Nat.pow_zero, Nat.one_mul]
            simp only [pieriMult]
            split_ifs with hd
            · exfalso
              have he : ∀ i, μ i = lam'.row i := by simpa using hd
              apply hn
              have hμ : μ = lam'.row := funext he
              subst hμ
              refine ⟨(inBox_zero lam kX lam'.row lam'.row).mpr rfl, ?_⟩
              show finSumNat lam'.row = partWeight lam
              omega
            · rfl
          · rw [Nat.zero_pow (Nat.pos_of_ne_zero hz), Nat.zero_mul]
        · rfl
  | j + 1, hj, μ => by
      have hjr : j < r := hj
      have hg : ∀ v, v ≠ lam'.row ⟨j, hjr⟩ →
          branchCoeffAux r kX kY 0 lam lam' j (Nat.le_of_lt hj)
            (fun t => if t.val = j then v else μ t) = 0 := by
        intro v hv
        apply (aux_val0 lam lam' j (Nat.le_of_lt hj) _).2
        rintro ⟨hb, -⟩
        apply hv
        exact ((hb.1 ⟨j, hjr⟩ (Nat.le_refl j)).trans (if_pos rfl)).symm
      rw [aux_succ, sumRange_single _ _ (lam'.row ⟨j, hjr⟩) _ hg]
      have hiff := inBox_succ lam kX j hj μ lam'.row
      constructor
      · rintro ⟨hb, hw⟩
        obtain ⟨v, hlo, hhi, hb'⟩ := hiff.mp hb
        have hv : lam'.row ⟨j, hjr⟩ = v := (hb'.1 ⟨j, hjr⟩ (Nat.le_refl j)).trans (if_pos rfl)
        subst hv
        rw [if_pos (And.intro hlo hhi)]
        exact (aux_val0 lam lam' j (Nat.le_of_lt hj) _).1 ⟨hb', hw⟩
      · intro hn
        split_ifs with hc
        · apply (aux_val0 lam lam' j (Nat.le_of_lt hj) _).2
          rintro ⟨hb', hw⟩
          exact hn ⟨hiff.mpr ⟨_, hc.1, hc.2, hb'⟩, hw⟩
        · rfl

theorem claim3 {r kX kY : Nat} (lam : YPart (r + 1) kY) (lam' : YPart r kX) :
    (InBox lam kX r (fun _ => 0) lam'.row ∧ partWeight lam' = partWeight lam) ↔
      (lam.row (Fin.last r) = 0 ∧ ∀ i : Fin r, lam'.row i = lam.row i.castSucc) := by
  have hw : partWeight lam =
      finSumNat (fun i : Fin r => lam.row i.castSucc) + lam.row (Fin.last r) := rfl
  have hw' : partWeight lam' = finSumNat lam'.row := rfl
  rw [hw, hw']
  constructor
  · rintro ⟨⟨-, hb⟩, hs⟩
    have hle : ∀ i : Fin r, lam'.row i ≤ lam.row i.castSucc :=
      fun i => Nat.le_trans (hb i i.isLt).2 (min_le_left _ _)
    have hsum := finSumNat_le lam'.row (fun i : Fin r => lam.row i.castSucc) hle
    have hlast : lam.row (Fin.last r) = 0 := by omega
    refine ⟨hlast, finSumNat_eq_of_le lam'.row (fun i : Fin r => lam.row i.castSucc) hle ?_⟩
    omega
  · rintro ⟨hlast, heq⟩
    refine ⟨⟨fun t ht => absurd t.isLt (Nat.not_lt.mpr ht), fun t _ => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [heq t]
      exact lam.anti t.castSucc t.succ (cs_le_succ t)
    · exact le_min (Nat.le_of_eq (heq t)) (lam'.bound t)
    · rw [hlast, Nat.add_zero]
      exact congrArg finSumNat (funext heq)

theorem part3 (r kX kY : Nat) (lam : YPart (r + 1) kY) (lam' : YPart r kX) :
    (0 < branchCoeff r kX kY 0 lam lam' ↔
        lam.row (Fin.last r) = 0 ∧ ∀ i : Fin r, lam'.row i = lam.row i.castSucc) ∧
      (0 < branchCoeff r kX kY 0 lam lam' → branchCoeff r kX kY 0 lam lam' = 1) := by
  have hb : branchCoeff r kX kY 0 lam lam' =
      branchCoeffAux r kX kY 0 lam lam' r (Nat.le_refl r) (fun _ => 0) := rfl
  have hval := aux_val0 lam lam' r (Nat.le_refl r) (fun _ => 0)
  rw [hb]
  by_cases hP : InBox lam kX r (fun _ => 0) lam'.row ∧ partWeight lam' = partWeight lam
  · rw [hval.1 hP]
    exact ⟨⟨fun _ => (claim3 lam lam').mp hP, fun _ => Nat.one_pos⟩, fun _ => rfl⟩
  · rw [hval.2 hP]
    exact ⟨⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd ((claim3 lam lam').mpr h) hP⟩,
      fun h => absurd h (Nat.lt_irrefl 0)⟩

theorem succ_sum_le {r kY : Nat} (lam : YPart (r + 1) kY) :
    finSumNat (fun t : Fin r => lam.row t.succ) ≤ partWeight lam := by
  show finSumNat (fun t : Fin r => lam.row t.succ) ≤ finSumNat lam.row
  rw [finSumNat_eq, finSumNat_eq, Fin.sum_univ_succ]
  exact Nat.le_add_left _ _

theorem part4 (r kX kY d : Nat) (hd : 0 < d) (lam : YPart (r + 1) kY) (lam' : YPart r kX) :
    0 < branchCoeff r kX kY d lam lam' ↔
      partWeight lam' = partWeight lam ∧ ∀ i : Fin r, lam.row i.succ ≤ lam'.row i := by
  have hb : branchCoeff r kX kY d lam lam' =
      branchCoeffAux r kX kY d lam lam' r (Nat.le_refl r) (fun _ => 0) := rfl
  rw [hb, aux_pos lam lam' r (Nat.le_refl r) (fun _ => 0)]
  have hwl : partWeight lam' = finSumNat lam'.row := rfl
  constructor
  · rintro ⟨ν, ⟨-, hbox⟩, hp⟩
    rw [aux_zero] at hp
    split_ifs at hp with hle
    · have hp2 : 0 < pieriMult r kX (partWeight lam - finSumNat ν) ν lam'.row := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, Nat.mul_zero] at hp
        exact Nat.lt_irrefl 0 hp
      obtain ⟨h1, h2⟩ := pieri_imp _ ν lam'.row hp2
      refine ⟨?_, fun i => Nat.le_trans (hbox i i.isLt).1 (h1 i)⟩
      rw [hwl, h2]
      omega
    · exact absurd hp (Nat.lt_irrefl 0)
  · rintro ⟨hw, hi⟩
    refine ⟨fun t => lam.row t.succ,
      ⟨fun t ht => absurd t.isLt (Nat.not_lt.mpr ht),
        fun t _ => ⟨Nat.le_refl _, le_min (lam.anti _ _ (cs_le_succ t))
          (Nat.le_trans (hi t) (lam'.bound t))⟩⟩, ?_⟩
    have hle : finSumNat (fun t : Fin r => lam.row t.succ) ≤ partWeight lam := succ_sum_le lam
    rw [aux_zero, if_pos hle]
    apply Nat.mul_pos (pow_pos hd _)
    apply pieri_of lam' _ _ (fun t => hi t)
    rw [← hwl, hw]
    omega

-- Section: SSYT branching

theorem countLt_succ {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) (i : Fin (r + 1))
    (m : Nat) (hm : m + 1 ≤ lam.row i) :
    countLtRow T i (m + 1) hm =
      countLtRow T i m (Nat.le_of_lt hm) + if (T.entry i m hm).val < r then 1 else 0 := rfl

theorem countLt_spec {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) (i : Fin (r + 1)) :
    ∀ (m : Nat) (hm : m ≤ lam.row i), countLtRow T i m hm ≤ m ∧
      ∀ (j : Nat) (hj : j < m),
        (j < countLtRow T i m hm ↔ (T.entry i j (Nat.lt_of_lt_of_le hj hm)).val < r)
  | 0, _ => ⟨Nat.le_refl 0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | m + 1, hm => by
      obtain ⟨ih1, ih2⟩ := countLt_spec T i m (Nat.le_of_lt hm)
      rw [countLt_succ]
      by_cases hlt : (T.entry i m hm).val < r
      · rw [if_pos hlt]
        have hall : ∀ (j : Nat) (hj : j < m),
            (T.entry i j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt hm))).val < r := by
          intro j hj
          exact Nat.lt_of_le_of_lt
            (T.row_mono i j m (Nat.lt_of_lt_of_le hj (Nat.le_of_lt hm)) hm (Nat.le_of_lt hj)) hlt
        have hc : countLtRow T i m (Nat.le_of_lt hm) = m := by
          apply Nat.le_antisymm ih1
          apply Nat.not_lt.mp
          intro hcon
          exact Nat.lt_irrefl _ ((ih2 _ hcon).mpr (hall _ hcon))
        rw [hc]
        refine ⟨Nat.le_refl _, fun j hj => ⟨fun _ => ?_, fun _ => hj⟩⟩
        by_cases hjm : j < m
        · exact hall j hjm
        · have hjeq : j = m := by omega
          subst hjeq
          exact hlt
      · rw [if_neg hlt, Nat.add_zero]
        refine ⟨Nat.le_succ_of_le ih1, fun j hj => ?_⟩
        by_cases hjm : j < m
        · exact ih2 j hjm
        · have hjeq : j = m := by omega
          subst hjeq
          constructor
          · intro h'
            omega
          · intro h'
            exact absurd h' hlt

theorem entry_ge_row {n k : Nat} {lam : YPart n k} (T : SSYT lam) :
    ∀ (a : Nat) (ha : a < n) (j : Nat) (hj : j < lam.row ⟨a, ha⟩),
      a ≤ (T.entry ⟨a, ha⟩ j hj).val
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, ha, j, hj => by
      have ha' : a < n := Nat.lt_of_succ_lt ha
      have hj' : j < lam.row ⟨a, ha'⟩ :=
        Nat.lt_of_lt_of_le hj (lam.anti ⟨a, ha'⟩ ⟨a + 1, ha⟩ (Nat.le_succ a))
      have h1 := entry_ge_row T a ha' j hj'
      have h2 := T.col_strict ⟨a, ha'⟩ ⟨a + 1, ha⟩ j hj' hj (Nat.lt_succ_self a)
      omega

def shapeRow {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) (i : Fin r) : Nat :=
  countLtRow T i.castSucc (lam.row i.castSucc) (Nat.le_refl _)

theorem shapeRow_le {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) (i : Fin r) :
    shapeRow T i ≤ lam.row i.castSucc :=
  (countLt_spec T i.castSucc _ (Nat.le_refl _)).1

theorem shapeRow_lt_iff {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) (i : Fin r) (j : Nat)
    (hj : j < lam.row i.castSucc) :
    j < shapeRow T i ↔ (T.entry i.castSucc j hj).val < r :=
  (countLt_spec T i.castSucc _ (Nat.le_refl _)).2 j hj

theorem succ_le_shapeRow {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) (i : Fin r) :
    lam.row i.succ ≤ shapeRow T i := by
  apply Nat.not_lt.mp
  intro hcon
  have h1 : shapeRow T i < lam.row i.castSucc :=
    Nat.lt_of_lt_of_le hcon (lam.anti i.castSucc i.succ (cs_le_succ i))
  have h2 := T.col_strict i.castSucc i.succ (shapeRow T i) h1 hcon (cs_lt_succ i)
  have h3 := (T.entry i.succ (shapeRow T i) hcon).isLt
  have h4 : (T.entry i.castSucc (shapeRow T i) h1).val < r := by omega
  exact Nat.lt_irrefl _ ((shapeRow_lt_iff T i (shapeRow T i) h1).mpr h4)

def shapeOf {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) : YPart r k where
  row := shapeRow T
  anti := by
    intro i j hij
    rcases Nat.eq_or_lt_of_le hij with h | h
    · have hij' : i = j := Fin.ext h
      subst hij'
      exact Nat.le_refl _
    · calc shapeRow T j ≤ lam.row j.castSucc := shapeRow_le T j
        _ ≤ lam.row i.succ := lam.anti i.succ j.castSucc (by show i.val + 1 ≤ j.val; omega)
        _ ≤ shapeRow T i := succ_le_shapeRow T i
  bound := fun i => Nat.le_trans (shapeRow_le T i) (lam.bound _)

theorem shapeOf_interlaces {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) :
    Interlaces (shapeOf T) lam :=
  fun i => ⟨succ_le_shapeRow T i, shapeRow_le T i⟩

def restrictT {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) : SSYT (shapeOf T) where
  entry i j h := ⟨(T.entry i.castSucc j (Nat.lt_of_lt_of_le h (shapeRow_le T i))).val,
    (shapeRow_lt_iff T i j (Nat.lt_of_lt_of_le h (shapeRow_le T i))).mp h⟩
  row_mono i j₁ j₂ h₁ h₂ hle :=
    T.row_mono i.castSucc j₁ j₂ (Nat.lt_of_lt_of_le h₁ (shapeRow_le T i))
      (Nat.lt_of_lt_of_le h₂ (shapeRow_le T i)) hle
  col_strict i₁ i₂ j h₁ h₂ hlt :=
    T.col_strict i₁.castSucc i₂.castSucc j (Nat.lt_of_lt_of_le h₁ (shapeRow_le T i₁))
      (Nat.lt_of_lt_of_le h₂ (shapeRow_le T i₂)) hlt

def extendEntry {r k : Nat} (μ : YPart r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat) :
    Fin (r + 1) :=
  if hi : i.val < r then
    (if hj : j < μ.row ⟨i.val, hi⟩ then (T'.entry ⟨i.val, hi⟩ j hj).castSucc else Fin.last r)
  else Fin.last r

theorem extendEntry_val {r k : Nat} (μ : YPart r k) (T' : SSYT μ) {i : Fin (r + 1)} {j : Nat}
    (hi : i.val < r) (hj : j < μ.row ⟨i.val, hi⟩) :
    (extendEntry μ T' i j).val = (T'.entry ⟨i.val, hi⟩ j hj).val := by
  have h1 : extendEntry μ T' i j = (T'.entry ⟨i.val, hi⟩ j hj).castSucc := by
    unfold extendEntry
    rw [dif_pos hi, dif_pos hj]
  exact congrArg Fin.val h1

theorem extendEntry_ne {r k : Nat} (μ : YPart r k) (T' : SSYT μ) {i : Fin (r + 1)} {j : Nat}
    (h : ¬ ∃ hi : i.val < r, j < μ.row ⟨i.val, hi⟩) : (extendEntry μ T' i j).val = r := by
  unfold extendEntry
  split_ifs with hi hj
  · exact absurd ⟨hi, hj⟩ h
  all_goals rfl

theorem extendEntry_lt_iff {r k : Nat} (μ : YPart r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat) :
    (extendEntry μ T' i j).val < r ↔ ∃ hi : i.val < r, j < μ.row ⟨i.val, hi⟩ := by
  by_cases h : ∃ hi : i.val < r, j < μ.row ⟨i.val, hi⟩
  · obtain ⟨hi, hj⟩ := h
    rw [extendEntry_val μ T' hi hj]
    exact ⟨fun _ => ⟨hi, hj⟩, fun _ => (T'.entry ⟨i.val, hi⟩ j hj).isLt⟩
  · rw [extendEntry_ne μ T' h]
    exact ⟨fun h' => absurd h' (Nat.lt_irrefl r), fun h' => absurd h' h⟩

def extendT {r k : Nat} {lam : YPart (r + 1) k} (μ : YPart r k) (hμ : Interlaces μ lam)
    (T' : SSYT μ) : SSYT lam where
  entry i j _ := extendEntry μ T' i j
  row_mono i j₁ j₂ h₁ h₂ hle := by
    show (extendEntry μ T' i j₁).val ≤ (extendEntry μ T' i j₂).val
    by_cases hA : ∃ hi : i.val < r, j₂ < μ.row ⟨i.val, hi⟩
    · obtain ⟨hi, hj₂⟩ := hA
      have hj₁ : j₁ < μ.row ⟨i.val, hi⟩ := Nat.lt_of_le_of_lt hle hj₂
      rw [extendEntry_val μ T' hi hj₁, extendEntry_val μ T' hi hj₂]
      exact T'.row_mono _ _ _ hj₁ hj₂ hle
    · rw [extendEntry_ne μ T' hA]
      exact Nat.lt_succ_iff.mp (extendEntry μ T' i j₁).isLt
  col_strict i₁ i₂ j h₁ h₂ hlt := by
    show (extendEntry μ T' i₁ j).val < (extendEntry μ T' i₂ j).val
    have hi₁ : i₁.val < r := Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp i₂.isLt)
    have hsucc := (hμ ⟨i₁.val, hi₁⟩).1
    have hanti := lam.anti (Fin.succ ⟨i₁.val, hi₁⟩) i₂ (by show i₁.val + 1 ≤ i₂.val; omega)
    have hj₁ : j < μ.row ⟨i₁.val, hi₁⟩ :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h₂ hanti) hsucc
    rw [extendEntry_val μ T' hi₁ hj₁]
    by_cases hB : ∃ hi : i₂.val < r, j < μ.row ⟨i₂.val, hi⟩
    · obtain ⟨hi₂, hj₂⟩ := hB
      rw [extendEntry_val μ T' hi₂ hj₂]
      exact T'.col_strict _ _ j hj₁ hj₂ hlt
    · rw [extendEntry_ne μ T' hB]
      exact (T'.entry _ j hj₁).isLt

def toPair {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) :
    Σ μ : { μ : YPart r k // Interlaces μ lam }, SSYT μ.val :=
  ⟨⟨shapeOf T, shapeOf_interlaces T⟩, restrictT T⟩

def ofPair {r k : Nat} {lam : YPart (r + 1) k}
    (P : Σ μ : { μ : YPart r k // Interlaces μ lam }, SSYT μ.val) : SSYT lam :=
  extendT P.1.val P.1.property P.2

theorem ssyt_ext {n k : Nat} {lam : YPart n k} (T₁ T₂ : SSYT lam)
    (h : ∀ i j hj, (T₁.entry i j hj).val = (T₂.entry i j hj).val) : T₁ = T₂ := by
  obtain ⟨e₁, m₁, c₁⟩ := T₁
  obtain ⟨e₂, m₂, c₂⟩ := T₂
  have he : e₁ = e₂ := by
    funext i j hj
    exact Fin.ext (h i j hj)
  subst he
  rfl

theorem part_ext {n k : Nat} (p q : YPart n k) (h : p.row = q.row) : p = q := by
  obtain ⟨pr, pa, pb⟩ := p
  obtain ⟨qr, qa, qb⟩ := q
  have h' : pr = qr := h
  subst h'
  rfl

theorem eq_of_lt_iff (L a b : Nat) (ha : a ≤ L) (hb : b ≤ L)
    (h : ∀ j, j < L → (j < a ↔ j < b)) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := (h a (Nat.lt_of_lt_of_le hab hb)).mpr hab
    omega
  · exact hab
  · have := (h b (Nat.lt_of_lt_of_le hab ha)).mp hab
    omega

theorem sigma_ext {r k : Nat} {lam : YPart (r + 1) k}
    (a b : { μ : YPart r k // Interlaces μ lam })
    (Ta : SSYT a.val) (Tb : SSYT b.val) (hab : a = b)
    (hT : ∀ i j (h₁ : j < a.val.row i) (h₂ : j < b.val.row i),
      (Ta.entry i j h₁).val = (Tb.entry i j h₂).val) :
    (⟨a, Ta⟩ : Σ μ : { μ : YPart r k // Interlaces μ lam }, SSYT μ.val) = ⟨b, Tb⟩ := by
  subst hab
  have hT' : Ta = Tb := ssyt_ext Ta Tb (fun i j h => hT i j h h)
  subst hT'
  rfl

theorem ofPair_toPair {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) :
    ofPair (toPair T) = T := by
  apply ssyt_ext
  intro i j hj
  show (extendEntry (shapeOf T) (restrictT T) i j).val = (T.entry i j hj).val
  by_cases hA : ∃ hi : i.val < r, j < (shapeOf T).row ⟨i.val, hi⟩
  · obtain ⟨hi, hj'⟩ := hA
    exact (extendEntry_val (shapeOf T) (restrictT T) hi hj').trans rfl
  · rw [extendEntry_ne (shapeOf T) (restrictT T) hA]
    have hle : (T.entry i j hj).val ≤ r := Nat.lt_succ_iff.mp (T.entry i j hj).isLt
    by_cases hi : i.val < r
    · have hj' : ¬ j < shapeRow T ⟨i.val, hi⟩ := fun h => hA ⟨hi, h⟩
      have hj'' : j < lam.row (Fin.castSucc ⟨i.val, hi⟩) := hj
      have h1 := (shapeRow_lt_iff T ⟨i.val, hi⟩ j hj'').not.mp hj'
      have h2 : ¬ (T.entry i j hj).val < r := h1
      omega
    · have hge : i.val ≤ (T.entry i j hj).val := entry_ge_row T i.val i.isLt j hj
      have := i.isLt
      omega

theorem toPair_ofPair {r k : Nat} {lam : YPart (r + 1) k}
    (P : Σ μ : { μ : YPart r k // Interlaces μ lam }, SSYT μ.val) : toPair (ofPair P) = P := by
  obtain ⟨⟨μ, hμ⟩, T'⟩ := P
  have hrow : shapeRow (extendT μ hμ T' : SSYT lam) = μ.row := by
    funext i
    refine eq_of_lt_iff (lam.row i.castSucc) _ _ (shapeRow_le _ i) (hμ i).2 (fun j hj => ?_)
    rw [shapeRow_lt_iff _ i j hj]
    show (extendEntry μ T' i.castSucc j).val < r ↔ j < μ.row i
    rw [extendEntry_lt_iff]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨i.isLt, h⟩
  refine sigma_ext ⟨shapeOf (extendT μ hμ T'), shapeOf_interlaces _⟩ ⟨μ, hμ⟩
    (restrictT (extendT μ hμ T')) T' (Subtype.ext (part_ext (shapeOf (extendT μ hμ T')) μ hrow))
    (fun i j h₁ h₂ => ?_)
  have hi : (Fin.castSucc i).val < r := i.isLt
  have hj : j < μ.row ⟨(Fin.castSucc i).val, hi⟩ := h₂
  show (extendEntry μ T' (Fin.castSucc i) j).val = (T'.entry i j h₂).val
  exact (extendEntry_val μ T' hi hj).trans rfl

theorem countLt_last {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) :
    countLtRow T (Fin.last r) (lam.row (Fin.last r)) (Nat.le_refl _) = 0 := by
  obtain ⟨h1, h2⟩ := countLt_spec T (Fin.last r) _ (Nat.le_refl _)
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have h0 : 0 < lam.row (Fin.last r) := Nat.lt_of_lt_of_le hpos h1
  have h3 := (h2 0 h0).mp hpos
  have hge : r ≤ (T.entry (Fin.last r) 0 (Nat.lt_of_lt_of_le h0 (Nat.le_refl _))).val :=
    entry_ge_row T r (Nat.lt_succ_self r) 0 h0
  exact absurd h3 (Nat.not_lt.mpr hge)

theorem countLast_eq {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) :
    countLastEntry T = partWeight lam - partWeight (shapeOf T) := by
  have h1 : countLastEntry T =
      finSumNat (fun i : Fin r => lam.row i.castSucc - shapeRow T i) +
        (lam.row (Fin.last r) -
          countLtRow T (Fin.last r) (lam.row (Fin.last r)) (Nat.le_refl _)) := rfl
  rw [h1, countLt_last, Nat.sub_zero]
  have h2 : partWeight lam =
      finSumNat (fun i : Fin r => lam.row i.castSucc) + lam.row (Fin.last r) := rfl
  have h3 : partWeight (shapeOf T) = finSumNat (shapeRow T) := rfl
  rw [h2, h3]
  have h4 : finSumNat (fun i : Fin r => lam.row i.castSucc - shapeRow T i) +
      finSumNat (shapeRow T) = finSumNat (fun i : Fin r => lam.row i.castSucc) := by
    rw [finSumNat_eq, finSumNat_eq, finSumNat_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := shapeRow_le T i
    omega
  omega

theorem shape_weight_le {r k : Nat} {lam : YPart (r + 1) k} (T : SSYT lam) :
    partWeight (shapeOf T) ≤ partWeight lam := by
  have h2 : partWeight lam =
      finSumNat (fun i : Fin r => lam.row i.castSucc) + lam.row (Fin.last r) := rfl
  have h3 : partWeight (shapeOf T) = finSumNat (shapeRow T) := rfl
  rw [h2, h3]
  have := finSumNat_le (shapeRow T) (fun i : Fin r => lam.row i.castSucc) (shapeRow_le T)
  omega

theorem part1 (r k : Nat) (lam : YPart (r + 1) k) :
    ∃ (toP : SSYT lam → Σ μ : { μ : YPart r k // Interlaces μ lam }, SSYT μ.val)
      (ofP : (Σ μ : { μ : YPart r k // Interlaces μ lam }, SSYT μ.val) → SSYT lam),
      (∀ T, ofP (toP T) = T) ∧ (∀ P, toP (ofP P) = P) ∧
      (∀ T, partWeight (toP T).1.val ≤ partWeight lam ∧
        countLastEntry T = partWeight lam - partWeight (toP T).1.val) :=
  ⟨toPair, ofPair, ofPair_toPair, toPair_ofPair, fun T => ⟨shape_weight_le T, countLast_eq T⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_168141.main := by
  refine ⟨fun r k lam => Sol.part1 r k lam, fun r k s μ ν => Sol.part2 r k s μ ν, ?_, ?_, ?_⟩
  · intro r n m _ _ lam lam'
    exact Sol.part3 r (n - r) (m - (r + 1)) lam lam'
  · intro r n m d _ _ hd lam lam'
    exact Sol.part4 r (n - r) (m - (r + 1)) d hd lam lam'
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
