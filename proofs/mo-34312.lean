import OMAStatements.S_mo_34312

namespace Sol

open LieAlgebra OMA.S_mo_34312

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-! Basic facts about the quotient map `qhom` -/

theorem qhom_apply (I : LieIdeal K L) (x : L) :
    qhom K L I x = LieSubmodule.Quotient.mk' I x := by
  first
  | rfl
  | simp [qhom]

theorem qhom_eq_zero_iff (I : LieIdeal K L) (x : L) : qhom K L I x = 0 ↔ x ∈ I := by
  rw [qhom_apply]
  first
  | exact LieSubmodule.Quotient.mk_eq_zero I
  | exact LieSubmodule.Quotient.mk_eq_zero'
  | simp

theorem qhom_surj (I : LieIdeal K L) : Function.Surjective (qhom K L I) := by
  intro y
  obtain ⟨x, hx⟩ := LieSubmodule.Quotient.surjective_mk' I y
  exact ⟨x, by rw [qhom_apply]; exact hx⟩

theorem qhom_ker (I : LieIdeal K L) : (qhom K L I).ker = I := by
  ext x
  rw [LieHom.mem_ker]
  exact qhom_eq_zero_iff I x

/-! Unfolding `kseq` -/

theorem kseq_zero : kseq K L 0 = ⊥ := by
  first
  | rfl
  | rw [kseq]

theorem kseq_succ (n : ℕ) : kseq K L (n + 1) =
    (LieIdeal.killingCompl K (L ⧸ kseq K L n) ⊤).comap (qhom K L (kseq K L n)) := by
  first
  | rfl
  | rw [kseq]

theorem kseq_le_succ (n : ℕ) : kseq K L n ≤ kseq K L (n + 1) := by
  rw [kseq_succ n]
  intro x hx
  rw [LieIdeal.mem_comap, (qhom_eq_zero_iff _ x).mpr hx]
  exact LieSubmodule.zero_mem _

/-! Solvability under maps and extensions -/

theorem derived_map_le {L' : Type*} [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (J : LieIdeal K L) (m : ℕ) :
    (derivedSeriesOfIdeal K L m J).map f ≤ derivedSeriesOfIdeal K L' m (J.map f) := by
  induction m with
  | zero =>
    rw [derivedSeriesOfIdeal_zero, derivedSeriesOfIdeal_zero]
  | succ m ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ]
    exact le_trans (LieIdeal.map_bracket_le f) (LieSubmodule.mono_lie ih ih)

theorem derived_map_eq {L' : Type*} [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) (J : LieIdeal K L) (m : ℕ) :
    (derivedSeriesOfIdeal K L m J).map f = derivedSeriesOfIdeal K L' m (J.map f) := by
  induction m with
  | zero =>
    rw [derivedSeriesOfIdeal_zero, derivedSeriesOfIdeal_zero]
  | succ m ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq f hf, ih]

theorem solvable_map {L' : Type*} [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (hf : Function.Surjective f) (J : LieIdeal K L) (hJ : IsSolvable J) :
    IsSolvable (J.map f) := by
  obtain ⟨a, ha⟩ := (isSolvable_iff K J).mp hJ
  rw [LieIdeal.derivedSeries_eq_bot_iff] at ha
  rw [isSolvable_iff K]
  refine ⟨a, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, ← derived_map_eq f hf J a, ha]
  exact LieIdeal.map_eq_bot_iff.mpr bot_le

theorem solvable_of_ext {L' : Type*} [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L')
    (J I : LieIdeal K L) (hker : f.ker ≤ I) (hI : IsSolvable I) (hJ : IsSolvable (J.map f)) :
    IsSolvable J := by
  obtain ⟨a, ha⟩ := (isSolvable_iff K (J.map f)).mp hJ
  obtain ⟨b, hb⟩ := (isSolvable_iff K I).mp hI
  rw [LieIdeal.derivedSeries_eq_bot_iff] at ha hb
  have h1 : derivedSeriesOfIdeal K L a J ≤ I := by
    refine le_trans ?_ hker
    rw [← LieIdeal.map_eq_bot_iff, eq_bot_iff, ← ha]
    exact derived_map_le f J a
  rw [isSolvable_iff K]
  refine ⟨b + a, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_add, eq_bot_iff, ← hb]
  exact derivedSeriesOfIdeal_mono h1 b

/-! The two key steps -/

theorem comap_le_radical [Module.Finite K L] (I : LieIdeal K L) (hI : I ≤ radical K L) :
    (LieIdeal.killingCompl K (L ⧸ I) ⊤).comap (qhom K L I) ≤ radical K L := by
  refine (LieAlgebra.LieIdeal.solvable_iff_le_radical K L _).mp ?_
  have hJ : IsSolvable (LieIdeal.killingCompl K (L ⧸ I) ⊤) :=
    (LieAlgebra.LieIdeal.solvable_iff_le_radical K (L ⧸ I) _).mpr
      (killingCompl_top_le_radical K (L ⧸ I))
  have hI' : IsSolvable I := (LieAlgebra.LieIdeal.solvable_iff_le_radical K L I).mpr hI
  exact solvable_of_ext (qhom K L I) _ I (qhom_ker I).le hI'
    (le_solvable_ideal_solvable LieIdeal.map_comap_le hJ)

theorem radical_le_of_fixed [Module.Finite K L] (I : LieIdeal K L)
    (h : (LieIdeal.killingCompl K (L ⧸ I) ⊤).comap (qhom K L I) = I) :
    radical K L ≤ I := by
  have hK : LieIdeal.killingCompl K (L ⧸ I) ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := qhom_surj I y
    have hx : x ∈ (LieIdeal.killingCompl K (L ⧸ I) ⊤).comap (qhom K L I) := hy
    rw [h] at hx
    rw [LieSubmodule.mem_bot]
    exact (qhom_eq_zero_iff I x).mpr hx
  haveI : IsKilling K (L ⧸ I) := ⟨hK⟩
  have hrad : radical K (L ⧸ I) = ⊥ := by
    first
    | exact HasTrivialRadical.radical_eq_bot
    | simp
  have hsol : IsSolvable ((radical K L).map (qhom K L I)) :=
    solvable_map (qhom K L I) (qhom_surj I) (radical K L) inferInstance
  have hle : (radical K L).map (qhom K L I) ≤ radical K (L ⧸ I) :=
    (LieAlgebra.LieIdeal.solvable_iff_le_radical K (L ⧸ I) _).mp hsol
  rw [hrad, le_bot_iff, LieIdeal.map_eq_bot_iff, qhom_ker] at hle
  exact hle

theorem kseq_le_radical [Module.Finite K L] (n : ℕ) : kseq K L n ≤ radical K L := by
  induction n with
  | zero => rw [kseq_zero]; exact bot_le
  | succ n ih => rw [kseq_succ n]; exact comap_le_radical _ ih

theorem main_aux (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → kseq K L n = LieAlgebra.radical K L := by
  have hmono : Monotone (kseq K L) := monotone_nat_of_le_succ kseq_le_succ
  obtain ⟨N, hN⟩ :=
    WellFoundedGT.monotone_chain_condition (⟨kseq K L, hmono⟩ : ℕ →o LieIdeal K L)
  have hN' : ∀ m, N ≤ m → kseq K L N = kseq K L m := hN
  have hfix : (LieIdeal.killingCompl K (L ⧸ kseq K L N) ⊤).comap (qhom K L (kseq K L N)) =
      kseq K L N := by
    rw [← kseq_succ N]
    exact (hN' (N + 1) (Nat.le_succ N)).symm
  have hrad : kseq K L N = radical K L :=
    le_antisymm (kseq_le_radical N) (radical_le_of_fixed _ hfix)
  refine ⟨N, fun n hn => ?_⟩
  rw [← hN' n hn]
  exact hrad

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro K L _ _ _ _ _
  exact Sol.main_aux K L
