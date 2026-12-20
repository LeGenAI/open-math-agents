import OMAStatements.S_mo_326956
import Mathlib

namespace Sol

open OMA.S_mo_326956

/-- In a semisimple ring, for a simple module `S = M i 0` there is an element acting as the
identity on `S` and as zero on every module of a family consisting of zero modules and simple
modules not isomorphic to `S`. -/
theorem exists_sep {A : Type} [Ring A] [IsSemisimpleRing A]
    {ι : Type} (M : ι → ℕ → Type) [∀ i n, AddCommGroup (M i n)] [∀ i n, Module A (M i n)]
    (i : ι) (hS : IsSimpleModule A (M i 0)) (P : ι → ℕ → Prop)
    (hT : ∀ j n, P j n →
      (IsSimpleModule A (M j n) ∧ ¬ Nonempty (M i 0 ≃ₗ[A] M j n)) ∨ Subsingleton (M j n)) :
    ∃ e : A, (∀ x : M i 0, e • x = x) ∧ ∀ j n, P j n → ∀ t : M j n, e • t = 0 := by
  classical
  obtain ⟨I, hI⟩ : ∃ I : Submodule A A,
      ∀ a, a ∈ I ↔ ∀ j n, P j n → ∀ t : M j n, a • t = 0 :=
    ⟨{ carrier := {a | ∀ j n, P j n → ∀ t : M j n, a • t = 0}
       add_mem' := by
         intro a b ha hb j n hP t
         rw [add_smul, ha j n hP t, hb j n hP t, add_zero]
       zero_mem' := by
         intro j n hP t
         exact zero_smul A t
       smul_mem' := by
         intro c a ha j n hP t
         rw [smul_eq_mul, mul_smul, ha j n hP t, smul_zero] }, fun a => Iff.rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Submodule A A, ∀ a, a ∈ K ↔ ∀ x : M i 0, a • x = 0 :=
    ⟨{ carrier := {a | ∀ x : M i 0, a • x = 0}
       add_mem' := by
         intro a b ha hb x
         rw [add_smul, ha x, hb x, add_zero]
       zero_mem' := by
         intro x
         exact zero_smul A x
       smul_mem' := by
         intro c a ha x
         rw [smul_eq_mul, mul_smul, ha x, smul_zero] }, fun a => Iff.rfl⟩
  haveI : IsSimpleModule A (M i 0) := hS
  have hsimple : ∀ L : Submodule A A, IsSimpleModule A L → L ≤ I ⊔ K := by
    intro L hL
    haveI : IsSimpleModule A L := hL
    by_cases hLS : Nonempty (L ≃ₗ[A] M i 0)
    · apply le_sup_of_le_left
      intro l hl
      rw [hI]
      intro j n hP t
      rcases hT j n hP with ⟨hsimp, hnot⟩ | hsub
      · haveI : IsSimpleModule A (M j n) := hsimp
        rcases LinearMap.bijective_or_eq_zero
            ((LinearMap.toSpanSingleton A (M j n) t).comp L.subtype) with hb | hz
        · exact (hnot ⟨hLS.some.symm.trans (LinearEquiv.ofBijective _ hb)⟩).elim
        · simpa using LinearMap.congr_fun hz ⟨l, hl⟩
      · exact Subsingleton.elim _ _
    · apply le_sup_of_le_right
      intro l hl
      rw [hK]
      intro x
      rcases LinearMap.bijective_or_eq_zero
          ((LinearMap.toSpanSingleton A (M i 0) x).comp L.subtype) with hb | hz
      · exact (hLS ⟨LinearEquiv.ofBijective _ hb⟩).elim
      · simpa using LinearMap.congr_fun hz ⟨l, hl⟩
  have htop : I ⊔ K = ⊤ := by
    rw [eq_top_iff, ← IsSemisimpleModule.sSup_simples_eq_top A A]
    exact sSup_le fun L hL => hsimple L hL
  have h1 : (1 : A) ∈ I ⊔ K := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨e, he, k, hk, hek⟩ := Submodule.mem_sup.1 h1
  refine ⟨e, fun x => ?_, fun j n hP t => (hI e).1 he j n hP t⟩
  have hkx : k • x = 0 := (hK k).1 hk x
  calc e • x = e • x + k • x := by rw [hkx, add_zero]
    _ = (e + k) • x := (add_smul e k x).symm
    _ = x := by rw [hek, one_smul]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_326956.main := by
  intro N ι _ _ V A _ _ q M _ _ _ _ _ hq h0 h3 h4
  have hE : ∀ i, ∃ e : A, (∀ x : M i 0, e • x = x) ∧
      ∀ j n, (n ≤ N ∧ ¬ (i = j ∧ n = 0)) → ∀ t : M j n, e • t = 0 := by
    intro i
    apply Sol.exists_sep M i (h0 i) (fun j n => n ≤ N ∧ ¬ (i = j ∧ n = 0))
    intro j n hP
    have hP' : n ≤ N ∧ ¬ (i = j ∧ n = 0) := hP
    rcases h3 j n hP'.1 with hs | hs
    · exact Or.inl ⟨hs, fun hne => hP'.2 (h4 i j n hP'.1 hne)⟩
    · exact Or.inr hs
  choose e he1 he2 using hE
  choose v hv using fun i => hq (e i)
  have hone : ∀ i, LinearMap.trace ℂ (M i 0) (DistribSMul.toLinearMap ℂ (M i 0) (e i)) /
      (Module.finrank ℂ (M i 0) : ℂ) = 1 := by
    intro i
    haveI : IsSimpleModule A (M i 0) := h0 i
    haveI : Nontrivial (M i 0) := IsSimpleModule.nontrivial A (M i 0)
    have hid : DistribSMul.toLinearMap ℂ (M i 0) (e i) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      simp only [DistribSMul.toLinearMap_apply, LinearMap.id_apply]
      exact he1 i x
    have hpos : 0 < Module.finrank ℂ (M i 0) := Module.finrank_pos
    rw [hid, LinearMap.trace_id]
    exact div_self (by exact_mod_cast hpos.ne')
  have h1 : ∀ i j n, n ≤ N →
      OMA.S_mo_326956.coeff q M j n (v i) = if i = j ∧ n = 0 then 1 else 0 := by
    intro i j n hn
    unfold OMA.S_mo_326956.coeff
    rw [hv i]
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      exact hone _
    · have hz : DistribSMul.toLinearMap ℂ (M j n) (e i) = 0 := by
        apply LinearMap.ext
        intro t
        simp only [DistribSMul.toLinearMap_apply, LinearMap.zero_apply]
        exact he2 i j n ⟨hn, hij⟩ t
      rw [hz, map_zero, zero_div]
  refine ⟨v, h1, fun i j n m hn hm => ?_⟩
  rw [Fintype.sum_eq_single i]
  · rw [h1 i i n hn, h1 i j m hm]
    by_cases hn0 : n = 0 <;> by_cases hm0 : m = 0 <;> by_cases hij : i = j <;>
      simp [hn0, hm0, hij]
  · intro k hk
    rw [h1 k i n hn]
    simp [hk]
