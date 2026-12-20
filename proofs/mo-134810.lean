import OMAStatements.S_mo_134810
import Mathlib

namespace Sol

open Complex

theorem const_of_exp {A : Type} [TopologicalSpace A] [PreconnectedSpace A] {g : A → ℂ}
    (hg : Continuous g) (h : ∀ a a', exp (g a) = exp (g a')) (a a' : A) : g a = g a' :=
  Complex.isCoveringMap_exp.const_of_comp hg (fun a a' => Subtype.ext (h a a')) a a'

theorem part1 (p : OMA.S_mo_134810.Plane) :
    (∀ z, OMA.S_mo_134810.movePt z p = p) ↔ p = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst (h (Complex.log 2))
    have h2 := congrArg Prod.snd (h (-Complex.log 2))
    simp only [OMA.S_mo_134810.movePt, neg_neg] at h1 h2
    rw [Complex.exp_log two_ne_zero] at h1 h2
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_zero]
      linear_combination h1
    · simp only [Prod.snd_zero]
      linear_combination h2
  · rintro rfl z
    refine Prod.ext ?_ ?_ <;> simp [OMA.S_mo_134810.movePt]

theorem movePt_zero (p : OMA.S_mo_134810.Plane) : OMA.S_mo_134810.movePt 0 p = p := by
  refine Prod.ext ?_ ?_ <;> simp [OMA.S_mo_134810.movePt]

theorem continuous_movePt (p : OMA.S_mo_134810.Plane) :
    Continuous fun z => OMA.S_mo_134810.movePt z p := by
  unfold OMA.S_mo_134810.movePt
  fun_prop

theorem part2 (E : Type) [TopologicalSpace E] [Nonempty E]
    [SimplyConnectedSpace (E × OMA.S_mo_134810.Plane)]
    [LocallyPathConnectedSpace (E × OMA.S_mo_134810.Plane)]
    (a : ℂ → E → E) (ha0 : ∀ e, a 0 e = e) (hac : ∀ e, Continuous fun z => a z e)
    (f : E × OMA.S_mo_134810.Plane → ℂ) (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
    (hinv : OMA.S_mo_134810.torusInv a f) :
    ∃ L : E × OMA.S_mo_134810.Plane → ℂ, Continuous L ∧ OMA.S_mo_134810.torusInv a L ∧
      ∀ x, exp (L x) = f x := by
  let x0 : E × OMA.S_mo_134810.Plane := (Classical.arbitrary E, 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(E × OMA.S_mo_134810.Plane, ℂ)) (a₀ := x0) (e₀ := Complex.log (f x0))
    (Complex.exp_log (hf0 x0)) (fun x => Set.mem_compl_singleton_iff.mpr (hf0 x))
  have hFe : ∀ x, exp (F x) = f x := fun x => congrFun hF x
  refine ⟨F, F.continuous, ?_, hFe⟩
  intro z e p
  have hgc : Continuous fun w : ℂ => F (a w e, OMA.S_mo_134810.movePt w p) :=
    F.continuous.comp ((hac e).prodMk (continuous_movePt p))
  have key := const_of_exp hgc (fun w w' => by
    simp only [hFe]
    rw [hinv w e p, hinv w' e p]) z 0
  rw [key, ha0, movePt_zero]

theorem part3 (E : Type) [TopologicalSpace E] [Nonempty E] (a : ℂ → E → E) :
    ∃ F : E × OMA.S_mo_134810.Plane → ℂ, Continuous F ∧ OMA.S_mo_134810.torusInv a F ∧
      (∀ e, F (e,0) = 1) ∧ (∀ e, ∀ p : OMA.S_mo_134810.Cut, F (e,p.val) ≠ 0) ∧
      ¬ ∃ L : E × OMA.S_mo_134810.Cut → ℂ, Continuous L ∧
        ∀ e p, exp (L (e,p)) = F (e,p.val) := by
  refine ⟨fun x => 1 - x.2.1 * x.2.2, by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro z e p
    simp only [OMA.S_mo_134810.movePt]
    have hz : exp z * exp (-z) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (-(p.1 * p.2)) * hz
  · intro e
    simp
  · intro e p
    exact p.2
  · rintro ⟨L, hL, hexp⟩
    let e0 : E := Classical.arbitrary E
    have hmem : ∀ w : ℂ, 1 - (1, 1 - exp w).1 * (1, 1 - exp w).2 ≠ 0 := by
      intro w
      simp only
      rw [one_mul, sub_sub_cancel]
      exact Complex.exp_ne_zero w
    let γ : ℂ → OMA.S_mo_134810.Cut := fun w => ⟨(1, 1 - exp w), hmem w⟩
    have hγ : Continuous γ :=
      Continuous.subtype_mk (p := fun q : OMA.S_mo_134810.Plane => 1 - q.1 * q.2 ≠ 0)
        (f := fun w : ℂ => ((1 : ℂ), 1 - exp w)) (by fun_prop) hmem
    have hgc : Continuous fun w : ℂ => L (e0, γ w) - w :=
      (hL.comp (continuous_const.prodMk hγ)).sub continuous_id
    have hval : ∀ w, exp (L (e0, γ w) - w) = 1 := by
      intro w
      rw [Complex.exp_sub, hexp]
      have hw : (1 : ℂ) - 1 * (1 - exp w) = exp w := by ring
      simp only [γ]
      rw [hw, div_self (Complex.exp_ne_zero w)]
    have key := const_of_exp hgc (fun w w' => by rw [hval w, hval w']) (2 * (Real.pi : ℂ) * I) 0
    have hγeq : γ (2 * (Real.pi : ℂ) * I) = γ 0 := by
      apply Subtype.ext
      simp only [γ, Complex.exp_two_pi_mul_I, Complex.exp_zero]
    rw [hγeq, sub_zero] at key
    have : (2 * (Real.pi : ℂ) * I : ℂ) = 0 := by linear_combination -key
    exact Complex.two_pi_I_ne_zero this

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_134810.main := by
  intro E _ _ _ _ a ha0 hac
  exact ⟨Sol.part1, fun f hf hf0 hinv => Sol.part2 E a ha0 hac f hf hf0 hinv, Sol.part3 E a⟩
