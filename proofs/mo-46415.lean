import OMAStatements.S_mo_46415
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

open CategoryTheory CategoryTheory.Limits

namespace Sol

universe u v w t

theorem part1 {C : Type u} [Category.{v} C] [Abelian C] {A M B D : C}
    (a : A ⟶ M) (π : M ⟶ B) (j : D ⟶ B) [Mono a] [Epi π] [Mono j]
    (z : a ≫ π = 0) :
    OMA.S_mo_46415.Realises a π j ↔
      ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j := by
  unfold OMA.S_mo_46415.Realises
  constructor
  · rintro ⟨N, n, q, hn, hq, hcomm, _, v, hv⟩
    have hk : kernel.ι q ≫ (n ≫ cokernel.π a) = 0 := by
      rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, comp_zero]
    refine ⟨Abelian.epiDesc q (n ≫ cokernel.π a) hk, ?_⟩
    apply (cancel_epi q).1
    rw [Abelian.comp_epiDesc_assoc, Category.assoc, cokernel.π_desc, hcomm]
  · rintro ⟨s, hs⟩
    have hsm : Mono s := mono_of_mono_fac hs
    refine ⟨pullback (cokernel.π a) s, pullback.fst (cokernel.π a) s,
      pullback.snd (cokernel.π a) s, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · calc pullback.fst (cokernel.π a) s ≫ π
          = pullback.fst (cokernel.π a) s ≫ cokernel.π a ≫ cokernel.desc a π z := by
            rw [cokernel.π_desc]
        _ = pullback.snd (cokernel.π a) s ≫ s ≫ cokernel.desc a π z := by
            rw [pullback.condition_assoc]
        _ = pullback.snd (cokernel.π a) s ≫ j := by rw [hs]
    · exact ⟨pullback.lift a 0 (by simp), pullback.lift_fst _ _ _⟩
    · have hk : (kernel.ι (pullback.snd (cokernel.π a) s) ≫ pullback.fst (cokernel.π a) s) ≫
          cokernel.π a = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, kernel.condition, zero_comp]
      exact ⟨Abelian.monoLift a _ hk, Abelian.monoLift_comp a _ hk⟩

theorem part2 {C : Type u} [Category.{v} C] {H : Type w} [Category.{t} H] (F : C ⥤ H)
    [F.Full] [F.Faithful] {X Y Z : C} (p : Y ⟶ Z) (j : X ⟶ Z) :
    (∃ s : X ⟶ Y, s ≫ p = j) ↔ ∃ s : F.obj X ⟶ F.obj Y, s ≫ F.map p = F.map j := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨F.map s, by rw [← F.map_comp, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨F.preimage s, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, hs]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  exact ⟨Sol.part1 a π j z, fun H _ F _ _ =>
    (Sol.part1 a π j z).trans (Sol.part2 F (cokernel.desc a π z) j)⟩
