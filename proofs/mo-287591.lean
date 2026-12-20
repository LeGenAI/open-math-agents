import OMAStatements.S_mo_287591
import Mathlib

open CategoryTheory

namespace Sol
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_287591.main := by
  intro k _ C D _ _ _ _ _ _ I L R S T e a b he ha hb hSP
  unfold OMA.S_mo_287591.SerrePair at hSP ⊢
  obtain ⟨r, l, hr, hl⟩ := hSP
  refine ⟨fun X Y =>
      (a Y (S.obj (I.obj X))).trans ((r (I.obj X) (I.obj Y)).trans (e X Y).dualMap),
    fun X Y =>
      (b (T.obj (I.obj Y)) X).trans ((l (I.obj X) (I.obj Y)).trans (e X Y).dualMap),
    ?_, ?_⟩
  · intro X Y X' Y' f g t h
    have h1 := @ha Y Y' (S.obj (I.obj X)) (S.obj (I.obj X')) g t (S.map (I.map f))
    have h2 := hr (I.map f) (I.map g) (a Y (S.obj (I.obj X)) t) (I.map h)
    have h3 : I.map (f ≫ h ≫ g) = I.map f ≫ I.map h ≫ I.map g := by
      first
      | rw [Functor.map_comp, Functor.map_comp]
      | simp
    have key : r (I.obj X') (I.obj Y')
          (a Y' (S.obj (I.obj X')) (g ≫ t ≫ R.map (S.map (I.map f)))) (e X' Y' h) =
        r (I.obj X) (I.obj Y) (a Y (S.obj (I.obj X)) t) (e X Y (f ≫ h ≫ g)) := by
      rw [h1, he, he, h2, h3]
    first
    | exact key
    | (simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, Functor.comp_map,
        Functor.comp_obj]; exact key)
  · intro X Y X' Y' f g t h
    have h1 := @hb (T.obj (I.obj Y)) (T.obj (I.obj Y')) X X' (T.map (I.map g)) t f
    have h2 := hl (I.map f) (I.map g) (b (T.obj (I.obj Y)) X t) (I.map h)
    have h3 : I.map (f ≫ h ≫ g) = I.map f ≫ I.map h ≫ I.map g := by
      first
      | rw [Functor.map_comp, Functor.map_comp]
      | simp
    have key : l (I.obj X') (I.obj Y')
          (b (T.obj (I.obj Y')) X' (L.map (T.map (I.map g)) ≫ t ≫ f)) (e X' Y' h) =
        l (I.obj X) (I.obj Y) (b (T.obj (I.obj Y)) X t) (e X Y (f ≫ h ≫ g)) := by
      rw [h1, he, he, h2, h3]
    first
    | exact key
    | (simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, Functor.comp_map,
        Functor.comp_obj]; exact key)
