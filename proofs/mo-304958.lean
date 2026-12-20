import OMAStatements.S_mo_304958
import Mathlib.Order.Heyting.Basic

namespace Sol

open OMA.S_mo_304958

universe u

variable {D : Type u} [HeytingAlgebra D]

theorem part1 (b a : D) : IsMonad (polyFunctor b a) ↔ a = ⊤ := by
  constructor
  · rintro ⟨-, h2, -⟩
    have h := h2 ⊤
    simp only [polyFunctor] at h
    exact top_unique (h.trans inf_le_left)
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      simp only [polyFunctor, top_inf_eq]
      exact himp_le_himp_left hxy
    · intro x
      simp only [polyFunctor, top_inf_eq, le_himp]
    · intro x
      simp only [polyFunctor, top_inf_eq, himp_idem, le_refl]

theorem part2 (f g : D → D) (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (gc : GaloisConnection f g) :
    IsMonad (g ∘ f) ∧ IsPullbackPreserving (g ∘ f) := by
  refine ⟨⟨gc.monotone_u.comp gc.monotone_l, fun x => gc.le_u_l x, fun x => ?_⟩,
    fun x y => ?_⟩
  · simp only [Function.comp_apply]
    exact gc.monotone_u (gc.l_u_le (f x))
  · simp only [Function.comp_apply]
    rw [hf]
    apply le_antisymm
    · exact le_inf (gc.monotone_u inf_le_left) (gc.monotone_u inf_le_right)
    · exact gc.le_u (le_inf (gc.l_le inf_le_left) (gc.l_le inf_le_right))

theorem part3a (f g : D → D) (b : D) (gc : GaloisConnection f g) :
    (∀ x, g (f x) = polyFunctor b ⊤ x) ↔ (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) := by
  constructor
  · intro h x y
    rw [gc.le_iff_le, h x]
    simp only [polyFunctor, top_inf_eq, le_himp_iff]
  · intro h x
    simp only [polyFunctor, top_inf_eq]
    apply le_antisymm
    · rw [le_himp_iff, ← h x]
      exact gc.l_u_le (f x)
    · apply gc.le_u
      rw [h x]
      exact le_himp_iff.mp le_rfl

theorem part3b (f g : D → D) (b : D) (gc : GaloisConnection f g) :
    (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) ↔
      ((∀ x, f x = f (x ⊓ b)) ∧ (∀ x y, x ≤ b → y ≤ b → f x ≤ f y → x ≤ y)) := by
  constructor
  · intro h
    refine ⟨fun x => le_antisymm ((h _ _).mpr le_rfl) ((h _ _).mpr ?_),
      fun x y hx _ hxy => ?_⟩
    · exact inf_le_left.trans inf_le_left
    · have h' := (h y x).mp hxy
      rwa [inf_eq_left.mpr hx] at h'
  · rintro ⟨h1, h2⟩ x y
    constructor
    · intro hyx
      rw [h1 y, h1 x] at hyx
      exact (h2 _ _ inf_le_right inf_le_right hyx).trans inf_le_left
    · intro hyx
      rw [h1 y, h1 x]
      exact gc.monotone_l (le_inf hyx inf_le_right)

theorem gc_inf (b : D) : GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) := by
  intro x y
  show b ⊓ x ≤ y ↔ x ≤ b ⇨ y
  exact le_himp_iff'.symm

theorem part4 (b : D) :
    InFa (fun x => b ⊓ x) ∧ GeneratesPolyMonad (fun x => b ⊓ x) ∧
      GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) ∧
      (∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x) := by
  have key : ∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x := by
    intro x
    simp only [polyFunctor, top_inf_eq, himp_inf_distrib, himp_self]
  refine ⟨⟨fun x y => ?_, fun x y => ?_, ⟨fun y => b ⇨ y, gc_inf b⟩⟩,
    ⟨fun y => b ⇨ y, gc_inf b, b, ⊤, le_top, key⟩, gc_inf b, key⟩
  · exact inf_inf_distrib_left b x y
  · exact inf_sup_left b x y

theorem part5a (f g : D → D) (gc : GaloisConnection f g) :
    IsCartesianMonad (g ∘ f) ↔ (∀ x, g (f x) = x) := by
  constructor
  · rintro ⟨-, -, h3, -⟩ x
    have h := h3 x ⊤ le_top
    rw [top_inf_eq] at h
    exact h.symm
  · intro h
    have hid : g ∘ f = id := funext h
    rw [hid]
    refine ⟨⟨monotone_id, fun x => le_rfl, fun x => le_rfl⟩, fun x y => rfl,
      fun x y hxy => ?_, fun x y hxy => ?_⟩
    · exact (inf_eq_right.mpr hxy).symm
    · exact (inf_eq_right.mpr hxy).symm

theorem part5b (f g : D → D) (gc : GaloisConnection f g) :
    (∀ x, g (f x) = x) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y) := by
  constructor
  · intro h x y
    rw [gc.le_iff_le, h y]
  · intro h x
    apply le_antisymm
    · exact (h _ _).mp (gc.l_u_le (f x))
    · exact gc.le_u_l x

theorem part6 (hb : ∃ b : D, b ≠ ⊤) :
    ∃ f : D → D, InFa f ∧ GeneratesPolyMonad f ∧
      ∀ g : D → D, GaloisConnection f g → ¬ IsCartesianMonad (g ∘ f) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨h1, h2, -, -⟩ := part4 b
  refine ⟨fun x => b ⊓ x, h1, h2, fun g gc hc => hb ?_⟩
  have hid := (part5a (fun x => b ⊓ x) g gc).mp hc
  have hemb := (part5b (fun x => b ⊓ x) g gc).mp hid
  have hle : (fun x => b ⊓ x) ⊤ ≤ (fun x => b ⊓ x) b := by
    show b ⊓ ⊤ ≤ b ⊓ b
    exact le_inf inf_le_left inf_le_left
  exact top_unique ((hemb ⊤ b).mp hle)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  intro D _
  exact ⟨fun b a _ => Sol.part1 b a, fun f g hf gc => Sol.part2 f g hf gc,
    fun f g b gc => ⟨Sol.part3a f g b gc, Sol.part3b f g b gc⟩, fun b => Sol.part4 b,
    fun f g gc => ⟨Sol.part5a f g gc, Sol.part5b f g gc⟩, Sol.part6⟩
