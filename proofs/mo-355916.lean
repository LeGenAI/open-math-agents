import OMAStatements.S_mo_355916
import Mathlib

open OMA.S_mo_355916

namespace Sol

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddAction A D]

theorem pi_vadd (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a : A) (d : D) :
    π (a +ᵥ d) = π d + polar π l a := by
  have h1 := h a d l
  rw [hl, sub_zero, sub_eq_iff_eq_add] at h1
  exact h1

theorem polar_zero (π : D → B) (l : D) (hl : π l = 0) : polar π l (0 : A) = 0 := by
  show π ((0 : A) +ᵥ l) = 0
  rw [zero_vadd]
  exact hl

theorem polar_add (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a b : A) :
    polar π l (a + b) = polar π l a + polar π l b := by
  have h1 := pi_vadd π l hl h a (b +ᵥ l)
  rw [← add_vadd] at h1
  rw [add_comm (polar π l a)]
  exact h1

theorem polar_neg (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a : A) :
    polar π l (-a) = -polar π l a := by
  have h1 := polar_add π l hl h a (-a)
  rw [add_neg_cancel, polar_zero π l hl] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem polar_sub (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a b : A) :
    polar π l (a - b) = polar π l a - polar π l b := by
  rw [sub_eq_add_neg a b, polar_add π l hl h, polar_neg π l hl h, sub_eq_add_neg]

theorem pi_vadd_of (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a : A) (e : D)
    (he : π e = 0) : π (a +ᵥ e) = polar π l a := by
  rw [pi_vadd π l hl h, he, zero_add]

theorem pi_back (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (d : D) (a : A) :
    π (back d a) = π d - polar π l a := by
  show π (-a +ᵥ d) = π d - polar π l a
  rw [pi_vadd π l hl h, polar_neg π l hl h, sub_eq_add_neg]

theorem part3 (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f)
    (p q : LinearSystem π × A) :
    translate π p = translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k := by
  constructor
  · intro hpq
    have hpq' : p.2 +ᵥ p.1.val = q.2 +ᵥ q.1.val := hpq
    have hpol : polar π l q.2 = polar π l p.2 := by
      rw [← pi_vadd_of π l hl h q.2 q.1.val q.1.property,
        ← pi_vadd_of π l hl h p.2 p.1.val p.1.property, hpq']
    refine ExistsUnique.intro (q.2 - p.2) ⟨?_, ?_, ?_⟩ ?_
    · rw [polar_sub π l hl h, hpol, sub_self]
    · show q.1.val = -(q.2 - p.2) +ᵥ p.1.val
      rw [show -(q.2 - p.2) = -q.2 + p.2 by abel, add_vadd, hpq', neg_vadd_vadd]
    · abel
    · rintro k ⟨-, -, hk⟩
      rw [hk]
      abel
  · rintro ⟨k, ⟨-, hk1, hk2⟩, -⟩
    show p.2 +ᵥ p.1.val = q.2 +ᵥ q.1.val
    rw [hk1, hk2, add_vadd]
    show p.2 +ᵥ p.1.val = p.2 +ᵥ (k +ᵥ (-k +ᵥ p.1.val))
    rw [vadd_neg_vadd]

theorem part4 (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f)
    (p : LinearSystem π × A) (k : A) (hk : polar π l k = 0) :
    ∃ q : LinearSystem π × A, q.1.val = back p.1.val k ∧ q.2 = p.2 + k ∧
      translate π q = translate π p ∧ (q = p ↔ k = 0) := by
  refine ⟨(⟨back p.1.val k, ?_⟩, p.2 + k), rfl, rfl, ?_, ?_⟩
  · show π (back p.1.val k) = 0
    rw [pi_back π l hl h, p.1.property, hk, sub_zero]
  · show (p.2 + k) +ᵥ (-k +ᵥ p.1.val) = p.2 +ᵥ p.1.val
    rw [add_vadd, vadd_neg_vadd]
  · constructor
    · intro hq
      have h2 : p.2 + k = p.2 := congrArg Prod.snd hq
      exact add_left_cancel (h2.trans (add_zero p.2).symm)
    · rintro rfl
      refine Prod.ext (Subtype.ext ?_) (add_zero p.2)
      show -(0 : A) +ᵥ p.1.val = p.1.val
      rw [neg_zero, zero_vadd]

theorem part5 (π : D → B) (l : D) (hl : π l = 0)
    (h : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) :
    Function.Bijective (translate (A := A) π) ↔
      Function.Injective (polar (A := A) π l) ∧
      Set.range π ⊆ Set.range (polar (A := A) π l) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hk : polar π l (a - b) = 0 := by
        rw [polar_sub π l hl h, hab, sub_self]
      obtain ⟨q, -, -, hq, hiff⟩ :=
        part4 π l hl h ((⟨l, hl⟩ : LinearSystem π), (0 : A)) (a - b) hk
      exact sub_eq_zero.mp (hiff.mp (hinj hq))
    · rintro _ ⟨d, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj d
      exact ⟨p.2, (pi_vadd_of π l hl h p.2 p.1.val p.1.property).symm⟩
  · rintro ⟨hinj, hsub⟩
    refine ⟨?_, ?_⟩
    · intro p q hpq
      obtain ⟨k, ⟨hk0, hk1, hk2⟩, -⟩ := (part3 π l hl h p q).mp hpq
      have hk : k = 0 := hinj (hk0.trans (polar_zero (A := A) π l hl).symm)
      subst hk
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [hk1]
        show p.1.val = -(0 : A) +ᵥ p.1.val
        rw [neg_zero, zero_vadd]
      · rw [hk2, add_zero]
    · intro d
      obtain ⟨a, ha⟩ := hsub (Set.mem_range_self d)
      refine ⟨(⟨back d a, ?_⟩, a), ?_⟩
      · show π (back d a) = 0
        rw [pi_back π l hl h, ha, sub_self]
      · show a +ᵥ (-a +ᵥ d) = d
        exact vadd_neg_vadd a d

end Sol

open OMA.S_mo_355916 in
theorem OMA.solution : type_of% @OMA.S_mo_355916.main := by
  intro A B D _ _ _ π l hl h
  refine ⟨fun a b => Sol.polar_add π l hl h a b, ?_, fun p q => Sol.part3 π l hl h p q,
    fun p k hk => Sol.part4 π l hl h p k hk, Sol.part5 π l hl h, ?_⟩
  · refine ⟨{ toFun := fun p => ⟨(translate π p, p.2),
                  Sol.pi_vadd_of π l hl h p.2 p.1.val p.1.property⟩,
                invFun := fun q => (⟨back q.val.1 q.val.2,
                  (Sol.pi_back π l hl h q.val.1 q.val.2).trans (sub_eq_zero.mpr q.property)⟩,
                  q.val.2),
                left_inv := fun p => by
                  refine Prod.ext (Subtype.ext ?_) rfl
                  show -p.2 +ᵥ (p.2 +ᵥ p.1.val) = p.1.val
                  exact neg_vadd_vadd p.2 p.1.val,
                right_inv := fun q => by
                  refine Subtype.ext (Prod.ext ?_ rfl)
                  show q.val.2 +ᵥ (-q.val.2 +ᵥ q.val.1) = q.val.1
                  exact vadd_neg_vadd q.val.2 q.val.1 }, fun p => rfl, fun q => rfl⟩
  · intro A' B' D' _ _ _ π' u v r hr hπ
    refine ⟨fun a => ?_, fun p => ?_, fun e a => ?_⟩
    · show π' (u a +ᵥ r l) = v (π (a +ᵥ l))
      rw [← hr, hπ]
    · refine ⟨(⟨r p.1.val, ?_⟩, u p.2), rfl, rfl, ?_⟩
      · show π' (r p.1.val) = 0
        rw [hπ, p.1.property, map_zero]
      · show u p.2 +ᵥ r p.1.val = r (p.2 +ᵥ p.1.val)
        rw [hr]
    · show r (-a +ᵥ e) = -(u a) +ᵥ r e
      rw [hr, map_neg]
