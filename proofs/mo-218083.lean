import OMAStatements.S_mo_218083
import Mathlib

namespace Sol

open OMA.S_mo_218083

theorem finsupp_nsmul_cancel {X : Type} {n : ℕ} (hn : n ≠ 0) {D E : X →₀ ℤ}
    (h : n • D = n • E) : D = E := by
  ext x
  have hx : n • D x = n • E x := DFunLike.congr_fun h x
  rw [nsmul_eq_mul, nsmul_eq_mul] at hx
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  exact mul_left_cancel₀ hn' hx

theorem f_injective {X Y K A B : Type} [AddCommGroup A] [AddCommGroup B]
    (dx : K → X →₀ ℤ) (dy : K → Y →₀ ℤ)
    (px : (X →₀ ℤ) →+ A) (py : (Y →₀ ℤ) →+ B)
    (s : Y → X) (pull : (Y →₀ ℤ) →+ (X →₀ ℤ)) (f : B →+ A)
    (hpy : Function.Surjective py)
    (hkx : ∀ D, px D = 0 ↔ ∃ r, D = dx r)
    (hky : ∀ D, py D = 0 ↔ ∃ r, D = dy r)
    (hpull : ∀ D y, pull D (s y) = D y)
    (hdx : ∀ r y, dx r (s y) = dy r y)
    (hf : ∀ D, f (py D) = px (pull D)) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨D, rfl⟩ := hpy b
  rw [hf D] at hb
  obtain ⟨r, hr⟩ := (hkx (pull D)).1 hb
  have hD : D = dy r := by
    ext y
    rw [← hpull D y, hr, hdx r y]
  exact (hky D).2 ⟨r, hD⟩

theorem torsion_in_range {X Y K A B : Type} [AddCommGroup A] [AddCommGroup B]
    (dx : K → X →₀ ℤ) (dy : K → Y →₀ ℤ)
    (px : (X →₀ ℤ) →+ A) (py : (Y →₀ ℤ) →+ B)
    (s : Y → X) (push : (X →₀ ℤ) →+ (Y →₀ ℤ))
    (pull : (Y →₀ ℤ) →+ (X →₀ ℤ)) (f : B →+ A)
    (hpx : Function.Surjective px)
    (hkx : ∀ D, px D = 0 ↔ ∃ r, D = dx r)
    (hpush : ∀ D y, push D y = D (s y))
    (hdx : ∀ r y, dx r (s y) = dy r y)
    (hpulld : ∀ r, pull (dy r) = dx r)
    (hf : ∀ D, f (py D) = px (pull D))
    (n : ℕ) (hn : n ≠ 0) (a : A) (ha : n • a = 0) : ∃ b, f b = a := by
  obtain ⟨D, rfl⟩ := hpx a
  rw [← map_nsmul px n D] at ha
  obtain ⟨r, hr⟩ := (hkx (n • D)).1 ha
  have hpushr : push (dx r) = dy r := by
    ext y
    rw [hpush, hdx]
  have h1 : n • pull (push D) = n • D := by
    rw [← map_nsmul pull n (push D), ← map_nsmul push n D, hr, hpushr, hpulld]
  have h2 := finsupp_nsmul_cancel hn h1
  exact ⟨py (push D), by rw [hf, h2]⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_218083.main := by
  intro X Y K A B _ _ l hl dx dy px py s push pull f hpx hpy hkx hky hpush hpull hdx hpulld hf
  have hinj : Function.Injective f :=
    Sol.f_injective dx dy px py s pull f hpy hkx hky hpull hdx hf
  have htors : ∀ n : ℕ, n ≠ 0 → ∀ a : A, n • a = 0 → ∃ b, f b = a :=
    Sol.torsion_in_range dx dy px py s push pull f hpx hkx hpush hdx hpulld hf
  constructor
  · intro u v huv
    apply Subtype.ext
    funext j
    have hj := congrArg (fun w : OMA.S_mo_218083.Tower l A => w.val j) huv
    exact hinj hj
  · intro v
    have hex : ∀ j : ℕ, ∃ b, f b = v.val j := fun j =>
      htors (l ^ j) (pow_ne_zero _ hl.ne') (v.val j) (v.property.1 j)
    choose b hb using hex
    refine ⟨⟨b, fun j => ?_, fun j => ?_⟩, ?_⟩
    · apply hinj
      rw [map_nsmul, hb, map_zero]
      exact v.property.1 j
    · apply hinj
      rw [map_nsmul, hb, hb]
      exact v.property.2 j
    · apply Subtype.ext
      funext j
      exact hb j
