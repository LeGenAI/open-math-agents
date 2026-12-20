import OMAStatements.S_mo_256361

namespace Sol

open Polynomial OMA.S_mo_256361

variable {R : Type} [CommRing R] [IsDomain R]

theorem v_eq : (v : S R) = X := rfl

theorem u_eq : (u : S R) = C X := rfl

theorem v_ne : (v : S R) ≠ 0 := by
  rw [v_eq]
  exact X_ne_zero

theorem coeff0_uv (a b : S R) : (u * a + v * b).coeff 0 = X * a.coeff 0 := by
  rw [u_eq, v_eq, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero]

theorem diag_surj : Function.Surjective (diag (R := R)) := by
  intro r
  refine ⟨C (C r), ?_⟩
  show ((C (C r)).coeff 0).coeff 0 = r
  rw [coeff_C_zero, coeff_C_zero]

theorem diag_ker (f : S R) : diag f = 0 ↔ ∃ a b : S R, f = u * a + v * b := by
  constructor
  · intro hf
    have hf' : (f.coeff 0).coeff 0 = 0 := hf
    obtain ⟨h, hh⟩ := X_dvd_iff.mpr hf'
    have hg0 : (f - C (f.coeff 0)).coeff 0 = 0 := by
      rw [coeff_sub, coeff_C_zero, sub_self]
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr hg0
    refine ⟨C h, g, ?_⟩
    rw [u_eq, v_eq, ← C_mul, ← hh]
    linear_combination hg
  · rintro ⟨a, b, rfl⟩
    show ((u * a + v * b).coeff 0).coeff 0 = 0
    rw [coeff0_uv, coeff_X_mul_zero]

theorem kos (a b : S R) : u * a + v * b = 0 ↔ ∃ t : S R, a = -v * t ∧ b = u * t := by
  constructor
  · intro h
    have h0 : (X : R[X]) * a.coeff 0 = 0 := by
      rw [← coeff0_uv a b, h, coeff_zero]
    have ha0 : a.coeff 0 = 0 := (mul_eq_zero.mp h0).resolve_left X_ne_zero
    obtain ⟨a', ha'⟩ := X_dvd_iff.mpr ha0
    rw [← v_eq] at ha'
    subst ha'
    have h2 : v * (u * a' + b) = 0 := by linear_combination h
    have h3 : u * a' + b = 0 := (mul_eq_zero.mp h2).resolve_left v_ne
    exact ⟨-a', by ring, by linear_combination h3⟩
  · rintro ⟨t, rfl, rfl⟩
    ring

theorem inj : Function.Injective (fun t : S R => (-v * t, u * t)) := by
  intro t1 t2 h
  have h1 : -v * t1 = -v * t2 := congrArg Prod.fst h
  exact mul_left_cancel₀ (neg_ne_zero.mpr v_ne) h1

theorem kos2 (a b : S R) : -v * a + u * b = 0 ↔ ∃ t : S R, a = u * t ∧ b = v * t := by
  constructor
  · intro h
    obtain ⟨t, hb, ha⟩ := (kos b (-a)).mp (by linear_combination h)
    exact ⟨-t, by linear_combination -ha, by linear_combination hb⟩
  · rintro ⟨t, rfl, rfl⟩
    ring

theorem noeq : ¬ Nonempty (R ≃ {t : S R // u * t = 0 ∧ v * t = 0}) := by
  rintro ⟨e⟩
  have h : e 0 = e 1 := by
    apply Subtype.ext
    rw [(mul_eq_zero.mp (e 0).2.2).resolve_left v_ne,
      (mul_eq_zero.mp (e 1).2.2).resolve_left v_ne]
  exact zero_ne_one (e.injective h)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  intro R _ _
  exact ⟨Sol.diag_surj, Sol.diag_ker, Sol.kos, Sol.inj, Sol.kos2, Sol.noeq⟩
