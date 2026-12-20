import OMAStatements.S_mo_316715
import Mathlib

namespace Sol

noncomputable section

theorem no_triple (p : OMA.S_mo_316715.Plane) (i j k : ℕ)
    (hi : p ∈ OMA.S_mo_316715.fixedLine i) (hj : p ∈ OMA.S_mo_316715.fixedLine j)
    (hk : p ∈ OMA.S_mo_316715.fixedLine k) : i = j ∨ i = k ∨ j = k := by
  rcases p with ⟨x, y⟩ | d
  · change y = (i : ℂ) * x + (i : ℂ) ^ 2 at hi
    change y = (j : ℂ) * x + (j : ℂ) ^ 2 at hj
    change y = (k : ℂ) * x + (k : ℂ) ^ 2 at hk
    have hprod : ((i : ℂ) - j) * ((i : ℂ) - k) * ((j : ℂ) - k) = 0 := by
      linear_combination (-((j : ℂ) - k)) * hi + ((i : ℂ) - k) * hj - ((i : ℂ) - j) * hk
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · left
        exact_mod_cast sub_eq_zero.mp h'
      · right
        left
        exact_mod_cast sub_eq_zero.mp h'
    · right
      right
      exact_mod_cast sub_eq_zero.mp h
  · change d = some (i : ℂ) at hi
    change d = some (j : ℂ) at hj
    left
    have h : (i : ℂ) = j := Option.some_injective _ (hi.symm.trans hj)
    exact_mod_cast h

theorem norm0 : ‖(0 : ℂ)‖ < 1 := by
  rw [norm_zero]
  norm_num

theorem norm_half : ‖(1 : ℂ) / 2‖ < 1 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]
  norm_num

def P1 (i : ℕ) : OMA.S_mo_316715.Plane := Sum.inl (0, (i : ℂ) ^ 2)

def P0 (m : ℕ) : OMA.S_mo_316715.Plane := Sum.inl (-1, (m : ℂ))

theorem P1_inj : Function.Injective P1 := by
  intro i j h
  have h1 : (i : ℂ) ^ 2 = (j : ℂ) ^ 2 := congrArg Prod.snd (Sum.inl_injective h)
  have h2 : i ^ 2 = j ^ 2 := by exact_mod_cast h1
  exact Nat.pow_left_injective (by norm_num) h2

theorem P0_inj : Function.Injective P0 := by
  intro m n h
  have h1 : (m : ℂ) = (n : ℂ) := congrArg Prod.snd (Sum.inl_injective h)
  exact_mod_cast h1

def S1 : Finset OMA.S_mo_316715.Plane := Finset.map ⟨P1, P1_inj⟩ (Finset.range 7)

def S0 : Finset OMA.S_mo_316715.Plane := Finset.map ⟨P0, P0_inj⟩ {0, 2, 6, 12, 20, 30}

theorem card_S1 : S1.card = 7 := by
  rw [S1, Finset.card_map, Finset.card_range]

theorem card_S0 : S0.card = 6 := by
  rw [S0, Finset.card_map]
  decide

theorem inter_half :
    OMA.S_mo_316715.fixed ∩ OMA.S_mo_316715.moving (1 / 2) =
      (S1 : Set OMA.S_mo_316715.Plane) := by
  ext p
  rw [Set.mem_inter_iff, Finset.mem_coe, S1, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, hi, hpi⟩, hm⟩
    rcases p with ⟨x, y⟩ | d
    · change x = 2 * (1 / 2 : ℂ) - 1 at hm
      change y = (i : ℂ) * x + (i : ℂ) ^ 2 at hpi
      have hx : x = 0 := by
        rw [hm]
        norm_num
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      show Sum.inl ((0 : ℂ), (i : ℂ) ^ 2) = Sum.inl (x, y)
      rw [hpi, hx]
      simp
    · change d = none at hm
      change d = some (i : ℂ) at hpi
      rw [hm] at hpi
      simp at hpi
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, Finset.mem_range.mp hi, ?_⟩, ?_⟩
    · show (i : ℂ) ^ 2 = (i : ℂ) * 0 + (i : ℂ) ^ 2
      ring
    · show (0 : ℂ) = 2 * (1 / 2) - 1
      norm_num

theorem P0_mem_fixed (m i : ℕ) (hi : i < 7) (h : (m : ℂ) = (i : ℂ) * (-1) + (i : ℂ) ^ 2) :
    P0 m ∈ OMA.S_mo_316715.fixed :=
  ⟨i, hi, h⟩

theorem inter_zero :
    OMA.S_mo_316715.fixed ∩ OMA.S_mo_316715.moving 0 = (S0 : Set OMA.S_mo_316715.Plane) := by
  ext p
  rw [Set.mem_inter_iff, Finset.mem_coe, S0, Finset.mem_map]
  constructor
  · rintro ⟨⟨i, hi, hpi⟩, hm⟩
    rcases p with ⟨x, y⟩ | d
    · change x = 2 * (0 : ℂ) - 1 at hm
      change y = (i : ℂ) * x + (i : ℂ) ^ 2 at hpi
      have hx : x = -1 := by
        rw [hm]
        norm_num
      subst hx
      subst hpi
      interval_cases i
      · exact ⟨0, by decide, by norm_num [P0]⟩
      · exact ⟨0, by decide, by norm_num [P0]⟩
      · exact ⟨2, by decide, by norm_num [P0]⟩
      · exact ⟨6, by decide, by norm_num [P0]⟩
      · exact ⟨12, by decide, by norm_num [P0]⟩
      · exact ⟨20, by decide, by norm_num [P0]⟩
      · exact ⟨30, by decide, by norm_num [P0]⟩
    · change d = none at hm
      change d = some (i : ℂ) at hpi
      rw [hm] at hpi
      simp at hpi
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact P0_mem_fixed 0 0 (by norm_num) (by norm_num)
      · exact P0_mem_fixed 2 2 (by norm_num) (by norm_num)
      · exact P0_mem_fixed 6 3 (by norm_num) (by norm_num)
      · exact P0_mem_fixed 12 4 (by norm_num) (by norm_num)
      · exact P0_mem_fixed 20 5 (by norm_num) (by norm_num)
      · exact P0_mem_fixed 30 6 (by norm_num) (by norm_num)
    · show (-1 : ℂ) = 2 * 0 - 1
      norm_num

theorem chi_part (χ : Set OMA.S_mo_316715.Plane → ℤ) (b : ℂ → ℕ → ℤ)
    (h1 : ∀ s : Finset OMA.S_mo_316715.Plane, χ (s : Set OMA.S_mo_316715.Plane) = s.card)
    (h2 : ∀ t, χ (OMA.S_mo_316715.moving t) = 2)
    (h3 : ∀ t, χ (OMA.S_mo_316715.branch t) +
      χ (OMA.S_mo_316715.fixed ∩ OMA.S_mo_316715.moving t) =
        χ OMA.S_mo_316715.fixed + χ (OMA.S_mo_316715.moving t))
    (h4 : ∀ t, χ (OMA.S_mo_316715.branch t) + χ (OMA.S_mo_316715.branch t)ᶜ = 3)
    (h5 : ∀ t, OMA.S_mo_316715.euler b t =
      χ (OMA.S_mo_316715.branch t) + 2 * χ (OMA.S_mo_316715.branch t)ᶜ) :
    OMA.S_mo_316715.euler b (1 / 2) = OMA.S_mo_316715.euler b 0 + 1 ∧
      ¬ ∀ i, b (1 / 2) i = b 0 i := by
  have hA : χ (OMA.S_mo_316715.fixed ∩ OMA.S_mo_316715.moving (1 / 2)) = 7 := by
    rw [inter_half, h1]
    exact_mod_cast card_S1
  have hB : χ (OMA.S_mo_316715.fixed ∩ OMA.S_mo_316715.moving 0) = 6 := by
    rw [inter_zero, h1]
    exact_mod_cast card_S0
  have e1 : OMA.S_mo_316715.euler b (1 / 2) = OMA.S_mo_316715.euler b 0 + 1 := by
    have a1 := h3 (1 / 2)
    have a2 := h3 0
    have a3 := h4 (1 / 2)
    have a4 := h4 0
    have a5 := h5 (1 / 2)
    have a6 := h5 0
    have a7 := h2 (1 / 2)
    have a8 := h2 0
    linarith
  refine ⟨e1, fun hall => ?_⟩
  have e2 : OMA.S_mo_316715.euler b (1 / 2) = OMA.S_mo_316715.euler b 0 := by
    simp only [OMA.S_mo_316715.euler, hall]
  linarith

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_316715.main :=
  ⟨fun p i j k hi hj hk => Sol.no_triple p i j k hi hj hk, Sol.norm0, Sol.norm_half,
    fun χ b h1 h2 h3 h4 h5 => Sol.chi_part χ b h1 h2 h3 h4 h5⟩
