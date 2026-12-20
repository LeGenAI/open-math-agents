import OMAStatements.S_mo_82224

namespace Sol
open OMA.S_mo_82224

theorem card_first {K : Type} [Field K] (a : K) :
    Nat.card {q : K × K // q.1 = a * q.2 ^ 2} = Nat.card K :=
  Nat.card_congr
    { toFun := fun q => q.1.2
      invFun := fun z => ⟨(a * z ^ 2, z), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
      right_inv := fun _ => rfl }

theorem card_zero_sq {K : Type} [Field K] :
    Nat.card {z : K // (0 : K) * z ^ 2 = 0} = Nat.card K :=
  Nat.card_congr (Equiv.subtypeUnivEquiv (fun z => zero_mul (z ^ 2)))

theorem card_unit_true {K : Type} [Field K] :
    Nat.card {_pt : Unit // (0 : K) = 0} = 1 :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))).trans Nat.card_unique

theorem card_empty_one {K : Type} [Field K] :
    Nat.card {_pt : Unit // (1 : K) = 0} = 0 := by
  haveI : IsEmpty {_pt : Unit // (1 : K) = 0} := ⟨fun x => one_ne_zero x.2⟩
  exact Nat.card_of_isEmpty

theorem card_one_sq {K : Type} [Field K] :
    Nat.card {z : K // (1 : K) * z ^ 2 = 0} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, by simp⟩, fun ⟨z, hz⟩ => Subtype.ext ?_⟩
  simpa using hz

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_82224.main := by
  intro p hp
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine ⟨⟨hpC, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z
    constructor
    · intro h
      calc x * (p * y) = p * (x * y) := by ring
        _ = p * z ^ 2 := by rw [h]
    · intro h
      have h' : (p : ℂ) * (x * y) = p * z ^ 2 := by
        rw [← h]
        ring
      exact mul_left_cancel₀ hpC h'
  · unfold OMA.S_mo_82224.hasSingularity
    rintro ⟨x, y, z, hne, -, hy, hx, hz⟩
    have h2p : (2 : ℂ) * p ≠ 0 := mul_ne_zero two_ne_zero hpC
    have hz0 : z = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h h2p
      · exact h
    rcases hne with h | h | h
    · exact h hx
    · exact h hy
    · exact h hz0
  · unfold OMA.S_mo_82224.hasSingularity
    exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by ring, rfl, rfl, by ring⟩
  · intro r _ K _ _ _ hK
    have hp0 : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
    have c1 : Nat.card (OMA.S_mo_82224.points K 1) = OMA.S_mo_82224.poleSum p 1 r := by
      unfold OMA.S_mo_82224.points OMA.S_mo_82224.poleSum
      rw [Nat.card_sum, Nat.card_sum, Sol.card_first, hK, Sol.card_one_sq, Sol.card_empty_one]
      ring
    have c2 : Nat.card (OMA.S_mo_82224.points K p) = OMA.S_mo_82224.poleSum p 2 r := by
      rw [hp0]
      unfold OMA.S_mo_82224.points OMA.S_mo_82224.poleSum
      rw [Nat.card_sum, Nat.card_sum, Sol.card_first, Sol.card_zero_sq, hK, Sol.card_unit_true]
      ring
    refine ⟨c1, c2, ?_, by rw [hp0]⟩
    unfold OMA.S_mo_82224.poleSum
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    rw [one_pow]
    generalize p ^ r = t at hpos ⊢
    omega
