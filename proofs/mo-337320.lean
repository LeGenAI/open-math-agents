import OMAStatements.S_mo_337320

namespace Sol
open OMA.S_mo_337320

theorem alt_succ (b : Nat → Nat) (n : Nat) :
    alt b (n+1) = (b (n+1) : Int) - alt b n := rfl

theorem alt_zero (b : Nat → Nat) : alt b 0 = (b 0 : Int) := rfl

theorem alt_eq (c b r : Nat → Nat) (h : cellular c b r) :
    ∀ n, alt b n = alt c n - (r (n+1) : Int) := by
  intro n
  induction n with
  | zero =>
    have h0 := h.2 0
    have hr := h.1
    rw [alt_zero, alt_zero]
    omega
  | succ n ih =>
    have h1 := h.2 (n+1)
    rw [alt_succ b n, alt_succ c n]
    omega

theorem part1 (c b b' r r' : Nat → Nat) (h : cellular c b r) (h' : cellular c b' r')
    (i : Nat) : alt b (i+1) + alt b' i ≤ (c (i+1) : Int) := by
  have e1 := alt_eq c b r h (i+1)
  have e2 := alt_eq c b' r' h' i
  have e3 := alt_succ c i
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_337320.main := by
  refine ⟨Sol.part1, ?_⟩
  intro c b₂ b₃ r₂ r₃ h2 h3 e20 e21 e22 e23 e30 e31 e32 e33
  have key : OMA.S_mo_337320.alt b₃ 3 + OMA.S_mo_337320.alt b₂ 2 ≤ (c 3 : Int) :=
    Sol.part1 c b₃ b₂ r₃ r₂ h3 h2 2
  have a3 : OMA.S_mo_337320.alt b₃ 3
      = (b₃ 3 : Int) - ((b₃ 2 : Int) - ((b₃ 1 : Int) - (b₃ 0 : Int))) := rfl
  have a2 : OMA.S_mo_337320.alt b₂ 2 = (b₂ 2 : Int) - ((b₂ 1 : Int) - (b₂ 0 : Int)) := rfl
  rw [a3, a2] at key
  omega
