import OMAStatements.S_mo_456726
import Mathlib.Tactic

namespace Sol

theorem t_bound {N T : Nat} (f : Fin 4 → Nat) (hT : T ≤ f 0 + f 1 + f 2 + f 3)
    (hf : ∀ i, f i + 2 ≤ N) : T + 8 ≤ 4 * N := by
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  intro A X add van jet N r t u H1 H2 H3 H4 H5 H6 H7 H8 H9 Y
  refine ⟨?_, ?_⟩
  · intro x x' y y' hx hx' hy hy' hadd
    have hyv : ∀ i, van i y := hy
    have hyv' : ∀ i, van i y' := hy'
    by_cases hne : y = y'
    · subst hne
      exact ⟨H1 x x' y hadd, rfl⟩
    · exfalso
      have hm1 : y ∈ [y', y, x, x'] := by simp
      have hm2 : y' ∈ [y', y, x, x'] := by simp
      have hu : ∀ i, u [y', y, x, x'] i + 2 ≤ N := fun i =>
        H8 [y', y, x, x'] i y y' hm1 hm2 hne (hyv i) (hyv' i)
      have e7 := Sol.t_bound (u [y', y, x, x']) (H7 [y', y, x, x']) hu
      have e6 := H6 [y', y, x, x']
      have e5 := H5 x x' y y' hadd
      have a1 := H3 y [x, x']
      have a2 := H4 x [x'] hx
      have a3 := H4 x' [] hx'
      omega
  · intro x y hx hy hjet
    have hyv : ∀ i, van i y := hy
    have hu : ∀ i, u [y, x] i + 2 ≤ N := fun i =>
      H9 [y, x] i x y (by simp) (by simp) hx (hyv i) (hjet i)
    have e7 := Sol.t_bound (u [y, x]) (H7 [y, x]) hu
    have e6 := H6 [y, x]
    have a1 := H3 y [x]
    have a2 := H4 x [] hx
    omega
