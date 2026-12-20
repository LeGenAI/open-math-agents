import OMAStatements.S_mo_124197

namespace Sol

open OMA.S_mo_124197

/-- Rearranging a product of five factors with an associative commutative operation. -/
theorem rearr {α : Type} (m : α → α → α)
    (hA : ∀ u v w, m (m u v) w = m u (m v w)) (hC : ∀ u v, m u v = m v u)
    (x1 x2 x3 x4 x5 : α) :
    m (m (m x1 x2) (m x3 x4)) x5 = m (m (m x2 x4) x5) (m x1 x3) := by
  have h1 : m (m x1 x2) (m x3 x4) = m (m x1 x3) (m x2 x4) := by
    rw [hA x1 x2 (m x3 x4), ← hA x2 x3 x4, hC x2 x3, hA x3 x2 x4, ← hA x1 x3 (m x2 x4)]
  rw [h1, hA (m x1 x3) (m x2 x4) x5, hC (m x1 x3) (m (m x2 x4) x5)]

/-- Product of two pushforwards to `y` as one pushforward from `yab` (projection formula
and base change on the square `y, ya, yb, yab`). -/
theorem step_pair (C : Calc) (X1 : C.D ya) (X2 : C.D yb) :
    C.mul (C.down y ya rfl X1) (C.down y yb rfl X2) =
      C.down y yab rfl (C.mul (C.up ya yab rfl X1) (C.up yb yab rfl X2)) := by
  rw [C.proj (i := y) (j := ya) (ij := rfl) X1 (C.down y yb rfl X2)]
  rw [C.base (i := y) (j := yb) (k := ya) (l := yab) (ij := rfl) (ik := rfl)
    rfl rfl rfl rfl X2]
  rw [C.comm X1 (C.down ya yab rfl (C.up yb yab rfl X2))]
  rw [C.proj (i := ya) (j := yab) (ij := rfl) (C.up yb yab rfl X2) X1]
  rw [C.push (i := y) (j := ya) (k := yab) (ij := rfl) (jk := rfl) rfl]
  rw [C.comm (C.up yb yab rfl X2) (C.up ya yab rfl X1)]

/-- Pulling the product back to `yc` (base change on the square `y, yab, yc, full`). -/
theorem step_up (C : Calc) (X1 : C.D ya) (X2 : C.D yb) :
    C.up y yc rfl (C.mul (C.down y ya rfl X1) (C.down y yb rfl X2)) =
      C.down yc full rfl (C.mul (C.up ya full rfl X1) (C.up yb full rfl X2)) := by
  rw [step_pair C X1 X2]
  rw [C.base (i := y) (j := yab) (k := yc) (l := full) (ij := rfl) (ik := rfl)
    rfl rfl rfl rfl (C.mul (C.up ya yab rfl X1) (C.up yb yab rfl X2))]
  rw [C.tensor (i := yab) (j := full) (ij := rfl) (C.up ya yab rfl X1) (C.up yb yab rfl X2)]
  rw [C.pull (i := ya) (j := yab) (k := full) (ij := rfl) (jk := rfl) rfl X1]
  rw [C.pull (i := yb) (j := yab) (k := full) (ij := rfl) (jk := rfl) rfl X2]

theorem main_proof (C : Calc) (Q₁ : C.D ya) (Q₂ : C.D yb) (P : C.D yc)
    (A : C.D a) (B : C.D b) :
    C.down c yc rfl (C.mul (C.up y yc rfl (C.mul
      (C.down y ya rfl (C.mul (C.up a ya rfl A) Q₁))
      (C.down y yb rfl (C.mul (C.up b yb rfl B) Q₂)))) P) =
    C.down c abc rfl (C.mul (kernel C Q₁ Q₂ P)
      (C.mul (C.up a abc rfl A) (C.up b abc rfl B))) := by
  rw [step_up C (C.mul (C.up a ya rfl A) Q₁) (C.mul (C.up b yb rfl B) Q₂)]
  rw [C.proj (i := yc) (j := full) (ij := rfl) _ P]
  rw [C.push (i := c) (j := yc) (k := full) (ij := rfl) (jk := rfl) rfl]
  unfold kernel
  rw [C.proj (i := abc) (j := full) (ij := rfl) _
    (C.mul (C.up a abc rfl A) (C.up b abc rfl B))]
  rw [C.push (i := c) (j := abc) (k := full) (ij := rfl) (jk := rfl) rfl]
  rw [C.tensor (i := abc) (j := full) (ij := rfl) (C.up a abc rfl A) (C.up b abc rfl B)]
  rw [C.pull (i := a) (j := abc) (k := full) (ij := rfl) (jk := rfl) rfl A]
  rw [C.pull (i := b) (j := abc) (k := full) (ij := rfl) (jk := rfl) rfl B]
  rw [C.tensor (i := ya) (j := full) (ij := rfl) (C.up a ya rfl A) Q₁]
  rw [C.tensor (i := yb) (j := full) (ij := rfl) (C.up b yb rfl B) Q₂]
  rw [C.pull (i := a) (j := ya) (k := full) (ij := rfl) (jk := rfl) rfl A]
  rw [C.pull (i := b) (j := yb) (k := full) (ij := rfl) (jk := rfl) rfl B]
  exact congrArg (C.down c full rfl)
    (rearr (@Calc.mul C full) (fun u v w => C.assoc u v w) (fun u v => C.comm u v)
      (C.up a full rfl A) (C.up ya full rfl Q₁) (C.up b full rfl B)
      (C.up yb full rfl Q₂) (C.up yc full rfl P))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  intro C Q₁ Q₂ P A B
  exact Sol.main_proof C Q₁ Q₂ P A B
