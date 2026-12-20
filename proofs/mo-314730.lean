import OMAStatements.S_mo_314730
import Mathlib.Data.Fin.Basic

namespace Sol

open OMA.S_mo_314730

theorem rho_hyp {G : Type} [Mul G] (t : Fin 5 → G) (ρ : G → V → V)
    (hmul : ∀ a b v, ρ (a * b) v = ρ a (ρ b v)) (ht : ∀ i v, ρ (t i) v = trans i v)
    (v : V) :
    ρ (hyp t) v = trans 0 (trans 1 (trans 2 (trans 3 (trans 4
      (trans 4 (trans 3 (trans 2 (trans 1 (trans 0 v))))))))) := by
  simp only [hyp, up, down, hmul, ht]

theorem chain_e1 : trans 0 (trans 1 (trans 2 (trans 3 (trans 4
      (trans 4 (trans 3 (trans 2 (trans 1 (trans 0 ((1, 0, 0, 0) : V)))))))))) =
      ((-1, 0, 0, 0) : V) := by
  decide

theorem chain_e2 : trans 0 (trans 1 (trans 2 (trans 3 (trans 4
      (trans 4 (trans 3 (trans 2 (trans 1 (trans 0 ((0, 1, 0, 0) : V)))))))))) =
      ((0, -1, 0, 0) : V) := by
  decide

theorem chain_e3 : trans 0 (trans 1 (trans 2 (trans 3 (trans 4
      (trans 4 (trans 3 (trans 2 (trans 1 (trans 0 ((1, 1, 0, 0) : V)))))))))) =
      ((-1, -1, 0, 0) : V) := by
  decide

theorem trans_f1 : trans 0 ((1, 0, 0, 0) : V) = ((1, 0, 0, 0) : V) := by
  decide

theorem trans_f2 : trans 0 ((0, 1, 0, 0) : V) = ((1, 1, 0, 0) : V) := by
  decide

theorem hyp_comm {G : Type} [Mul G] (t : Fin 5 → G)
    (hassoc : ∀ a b c : G, (a * b) * c = a * (b * c))
    (h0 : hyp t * t 0 = t 0 * hyp t)
    (hup : ∀ i : Fin 4, t i.succ * up t = up t * t i.castSucc)
    (hdown : ∀ i : Fin 4, t i.castSucc * down t = down t * t i.succ) :
    ∀ i, hyp t * t i = t i * hyp t := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0
  · show (up t * down t) * t j.succ = t j.succ * (up t * down t)
    calc (up t * down t) * t j.succ = up t * (down t * t j.succ) := hassoc _ _ _
      _ = up t * (t j.castSucc * down t) := by rw [hdown j]
      _ = (up t * t j.castSucc) * down t := (hassoc _ _ _).symm
      _ = (t j.succ * up t) * down t := by rw [hup j]
      _ = t j.succ * (up t * down t) := hassoc _ _ _

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_314730.main := by
  intro G _ e t ρ hassoc hcent h0 hup hdown he hmul ht h g
  have hH : ∀ v, ρ h v = OMA.S_mo_314730.trans 0 (OMA.S_mo_314730.trans 1
      (OMA.S_mo_314730.trans 2 (OMA.S_mo_314730.trans 3 (OMA.S_mo_314730.trans 4
      (OMA.S_mo_314730.trans 4 (OMA.S_mo_314730.trans 3 (OMA.S_mo_314730.trans 2
      (OMA.S_mo_314730.trans 1 (OMA.S_mo_314730.trans 0 v))))))))) :=
    fun v => Sol.rho_hyp t ρ hmul ht v
  have hG : ∀ v, ρ g v = OMA.S_mo_314730.trans 0 v := fun v => ht 0 v
  have hHG : ∀ v, ρ (h * g) v = ρ h (OMA.S_mo_314730.trans 0 v) := by
    intro v
    rw [hmul, hG]
  have e1 : ρ h (1, 0, 0, 0) = (-1, 0, 0, 0) := by rw [hH]; exact Sol.chain_e1
  have e2 : ρ h (0, 1, 0, 0) = (0, -1, 0, 0) := by rw [hH]; exact Sol.chain_e2
  have e3 : ρ h (1, 1, 0, 0) = (-1, -1, 0, 0) := by rw [hH]; exact Sol.chain_e3
  have sep : ∀ x y : G, ∀ v : OMA.S_mo_314730.V, ρ x v ≠ ρ y v → x ≠ y :=
    fun x y v hv hxy => hv (by rw [hxy])
  refine ⟨sep _ _ (1, 0, 0, 0) ?_, sep _ _ (0, 1, 0, 0) ?_, sep _ _ (1, 0, 0, 0) ?_,
    sep _ _ (1, 0, 0, 0) ?_, sep _ _ (0, 1, 0, 0) ?_, sep _ _ (1, 0, 0, 0) ?_, ?_⟩
  · rw [e1, he]
    decide
  · rw [hG, Sol.trans_f2, he]
    decide
  · rw [hHG, Sol.trans_f1, e1, he]
    decide
  · rw [e1, hG, Sol.trans_f1]
    decide
  · rw [e2, hHG, Sol.trans_f2, e3]
    decide
  · rw [hG, Sol.trans_f1, hHG, Sol.trans_f1, e1]
    decide
  · intro C tw act htw hcancel hact hactmul x
    have hcomm : ∀ i, h * t i = t i * h := Sol.hyp_comm t hassoc h0 hup hdown
    have hc := hcent h hcomm
    have hx : ∀ y, act h y = y := by
      intro y
      apply htw
      apply hcancel _ _ h
      rw [hact, hc]
    have hgx : act (h * g) x = act g x := by
      rw [hactmul, hx]
    refine ⟨hx x, hgx, fun P => ?_⟩
    rw [hx x, hgx]
    generalize P x = p
    generalize P (act g x) = q
    cases p <;> cases q <;> rfl
