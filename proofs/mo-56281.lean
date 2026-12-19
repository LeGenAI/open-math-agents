import OMAStatements.S_mo_56281

namespace Sol

open OMA.S_mo_56281

open Classical in
noncomputable def red (inst : Instance3DM) : NiceDomInstance where
  n := 1
  gens := []
  target := fun _ => if Has3DM inst then 0 else 1

theorem red_n (inst : Instance3DM) : (red inst).n = 1 := rfl

theorem red_gens (inst : Instance3DM) : (red inst).gens = [] := rfl

open Classical in
theorem red_target (inst : Instance3DM) (r : Fin (red inst).n) :
    (red inst).target r = if Has3DM inst then 0 else 1 := rfl

theorem not_mem_red_gens (inst : Instance3DM) (v : Fin (red inst).n → Int) :
    v ∉ (red inst).gens := by
  rw [red_gens]
  exact List.not_mem_nil

theorem sumFin_nil {α : Type} (l : List α) (hl : l = []) (f : Fin l.length → Int) :
    sumFin f = 0 := by
  subst hl
  rfl

theorem dominator_of_has (inst : Instance3DM) (h : Has3DM inst) :
    HasDominator (red inst).gens (red inst).target := by
  refine ⟨fun _ => 0, ⟨fun _ => 0, fun r => (sumFin_nil _ (red_gens inst) _).symm⟩, fun r => ?_⟩
  rw [red_target, if_pos h]
  exact Int.le_refl 0

theorem has_of_dominator (inst : Instance3DM)
    (h : HasDominator (red inst).gens (red inst).target) : Has3DM inst := by
  obtain ⟨y, ⟨coeff, hy⟩, hle⟩ := h
  refine Classical.byContradiction fun hn => ?_
  have hpos : 0 < (red inst).n := by
    rw [red_n]
    exact Nat.zero_lt_one
  have h1 := hle ⟨0, hpos⟩
  have h2 := hy ⟨0, hpos⟩
  rw [sumFin_nil _ (red_gens inst)] at h2
  rw [red_target, if_neg hn, h2] at h1
  omega

theorem yes_has : Has3DM witnessYes3DM := by
  refine ⟨fun t => decide (t.val < 2), ?_, ?_, ?_⟩ <;> decide

def selOf (b0 b1 b2 : Bool) : Fin witnessNo3DM.m → Bool :=
  fun t => if t.val = 0 then b0 else if t.val = 1 then b1 else b2

theorem selOf_bad : ∀ b0 b1 b2 : Bool,
    classHitCount witnessNo3DM.a (selOf b0 b1 b2) ⟨1, by decide⟩ = 1 →
    classHitCount witnessNo3DM.b (selOf b0 b1 b2) ⟨1, by decide⟩ = 1 →
    classHitCount witnessNo3DM.c (selOf b0 b1 b2) ⟨1, by decide⟩ = 1 → False := by
  decide

theorem sel_eq (sel : Fin witnessNo3DM.m → Bool) :
    sel = selOf (sel ⟨0, by decide⟩) (sel ⟨1, by decide⟩) (sel ⟨2, by decide⟩) := by
  funext t
  obtain ⟨v, hv⟩ := t
  have hv' : v < 3 := hv
  rcases v with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · exact absurd hv' (by omega)

theorem no_has : ¬ Has3DM witnessNo3DM := by
  rintro ⟨sel, ha, hb, hc⟩
  rw [sel_eq sel] at ha hb hc
  exact selOf_bad _ _ _ (ha _) (hb _) (hc _)

theorem vec1_nice : IsNiceVec promptExampleVec1 :=
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, 3, by decide⟩

theorem vec2_nice : IsNiceVec promptExampleVec2 :=
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, 1, by decide⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_56281.main := by
  refine ⟨⟨Sol.red, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Sol.vec1_nice, Sol.vec2_nice⟩
  · intro inst v hv
    exact absurd hv (Sol.not_mem_red_gens inst v)
  · intro inst v hv
    exact absurd hv (Sol.not_mem_red_gens inst v)
  · intro inst
    rw [Sol.red_n]
    omega
  · intro inst
    rw [Sol.red_gens]
    exact Nat.zero_le _
  · intro inst r
    rw [Sol.red_target]
    split
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro inst
    exact ⟨Sol.dominator_of_has inst, Sol.has_of_dominator inst⟩
  · exact ⟨Sol.yes_has, Sol.dominator_of_has _ Sol.yes_has⟩
  · exact ⟨Sol.no_has, fun h => Sol.no_has (Sol.has_of_dominator _ h)⟩
