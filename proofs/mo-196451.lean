import OMAStatements.S_mo_196451

namespace Sol

/-- Every `H i` with `i ≤ n` is a subsingleton with point `z i`. -/
theorem allz (n : Nat) (H E : Nat → Type)
    (z : ∀ i, H i) (zr : ∀ i, E i)
    (pull : ∀ i, H i → H (i+1)) (edge : ∀ i, H (i+1) → E i)
    (h0 : ∀ v : H 0, v = z 0)
    (hE : ∀ i, i < n → ∀ e, e = zr i)
    (hp : ∀ i, i < n → pull i (z i) = z (i+1))
    (hx : ∀ i, i < n → ∀ v, edge i v = zr i → ∃ u, pull i u = v) :
    ∀ i, i ≤ n → ∀ v : H i, v = z i := by
  intro i
  induction i with
  | zero => intro _ v; exact h0 v
  | succ m ih =>
    intro hm v
    have hlt : m < n := Nat.lt_of_succ_le hm
    obtain ⟨u, hu⟩ := hx m hlt v (hE m hlt _)
    have hu' : u = z m := ih (Nat.le_of_lt hlt) u
    subst hu'
    rw [← hu, hp m hlt]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_196451.main := by
  intro n H E z zr pull edge h0 hE hp hx A k V G modπ restrict delta j zeroG hj hd hr hs
  have hH := Sol.allz n H E z zr pull edge h0 hE hp hx n (Nat.le_refl n)
  have hG : ∀ v : G, v = zeroG := fun v =>
    hj v zeroG ((hH (j v)).trans (hH (j zeroG)).symm)
  refine ⟨hG, fun t => restrict (Classical.choose (hs t)), fun a => ?_, fun s t hst => ?_,
    fun v => ?_⟩
  · exact (hr (Classical.choose (hs (modπ a))) a).2 (Classical.choose_spec (hs (modπ a)))
  · exact (Classical.choose_spec (hs s)).symm.trans
      (((hr (Classical.choose (hs s)) (Classical.choose (hs t))).1 hst).trans
        (Classical.choose_spec (hs t)))
  · obtain ⟨a, ha⟩ := (hd v).1 (hG _)
    exact ⟨modπ a,
      ((hr (Classical.choose (hs (modπ a))) a).2 (Classical.choose_spec (hs (modπ a)))).trans ha⟩
