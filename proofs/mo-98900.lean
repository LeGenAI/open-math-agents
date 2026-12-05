import OMAStatements.S_mo_98900

-- Problem: Deriving the Riemann non-trivial zeros from $\zeta_{H}(s,a) + \zeta_{H}(s,1-a)$
-- Upstream: formal-conjectures statements/mo-98900.lean:0 (declaration OMA.S_mo_98900.main)
-- Credit: @LeGenAI
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! The condition on `a` is invariant under `a ↦ 1 - a` (the two Hurwitz zeta values are only
swapped), but the proposed list contains `1 / 3` and not `2 / 3`. Instantiating the statement at
both shifts therefore gives a contradiction; nothing about the zeta function is used. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98900.main) := by
  intro h
  have h1 := h (1 / 3) (by norm_num) (by norm_num)
  have h2 := h (2 / 3) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at h1
  rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num] at h2
  have hP := h1.2 (Or.inr (Or.inl rfl))
  have h23 := h2.1 fun s hs1 hs2 => by rw [add_comm]; exact hP s hs1 hs2
  norm_num at h23
