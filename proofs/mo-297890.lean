import OMAStatements.S_mo_297890
import Mathlib

open Filter Topology

namespace Sol

theorem cost_eq (ε a : ℝ) :
    OMA.S_mo_297890.cost ε a = if |a| ≤ 1 + ε then ((a ^ 2 : ℝ) : WithTop ℝ) else ⊤ := by
  simp only [OMA.S_mo_297890.cost, OMA.S_mo_297890.path, mul_one]

theorem eventually_one_add_lt (e : ℕ → ℝ) (he0 : Tendsto e atTop (𝓝 0)) {m : ℝ}
    (hm : 1 < m) : ∀ᶠ n in atTop, 1 + e n < m := by
  have h2 : Tendsto (fun n => 1 + e n) atTop (𝓝 (1 + 0)) := he0.const_add 1
  rw [add_zero] at h2
  exact h2.eventually (eventually_lt_nhds hm)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  refine ⟨?_, ?_⟩
  · intro a t
    have h := hasDerivAt_const_mul (x := t) a
    exact h
  · intro e he he0 a
    refine ⟨?_, ?_⟩
    · intro u hu c hc
      rw [Sol.cost_eq] at hc
      by_cases ha : |a| ≤ 1
      · have ha' : |a| ≤ 1 + 0 := by linarith
        rw [if_pos ha'] at hc
        have hc' : c < a ^ 2 := WithTop.coe_lt_coe.mp hc
        have hsq : Tendsto (fun n => u n ^ 2) atTop (𝓝 (a ^ 2)) := hu.pow 2
        filter_upwards [hsq.eventually (eventually_gt_nhds hc')] with n hn
        rw [Sol.cost_eq]
        split_ifs
        · exact WithTop.coe_lt_coe.mpr hn
        · exact WithTop.coe_lt_top c
      · push_neg at ha
        have h1 : Tendsto (fun n => |u n|) atTop (𝓝 |a|) := hu.abs
        obtain ⟨m, hm1, hm2⟩ := exists_between ha
        filter_upwards [Sol.eventually_one_add_lt e he0 hm1,
          h1.eventually (eventually_gt_nhds hm2)] with n hn1 hn2
        have hn : ¬ |u n| ≤ 1 + e n := by linarith
        rw [Sol.cost_eq, if_neg hn]
        exact WithTop.coe_lt_top c
    · refine ⟨fun _ => a, tendsto_const_nhds, ?_⟩
      by_cases ha : |a| ≤ 1
      · filter_upwards with n
        have hn := he n
        have h1 : |a| ≤ 1 + e n := by linarith
        have h2 : |a| ≤ 1 + 0 := by linarith
        rw [Sol.cost_eq, Sol.cost_eq, if_pos h1, if_pos h2]
      · push_neg at ha
        filter_upwards [Sol.eventually_one_add_lt e he0 ha] with n hn
        have h1 : ¬ |a| ≤ 1 + e n := by linarith
        have h2 : ¬ |a| ≤ 1 + 0 := by linarith
        rw [Sol.cost_eq, Sol.cost_eq, if_neg h1, if_neg h2]
