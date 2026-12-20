import OMAStatements.S_mo_407141
import Mathlib.Data.Real.Archimedean

open Filter Topology

namespace Sol

theorem doubling {V X Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup X] [AddCommGroup Y] (q : V →+ Y) (r : ℝ)
    (hinj : Set.InjOn q (Metric.ball 0 (2 * r))) (h : X →+ Y)
    (hW : ∀ x, ∃ v : V, ‖v‖ < r ∧ q v = h x) :
    ∀ k : ℕ, ∀ (x : X) (v : V), ‖v‖ < r → q v = h x → (2:ℝ) ^ k * ‖v‖ < r := by
  intro k
  induction k with
  | zero =>
    intro x v hv _
    simpa using hv
  | succ k ih =>
    intro x v hv hqv
    obtain ⟨w, hw, hqw⟩ := hW (x + x)
    have h1 : v + v ∈ Metric.ball (0 : V) (2 * r) := by
      rw [mem_ball_zero_iff]
      calc ‖v + v‖ ≤ ‖v‖ + ‖v‖ := norm_add_le v v
        _ < 2 * r := by linarith
    have h2 : w ∈ Metric.ball (0 : V) (2 * r) := by
      rw [mem_ball_zero_iff]
      have hr : 0 < r := lt_of_le_of_lt (norm_nonneg v) hv
      linarith
    have h3 : q (v + v) = q w := by
      rw [map_add, hqv, hqw, map_add]
    have hvw : v + v = w := hinj h1 h2 h3
    have h4 := ih (x + x) w hw hqw
    have hn : ‖w‖ = 2 * ‖v‖ := by
      rw [← hvw, ← two_smul ℝ v, norm_smul, Real.norm_two]
    rw [hn] at h4
    have he : (2:ℝ) ^ (k + 1) * ‖v‖ = 2 ^ k * (2 * ‖v‖) := by ring
    rw [he]
    exact h4

theorem small_hom_zero {V X Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup X] [AddCommGroup Y] (q : V →+ Y) (r : ℝ)
    (hinj : Set.InjOn q (Metric.ball 0 (2 * r))) (h : X →+ Y)
    (hW : ∀ x, ∃ v : V, ‖v‖ < r ∧ q v = h x) : h = 0 := by
  ext x
  obtain ⟨v, hv, hqv⟩ := hW x
  have hall : ∀ k : ℕ, (2:ℝ) ^ k * ‖v‖ < r := fun k => doubling q r hinj h hW k x v hv hqv
  have hv0 : ‖v‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / ‖v‖) (by norm_num : (1:ℝ) < 2)
    rw [div_lt_iff₀ hpos] at hk
    linarith [hall k]
  rw [norm_eq_zero] at hv0
  rw [AddMonoidHom.zero_apply, ← hqv, hv0, map_zero]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_407141.main := by
  intro V X Y S _ _ _ _ _ _ _ _ _ q r hr hopen hinj f hf
  have hWo : IsOpen (q '' Metric.ball 0 r) := hopen _ Metric.isOpen_ball
  have h0 : (0 : Y) ∈ q '' Metric.ball 0 r := ⟨0, Metric.mem_ball_self hr, map_zero q⟩
  have hloc : ∀ s0 : S, ∀ᶠ s in 𝓝 s0, f s = f s0 := by
    intro s0
    have hc2 : Continuous (fun p : S × X => f s0 p.2) := by
      have hpair : Continuous (fun p : S × X => ((s0, p.2) : S × X)) :=
        continuous_const.prodMk continuous_snd
      have hcomp := hf.comp hpair
      exact hcomp
    have hcont : Continuous (fun p : S × X => f p.1 p.2 - f s0 p.2) := hf.sub hc2
    have hev : ∀ᶠ s in 𝓝 s0, ∀ x ∈ (Set.univ : Set X),
        f s x - f s0 x ∈ q '' Metric.ball 0 r := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      have hx : (fun p : S × X => f p.1 p.2 - f s0 p.2) (s0, x) ∈ q '' Metric.ball 0 r := by
        show f s0 x - f s0 x ∈ q '' Metric.ball 0 r
        rw [sub_self]
        exact h0
      exact hcont.continuousAt.preimage_mem_nhds (hWo.mem_nhds hx)
    filter_upwards [hev] with s hs
    have hz : f s - f s0 = 0 := by
      apply Sol.small_hom_zero q r hinj (f s - f s0)
      intro x
      obtain ⟨v, hv, hqv⟩ := hs x (Set.mem_univ x)
      refine ⟨v, mem_ball_zero_iff.mp hv, ?_⟩
      rw [hqv, AddMonoidHom.sub_apply]
    exact sub_eq_zero.mp hz
  have hlc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr hloc
  exact ⟨hlc, fun _ s t => hlc.apply_eq_of_preconnectedSpace s t⟩
