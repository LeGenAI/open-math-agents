import OMAStatements.S_mo_392364
import Mathlib

namespace Sol

/-- Indicator of the zero-weight vertices. -/
noncomputable def zind {ι : Type} (w : ι → ℝ) (i : ι) : ℝ := if w i = 0 then 1 else 0

/-- Mass on the zero-weight vertices. -/
noncomputable def zmass {ι : Type} [Fintype ι] (w x : ι → ℝ) : ℝ := ∑ i, zind w i * x i

/-- Straight-line homotopy to the normalised zero-weight part. -/
noncomputable def retr {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ℝ × (ι → ℝ)) : ι → ℝ :=
  fun i => (1 - p.1) * p.2 i + p.1 * (zind w i * p.2 i / zmass w p.2)

theorem retr_apply {ι : Type} [Fintype ι] (w : ι → ℝ) (t : ℝ) (x : ι → ℝ) (i : ι) :
    retr w (t, x) i = (1 - t) * x i + t * (zind w i * x i / zmass w x) := rfl

theorem zind_nonneg {ι : Type} (w : ι → ℝ) (i : ι) : 0 ≤ zind w i := by
  unfold zind
  split_ifs <;> norm_num

theorem w_zind {ι : Type} (w : ι → ℝ) (i : ι) : w i * zind w i = 0 := by
  unfold zind
  split_ifs with h
  · simp [h]
  · simp

theorem zmass_cont {ι : Type} [Fintype ι] (w : ι → ℝ) :
    Continuous (fun y : ℝ × (ι → ℝ) => zmass w y.2) := by
  show Continuous (fun y : ℝ × (ι → ℝ) => ∑ i, zind w i * y.2 i)
  exact continuous_finsetSum _
    (fun i _ => continuous_const.mul ((continuous_apply i).comp continuous_snd))

theorem retr_continuousOn {ι : Type} [Fintype ι] (w : ι → ℝ) (S : Set (ℝ × (ι → ℝ)))
    (hS : ∀ p ∈ S, zmass w p.2 ≠ 0) : ContinuousOn (retr w) S := by
  apply continuousOn_pi.2
  intro i
  have hA : Continuous (fun y : ℝ × (ι → ℝ) => zmass w y.2) := zmass_cont w
  have hxi : Continuous (fun y : ℝ × (ι → ℝ) => y.2 i) :=
    (continuous_apply i).comp continuous_snd
  have h1 : Continuous (fun y : ℝ × (ι → ℝ) => (1 - y.1) * y.2 i) :=
    (continuous_const.sub continuous_fst).mul hxi
  have h3 : Continuous (fun y : ℝ × (ι → ℝ) => zind w i * y.2 i) :=
    continuous_const.mul hxi
  have h4 : ContinuousOn (fun y : ℝ × (ι → ℝ) => zind w i * y.2 i / zmass w y.2) S :=
    h3.continuousOn.div hA.continuousOn hS
  have h5 : ContinuousOn (fun y : ℝ × (ι → ℝ) =>
      (1 - y.1) * y.2 i + y.1 * (zind w i * y.2 i / zmass w y.2)) S :=
    h1.continuousOn.add (continuous_fst.continuousOn.mul h4)
  exact h5

theorem exists_pos_lb {ι : Type} [Fintype ι] (w : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, 0 < w i → c ≤ w i := by
  classical
  by_cases hS : (Finset.univ.filter (fun i => 0 < w i)).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ w hS
    refine ⟨w j, (Finset.mem_filter.mp hj).2, ?_⟩
    intro i hi
    exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · refine ⟨1, one_pos, ?_⟩
    intro i hi
    exact (hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).elim

theorem zmass_bound {ι : Type} [Fintype ι] (w x : ι → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, 0 < w i → c ≤ w i) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) :
    c * (1 - zmass w x) ≤ OMA.S_mo_392364.height w x := by
  have e1 : ∑ i, (1 - zind w i) * x i = 1 - zmass w x := by
    unfold zmass
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hx1]
  rw [← e1, Finset.mul_sum]
  unfold OMA.S_mo_392364.height
  apply Finset.sum_le_sum
  intro i _
  unfold zind
  by_cases h : w i = 0
  · rw [if_pos h, h]
    simp
  · rw [if_neg h, sub_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (hc i (lt_of_le_of_ne (hw i) (Ne.symm h))) (hx0 i)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_392364.main := by
  intro ι _ K w hK hw
  obtain ⟨c, hc0, hc⟩ := Sol.exists_pos_lb w
  refine ⟨c / 2, by positivity, ?_⟩
  intro e he0 hec
  have hpos : ∀ x, OMA.S_mo_392364.low K w e x → 0 < Sol.zmass w x := by
    intro x hx
    have hb := Sol.zmass_bound w x c hw hc hx.1.1 hx.1.2.1
    have hh : OMA.S_mo_392364.height w x < e := hx.2
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hneg)]
  refine ⟨Sol.retr w, ?_, ?_, ?_, ?_⟩
  · exact Sol.retr_continuousOn w {p | OMA.S_mo_392364.low K w e p.2}
      (fun p hp => (hpos p.2 hp).ne')
  · intro x hx
    constructor
    · funext i
      rw [Sol.retr_apply]
      ring
    · unfold OMA.S_mo_392364.height
      apply Finset.sum_eq_zero
      intro i _
      rw [Sol.retr_apply]
      have hz := Sol.w_zind w i
      calc w i * ((1 - 1) * x i + 1 * (Sol.zind w i * x i / Sol.zmass w x))
          = (w i * Sol.zind w i) * x i / Sol.zmass w x := by ring
        _ = 0 := by rw [hz, zero_mul, zero_div]
  · intro x hx t ht
    have hA := hpos x hx
    obtain ⟨⟨hx0, hx1, hxK⟩, hxe⟩ := hx
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      rw [Sol.retr_apply]
      have h1 : 0 ≤ (1 - t) * x i := mul_nonneg (by linarith [ht.2]) (hx0 i)
      have h2 : 0 ≤ t * (Sol.zind w i * x i / Sol.zmass w x) :=
        mul_nonneg ht.1 (div_nonneg (mul_nonneg (Sol.zind_nonneg w i) (hx0 i)) hA.le)
      linarith
    · have hsum : ∑ i, Sol.retr w (t, x) i
          = ∑ i, ((1 - t) * x i + t / Sol.zmass w x * (Sol.zind w i * x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Sol.retr_apply]
        ring
      rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1]
      show (1 - t) * 1 + t / Sol.zmass w x * Sol.zmass w x = 1
      rw [div_mul_cancel₀ t hA.ne']
      ring
    · apply hK _ hxK
      intro i hi
      have hi' : 0 < Sol.retr w (t, x) i := hi
      show 0 < x i
      by_contra hxi
      have hx0' : x i = 0 := le_antisymm (not_lt.mp hxi) (hx0 i)
      rw [Sol.retr_apply, hx0'] at hi'
      simp at hi'
    · have hh : OMA.S_mo_392364.height w (Sol.retr w (t, x))
          = (1 - t) * OMA.S_mo_392364.height w x := by
        unfold OMA.S_mo_392364.height
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Sol.retr_apply]
        have hz := Sol.w_zind w i
        calc w i * ((1 - t) * x i + t * (Sol.zind w i * x i / Sol.zmass w x))
            = (1 - t) * (w i * x i) + t * ((w i * Sol.zind w i) * x i / Sol.zmass w x) := by
              ring
          _ = (1 - t) * (w i * x i) := by rw [hz, zero_mul, zero_div, mul_zero, add_zero]
      have hnn : 0 ≤ OMA.S_mo_392364.height w x :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx0 i))
      show OMA.S_mo_392364.height w (Sol.retr w (t, x)) < e
      rw [hh]
      nlinarith [mul_nonneg ht.1 hnn]
  · intro x hx hh0 t
    obtain ⟨hx0, hx1, _⟩ := hx
    have hh0' : ∑ i, w i * x i = 0 := hh0
    have hterm : ∀ i, w i * x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (hx0 j))).mp hh0' i
        (Finset.mem_univ i)
    have hzx : ∀ i, Sol.zind w i * x i = x i := by
      intro i
      unfold Sol.zind
      by_cases h : w i = 0
      · rw [if_pos h, one_mul]
      · rw [if_neg h, zero_mul]
        rcases mul_eq_zero.mp (hterm i) with h' | h'
        · exact absurd h' h
        · exact h'.symm
    have hA1 : Sol.zmass w x = 1 := by
      unfold Sol.zmass
      simp only [hzx]
      exact hx1
    funext i
    rw [Sol.retr_apply, hzx i, hA1]
    ring
