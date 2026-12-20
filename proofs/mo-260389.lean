import OMAStatements.S_mo_260389
import Mathlib

namespace Sol

open OMA.S_mo_260389

noncomputable def rr (p : Plane) : ℂ := p.1 - starRingEnd ℂ p.2

noncomputable def ss (z : ℂ) : Plane := (z / 2, -(starRingEnd ℂ z) / 2)

noncomputable def HH (x : ℝ × Plane) : Plane :=
  ((1 - (x.1 : ℂ)) * x.2.1 + (x.1 : ℂ) * (ss (rr x.2)).1,
    (1 - (x.1 : ℂ)) * x.2.2 + (x.1 : ℂ) * (ss (rr x.2)).2)

noncomputable def JJ (x : ℝ × ℂ) : ℂ :=
  Complex.exp (((Real.pi * x.1 : ℝ) : ℂ) * Complex.I) * x.2

theorem part1 (q : Space) : q ∈ Set.range cover ↔ q.1 * q.2.1 = q.2.2 ^ 2 := by
  constructor
  · rintro ⟨p, rfl⟩
    simp only [cover]
    ring
  · intro h
    obtain ⟨a, b, c⟩ := q
    simp only at h
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by norm_num)
    by_cases hu0 : u = 0
    · have ha : a = 0 := by
        rw [← hu, hu0, zero_pow two_ne_zero]
      have hc : c = 0 := by
        have h2 : c ^ 2 = 0 := by
          rw [← h, ha, zero_mul]
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by norm_num)
      subst ha
      subst hc
      subst hv
      refine ⟨(0, v), ?_⟩
      simp [cover]
    · subst hu
      have e1 : (c / u) ^ 2 = b := by
        rw [div_pow, ← h]
        exact mul_div_cancel_left₀ b (pow_ne_zero 2 hu0)
      have e2 : u * (c / u) = c := by
        field_simp
      refine ⟨(u, c / u), ?_⟩
      simp only [cover, e1, e2]

theorem part2 (p q : Plane) : cover p = cover q ↔ p = q ∨ p = -q := by
  obtain ⟨u, v⟩ := p
  obtain ⟨x, y⟩ := q
  simp only [cover, Prod.mk.injEq, Prod.neg_mk]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : u = x ∨ u = -x := sq_eq_sq_iff_eq_or_eq_neg.mp h1
    have hv : v = y ∨ v = -y := sq_eq_sq_iff_eq_or_eq_neg.mp h2
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · rw [hu, hv] at h3
      have hxy : x * y = 0 := by linear_combination (-1 / 2 : ℂ) * h3
      rcases mul_eq_zero.mp hxy with hx | hy
      · exact Or.inr ⟨by rw [hu, hx, neg_zero], hv⟩
      · exact Or.inl ⟨hu, by rw [hv, hy, neg_zero]⟩
    · rw [hu, hv] at h3
      have hxy : x * y = 0 := by linear_combination (-1 / 2 : ℂ) * h3
      rcases mul_eq_zero.mp hxy with hx | hy
      · exact Or.inl ⟨by rw [hu, hx, neg_zero], hv⟩
      · exact Or.inr ⟨hu, by rw [hv, hy, neg_zero]⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · rw [hu, hv]
      exact ⟨rfl, rfl, rfl⟩
    · rw [hu, hv]
      exact ⟨by ring, by ring, by ring⟩

theorem part3 (p : Plane) (hp : p ≠ 0) (ξ : Space) (h : conormal p ξ) : disc ξ = 0 := by
  obtain ⟨u, v⟩ := p
  obtain ⟨a, b, c⟩ := ξ
  simp only [conormal] at h
  obtain ⟨h1, h2⟩ := h
  simp only [disc]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hp
      simp [hu, hv]
    rw [hu] at h1 h2
    have hc : c = 0 := by
      have h3 : c * v = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_right hv
    have hb : b = 0 := by
      have h3 : b * v = 0 := by linear_combination h2 / 2
      exact (mul_eq_zero.mp h3).resolve_right hv
    rw [hb, hc]
    ring
  · by_cases hv : v = 0
    · rw [hv] at h1 h2
      have ha : a = 0 := by
        have h3 : a * u = 0 := by linear_combination h1 / 2
        exact (mul_eq_zero.mp h3).resolve_right hu
      have hc : c = 0 := by
        have h3 : c * u = 0 := by linear_combination h2
        exact (mul_eq_zero.mp h3).resolve_right hu
      rw [ha, hc]
      ring
    · have huv : u * v ≠ 0 := mul_ne_zero hu hv
      have key : (4 * a * b - c ^ 2) * (u * v) = 0 := by
        linear_combination (2 * b * v) * h1 - (c * v) * h2
      exact (mul_eq_zero.mp key).resolve_right huv

theorem disc_dc : disc dc ≠ 0 := by
  norm_num [disc, dc]

theorem rr_cont : Continuous rr := by
  unfold rr
  exact continuous_fst.sub (Complex.continuous_conj.comp continuous_snd)

theorem ss_cont : Continuous ss := by
  unfold ss
  exact (continuous_id.div_const 2).prodMk (Complex.continuous_conj.neg.div_const 2)

theorem HH_cont : Continuous HH := by
  have ht : Continuous (fun x : ℝ × Plane => ((x.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hsr : Continuous (fun x : ℝ × Plane => ss (rr x.2)) :=
    ss_cont.comp (rr_cont.comp continuous_snd)
  unfold HH
  exact Continuous.prodMk
    (((continuous_const.sub ht).mul continuous_snd.fst).add (ht.mul hsr.fst))
    (((continuous_const.sub ht).mul continuous_snd.snd).add (ht.mul hsr.snd))

theorem JJ_cont : Continuous JJ := by
  unfold JJ
  have h1 : Continuous (fun x : ℝ × ℂ => (((Real.pi * x.1 : ℝ) : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul continuous_const
  exact (Complex.continuous_exp.comp h1).mul continuous_snd

theorem rr_ss (z : ℂ) : rr (ss z) = z := by
  apply Complex.ext <;>
  simp only [rr, ss, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

theorem ss_neg (z : ℂ) : ss (-z) = -ss z := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
  simp only [ss, Prod.fst_neg, Prod.snd_neg, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

theorem rr_neg (p : Plane) : rr (-p) = -rr p := by
  apply Complex.ext <;>
  simp only [rr, Prod.fst_neg, Prod.snd_neg, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im] <;> ring

theorem inside_ss (z : ℂ) : inside (ss z) := by
  simp only [inside, ss, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem rr_HH (t : ℝ) (p : Plane) : rr (HH (t, p)) = rr p := by
  apply Complex.ext <;>
  simp only [rr, HH, ss, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

theorem HH_neg (t : ℝ) (p : Plane) : HH (t, -p) = -HH (t, p) := by
  simp only [HH, rr_neg, ss_neg, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

theorem normSq_rr_le (q : Plane) : Complex.normSq (rr q) ≤ 2 * size q := by
  simp only [size, rr, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  nlinarith [sq_nonneg (q.1.re + q.2.re), sq_nonneg (q.1.im - q.2.im)]

theorem size_le (p : Plane) (hp : inside p) : size p ≤ Complex.normSq (rr p) := by
  simp only [inside, Complex.mul_re] at hp
  simp only [size, rr, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  nlinarith [hp]

theorem inside_HH (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : Plane) (hp : inside p) :
    inside (HH (t, p)) := by
  obtain ⟨ht0, ht1⟩ := ht
  simp only [inside, Complex.mul_re] at hp
  simp only [inside, rr, HH, ss, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  have e1 : 0 ≤ (1 - t) ^ 2 * (-(p.1.re * p.2.re - p.1.im * p.2.im)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have e2 : 0 ≤ (t * (1 - t)) * ((p.1.re ^ 2 + p.1.im ^ 2 + p.2.re ^ 2 + p.2.im ^ 2) / 2 -
      (p.1.re * p.2.re - p.1.im * p.2.im)) :=
    mul_nonneg (mul_nonneg ht0 (by linarith))
      (by nlinarith [sq_nonneg (p.1.re - p.2.re), sq_nonneg (p.1.im + p.2.im), hp])
  have e3 : 0 ≤ t ^ 2 * ((p.1.re - p.2.re) ^ 2 + (p.1.im + p.2.im) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith [e1, e2, e3]

theorem JJ_props (z : ℂ) : JJ (0, z) = z ∧ JJ (1, z) = -z ∧ ∀ t, ‖JJ (t, z)‖ = ‖z‖ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [JJ]
  · simp [JJ, Complex.exp_pi_mul_I]
  · intro t
    simp only [JJ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_260389.main := by
  refine ⟨Sol.part1, Sol.part2, fun p hp ξ h => Sol.part3 p hp ξ h, Sol.disc_dc,
    Sol.rr, Sol.ss, Sol.HH, Sol.JJ, Sol.rr_cont, Sol.ss_cont, Sol.HH_cont, Sol.JJ_cont,
    ?_, ?_, ?_, Sol.JJ_props⟩
  · intro z
    exact ⟨Sol.inside_ss z, Sol.rr_ss z, Sol.ss_neg z⟩
  · intro p
    refine ⟨Sol.rr_neg p, ?_, ?_⟩
    · simp [Sol.HH]
    · simp [Sol.HH]
  · intro t ht p hp
    refine ⟨Sol.inside_HH t ht p hp, Sol.HH_neg t p, Sol.rr_HH t p, Sol.size_le p hp, ?_⟩
    rw [← Sol.rr_HH t p]
    exact Sol.normSq_rr_le _
