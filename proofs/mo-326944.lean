import OMAStatements.S_mo_326944

namespace Sol

open OMA.S_mo_326944

def cOne : Circle := ⟨1, 0, by norm_num⟩
def cNeg : Circle := ⟨-1, 0, by norm_num⟩

theorem circ_ext : ∀ {a b : Circle}, a.c = b.c → a.s = b.s → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

theorem cOne_ne_cNeg : cOne ≠ cNeg := by
  intro h
  have h1 : cOne.c = cNeg.c := congrArg Circle.c h
  have h2 : (1 : ℝ) = -1 := h1
  norm_num at h2

theorem circle_cases (a : Circle) (hs : a.s = 0) : a = cOne ∨ a = cNeg := by
  have hu := a.unit
  rw [hs] at hu
  have h : (a.c - 1) * (a.c + 1) = 0 := by linear_combination hu
  rcases mul_eq_zero.mp h with h1 | h1
  · left
    exact circ_ext (show a.c = (1 : ℝ) by linarith) (show a.s = (0 : ℝ) from hs)
  · right
    exact circ_ext (show a.c = (-1 : ℝ) by linarith) (show a.s = (0 : ℝ) from hs)

theorem crit_cases (x y t : Circle) (h : critical (x, y, t)) :
    (x = cOne ∧ y = cNeg ∧ t = cOne) ∨ (x = cNeg ∧ y = cOne ∧ t = cOne) ∨
    (x = cNeg ∧ y = cNeg ∧ t = cOne) ∨ (x = cOne ∧ y = cNeg ∧ t = cNeg) ∨
    (x = cNeg ∧ y = cOne ∧ t = cNeg) ∨ (x = cNeg ∧ y = cNeg ∧ t = cNeg) := by
  unfold critical at h
  rcases h with ⟨_, h1, h2⟩ | ⟨hnc, h1, h2, h3⟩
  · exfalso
    have e1 : t.c = 0 := h1
    have e2 : t.s = 0 := h2
    have hu := t.unit
    rw [e1, e2] at hu
    norm_num at hu
  · have e1 : x.s * t.c = 0 := h1
    have e2 : y.s * t.c = 0 := h2
    have e3 : t.s = 0 := h3
    have hnc' : ¬ (x.c = 1 ∧ y.c = 1) := hnc
    have htc : t.c ≠ 0 := by
      intro h0
      have hu := t.unit
      rw [h0, e3] at hu
      norm_num at hu
    have hxs : x.s = 0 := (mul_eq_zero.mp e1).resolve_right htc
    have hys : y.s = 0 := (mul_eq_zero.mp e2).resolve_right htc
    rcases circle_cases x hxs with rfl | rfl <;> rcases circle_cases y hys with rfl | rfl <;>
      rcases circle_cases t e3 with rfl | rfl
    all_goals first
      | (simp; done)
      | (exfalso; exact hnc' ⟨rfl, rfl⟩)

theorem nc1 : negCount 1 = 0 := by
  show (if (1 : ℝ) < 0 then 1 else 0) = 0
  exact if_neg (by norm_num)

theorem ncm : negCount (-1) = 1 := by
  show (if (-1 : ℝ) < 0 then 1 else 0) = 1
  exact if_pos (by norm_num)

theorem i1 : index (cOne, cNeg, cOne) = 2 := by
  show negCount ((1 : ℝ) * 1) + negCount ((-1 : ℝ) * 1) + negCount (-(1 : ℝ)) = 2
  norm_num [nc1, ncm]

theorem i2 : index (cNeg, cOne, cOne) = 2 := by
  show negCount ((-1 : ℝ) * 1) + negCount ((1 : ℝ) * 1) + negCount (-(1 : ℝ)) = 2
  norm_num [nc1, ncm]

theorem i3 : index (cNeg, cNeg, cOne) = 3 := by
  show negCount ((-1 : ℝ) * 1) + negCount ((-1 : ℝ) * 1) + negCount (-(1 : ℝ)) = 3
  norm_num [nc1, ncm]

theorem i4 : index (cOne, cNeg, cNeg) = 1 := by
  show negCount ((1 : ℝ) * -1) + negCount ((-1 : ℝ) * -1) + negCount (-(-1 : ℝ)) = 1
  norm_num [nc1, ncm]

theorem i5 : index (cNeg, cOne, cNeg) = 1 := by
  show negCount ((-1 : ℝ) * -1) + negCount ((1 : ℝ) * -1) + negCount (-(-1 : ℝ)) = 1
  norm_num [nc1, ncm]

theorem i6 : index (cNeg, cNeg, cNeg) = 0 := by
  show negCount ((-1 : ℝ) * -1) + negCount ((-1 : ℝ) * -1) + negCount (-(-1 : ℝ)) = 0
  norm_num [nc1, ncm]

theorem crit_of (x y t : Circle) (hx : x.s = 0) (hy : y.s = 0) (ht : t.s = 0)
    (hnc : ¬ (x.c = 1 ∧ y.c = 1)) : critical (x, y, t) := by
  refine Or.inr ⟨hnc, ?_, ?_, ht⟩
  · show x.s * t.c = 0
    rw [hx, zero_mul]
  · show y.s * t.c = 0
    rw [hy, zero_mul]

theorem cNeg_c : cNeg.c ≠ 1 := by
  show (-1 : ℝ) ≠ 1
  norm_num

theorem c1 : critical (cOne, cNeg, cOne) :=
  crit_of _ _ _ rfl rfl rfl (fun h => cNeg_c h.2)
theorem c2 : critical (cNeg, cOne, cOne) :=
  crit_of _ _ _ rfl rfl rfl (fun h => cNeg_c h.1)
theorem c3 : critical (cNeg, cNeg, cOne) :=
  crit_of _ _ _ rfl rfl rfl (fun h => cNeg_c h.1)
theorem c4 : critical (cOne, cNeg, cNeg) :=
  crit_of _ _ _ rfl rfl rfl (fun h => cNeg_c h.2)
theorem c5 : critical (cNeg, cOne, cNeg) :=
  crit_of _ _ _ rfl rfl rfl (fun h => cNeg_c h.1)
theorem c6 : critical (cNeg, cNeg, cNeg) :=
  crit_of _ _ _ rfl rfl rfl (fun h => cNeg_c h.1)

theorem atIndex0 : atIndex 0 = {(cNeg, cNeg, cNeg)} := by
  ext ⟨x, y, t⟩
  rw [Set.mem_singleton_iff]
  constructor
  · intro hm
    have hm' : critical (x, y, t) ∧ index (x, y, t) = 0 := hm
    obtain ⟨hc, hi⟩ := hm'
    rcases crit_cases x y t hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [i1] at hi; omega
    · rw [i2] at hi; omega
    · rw [i3] at hi; omega
    · rw [i4] at hi; omega
    · rw [i5] at hi; omega
    · rfl
  · intro h
    rw [h]
    exact (show critical (cNeg, cNeg, cNeg) ∧ index (cNeg, cNeg, cNeg) = 0 from ⟨c6, i6⟩)

theorem atIndex1 : atIndex 1 = {(cOne, cNeg, cNeg), (cNeg, cOne, cNeg)} := by
  ext ⟨x, y, t⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    have hm' : critical (x, y, t) ∧ index (x, y, t) = 1 := hm
    obtain ⟨hc, hi⟩ := hm'
    rcases crit_cases x y t hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [i1] at hi; omega
    · rw [i2] at hi; omega
    · rw [i3] at hi; omega
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [i6] at hi; omega
  · rintro (h | h)
    · rw [h]
      exact (show critical (cOne, cNeg, cNeg) ∧ index (cOne, cNeg, cNeg) = 1 from ⟨c4, i4⟩)
    · rw [h]
      exact (show critical (cNeg, cOne, cNeg) ∧ index (cNeg, cOne, cNeg) = 1 from ⟨c5, i5⟩)

theorem atIndex2 : atIndex 2 = {(cOne, cNeg, cOne), (cNeg, cOne, cOne)} := by
  ext ⟨x, y, t⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    have hm' : critical (x, y, t) ∧ index (x, y, t) = 2 := hm
    obtain ⟨hc, hi⟩ := hm'
    rcases crit_cases x y t hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [i3] at hi; omega
    · rw [i4] at hi; omega
    · rw [i5] at hi; omega
    · rw [i6] at hi; omega
  · rintro (h | h)
    · rw [h]
      exact (show critical (cOne, cNeg, cOne) ∧ index (cOne, cNeg, cOne) = 2 from ⟨c1, i1⟩)
    · rw [h]
      exact (show critical (cNeg, cOne, cOne) ∧ index (cNeg, cOne, cOne) = 2 from ⟨c2, i2⟩)

theorem atIndex3 : atIndex 3 = {(cNeg, cNeg, cOne)} := by
  ext ⟨x, y, t⟩
  rw [Set.mem_singleton_iff]
  constructor
  · intro hm
    have hm' : critical (x, y, t) ∧ index (x, y, t) = 3 := hm
    obtain ⟨hc, hi⟩ := hm'
    rcases crit_cases x y t hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [i1] at hi; omega
    · rw [i2] at hi; omega
    · rfl
    · rw [i4] at hi; omega
    · rw [i5] at hi; omega
    · rw [i6] at hi; omega
  · intro h
    rw [h]
    exact (show critical (cNeg, cNeg, cOne) ∧ index (cNeg, cNeg, cOne) = 3 from ⟨c3, i3⟩)

theorem n0 : (atIndex 0).ncard = 1 := by
  rw [atIndex0, Set.ncard_singleton]

theorem n1 : (atIndex 1).ncard = 2 := by
  rw [atIndex1, Set.ncard_pair (fun h => cOne_ne_cNeg (congrArg Prod.fst h))]

theorem n2 : (atIndex 2).ncard = 2 := by
  rw [atIndex2, Set.ncard_pair (fun h => cOne_ne_cNeg (congrArg Prod.fst h))]

theorem n3 : (atIndex 3).ncard = 1 := by
  rw [atIndex3, Set.ncard_singleton]

theorem part1 : ∀ p, critical p → ¬central p ∧
    (p.1.c * p.2.2.c) * (p.2.1.c * p.2.2.c) * (-p.2.2.c) ≠ 0 := by
  rintro ⟨x, y, t⟩ hc
  have hx : x.c = 1 ∨ x.c = -1 := by
    rcases crit_cases x y t hc with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ |
      ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  have hy : y.c = 1 ∨ y.c = -1 := by
    rcases crit_cases x y t hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  have ht : t.c = 1 ∨ t.c = -1 := by
    rcases crit_cases x y t hc with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  have hxy : ¬ (x.c = 1 ∧ y.c = 1) := by
    rcases crit_cases x y t hc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    all_goals first | exact fun h => cNeg_c h.2 | exact fun h => cNeg_c h.1
  refine ⟨hxy, ?_⟩
  show (x.c * t.c) * (y.c * t.c) * (-t.c) ≠ 0
  have hx0 : x.c ≠ 0 := by rcases hx with h | h <;> rw [h] <;> norm_num
  have hy0 : y.c ≠ 0 := by rcases hy with h | h <;> rw [h] <;> norm_num
  have ht0 : t.c ≠ 0 := by rcases ht with h | h <;> rw [h] <;> norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx0 ht0) (mul_ne_zero hy0 ht0)) (neg_ne_zero.mpr ht0)

theorem triple_ext {u v : Forms} (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) (h3 : u.2.2 = v.2.2) :
    u = v :=
  Prod.ext h1 (Prod.ext h2 h3)

theorem obs : obstruction := by
  intro A B _ f g m₂ m₃ U W hg0 hsurj hinj hm2 hm3
  obtain ⟨a, ha⟩ := hsurj (1, 0, 0) (triple_ext rfl rfl rfl)
  obtain ⟨b, hb⟩ := hsurj (0, 1, 0) (triple_ext rfl rfl rfl)
  have haa : m₂ a a = 0 := by
    apply hinj _ (0, 0, -(U a a).2.2)
    have H := hm2 a a
    rw [ha] at H
    have H1 := congrArg (fun v => v.1) H
    have H2 := congrArg (fun v => v.2.1) H
    have H3 := congrArg (fun v => v.2.2) H
    simp only [Prod.fst_add, Prod.snd_add, d, wedge] at H1 H2 H3
    apply triple_ext <;> simp only [d] <;> linarith
  have hab : m₂ a b = 0 := by
    apply hinj _ (0, 0, 1 - (U a b).2.2)
    have H := hm2 a b
    rw [ha, hb] at H
    have H1 := congrArg (fun v => v.1) H
    have H2 := congrArg (fun v => v.2.1) H
    have H3 := congrArg (fun v => v.2.2) H
    simp only [Prod.fst_add, Prod.snd_add, d, wedge] at H1 H2 H3
    apply triple_ext <;> simp only [d] <;> linarith
  have hU : (U a b).2.2 = 1 := by
    have H := hm2 a b
    rw [ha, hb, hab, hg0] at H
    have H1 := congrArg (fun v => v.1) H
    simp only [Prod.fst_add, Prod.fst_zero, d, wedge] at H1
    linarith
  refine ⟨a, b, fun h0 => ?_⟩
  have H := hm3 a a b haa hab
  rw [h0, hg0, ha, hb] at H
  have H2 := congrArg (fun v => v.2.1) H
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, d, wedge] at H2
  linarith

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_326944.main := by
  refine ⟨Sol.part1, Sol.n0, Sol.n1, Sol.n2, Sol.n3, ?_, Sol.obs⟩
  intro r s t h0 h1 h2
  rw [Sol.n0] at h0
  rw [Sol.n1] at h1
  rw [Sol.n2] at h2
  omega
