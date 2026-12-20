import OMAStatements.S_mo_214827

namespace Sol

open OMA.S_mo_214827

/-- The two affine charts of the incidence scheme. -/
theorem part1 (R : Type) [CommRing R] (u v t s r : R) :
    (incidence u v t 1 s ↔ t = u*s ∧ v = (u*s-2)*s) ∧
    (incidence u v t r 1 ↔ t = v*r+2 ∧ u = (v*r+2)*r) := by
  unfold incidence
  constructor
  · constructor
    · rintro ⟨_, h2, h3⟩
      exact ⟨by linear_combination h2, by linear_combination h3 + s * h2⟩
    · rintro ⟨h1, h2⟩
      subst h1
      subst h2
      exact ⟨by ring, by ring, by ring⟩
  · constructor
    · rintro ⟨_, h2, h3⟩
      exact ⟨by linear_combination -h3, by linear_combination -h2 - r * h3⟩
    · rintro ⟨h1, h2⟩
      subst h1
      subst h2
      exact ⟨by ring, by ring, by ring⟩

/-- Sections over the cover by `D(t)` and `D(t-2)`, and the determinant criterion. -/
theorem part2 (R : Type) [CommRing R] (u v t h : R) (h2 : 2*h = 1) (huv : u*v = t*(t-2)) :
    (t*h + (t-2)*(-h) = 1) ∧
    (∀ k, t*k = 1 → incidence u v t (u*k) 1) ∧
    (∀ k, (t-2)*k = 1 → incidence u v t 1 (v*k)) ∧
    (∀ a b c d, incidence u v t a b → incidence u v t c d → a*d = b*c) := by
  refine ⟨by linear_combination h2, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨huv, by linear_combination u * hk, by linear_combination k * huv + (t-2) * hk⟩
  · intro k hk
    exact ⟨huv, by linear_combination -k * huv - t * hk, by linear_combination -v * hk⟩
  · rintro a b c d ⟨_, i2, i3⟩ ⟨_, j2, j3⟩
    linear_combination (-(a*d-b*c)) * h2 + h*d*i2 - h*b*j2 + h*a*j3 - h*c*i3

/-- A single monomial lies in the sum of the two subrings. -/
theorem mono_mem (R : Type) [CommRing R] (A B : Subring R) (u s r : R) (hu : u ∈ A)
    (hs : s ∈ A) (hr : r ∈ B) (huB : u ∈ B) (hsr : s * r = 1) (z : ℤ) (i j k : ℕ) :
    ∃ x ∈ A, ∃ y ∈ B, (z : R) * u^i * s^j * r^k = x - y := by
  rcases le_or_gt k j with hkj | hjk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    refine ⟨(z : R) * u^i * s^m,
      mul_mem (mul_mem (intCast_mem A z) (pow_mem hu i)) (pow_mem hs m), 0, zero_mem B, ?_⟩
    calc (z : R) * u^i * s^(k+m) * r^k = (z : R) * u^i * s^m * (s*r)^k := by ring
      _ = (z : R) * u^i * s^m - 0 := by rw [hsr, one_pow, mul_one, sub_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    refine ⟨0, zero_mem A, -((z : R) * u^i * r^m),
      neg_mem (mul_mem (mul_mem (intCast_mem B z) (pow_mem huB i)) (pow_mem hr m)), ?_⟩
    calc (z : R) * u^i * s^j * r^(j+m) = (z : R) * u^i * r^m * (s*r)^j := by ring
      _ = 0 - -((z : R) * u^i * r^m) := by rw [hsr, one_pow, mul_one, zero_sub, neg_neg]

/-- Surjectivity of the Čech difference map on the overlap. -/
theorem part3 (R : Type) [CommRing R] (u v t s r : R) (hinc : incidence u v t 1 s)
    (hsr : s*r = 1) (c : ℕ × ℕ × ℕ →₀ ℤ) :
    ∃ x ∈ Subring.closure ({u,s} : Set R),
      ∃ y ∈ Subring.closure ({v,r} : Set R), chart u s r c = x-y := by
  obtain ⟨_, h2, h3⟩ := hinc
  have hu : u = v*r*r + r + r := by
    linear_combination (-u - (t-2)*r) * hsr - r * h2 - r^2 * h3
  have hvB : v ∈ Subring.closure ({v,r} : Set R) := Subring.subset_closure (Set.mem_insert _ _)
  have hrB : r ∈ Subring.closure ({v,r} : Set R) :=
    Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have huA : u ∈ Subring.closure ({u,s} : Set R) := Subring.subset_closure (Set.mem_insert _ _)
  have hsA : s ∈ Subring.closure ({u,s} : Set R) :=
    Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have huB : u ∈ Subring.closure ({v,r} : Set R) := by
    rw [hu]
    exact add_mem (add_mem (mul_mem (mul_mem hvB hrB) hrB) hrB) hrB
  unfold chart Finsupp.sum
  refine Finset.sum_induction _
    (fun z => ∃ x ∈ Subring.closure ({u,s} : Set R),
      ∃ y ∈ Subring.closure ({v,r} : Set R), z = x - y) ?_ ?_ ?_
  · rintro a b ⟨x1, hx1, y1, hy1, rfl⟩ ⟨x2, hx2, y2, hy2, rfl⟩
    exact ⟨x1 + x2, add_mem hx1 hx2, y1 + y2, add_mem hy1 hy2, by ring⟩
  · exact ⟨0, zero_mem _, 0, zero_mem _, by ring⟩
  · intro n _
    exact mono_mem R _ _ u s r huA hsA hrB huB hsr (c n) n.1 n.2.1 n.2.2

/-- In characteristic two the whole projective line lies over the origin. -/
theorem part4 (R : Type) [CommRing R] [CharP R 2] (a b : R) : incidence 0 0 0 a b := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  exact ⟨by ring, by ring, by linear_combination b * h2⟩

theorem part5 : ∃ f : OMA.S_mo_214827.L, OMA.S_mo_214827.left f ∧ f ≠ 0 := by
  refine ⟨Finsupp.single 0 1, ?_, ?_⟩
  · intro i hi
    exact Finsupp.single_eq_of_ne (by omega)
  · exact Finsupp.single_ne_zero.mpr one_ne_zero

theorem part6 (f : OMA.S_mo_214827.L) :
    ∃ x y, OMA.S_mo_214827.left x ∧ OMA.S_mo_214827.right y ∧ x - y = f := by
  refine ⟨f.filter (fun i => 0 ≤ i), f.filter (fun i => 0 ≤ i) - f, ?_, ?_, sub_sub_cancel _ _⟩
  · intro i hi
    exact Finsupp.filter_apply_neg (fun i : ℤ => 0 ≤ i) f (not_le.mpr hi)
  · intro i hi
    rw [Finsupp.sub_apply, Finsupp.filter_apply_pos (fun i : ℤ => 0 ≤ i) f hi, sub_self]

theorem part7 (x y : OMA.S_mo_214827.L) (hx : OMA.S_mo_214827.left x)
    (hy : OMA.S_mo_214827.right y) (h : x - y = 0) : x = 0 ∧ y = 0 := by
  have hxy : x = y := sub_eq_zero.mp h
  have hx0 : x = 0 := by
    ext i
    show x i = 0
    rcases lt_or_ge i 0 with hi | hi
    · exact hx i hi
    · rw [hxy]
      exact hy i hi
  exact ⟨hx0, by rw [← hxy]; exact hx0⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  refine ⟨?_, ?_, ?_, ?_, Sol.part5, Sol.part6, ?_⟩
  · intro R _ u v t s r
    exact Sol.part1 R u v t s r
  · intro R _ u v t h h2 huv
    exact Sol.part2 R u v t h h2 huv
  · intro R _ u v t s r hinc hsr c
    exact Sol.part3 R u v t s r hinc hsr c
  · intro R _ _ a b
    exact Sol.part4 R a b
  · intro x y hx hy h
    exact Sol.part7 x y hx hy h
