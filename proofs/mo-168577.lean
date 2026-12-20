import OMAStatements.S_mo_168577
import Mathlib

namespace Sol

open OMA.S_mo_168577

theorem per (F : ℚ → ℂ) (h1 : ∀ x, F (x + 1) = F x) (x y : ℚ) (hy : y = x + 1) :
    F y = F x := by
  subst hy; exact h1 x

theorem t2 (F : ℚ → ℂ) (h4 : ∀ x, F (x/2) + F ((x+1)/2) + F (2*x) = -2 * F x)
    (x y z w : ℚ) (hy : y = x/2) (hz : z = (x+1)/2) (hw : w = 2*x) :
    F y + F z + F w = -2 * F x := by
  subst hy hz hw; exact h4 x

theorem gam (F : ℚ → ℂ)
    (h3 : ∀ (a b c d : ℤ), a*d - b*c = 1 → 11 ∣ c →
        ∀ x y : ℚ, c*x + d ≠ 0 → c*y + d ≠ 0 →
        F ((a*x+b)/(c*x+d)) - F ((a*y+b)/(c*y+d)) = F x - F y)
    (a b c d : ℤ) (hdet : a*d - b*c = 1) (hc : 11 ∣ c) (x y x' y' : ℚ)
    (hx : c*x + d ≠ 0) (hy : c*y + d ≠ 0)
    (hx' : x' = (a*x+b)/(c*x+d)) (hy' : y' = (a*y+b)/(c*y+d)) :
    F x' - F y' = F x - F y := by
  subst hx' hy'; exact h3 a b c d hdet hc x y hx hy

theorem re_conj (F : ℚ → ℂ) (h2 : ∀ x, F (-x) = star (F x)) (x y : ℚ) (hy : y = -x) :
    (F y).re = (F x).re := by
  subst hy
  have := congrArg Complex.re (h2 x)
  rw [Complex.star_def, Complex.conj_re] at this
  exact this

theorem analytic_part (F : ℚ → ℂ)
    (h1 : ∀ x, F (x + 1) = F x)
    (h2 : ∀ x, F (-x) = star (F x))
    (h3 : ∀ (a b c d : ℤ), a*d - b*c = 1 → 11 ∣ c →
        ∀ x y : ℚ, c*x + d ≠ 0 → c*y + d ≠ 0 →
        F ((a*x+b)/(c*x+d)) - F ((a*y+b)/(c*y+d)) = F x - F y)
    (h4 : ∀ x, F (x/2) + F ((x+1)/2) + F (2*x) = -2 * F x) :
    (F 0).im = 0 ∧ second F + third F = -5 * F 0 ∧ (F (-1/3)).re = -3/2 * (F 0).re := by
  have he1 : F (1/2) = F (-1/2) := per F h1 (-1/2) (1/2) (by norm_num)
  have he2 : F 0 + F (1/2) + F 0 = -2 * F 0 :=
    t2 F h4 0 0 (1/2) 0 (by norm_num) (by norm_num) (by norm_num)
  have he3 : F (1/4) + F (3/4) + F 1 = -2 * F (1/2) :=
    t2 F h4 (1/2) (1/4) (3/4) 1 (by norm_num) (by norm_num) (by norm_num)
  have he4 : F (3/4) = F (-1/4) := per F h1 (-1/4) (3/4) (by norm_num)
  have he5 : F 1 = F 0 := per F h1 0 1 (by norm_num)
  have he6 : F 0 - F (-1/4) = F (1/3) - F 0 :=
    gam F h3 (-3) 1 11 (-4) (by norm_num) (dvd_refl _) (1/3) 0 0 (-1/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 : (F (-1/4)).re = (F (1/4)).re := re_conj F h2 (1/4) (-1/4) (by norm_num)
  have hr2 : (F (-1/3)).re = (F (1/3)).re := re_conj F h2 (1/3) (-1/3) (by norm_num)
  have hi0 : (F 0).im = 0 := by
    have := congrArg Complex.im (h2 0)
    rw [neg_zero, Complex.star_def, Complex.conj_im] at this
    linarith
  have h14 : F (1/4) + F (-1/4) = 7 * F 0 := by
    linear_combination he3 - he4 - he5 - 2 * he2
  have h13 : F (1/3) = 2 * F 0 - F (-1/4) := by
    linear_combination -he6
  refine ⟨hi0, ?_, ?_⟩
  · show (F (-1/3) - F 0) + (F (-1/2) - F (-1/3)) = -5 * F 0
    linear_combination he2 - he1
  · have a1 := congrArg Complex.re h14
    have a2 := congrArg Complex.re h13
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat] at a1 a2
    rw [hr2]
    linarith

theorem lattice_part (u v : ℂ) (P Q f0 : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hf0 : 0 < f0)
    (hre : u.re + v.re = -5 * f0) (him : u.im + v.im = 0)
    (hL : periodLattice u v P Q)
    (hdet : u.re * v.im - u.im * v.re < 0) :
    f0 = P / 5 ∧ u.im = -Q ∧ v.im = Q := by
  obtain ⟨m1, n1, hu1, hu2⟩ := (hL u.re u.im).mp ⟨1, 0, by simp, by simp⟩
  obtain ⟨m2, n2, hv1, hv2⟩ := (hL v.re v.im).mp ⟨0, 1, by simp, by simp⟩
  obtain ⟨a, b, ha1, ha2⟩ := (hL P 0).mpr ⟨1, 0, by simp, by simp⟩
  obtain ⟨c, e, hc1, hc2⟩ := (hL (P/2) Q).mpr ⟨0, 1, by simp, by simp⟩
  have hQne : Q ≠ 0 := hQ.ne'
  have hPne : P ≠ 0 := hP.ne'
  have hn : (n1 : ℝ) + n2 = 0 := by
    have h : ((n1 : ℝ) + n2) * Q = 0 := by
      linear_combination -hu2 - hv2 + him
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hQne
  have hce : ((c : ℝ) - e) * n1 = 1 := by
    have h : (((c : ℝ) - e) * n1 - 1) * Q = 0 := by
      linear_combination -hc2 - (c : ℝ) * hu2 - (e : ℝ) * hv2 - (e : ℝ) * Q * hn
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h hQne
  have hceZ : (c - e) * n1 = 1 := by exact_mod_cast hce
  have hn1 : n1 = 1 ∨ n1 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hceZ with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hn1ne : (n1 : ℝ) ≠ 0 := by
    rcases hn1 with h | h <;> simp [h]
  have hab : (a : ℝ) - b = 0 := by
    have h : (((a : ℝ) - b) * n1) * Q = 0 := by
      linear_combination -ha2 - (a : ℝ) * hu2 - (b : ℝ) * hv2 - (b : ℝ) * Q * hn
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hn1ne
    · exact absurd h hQne
  have hsumre : u.re + v.re = ((m1 : ℝ) + m2) * P := by
    linear_combination hu1 + hv1 + (P / 2) * hn
  have hak : (a : ℝ) * ((m1 : ℝ) + m2) = 1 := by
    have h : ((a : ℝ) * ((m1 : ℝ) + m2) - 1) * P = 0 := by
      linear_combination -ha1 + v.re * hab - (a : ℝ) * hsumre
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd h hPne
  have hakZ : a * (m1 + m2) = 1 := by exact_mod_cast hak
  have hk : m1 + m2 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hakZ with ⟨_, h⟩ | ⟨_, h⟩
    · exfalso
      have h' : ((m1 : ℝ) + m2) = 1 := by exact_mod_cast h
      rw [h'] at hsumre
      linarith
    · exact h
  have hk' : ((m1 : ℝ) + m2) = -1 := by exact_mod_cast hk
  rw [hk'] at hsumre
  have hf : f0 = P / 5 := by linarith
  have hdet' : u.re * v.im - u.im * v.re = 5 * f0 * u.im := by
    linear_combination u.re * him - u.im * hre
  have hneg : u.im < 0 := by
    rw [hdet'] at hdet
    by_contra h
    push_neg at h
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 5 * f0) h
    linarith
  rcases hn1 with h | h
  · exfalso
    rw [h] at hu2
    push_cast at hu2
    linarith
  · rw [h] at hu2
    push_cast at hu2
    refine ⟨hf, by linarith, by linarith⟩

theorem nval (P Q r i t : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : r * Q + P * i = t * (P * Q)) :
    r / P + i / Q = t := by
  rw [div_add_div _ _ hP hQ, div_eq_iff (mul_ne_zero hP hQ)]
  exact h

theorem solve (F : ℚ → ℂ) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hF0 : 0 < (F 0).re)
    (h1 : ∀ x, F (x + 1) = F x)
    (h2 : ∀ x, F (-x) = star (F x))
    (h3 : ∀ (a b c d : ℤ), a*d - b*c = 1 → 11 ∣ c →
        ∀ x y : ℚ, c*x + d ≠ 0 → c*y + d ≠ 0 →
        F ((a*x+b)/(c*x+d)) - F ((a*y+b)/(c*y+d)) = F x - F y)
    (h4 : ∀ x, F (x/2) + F ((x+1)/2) + F (2*x) = -2 * F x)
    (hL : periodLattice (second F) (third F) P Q)
    (hdet : (second F).re * (third F).im - (second F).im * (third F).re < 0) :
    (F 0).re = P/5 ∧ (F 0).im = 0 ∧
      (second F).re = -P/2 ∧ (second F).im = -Q ∧
      (third F).re = -P/2 ∧ (third F).im = Q ∧
      normalized P Q (F 0) = 1/5 ∧
      normalized P Q (second F) = -3/2 ∧
      normalized P Q (third F) = 1/2 := by
  obtain ⟨hi0, hsum, hre13⟩ := analytic_part F h1 h2 h3 h4
  have hre : (second F).re + (third F).re = -5 * (F 0).re := by
    have := congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have him : (second F).im + (third F).im = 0 := by
    have := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat] at this
    rw [hi0] at this
    linarith
  obtain ⟨hf, hui, hvi⟩ :=
    lattice_part (second F) (third F) P Q (F 0).re hP hQ hF0 hre him hL hdet
  have hur : (second F).re = -P/2 := by
    have : (second F).re = (F (-1/3)).re - (F 0).re := Complex.sub_re _ _
    rw [this, hre13, hf]; ring
  have hvr : (third F).re = -P/2 := by linarith
  have hPne : P ≠ 0 := hP.ne'
  have hQne : Q ≠ 0 := hQ.ne'
  refine ⟨hf, hi0, hur, hui, hvr, hvi, ?_, ?_, ?_⟩
  · show (F 0).re / P + (F 0).im / Q = 1/5
    exact nval P Q _ _ _ hPne hQne (by rw [hf, hi0]; ring)
  · show (second F).re / P + (second F).im / Q = -3/2
    exact nval P Q _ _ _ hPne hQne (by rw [hur, hui]; ring)
  · show (third F).re / P + (third F).im / Q = 1/2
    exact nval P Q _ _ _ hPne hQne (by rw [hvr, hvi]; ring)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_168577.main := by
  intro F P Q hP hQ hF0 h1 h2 h3 h4 hL hdet
  exact Sol.solve F P Q hP hQ hF0 h1 h2 h3 h4 hL hdet
