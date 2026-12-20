import OMAStatements.S_mo_271232

namespace Sol

open MulOpposite

theorem vec3 (u : Fin 3 → ℝ) (a b c : ℝ) (hu : u = ![a, b, c]) :
    u 0 = a ∧ u 1 = b ∧ u 2 = c := by
  subst hu
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | simp

section Alg

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

theorem smul_h (h : A) (hop : ∀ m : M, op h • m = h • m) (a : A) (X : M) :
    a • (h • X) = h • (a • X) := by
  rw [← hop X, smul_comm a (op h) X, hop]

theorem op_smul_h (h a : A) (X : M) : op a • (h • X) = h • (op a • X) :=
  (smul_comm h (op a) X).symm

theorem L_smul (h : A) (P : A → A → A) (L : A → M → M)
    (hinj : Function.Injective (fun m : M => h • m))
    (hop : ∀ m : M, op h • m = h • m)
    (hP : ∀ a b, a * b - b * a = h * P a b)
    (hL : ∀ a m, a • m - op a • m = h • L a m) (a b : A) (m : M) :
    L a (b • m) = b • L a m + P a b • m := by
  apply hinj
  show h • L a (b • m) = h • (b • L a m + P a b • m)
  rw [← hL a (b • m), smul_add h (b • L a m) (P a b • m), ← smul_h h hop b (L a m),
    ← hL a m, smul_smul h (P a b) m, ← hP a b, sub_smul (a * b) (b * a) m, mul_smul a b m,
    mul_smul b a m, smul_sub b (a • m) (op a • m), ← smul_comm b (op a) m]
  abel

theorem L_hmul (h : A) (L : A → M → M)
    (hinj : Function.Injective (fun m : M => h • m))
    (hop : ∀ m : M, op h • m = h • m)
    (hL : ∀ a m, a • m - op a • m = h • L a m) (c : A) (m : M) :
    L (h * c) m = h • L c m := by
  apply hinj
  show h • L (h * c) m = h • h • L c m
  rw [← hL (h * c) m, ← hL c m, MulOpposite.op_mul, mul_smul h c m, mul_smul (op c) (op h) m,
    hop m, op_smul_h h c m, smul_sub h (c • m) (op c • m)]

theorem L_add_left (h : A) (L : A → M → M)
    (hinj : Function.Injective (fun m : M => h • m))
    (hL : ∀ a m, a • m - op a • m = h • L a m) (a a' : A) (m : M) :
    L (a + a') m = L a m + L a' m := by
  apply hinj
  show h • L (a + a') m = h • (L a m + L a' m)
  rw [smul_add h (L a m) (L a' m), ← hL (a + a') m, ← hL a m, ← hL a' m, MulOpposite.op_add,
    add_smul a a' m, add_smul (op a) (op a') m]
  abel

theorem L_add_right (h : A) (L : A → M → M)
    (hinj : Function.Injective (fun m : M => h • m))
    (hL : ∀ a m, a • m - op a • m = h • L a m) (a : A) (m m' : M) :
    L a (m + m') = L a m + L a m' := by
  apply hinj
  show h • L a (m + m') = h • (L a m + L a m')
  rw [smul_add h (L a m) (L a m'), ← hL a (m + m'), ← hL a m, ← hL a m', smul_add a m m',
    smul_add (op a) m m']
  abel

theorem L_comm (h : A) (P : A → A → A) (L : A → M → M)
    (hinj : Function.Injective (fun m : M => h • m))
    (hop : ∀ m : M, op h • m = h • m)
    (hP : ∀ a b, a * b - b * a = h * P a b)
    (hL : ∀ a m, a • m - op a • m = h • L a m) (a b : A) (m : M) :
    L a (L b m) - L b (L a m) = L (P a b) m := by
  have hh : ∀ a b : A, h • h • L a (L b m) =
      a • (b • m - op b • m) - op a • (b • m - op b • m) := by
    intro a b
    rw [← hL a (L b m), smul_sub h (a • L b m) (op a • L b m), ← smul_h h hop a (L b m),
      ← op_smul_h h a (L b m), ← hL b m]
  apply hinj
  apply hinj
  show h • h • (L a (L b m) - L b (L a m)) = h • h • L (P a b) m
  rw [smul_sub h (L a (L b m)) (L b (L a m)), smul_sub h (h • L a (L b m)) (h • L b (L a m)),
    hh a b, hh b a, ← L_hmul h L hinj hop hL (P a b) m, ← hL (h * P a b) m, ← hP a b]
  simp only [smul_sub, sub_smul, mul_smul, MulOpposite.op_sub, MulOpposite.op_mul]
  rw [smul_comm a (op b) m, smul_comm b (op a) m]
  abel

theorem d_P (h : A) (P : A → A → A) (L : A → M → M) (d : A →+ M)
    (hinj : Function.Injective (fun m : M => h • m))
    (hP : ∀ a b, a * b - b * a = h * P a b)
    (hL : ∀ a m, a • m - op a • m = h • L a m)
    (hd : ∀ a b, d (a * b) = a • d b + op b • d a)
    (hdh : ∀ a, d (h * a) = h • d a) (a b : A) :
    d (P a b) = L a (d b) - L b (d a) := by
  apply hinj
  show h • d (P a b) = h • (L a (d b) - L b (d a))
  rw [← hdh (P a b), ← hP a b, map_sub d (a * b) (b * a), hd a b, hd b a,
    smul_sub h (L a (d b)) (L b (d a)), ← hL a (d b), ← hL b (d a)]
  abel

theorem w_L (h x y z : A) (P : A → A → A) (L : A → M → M) (d : A →+ M) (e : A →+ ℝ)
    (w : M →+ (Fin 3 → ℝ))
    (hinj : Function.Injective (fun m : M => h • m))
    (hop : ∀ m : M, op h • m = h • m)
    (hP : ∀ a b, a * b - b * a = h * P a b)
    (hL : ∀ a m, a • m - op a • m = h • L a m)
    (hw : ∀ a m, w (a • m) = e a • w m) (he : e h = 0) (hPe : ∀ a b, e (P a b) = 0)
    (hwx : w (d x) = ![1, 0, 0]) (hwy : w (d y) = ![0, 1, 0]) (hwz : w (d z) = ![0, 0, 1])
    (hspan : ∀ m : M, ∃ a b c : A, ∃ n : M, m = a • d x + b • d y + c • d z + h • n)
    (a : A) (m : M) :
    w (L a m) = w m 0 • w (L a (d x)) + w m 1 • w (L a (d y)) + w m 2 • w (L a (d z)) := by
  obtain ⟨hx0, hx1, hx2⟩ := vec3 _ 1 0 0 hwx
  obtain ⟨hy0, hy1, hy2⟩ := vec3 _ 0 1 0 hwy
  obtain ⟨hz0, hz1, hz2⟩ := vec3 _ 0 0 1 hwz
  obtain ⟨b0, b1, b2, n, rfl⟩ := hspan m
  have hs : ∀ (b : A) (m' : M), w (L a (b • m')) = e b • w (L a m') := by
    intro b m'
    rw [L_smul h P L hinj hop hP hL a b m', map_add w (b • L a m') (P a b • m'),
      hw b (L a m'), hw (P a b) m', hPe a b, zero_smul, add_zero]
  have hLm : w (L a (b0 • d x + b1 • d y + b2 • d z + h • n)) =
      e b0 • w (L a (d x)) + e b1 • w (L a (d y)) + e b2 • w (L a (d z)) := by
    rw [L_add_right h L hinj hL a (b0 • d x + b1 • d y + b2 • d z) (h • n),
      L_add_right h L hinj hL a (b0 • d x + b1 • d y) (b2 • d z),
      L_add_right h L hinj hL a (b0 • d x) (b1 • d y)]
    simp only [map_add, hs, he, zero_smul, add_zero]
  have hwm : w (b0 • d x + b1 • d y + b2 • d z + h • n) =
      e b0 • w (d x) + e b1 • w (d y) + e b2 • w (d z) := by
    simp only [map_add, hw, he, zero_smul, add_zero]
  rw [hLm, hwm]
  ext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1,
    hz2]
  ring

end Alg

set_option maxHeartbeats 4000000 in
theorem key27 (p00 p01 p02 p10 p11 p12 p20 p21 p22 q00 q01 q02 q10 q11 q12 q20 q21 q22 r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℝ)
    (c1_0_0 : q00 * p00 + q01 * p10 + q02 * p20 - (p00 * q00 + p01 * q10 + p02 * q20) = r00)
    (c1_0_1 : q00 * p01 + q01 * p11 + q02 * p21 - (p00 * q01 + p01 * q11 + p02 * q21) = r01)
    (c1_0_2 : q00 * p02 + q01 * p12 + q02 * p22 - (p00 * q02 + p01 * q12 + p02 * q22) = r02)
    (c1_1_0 : q10 * p00 + q11 * p10 + q12 * p20 - (p10 * q00 + p11 * q10 + p12 * q20) = r10)
    (c1_1_1 : q10 * p01 + q11 * p11 + q12 * p21 - (p10 * q01 + p11 * q11 + p12 * q21) = r11)
    (c1_1_2 : q10 * p02 + q11 * p12 + q12 * p22 - (p10 * q02 + p11 * q12 + p12 * q22) = r12)
    (c1_2_0 : q20 * p00 + q21 * p10 + q22 * p20 - (p20 * q00 + p21 * q10 + p22 * q20) = r20)
    (c1_2_1 : q20 * p01 + q21 * p11 + q22 * p21 - (p20 * q01 + p21 * q11 + p22 * q21) = r21)
    (c1_2_2 : q20 * p02 + q21 * p12 + q22 * p22 - (p20 * q02 + p21 * q12 + p22 * q22) = r22)
    (c2_0_0 : r00 * q00 + r01 * q10 + r02 * q20 - (q00 * r00 + q01 * r10 + q02 * r20) = p00)
    (c2_0_1 : r00 * q01 + r01 * q11 + r02 * q21 - (q00 * r01 + q01 * r11 + q02 * r21) = p01)
    (c2_0_2 : r00 * q02 + r01 * q12 + r02 * q22 - (q00 * r02 + q01 * r12 + q02 * r22) = p02)
    (c2_1_0 : r10 * q00 + r11 * q10 + r12 * q20 - (q10 * r00 + q11 * r10 + q12 * r20) = p10)
    (c2_1_1 : r10 * q01 + r11 * q11 + r12 * q21 - (q10 * r01 + q11 * r11 + q12 * r21) = p11)
    (c2_1_2 : r10 * q02 + r11 * q12 + r12 * q22 - (q10 * r02 + q11 * r12 + q12 * r22) = p12)
    (c2_2_0 : r20 * q00 + r21 * q10 + r22 * q20 - (q20 * r00 + q21 * r10 + q22 * r20) = p20)
    (c2_2_1 : r20 * q01 + r21 * q11 + r22 * q21 - (q20 * r01 + q21 * r11 + q22 * r21) = p21)
    (c2_2_2 : r20 * q02 + r21 * q12 + r22 * q22 - (q20 * r02 + q21 * r12 + q22 * r22) = p22)
    (c3_0_0 : p00 * r00 + p01 * r10 + p02 * r20 - (r00 * p00 + r01 * p10 + r02 * p20) = q00)
    (c3_0_1 : p00 * r01 + p01 * r11 + p02 * r21 - (r00 * p01 + r01 * p11 + r02 * p21) = q01)
    (c3_0_2 : p00 * r02 + p01 * r12 + p02 * r22 - (r00 * p02 + r01 * p12 + r02 * p22) = q02)
    (c3_1_0 : p10 * r00 + p11 * r10 + p12 * r20 - (r10 * p00 + r11 * p10 + r12 * p20) = q10)
    (c3_1_1 : p10 * r01 + p11 * r11 + p12 * r21 - (r10 * p01 + r11 * p11 + r12 * p21) = q11)
    (c3_1_2 : p10 * r02 + p11 * r12 + p12 * r22 - (r10 * p02 + r11 * p12 + r12 * p22) = q12)
    (c3_2_0 : p20 * r00 + p21 * r10 + p22 * r20 - (r20 * p00 + r21 * p10 + r22 * p20) = q20)
    (c3_2_1 : p20 * r01 + p21 * r11 + p22 * r21 - (r20 * p01 + r21 * p11 + r22 * p21) = q21)
    (c3_2_2 : p20 * r02 + p21 * r12 + p22 * r22 - (r20 * p02 + r21 * p12 + r22 * p22) = q22)
    (d1_0 : p10 - q00 = 0)
    (d1_1 : p11 - q01 = 0)
    (d1_2 : p12 - q02 = 1)
    (d2_0 : q20 - r10 = 1)
    (d2_1 : q21 - r11 = 0)
    (d2_2 : q22 - r12 = 0)
    (d3_0 : r00 - p20 = 0)
    (d3_1 : r01 - p21 = 1)
    (d3_2 : r02 - p22 = 0)
    : False := by
  have s_q00 : q00 = p10 - 0 := by linear_combination -d1_0
  have s_r10 : r10 = q20 - 1 := by linear_combination -d2_0
  have s_p20 : p20 = r00 - 0 := by linear_combination -d3_0
  have s_q01 : q01 = p11 - 0 := by linear_combination -d1_1
  have s_r11 : r11 = q21 - 0 := by linear_combination -d2_1
  have s_p21 : p21 = r01 - 1 := by linear_combination -d3_1
  have s_q02 : q02 = p12 - 1 := by linear_combination -d1_2
  have s_r12 : r12 = q22 - 0 := by linear_combination -d2_2
  have s_p22 : p22 = r02 - 0 := by linear_combination -d3_2
  have s_p00 : p00 = -p11 - r02 := by linear_combination -(c2_0_0 + c2_1_1 + c2_2_2) + d3_2
  have s_q11 : q11 = -p10 - q22 := by linear_combination -(c3_0_0 + c3_1_1 + c3_2_2) + d1_0
  have s_r22 : r22 = -q21 - r00 := by linear_combination -(c1_0_0 + c1_1_1 + c1_2_2) + d2_1
  subst s_q00
  subst s_r10
  subst s_p20
  subst s_q01
  subst s_r11
  subst s_p21
  subst s_q02
  subst s_r12
  subst s_p22
  subst s_p00
  subst s_q11
  subst s_r22
  have h1 : (1:ℝ) = 0 := by
    linear_combination (11*p01*q12/15 + 41*p02*p10/15 + 2*p11*p12/3 + 2*p11*q20/3 - 8*p11/15 + 2*p12*q10 + 2*p12*r02/3 + q10*r01/3 - 2*q10 + 4*q20*r02/3 - r02) * c1_2_0 + (-p12*q20/3 + 11*p12/15 - 2*q10*r20/3 - 4*q20^2/3 + 17*q20/10 + 1/10) * c3_0_2 + (-2*p10*q20/3 + 44*p10/15 - q10*q21/3 - 4*q10*r00/3 + 2*q20*q22/3 - 6*q22/5) * c3_0_0 + (p12*q10/3 - q10*q20 + 19*q10/15) * c3_0_1 + (-p01*q10/3 - 2*p02*p12/5 + 2*p02*q20/3 - 4*p02/5 - p10*r02 - 2*p11*q22/3 - 11*p12*q12/15 + p12*q21 - q12*r01/3 - 3*q12/5 - q21) * c2_2_0 + (-p02*q10/15 - p10*p12/3 - 4*p10*q20/3 - 3*p10/2 - 11*q10*q12/15 + q10*q21/3 + q10*r00/3 - q12*r20/3 - 4*q20*q22/3 - 4*q22/15) * c2_0_1 + (28*p01*q10/15 + 2*p02/5 - 53*p10*p11/15 + 2*p10*q10 - 82*p10*r02/15 + 4*p11*q22/5 - 11*p12*q21/5 + 2*p12*r00/3 - 2*q10*q22 - q10*r21/3 + 2*q12/5 - 2*q20*q21/3 + 4*q20*r00/3 - 2*q21/3 - r00) * c1_0_0 + (p10*q10/3 + 2*p12*q12/3 - 19*q12/30) * c3_2_1 + (-p02*q21/15 - p11*r20/3 - 4*p12*r01/3 + 3*p12/5 - 11*q12*q21/15 - 4*q20*r01/3 - 4*q20/3 + 22*r01/15 - 29/30) * c2_1_2 + (-p01*p12 - p01*q20/3 + 17*p01/30 - p02*p11/15 - p10*r01 - p10 - 11*p11*q12/15 - 2*p11*q21/3 - p11*r00/3 - 2*p12*r21/3 + 2*q22 + r21) * c2_1_0 + (p01*q12/3 - 2*p02*p10/5 + 2*p02*q22/5 - 11*p10*q12/15 - 2*p10*r00 + p11*p12/3 + 2*p11*q20/3 - 7*p11/6 + 2*p12*r02/3 - 5*q10/3 + 11*q12*q22/15 + 7*r02/5) * c2_0_0 + (2*p02*q10/5 + 8*p10*p12/3 - 52*p10/15 + 7*p11*q12/5 + 4*p12*q22/3 + 2*q10*q12 + q10*q21/3 - q12*r20/3 + 2*q20*q22/3 - 8*q22/5) * c1_2_1 + (28*p01*q10/15 + p02*q20/3 - p02/15 - p10*p11/5 - 2*p10*q10 - 23*p10*r02/15 - 14*p11*q22/5 + 2*p12*q21/3 - 6*p12*r00/5 - 4*q10*q22 - 11*q12/15 + 2*q20*r00/3 - 19*q21/30 + 77*r00/30) * c1_1_1 + (52*p10^2/15 - 11*p10*q22/15 + 9*p11*q10/5 + 38*p12*q20/15 - 8*p12/5 + 2*q10^2 - 2*q10*r02/5 + q10*r20/3 + 2*q20^2/3 - 19*q20/30 - 1/5) * c1_0_1 + (52*p01*p10/15 - 11*p01*q22/15 + 9*p11^2/5 + 2*p11*q10 - 2*p11*r02/5 + 28*p12*r01/15 - 34*p12/15 + 2*q20*r01/3 - 2*q20/3 - 29*r01/10 + 31/10) * c1_1_0 + (-p01*q10/3 - 2*p02*q20/5 + p10*p11/3 - p10*r20 + 2*p12*q21/3 - 2*p12*r00/3 - 11*q12*q20/15 + 2*q20*q21 - 2*q20*r00/3 - 7*q21/10 - r00/5) * c2_0_2 + (-p11*q10/3 + p12^2/3 + 7*p12/10 - 2*q10*r02/3 + 2*q20/3 - 6/5) * c3_2_0 + (p02*p10/15 + 2*p02*q22/15 + 11*p10*q12/15 - 2*p11*p12/3 - 23*p11/30 + 2*p12*r02/3 + p12*r20 - q10*r01/3 - 10*q10/3 + 22*q12*q22/15 - 19*r02/30 - r20) * c2_1_1 + (-p02*q12/15 - p11*q10/3 - p12/5 - 11*q12^2/15 + 1/6) * c2_2_1 + (11*p10*q21/15 + 41*p10*r00/15 - 4*p11*q20/5 + 3*p11/5 + 2*q10*q20 + 17*q10*r01/15 - 23*q10/15 + 2*r02/5) * c1_0_2 + (17*p01*q20/15 + p01/15 + 23*p10*r01/15 - 4*p10/5 + 7*p11*q21/5 + 2*p11*r00/5 + 2*q10*q21 - 11*q22/15) * c1_1_2
  exact one_ne_zero h1

theorem key (p0 p1 p2 q0 q1 q2 r0 r1 r2 : Fin 3 → ℝ)
    (c1x : q0 0 • p0 + q0 1 • p1 + q0 2 • p2 - (p0 0 • q0 + p0 1 • q1 + p0 2 • q2) = r0)
    (c1y : q1 0 • p0 + q1 1 • p1 + q1 2 • p2 - (p1 0 • q0 + p1 1 • q1 + p1 2 • q2) = r1)
    (c1z : q2 0 • p0 + q2 1 • p1 + q2 2 • p2 - (p2 0 • q0 + p2 1 • q1 + p2 2 • q2) = r2)
    (c2x : r0 0 • q0 + r0 1 • q1 + r0 2 • q2 - (q0 0 • r0 + q0 1 • r1 + q0 2 • r2) = p0)
    (c2y : r1 0 • q0 + r1 1 • q1 + r1 2 • q2 - (q1 0 • r0 + q1 1 • r1 + q1 2 • r2) = p1)
    (c2z : r2 0 • q0 + r2 1 • q1 + r2 2 • q2 - (q2 0 • r0 + q2 1 • r1 + q2 2 • r2) = p2)
    (c3x : p0 0 • r0 + p0 1 • r1 + p0 2 • r2 - (r0 0 • p0 + r0 1 • p1 + r0 2 • p2) = q0)
    (c3y : p1 0 • r0 + p1 1 • r1 + p1 2 • r2 - (r1 0 • p0 + r1 1 • p1 + r1 2 • p2) = q1)
    (c3z : p2 0 • r0 + p2 1 • r1 + p2 2 • r2 - (r2 0 • p0 + r2 1 • p1 + r2 2 • p2) = q2)
    (d1 : p1 - q0 = ![0, 0, 1]) (d2 : q2 - r1 = ![1, 0, 0]) (d3 : r0 - p2 = ![0, 1, 0]) :
    False := by
  have v1 := vec3 _ 0 0 1 d1
  have v2 := vec3 _ 1 0 0 d2
  have v3 := vec3 _ 0 1 0 d3
  exact key27 (p0 0) (p0 1) (p0 2) (p1 0) (p1 1) (p1 2) (p2 0) (p2 1) (p2 2) (q0 0) (q0 1) (q0 2) (q1 0) (q1 1) (q1 2) (q2 0) (q2 1) (q2 2) (r0 0) (r0 1) (r0 2) (r1 0) (r1 1) (r1 2) (r2 0) (r2 1) (r2 2)
    (by have hh := congrFun c1x 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1x 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1x 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1y 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1y 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1y 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1z 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1z 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c1z 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2x 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2x 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2x 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2y 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2y 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2y 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2z 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2z 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c2z 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3x 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3x 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3x 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3y 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3y 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3y 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3z 0; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3z 1; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := congrFun c3z 2; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh; linear_combination hh)
    (by have hh := v1.1; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v1.2.1; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v1.2.2; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v2.1; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v2.2.1; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v2.2.2; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v3.1; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v3.2.1; simp only [Pi.sub_apply] at hh; linear_combination hh)
    (by have hh := v3.2.2; simp only [Pi.sub_apply] at hh; linear_combination hh)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_271232.main := by
  intro A M _ _ _ _ _ h x y z d P L e w hinj hop hP hL hd hdh hw he hPe hwx hwy hwz hspan hxy hyz hzx
  obtain ⟨r1, hr1⟩ := hxy
  obtain ⟨r2, hr2⟩ := hyz
  obtain ⟨r3, hr3⟩ := hzx
  have hwh : ∀ n : M, w (h • n) = 0 := fun n => by rw [hw, he, zero_smul]
  have hcomm : ∀ (a b c r : A), P a b = c + h * r → ∀ m : M,
      w (L a (L b m)) - w (L b (L a m)) = w (L c m) := by
    intro a b c r hab m
    rw [← map_sub w (L a (L b m)) (L b (L a m)), Sol.L_comm h P L hinj hop hP hL a b m, hab,
      Sol.L_add_left h L hinj hL c (h * r) m, map_add w (L c m) (L (h * r) m),
      Sol.L_hmul h L hinj hop hL r m, hwh (L r m), add_zero]
  have hcoc : ∀ (a b c r : A), P a b = c + h * r →
      w (L a (d b)) - w (L b (d a)) = w (d c) := by
    intro a b c r hab
    rw [← map_sub w (L a (d b)) (L b (d a)), ← Sol.d_P h P L d hinj hP hL hd hdh a b, hab,
      map_add d c (h * r), hdh r, map_add w (d c) (h • d r), hwh (d r), add_zero]
  have W := fun a m => Sol.w_L h x y z P L d e w hinj hop hP hL hw he hPe hwx hwy hwz hspan a m
  have C : ∀ (a b c r : A), P a b = c + h * r → ∀ k : A,
      w (L b (d k)) 0 • w (L a (d x)) + w (L b (d k)) 1 • w (L a (d y))
        + w (L b (d k)) 2 • w (L a (d z))
      - (w (L a (d k)) 0 • w (L b (d x)) + w (L a (d k)) 1 • w (L b (d y))
        + w (L a (d k)) 2 • w (L b (d z))) = w (L c (d k)) := by
    intro a b c r hab k
    rw [← W a (L b (d k)), ← W b (L a (d k))]
    exact hcomm a b c r hab (d k)
  exact Sol.key (w (L x (d x))) (w (L x (d y))) (w (L x (d z))) (w (L y (d x))) (w (L y (d y))) (w (L y (d z))) (w (L z (d x))) (w (L z (d y))) (w (L z (d z)))
    (C x y z r1 hr1 x) (C x y z r1 hr1 y) (C x y z r1 hr1 z)
    (C y z x r2 hr2 x) (C y z x r2 hr2 y) (C y z x r2 hr2 z)
    (C z x y r3 hr3 x) (C z x y r3 hr3 y) (C z x y r3 hr3 z)
    ((hcoc x y z r1 hr1).trans hwz) ((hcoc y z x r2 hr2).trans hwx) ((hcoc z x y r3 hr3).trans hwy)
