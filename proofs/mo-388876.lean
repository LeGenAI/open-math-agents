import OMAStatements.S_mo_388876
import Mathlib

open OMA.S_mo_388876 MeasureTheory
open scoped ContDiff

namespace Sol

-- Pure algebra

theorem stepU (R u G D2v xg : ℝ) (hcs : xg^2 ≤ R*G) (hD2 : D2v = 3*u^2 + 2*u*xg) :
    2*u^2 ≤ D2v + R*G := by
  rw [hD2]
  nlinarith [sq_nonneg (u + xg)]

theorem stepG (R iR u G D1v D2v t : ℝ) (hR : 0 < R) (hRi : R*iR = 1)
    (hu : 2*u^2 ≤ D2v + R*G) (hD1 : D1v = u*t + G) :
    2*G ≤ 4*D1v + 2*iR*D2v + R*t^2 := by
  refine le_of_mul_le_mul_left ?_ hR
  have e : R*(4*D1v + 2*iR*D2v + R*t^2) = 4*R*D1v + 2*D2v + R^2*t^2 := by
    linear_combination (2*D2v)*hRi
  rw [e, hD1]
  nlinarith [sq_nonneg (2*u + R*t)]

theorem alg3 (R x0 x1 x2 W0 W1 W2 L t : ℝ) (hR : 0 < R) (hρ : x0^2+x1^2+x2^2 ≤ R)
    (hL : L^2 ≤ (x0^2+x1^2+x2^2)*(W0^2+W1^2+W2^2)) :
    W0^2+W1^2+W2^2 ≤ 2*(W0^2+W1^2+W2^2 - L*t) + R*t^2 := by
  have h1 : L^2 ≤ R*(W0^2+W1^2+W2^2) :=
    le_trans hL (mul_le_mul_of_nonneg_right hρ (by positivity))
  refine le_of_mul_le_mul_left ?_ hR
  nlinarith [sq_nonneg (L - R*t)]

theorem lagr (x0 x1 x2 W0 W1 W2 : ℝ) :
    (x0*W1 - x1*W0)^2 ≤ (x0^2+x1^2+x2^2)*(W0^2+W1^2+W2^2) ∧
    (x0*W2 - x2*W0)^2 ≤ (x0^2+x1^2+x2^2)*(W0^2+W1^2+W2^2) ∧
    (x1*W2 - x2*W1)^2 ≤ (x0^2+x1^2+x2^2)*(W0^2+W1^2+W2^2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x0*W0+x1*W1+x2*W2), sq_nonneg (x0*W1 - x1*W0),
      sq_nonneg (x0*W2 - x2*W0), sq_nonneg (x1*W2 - x2*W1)]

noncomputable def Qf (x0 x1 x2 a00 a01 a02 a11 a12 a22 : ℝ) : ℝ :=
  (x0*a01 - x1*a00)^2 + (x0*a11 - x1*a01)^2 + (x0*a12 - x1*a02)^2
    + (x0*a02 - x2*a00)^2 + (x0*a12 - x2*a01)^2 + (x0*a22 - x2*a02)^2
    + (x1*a02 - x2*a01)^2 + (x1*a12 - x2*a11)^2 + (x1*a22 - x2*a12)^2

theorem algH (x0 x1 x2 a00 a01 a02 a11 a12 a22 : ℝ) :
    (x0^2+x1^2+x2^2)^2 * (a00^2+a01^2+a02^2+a01^2+a11^2+a12^2+a02^2+a12^2+a22^2) ≤
    (x0^2+x1^2+x2^2) * (6*Qf x0 x1 x2 a00 a01 a02 a11 a12 a22
      + 2*(x0^2+x1^2+x2^2)*(a00+a11+a22)^2) := by
  have hρ0 : 0 ≤ x0^2+x1^2+x2^2 := by positivity
  unfold Qf
  linarith [sq_nonneg (x0*(-a01*x1 + a11*x0) - x1*(-a00*x1 + a01*x0)),
    sq_nonneg (x0*(-a02*x1 + a12*x0) - x2*(-a00*x1 + a01*x0)),
    sq_nonneg (x1*(-a02*x1 + a12*x0) - x2*(-a01*x1 + a11*x0)),
    sq_nonneg (x0*(-a01*x2 + a12*x0) - x1*(-a00*x2 + a02*x0)),
    sq_nonneg (x0*(-a02*x2 + a22*x0) - x2*(-a00*x2 + a02*x0)),
    sq_nonneg (x1*(-a02*x2 + a22*x0) - x2*(-a01*x2 + a12*x0)),
    sq_nonneg (x0*(-a11*x2 + a12*x1) - x1*(-a01*x2 + a02*x1)),
    sq_nonneg (x0*(-a12*x2 + a22*x1) - x2*(-a01*x2 + a02*x1)),
    sq_nonneg (x1*(-a12*x2 + a22*x1) - x2*(-a11*x2 + a12*x1)),
    sq_nonneg (x0*(-a00*x0 - a01*x1 - a02*x2 + x0*(a00 + a11 + a22))
      + x1*(-a01*x0 - a11*x1 - a12*x2 + x1*(a00 + a11 + a22))
      + x2*(-a02*x0 - a12*x1 - a22*x2 + x2*(a00 + a11 + a22)) + (a00 + a11 + a22)*(x0^2 + x1^2 + x2^2)),
    sq_nonneg (x0*(-a01*x0 - a11*x1 - a12*x2 + x1*(a00 + a11 + a22))
      - x1*(-a00*x0 - a01*x1 - a02*x2 + x0*(a00 + a11 + a22))),
    sq_nonneg (x0*(-a02*x0 - a12*x1 - a22*x2 + x2*(a00 + a11 + a22))
      - x2*(-a00*x0 - a01*x1 - a02*x2 + x0*(a00 + a11 + a22))),
    sq_nonneg (x1*(-a02*x0 - a12*x1 - a22*x2 + x2*(a00 + a11 + a22))
      - x2*(-a01*x0 - a11*x1 - a12*x2 + x1*(a00 + a11 + a22))),
    mul_nonneg hρ0 (sq_nonneg (-a02*x1 + a12*x0)), mul_nonneg hρ0 (sq_nonneg (-a01*x2 + a12*x0)),
    mul_nonneg hρ0 (sq_nonneg (-a01*x2 + a02*x1)),
    mul_nonneg hρ0 (sq_nonneg (-a01*x1 + a02*x2 + a11*x0 - a22*x0)),
    mul_nonneg hρ0 (sq_nonneg (a00*x1 - a01*x0 + a12*x2 - a22*x1)),
    mul_nonneg hρ0 (sq_nonneg (a00*x2 - a02*x0 - a11*x2 + a12*x1))]

theorem algQ (x0 x1 x2 g0 g1 g2 a00 a01 a02 a11 a12 a22 p0 p1 p2 q0 q1 q2 s0 s1 s2 : ℝ)
    (hp0 : p0 = x0*a01 + g1 - x1*a00) (hp1 : p1 = x0*a11 - g0 - x1*a01) (hp2 : p2 = x0*a12 - x1*a02)
    (hq0 : q0 = x0*a02 + g2 - x2*a00) (hq1 : q1 = x0*a12 - x2*a01) (hq2 : q2 = x0*a22 - g0 - x2*a02)
    (hs0 : s0 = x1*a02 - x2*a01) (hs1 : s1 = x1*a12 + g2 - x2*a11) (hs2 : s2 = x1*a22 - g1 - x2*a12) :
    Qf x0 x1 x2 a00 a01 a02 a11 a12 a22 ≤
      2*((p0^2+p1^2+p2^2) + (q0^2+q1^2+q2^2) + (s0^2+s1^2+s2^2)) + 4*(g0^2+g1^2+g2^2) := by
  subst hp0 hp1 hp2 hq0 hq1 hq2 hs0 hs1 hs2
  unfold Qf
  nlinarith [sq_nonneg (x0*a01 - x1*a00 + 2*g1), sq_nonneg (x0*a11 - x1*a01 - 2*g0),
    sq_nonneg (x0*a02 - x2*a00 + 2*g2), sq_nonneg (x0*a22 - x2*a02 - 2*g0),
    sq_nonneg (x1*a12 - x2*a11 + 2*g2), sq_nonneg (x1*a22 - x2*a12 - 2*g1)]

theorem stepH (P ρ R Hs Qv Wn G T iP : ℝ) (hPi : P*iP = 1) (hiP : 0 ≤ iP) (hρ1 : P ≤ ρ)
    (hρ2 : ρ ≤ R) (hHs : 0 ≤ Hs) (hT : 0 ≤ T) (h1 : ρ*Hs ≤ 6*Qv + 2*ρ*T)
    (hQ : Qv ≤ 2*Wn + 4*G) : Hs ≤ iP*(12*Wn + 24*G + 2*R*T) := by
  have h2 := mul_le_mul_of_nonneg_right hρ1 hHs
  have h3 := mul_le_mul_of_nonneg_right hρ2 hT
  have h4 : P*Hs ≤ 12*Wn + 24*G + 2*R*T := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hiP
  have e : iP*(P*Hs) = Hs := by linear_combination Hs*hPi
  linarith

theorem comb (R iR iP uu G Hs T D1v D2v E Wn : ℝ) (hR : 0 ≤ R) (hiP : 0 ≤ iP)
    (hu : 2*uu ≤ D2v + R*G) (hG : 2*G ≤ 4*D1v + 2*iR*D2v + R*T)
    (hW : Wn ≤ 2*E + 3*R*T) (hH : Hs ≤ iP*(12*Wn + 24*G + 2*R*T)) :
    4*(uu + G + Hs) ≤ ((R+2+48*iP)*R + 144*iP*R + 8*R*iP)*T
      + (2*D2v + (R+2+48*iP)*(4*D1v + 2*iR*D2v) + 96*iP*E) := by
  have a := mul_le_mul_of_nonneg_left hW hiP
  have b := mul_le_mul_of_nonneg_left hG (by positivity : (0:ℝ) ≤ R+2+48*iP)
  linarith

theorem cs3 (x0 x1 x2 g0 g1 g2 : ℝ) :
    (x0*g0+x1*g1+x2*g2)^2 ≤ (x0^2+x1^2+x2^2)*(g0^2+g1^2+g2^2) := by
  nlinarith [sq_nonneg (x0*g1 - x1*g0), sq_nonneg (x0*g2 - x2*g0), sq_nonneg (x1*g2 - x2*g1)]

set_option maxHeartbeats 1000000 in
theorem pw_core (r1 r2 x0 x1 x2 u g0 g1 g2 a00 a01 a02 a11 a12 a22 t D1v D2v E01 E02 E12
    p0 p1 p2 q0 q1 q2 s0 s1 s2 : ℝ)
    (h1 : 0 < r1) (hρ1 : r1^2 ≤ x0^2+x1^2+x2^2) (hρ2 : x0^2+x1^2+x2^2 ≤ r2^2)
    (ht : t = a00 + a11 + a22)
    (hD1 : D1v = u*t + (g0^2+g1^2+g2^2))
    (hD2 : D2v = 3*u^2 + 2*u*(x0*g0+x1*g1+x2*g2))
    (hE01 : E01 = p0^2+p1^2+p2^2 - (x0*p1 - x1*p0)*t)
    (hE02 : E02 = q0^2+q1^2+q2^2 - (x0*q2 - x2*q0)*t)
    (hE12 : E12 = s0^2+s1^2+s2^2 - (x1*s2 - x2*s1)*t)
    (hp0 : p0 = x0*a01 + g1 - x1*a00) (hp1 : p1 = x0*a11 - g0 - x1*a01) (hp2 : p2 = x0*a12 - x1*a02)
    (hq0 : q0 = x0*a02 + g2 - x2*a00) (hq1 : q1 = x0*a12 - x2*a01) (hq2 : q2 = x0*a22 - g0 - x2*a02)
    (hs0 : s0 = x1*a02 - x2*a01) (hs1 : s1 = x1*a12 + g2 - x2*a11) (hs2 : s2 = x1*a22 - g1 - x2*a12) :
    4*(u^2 + (g0^2+g1^2+g2^2) + (a00^2+a01^2+a02^2+a01^2+a11^2+a12^2+a02^2+a12^2+a22^2)) ≤
      ((r2^2+2+48*(r1^2)⁻¹)*r2^2 + 144*(r1^2)⁻¹*r2^2 + 8*r2^2*(r1^2)⁻¹)*t^2
      + (2*D2v + (r2^2+2+48*(r1^2)⁻¹)*(4*D1v + 2*(r2^2)⁻¹*D2v) + 96*(r1^2)⁻¹*(E01+E02+E12)) := by
  have hP : 0 < r1^2 := by positivity
  have hρ0 : 0 < x0^2+x1^2+x2^2 := lt_of_lt_of_le hP hρ1
  have hR : 0 < r2^2 := lt_of_lt_of_le hρ0 hρ2
  have hRi : r2^2 * (r2^2)⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
  have hPi : r1^2 * (r1^2)⁻¹ = 1 := mul_inv_cancel₀ hP.ne'
  have hiP : 0 ≤ (r1^2)⁻¹ := inv_nonneg.2 hP.le
  have cs := cs3 x0 x1 x2 g0 g1 g2
  have hcs : (x0*g0+x1*g1+x2*g2)^2 ≤ r2^2*(g0^2+g1^2+g2^2) :=
    le_trans cs (mul_le_mul_of_nonneg_right hρ2 (by positivity))
  have hu := stepU (r2^2) u (g0^2+g1^2+g2^2) D2v (x0*g0+x1*g1+x2*g2) hcs hD2
  have hG := stepG (r2^2) (r2^2)⁻¹ u (g0^2+g1^2+g2^2) D1v D2v t hR hRi hu hD1
  have w01 := alg3 (r2^2) x0 x1 x2 p0 p1 p2 (x0*p1 - x1*p0) t hR hρ2 (lagr x0 x1 x2 p0 p1 p2).1
  have w02 := alg3 (r2^2) x0 x1 x2 q0 q1 q2 (x0*q2 - x2*q0) t hR hρ2 (lagr x0 x1 x2 q0 q1 q2).2.1
  have w12 := alg3 (r2^2) x0 x1 x2 s0 s1 s2 (x1*s2 - x2*s1) t hR hρ2 (lagr x0 x1 x2 s0 s1 s2).2.2
  rw [← hE01] at w01
  rw [← hE02] at w02
  rw [← hE12] at w12
  have hW : (p0^2+p1^2+p2^2) + (q0^2+q1^2+q2^2) + (s0^2+s1^2+s2^2) ≤
      2*(E01+E02+E12) + 3*r2^2*t^2 := by linarith only [w01, w02, w12]
  have hQ := algQ x0 x1 x2 g0 g1 g2 a00 a01 a02 a11 a12 a22 p0 p1 p2 q0 q1 q2 s0 s1 s2
    hp0 hp1 hp2 hq0 hq1 hq2 hs0 hs1 hs2
  have hH1 : (x0^2+x1^2+x2^2) * (a00^2+a01^2+a02^2+a01^2+a11^2+a12^2+a02^2+a12^2+a22^2) ≤
      6*Qf x0 x1 x2 a00 a01 a02 a11 a12 a22 + 2*(x0^2+x1^2+x2^2)*t^2 := by
    refine le_of_mul_le_mul_left ?_ hρ0
    have := algH x0 x1 x2 a00 a01 a02 a11 a12 a22
    rw [ht]
    linarith only [this]
  have hH := stepH (r1^2) (x0^2+x1^2+x2^2) (r2^2)
    (a00^2+a01^2+a02^2+a01^2+a11^2+a12^2+a02^2+a12^2+a22^2)
    (Qf x0 x1 x2 a00 a01 a02 a11 a12 a22)
    ((p0^2+p1^2+p2^2) + (q0^2+q1^2+q2^2) + (s0^2+s1^2+s2^2)) (g0^2+g1^2+g2^2) (t^2) (r1^2)⁻¹
    hPi hiP hρ1 hρ2 (by positivity) (sq_nonneg t) hH1 hQ
  exact comb (r2^2) (r2^2)⁻¹ (r1^2)⁻¹ (u^2) (g0^2+g1^2+g2^2)
    (a00^2+a01^2+a02^2+a01^2+a11^2+a12^2+a02^2+a12^2+a22^2) (t^2) D1v D2v (E01+E02+E12)
    ((p0^2+p1^2+p2^2) + (q0^2+q1^2+q2^2) + (s0^2+s1^2+s2^2)) hR.le hiP
    hu hG hW hH

-- Calculus on `E3`

theorem sm_diff {φ : E3 → ℝ} (h : ContDiff ℝ ∞ φ) : Differentiable ℝ φ :=
  (contDiff_infty_iff_fderiv.1 h).1

theorem sm_pd {φ : E3 → ℝ} (h : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (pd i φ) := by
  have h2 : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.1 h).2
  unfold pd
  exact h2.clm_apply contDiff_const

theorem sm_X (j : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x j) :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff

theorem sm_lap {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) := by
  unfold lap
  exact ContDiff.sum (fun i _ => sm_pd (sm_pd hu i) i)

theorem pd_add {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : E3) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp only [pd]
  rw [fderiv_fun_add (sm_diff hf x) (sm_diff hg x)]
  rfl

theorem pd_sub {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : E3) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp only [pd]
  rw [fderiv_fun_sub (sm_diff hf x) (sm_diff hg x)]
  rfl

theorem pd_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : E3) :
    pd i (fun y => f y * g y) x = f x * pd i g x + g x * pd i f x := by
  simp only [pd]
  rw [fderiv_fun_mul (sm_diff hf x) (sm_diff hg x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem pd_const (c : ℝ) (i : Fin 3) (x : E3) : pd i (fun _ => c) x = 0 := by
  simp [pd]

noncomputable def dl (a b : Fin 3) : ℝ := if a = b then 1 else 0

theorem dl_self (a : Fin 3) : dl a a = 1 := if_pos rfl

theorem dl_ne {a b : Fin 3} (h : a ≠ b) : dl a b = 0 := if_neg h

theorem sum_dl (i : Fin 3) (F : Fin 3 → ℝ) : ∑ k, dl i k * F k = F i := by
  simp [dl, ite_mul]

theorem pd_X (j i : Fin 3) (x : E3) : pd i (fun y : E3 => y j) x = dl j i := by
  have h : (fun y : E3 => y j) = ⇑(EuclideanSpace.proj j : E3 →L[ℝ] ℝ) := rfl
  simp only [pd]
  rw [h, ContinuousLinearMap.fderiv]
  simp [dl, PiLp.single_apply]

theorem pd_X_self (i : Fin 3) (x : E3) : pd i (fun y : E3 => y i) x = 1 := by
  rw [pd_X, dl_self]

theorem pd_pd_eq {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) (x : E3) :
    pd i (pd j u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hu).2).1 x
  have e : pd j u = fun y => fderiv ℝ u y (EuclideanSpace.single j 1) := rfl
  show fderiv ℝ (pd j u) x (EuclideanSpace.single i 1) = _
  rw [e, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem pd_comm {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) :
    pd i (pd j u) = pd j (pd i u) := by
  funext x
  rw [pd_pd_eq hu, pd_pd_eq hu]
  have hs : IsSymmSndFDerivAt ℝ u x :=
    (contDiff_infty.1 hu 2).contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs _ _

theorem pd_lap {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin 3) (x : E3) :
    pd j (lap u) x = ∑ k, pd k (pd k (pd j u)) x := by
  have hl : lap u = fun y => pd 0 (pd 0 u) y + pd 1 (pd 1 u) y + pd 2 (pd 2 u) y := by
    funext y
    simp only [lap, Fin.sum_univ_three]
  rw [hl, pd_add ((sm_pd (sm_pd hu 0) 0).add (sm_pd (sm_pd hu 1) 1)) (sm_pd (sm_pd hu 2) 2),
    pd_add (sm_pd (sm_pd hu 0) 0) (sm_pd (sm_pd hu 1) 1), Fin.sum_univ_three]
  have key : ∀ k, pd j (pd k (pd k u)) = pd k (pd k (pd j u)) := by
    intro k
    rw [pd_comm (sm_pd hu k) j k, pd_comm hu j k]
  rw [key 0, key 1, key 2]

theorem lap_eq (u : E3 → ℝ) (x : E3) :
    lap u x = pd 0 (pd 0 u) x + pd 1 (pd 1 u) x + pd 2 (pd 2 u) x := by
  simp only [lap, Fin.sum_univ_three]

/-- The angular derivative `x_i ∂_j u - x_j ∂_i u`. -/
noncomputable def w (u : E3 → ℝ) (i j : Fin 3) : E3 → ℝ :=
  fun x => x i * pd j u x - x j * pd i u x

theorem sm_w {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) : ContDiff ℝ ∞ (w u i j) :=
  ((sm_X i).mul (sm_pd hu j)).sub ((sm_X j).mul (sm_pd hu i))

theorem pd_w_apply {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j k : Fin 3) (x : E3) :
    pd k (w u i j) x = x i * pd k (pd j u) x + pd j u x * dl i k
      - (x j * pd k (pd i u) x + pd i u x * dl j k) := by
  rw [show w u i j = fun y => y i * pd j u y - y j * pd i u y from rfl]
  rw [pd_sub ((sm_X i).mul (sm_pd hu j)) ((sm_X j).mul (sm_pd hu i)), pd_mul (sm_X i) (sm_pd hu j),
    pd_mul (sm_X j) (sm_pd hu i), pd_X, pd_X]

theorem pd_w {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j k : Fin 3) :
    pd k (w u i j) = fun x => x i * pd k (pd j u) x + pd j u x * dl i k
      - (x j * pd k (pd i u) x + pd i u x * dl j k) :=
  funext (pd_w_apply hu i j k)

theorem lap_w {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) (x : E3) :
    ∑ k, pd k (pd k (w u i j)) x = x i * pd j (lap u) x - x j * pd i (lap u) x := by
  have hk : ∀ k, pd k (pd k (w u i j)) x = x i * pd k (pd k (pd j u)) x
      - x j * pd k (pd k (pd i u)) x
      + 2 * (dl i k * pd k (pd j u) x) - 2 * (dl j k * pd k (pd i u) x) := by
    intro k
    rw [pd_w hu i j k]
    rw [pd_sub (((sm_X i).mul (sm_pd (sm_pd hu j) k)).add ((sm_pd hu j).mul contDiff_const))
        (((sm_X j).mul (sm_pd (sm_pd hu i) k)).add ((sm_pd hu i).mul contDiff_const)),
      pd_add ((sm_X i).mul (sm_pd (sm_pd hu j) k)) ((sm_pd hu j).mul contDiff_const),
      pd_add ((sm_X j).mul (sm_pd (sm_pd hu i) k)) ((sm_pd hu i).mul contDiff_const),
      pd_mul (sm_X i) (sm_pd (sm_pd hu j) k), pd_mul (sm_X j) (sm_pd (sm_pd hu i) k),
      pd_mul (sm_pd hu j) contDiff_const, pd_mul (sm_pd hu i) contDiff_const,
      pd_X, pd_X, pd_const, pd_const]
    ring
  rw [Fin.sum_univ_three, hk 0, hk 1, hk 2, pd_lap hu j x, pd_lap hu i x, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have c1 : dl i 0 * pd 0 (pd j u) x + dl i 1 * pd 1 (pd j u) x + dl i 2 * pd 2 (pd j u) x
      = pd i (pd j u) x := by
    have := sum_dl i (fun k => pd k (pd j u) x)
    rwa [Fin.sum_univ_three] at this
  have c2 : dl j 0 * pd 0 (pd i u) x + dl j 1 * pd 1 (pd i u) x + dl j 2 * pd 2 (pd i u) x
      = pd j (pd i u) x := by
    have := sum_dl j (fun k => pd k (pd i u) x)
    rwa [Fin.sum_univ_three] at this
  have sym : pd i (pd j u) x = pd j (pd i u) x := congrFun (pd_comm hu i j) x
  linear_combination 2 * c1 - 2 * c2 + 2 * sym

-- The rotation curve and tangency

noncomputable def rot (x : E3) (i j : Fin 3) (θ : ℝ) : E3 :=
  x + (Real.cos θ - 1) • (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ))
    + Real.sin θ • (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))

theorem rot_norm (x : E3) (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) : ‖rot x i j θ‖ = ‖x‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [rot, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first
    | linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ
    | linear_combination (x 0 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq θ
    | linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem rot_zero (x : E3) (i j : Fin 3) : rot x i j 0 = x := by
  simp [rot]

theorem rot_deriv (x : E3) (i j : Fin 3) :
    HasDerivAt (rot x i j)
      (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ)) 0 := by
  have h1 := (((Real.hasDerivAt_cos 0).sub_const 1).smul_const
    (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ))).const_add x
  have h2 := (Real.hasDerivAt_sin 0).smul_const
    (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))
  have h := h1.add h2
  rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add, one_smul] at h
  exact h

theorem tang {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E3) (hb : ∀ y : E3, ‖y‖ = ‖x‖ → u y = 0)
    (i j : Fin 3) (hij : i ≠ j) : w u i j x = 0 := by
  have hc : HasDerivAt (u ∘ rot x i j)
      (fderiv ℝ u x (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))) 0 := by
    have := (sm_diff hu (rot x i j 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (rot_deriv x i j)
    rwa [rot_zero] at this
  have hk : HasDerivAt (u ∘ rot x i j) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ => hb _ (rot_norm x i j hij θ))
  have := hc.unique hk
  simp only [map_sub, map_smul, smul_eq_mul] at this
  simpa [w, pd] using this

-- The annulus and Lemma A

theorem isClosed_ann (r1 r2 : ℝ) : IsClosed (annulus r1 r2) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem isCompact_ann (r1 r2 : ℝ) : IsCompact (annulus r1 r2) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_ann r1 r2)
    ((Metric.isBounded_closedBall (x := (0 : E3)) (r := r2)).subset
      (fun x hx => mem_closedBall_zero_iff.2 hx.2))

theorem ion {F : E3 → ℝ} (hF : Continuous F) (r1 r2 : ℝ) : IntegrableOn F (annulus r1 r2) :=
  hF.continuousOn.integrableOn_compact (isCompact_ann r1 r2)

theorem lineB (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (A B s : ℝ) (hAB : A < B) (hz : ∀ t, t ^ 2 + s = A ∨ t ^ 2 + s = B → g t = 0) :
    ∫ t in {t : ℝ | A ≤ t ^ 2 + s ∧ t ^ 2 + s ≤ B}, g' t = 0 := by
  have ftc : ∀ p q : ℝ, p ≤ q → ∫ t in Set.Icc p q, g' t = g q - g p := by
    intro p q hpq
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
      (hg'.intervalIntegrable p q)
  by_cases hsB : B < s
  · have : {t : ℝ | A ≤ t ^ 2 + s ∧ t ^ 2 + s ≤ B} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      nlinarith [sq_nonneg t]
    rw [this, Measure.restrict_empty, integral_zero_measure]
  push_neg at hsB
  have hb0 : 0 ≤ Real.sqrt (B - s) := Real.sqrt_nonneg _
  have hbb : Real.sqrt (B - s) ^ 2 = B - s := Real.sq_sqrt (by linarith)
  have gb : g (Real.sqrt (B - s)) = 0 := hz _ (Or.inr (by linarith))
  have gmb : g (-Real.sqrt (B - s)) = 0 := hz _ (Or.inr (by rw [neg_sq]; linarith))
  by_cases hsA : A ≤ s
  · have : {t : ℝ | A ≤ t ^ 2 + s ∧ t ^ 2 + s ≤ B} = Set.Icc (-Real.sqrt (B - s)) (Real.sqrt (B - s)) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · rintro ⟨_, h2⟩
        constructor <;> nlinarith [sq_nonneg (t + Real.sqrt (B - s)), sq_nonneg (t - Real.sqrt (B - s))]
      · rintro ⟨h1, h2⟩
        constructor
        · nlinarith [sq_nonneg t]
        · nlinarith
    rw [this, ftc _ _ (by linarith), gb, gmb, sub_zero]
  · push_neg at hsA
    have ha0 : 0 < Real.sqrt (A - s) := Real.sqrt_pos.2 (by linarith)
    have haa : Real.sqrt (A - s) ^ 2 = A - s := Real.sq_sqrt (by linarith)
    have hab : Real.sqrt (A - s) < Real.sqrt (B - s) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have ga : g (Real.sqrt (A - s)) = 0 := hz _ (Or.inl (by linarith))
    have gma : g (-Real.sqrt (A - s)) = 0 := hz _ (Or.inl (by rw [neg_sq]; linarith))
    have : {t : ℝ | A ≤ t ^ 2 + s ∧ t ^ 2 + s ≤ B} =
        Set.Icc (-Real.sqrt (B - s)) (-Real.sqrt (A - s)) ∪ Set.Icc (Real.sqrt (A - s)) (Real.sqrt (B - s)) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt 0 t with ht | ht
        · right
          constructor
          · by_contra hc
            push_neg at hc
            nlinarith
          · nlinarith [sq_nonneg (t + Real.sqrt (B - s)), sq_nonneg (t - Real.sqrt (B - s))]
        · left
          constructor
          · nlinarith [sq_nonneg (t + Real.sqrt (B - s)), sq_nonneg (t - Real.sqrt (B - s))]
          · by_contra hc
            push_neg at hc
            nlinarith
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · constructor <;> nlinarith
        · constructor <;> nlinarith
    have hdisj : Disjoint (Set.Icc (-Real.sqrt (B - s)) (-Real.sqrt (A - s)))
        (Set.Icc (Real.sqrt (A - s)) (Real.sqrt (B - s))) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      simp only [Set.mem_Icc] at h1 h2
      linarith [h1.2, h2.1]
    rw [this, setIntegral_union hdisj measurableSet_Icc (hg'.integrableOn_Icc) (hg'.integrableOn_Icc),
      ftc _ _ (by linarith), ftc _ _ (by linarith), ga, gma, gb, gmb]
    ring

noncomputable def Em (i : Fin 3) : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem Em_mp (i : Fin 3) : MeasurePreserving (Em i) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact h2.comp h1

theorem Em_apply (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) (j : Fin 3) :
    (Em i (t, y)) j = Fin.insertNth (α := fun _ : Fin 3 => ℝ) i t y j := rfl

theorem lemmaA (r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hz : ∀ x : E3, ‖x‖ = r1 ∨ ‖x‖ = r2 → φ x = 0) (i : Fin 3) :
    ∫ x in annulus r1 r2, pd i φ x = 0 := by
  have hU : MeasurableSet (annulus r1 r2) := (isClosed_ann r1 r2).measurableSet
  have hint : Integrable ((annulus r1 r2).indicator (pd i φ)) :=
    (integrable_indicator_iff hU).2 (ion (sm_pd hφ i).continuous r1 r2)
  have hint2 : Integrable (fun z => (annulus r1 r2).indicator (pd i φ) (Em i z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) := by
    rw [← Measure.volume_eq_prod]
    exact ((Em_mp i).integrable_comp_emb (Em i).measurableEmbedding).2 hint
  rw [← integral_indicator hU, ← (Em_mp i).integral_comp' ((annulus r1 r2).indicator (pd i φ)),
    Measure.volume_eq_prod, integral_prod_symm _ hint2]
  have hin : ∀ y : Fin 2 → ℝ, ∫ t, (annulus r1 r2).indicator (pd i φ) (Em i (t, y)) = 0 := by
    intro y
    have hEm : ∀ t : ℝ, Em i (t, y) = Em i (0, y) + t • EuclideanSpace.single i (1:ℝ) := by
      intro t
      ext j
      rw [PiLp.add_apply, PiLp.smul_apply, Em_apply, Em_apply, PiLp.single_apply, smul_eq_mul]
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · simp
      · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hns : ∀ t : ℝ, ‖Em i (t, y)‖ ^ 2 = t ^ 2 + ∑ k, y k ^ 2 := by
      intro t
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
      simp [Em_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_univ_two]
    have hmem : ∀ t : ℝ, Em i (t, y) ∈ annulus r1 r2 ↔
        (r1 ^ 2 ≤ t ^ 2 + ∑ k, y k ^ 2 ∧ t ^ 2 + ∑ k, y k ^ 2 ≤ r2 ^ 2) := by
      intro t
      rw [← hns t]
      show r1 ≤ ‖Em i (t, y)‖ ∧ ‖Em i (t, y)‖ ≤ r2 ↔ _
      rw [sq_le_sq₀ h1.le (norm_nonneg _), sq_le_sq₀ (norm_nonneg _) (by linarith)]
    have hfun : (fun t => (annulus r1 r2).indicator (pd i φ) (Em i (t, y))) =
        {t : ℝ | r1 ^ 2 ≤ t ^ 2 + ∑ k, y k ^ 2 ∧ t ^ 2 + ∑ k, y k ^ 2 ≤ r2 ^ 2}.indicator
          (fun t => pd i φ (Em i (t, y))) := by
      funext t
      by_cases h : Em i (t, y) ∈ annulus r1 r2
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ {t : ℝ | r1 ^ 2 ≤ t ^ 2 + ∑ k, y k ^ 2 ∧
          t ^ 2 + ∑ k, y k ^ 2 ≤ r2 ^ 2} from (hmem t).1 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show t ∉ {t : ℝ | r1 ^ 2 ≤ t ^ 2 + ∑ k, y k ^ 2 ∧
          t ^ 2 + ∑ k, y k ^ 2 ≤ r2 ^ 2} from fun h' => h ((hmem t).2 h'))]
    have hmeas : MeasurableSet {t : ℝ | r1 ^ 2 ≤ t ^ 2 + ∑ k, y k ^ 2 ∧ t ^ 2 + ∑ k, y k ^ 2 ≤ r2 ^ 2} :=
      ((isClosed_le continuous_const ((continuous_pow 2).add continuous_const)).inter
        (isClosed_le ((continuous_pow 2).add continuous_const) continuous_const)).measurableSet
    rw [hfun, integral_indicator hmeas]
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Em i (0, y) + t • EuclideanSpace.single i (1:ℝ))
        (EuclideanSpace.single i (1:ℝ)) t := by
      intro t
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add (Em i (0, y))
    have hgfun : (fun t => φ (Em i (t, y))) =
        (fun t => φ (Em i (0, y) + t • EuclideanSpace.single i (1:ℝ))) :=
      funext fun t => by rw [hEm t]
    have hg'fun : (fun t => pd i φ (Em i (t, y))) =
        (fun t => pd i φ (Em i (0, y) + t • EuclideanSpace.single i (1:ℝ))) :=
      funext fun t => by rw [hEm t]
    have hderiv : ∀ t, HasDerivAt (fun t => φ (Em i (t, y))) (pd i φ (Em i (t, y))) t := by
      intro t
      rw [hgfun, hEm t]
      exact ((sm_diff hφ) _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hcont : Continuous (fun t => pd i φ (Em i (t, y))) := by
      rw [hg'fun]
      exact (sm_pd hφ i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    refine lineB (fun t => φ (Em i (t, y))) (fun t => pd i φ (Em i (t, y))) hderiv hcont
      (r1 ^ 2) (r2 ^ 2) (∑ k, y k ^ 2) (by nlinarith) ?_
    intro t ht
    apply hz
    rcases ht with ht | ht
    · left
      rw [← hns t] at ht
      exact (pow_left_inj₀ (norm_nonneg _) h1.le two_ne_zero).1 ht
    · right
      rw [← hns t] at ht
      exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ht
  simp only [hin, integral_zero]

-- Functions with zero integral over the annulus

def IZ (r1 r2 : ℝ) (F : E3 → ℝ) : Prop := Continuous F ∧ ∫ x in annulus r1 r2, F x = 0

theorem IZ_add {r1 r2 : ℝ} {F G : E3 → ℝ} (hF : IZ r1 r2 F) (hG : IZ r1 r2 G) :
    IZ r1 r2 (fun x => F x + G x) :=
  ⟨hF.1.add hG.1, by rw [integral_add (ion hF.1 r1 r2) (ion hG.1 r1 r2), hF.2, hG.2, add_zero]⟩

theorem IZ_sub {r1 r2 : ℝ} {F G : E3 → ℝ} (hF : IZ r1 r2 F) (hG : IZ r1 r2 G) :
    IZ r1 r2 (fun x => F x - G x) :=
  ⟨hF.1.sub hG.1, by rw [integral_sub (ion hF.1 r1 r2) (ion hG.1 r1 r2), hF.2, hG.2, sub_zero]⟩

theorem IZ_mul {r1 r2 : ℝ} (c : ℝ) {F : E3 → ℝ} (hF : IZ r1 r2 F) :
    IZ r1 r2 (fun x => c * F x) :=
  ⟨continuous_const.mul hF.1, by rw [integral_const_mul, hF.2, mul_zero]⟩

theorem IZ_pd (r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hz : ∀ x : E3, ‖x‖ = r1 ∨ ‖x‖ = r2 → φ x = 0) (k : Fin 3) : IZ r1 r2 (pd k φ) :=
  ⟨(sm_pd hφ k).continuous, lemmaA r1 r2 h1 h12 hφ hz k⟩

-- The divergence expressions

noncomputable def D1 (u : E3 → ℝ) : E3 → ℝ := fun x =>
  pd 0 (fun y => u y * pd 0 u y) x + pd 1 (fun y => u y * pd 1 u y) x
    + pd 2 (fun y => u y * pd 2 u y) x

noncomputable def D2 (u : E3 → ℝ) : E3 → ℝ := fun x =>
  pd 0 (fun y => u y * u y * y 0) x + pd 1 (fun y => u y * u y * y 1) x
    + pd 2 (fun y => u y * u y * y 2) x

noncomputable def Dv (u : E3 → ℝ) (i j : Fin 3) : E3 → ℝ := fun x =>
  pd 0 (fun y => w u i j y * pd 0 (w u i j) y) x + pd 1 (fun y => w u i j y * pd 1 (w u i j) y) x
    + pd 2 (fun y => w u i j y * pd 2 (w u i j) y) x
    - pd j (fun y => y i * (w u i j y * lap u y)) x + pd i (fun y => y j * (w u i j y * lap u y)) x

noncomputable def D3 (u : E3 → ℝ) : E3 → ℝ := fun x => Dv u 0 1 x + Dv u 0 2 x + Dv u 1 2 x

theorem D1_eq {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E3) :
    D1 u x = u x * (pd 0 (pd 0 u) x + pd 1 (pd 1 u) x + pd 2 (pd 2 u) x)
      + (pd 0 u x ^ 2 + pd 1 u x ^ 2 + pd 2 u x ^ 2) := by
  simp only [D1]
  rw [pd_mul hu (sm_pd hu 0), pd_mul hu (sm_pd hu 1), pd_mul hu (sm_pd hu 2)]
  ring

theorem D2_eq {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E3) :
    D2 u x = 3 * u x ^ 2 + 2 * u x * (x 0 * pd 0 u x + x 1 * pd 1 u x + x 2 * pd 2 u x) := by
  simp only [D2]
  rw [pd_mul (hu.mul hu) (sm_X 0), pd_mul (hu.mul hu) (sm_X 1), pd_mul (hu.mul hu) (sm_X 2),
    pd_mul hu hu 0 x, pd_mul hu hu 1 x, pd_mul hu hu 2 x, pd_X_self, pd_X_self, pd_X_self]
  beta_reduce
  ring

theorem Dv_eq {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) (hij : i ≠ j) (x : E3) :
    Dv u i j x = ∑ k, pd k (w u i j) x ^ 2
      - (x i * pd j (w u i j) x - x j * pd i (w u i j) x) * lap u x := by
  have hw := sm_w hu i j
  have hl := lap_w hu i j x
  rw [Fin.sum_univ_three] at hl
  rw [Fin.sum_univ_three]
  simp only [Dv]
  rw [pd_mul hw (sm_pd hw 0), pd_mul hw (sm_pd hw 1), pd_mul hw (sm_pd hw 2),
    pd_mul (sm_X i) (hw.mul (sm_lap hu)), pd_mul (sm_X j) (hw.mul (sm_lap hu)),
    pd_mul hw (sm_lap hu), pd_mul hw (sm_lap hu), pd_X, pd_X, dl_ne hij, dl_ne (Ne.symm hij)]
  beta_reduce
  linear_combination (w u i j x) * hl

theorem w_zero {r1 r2 : ℝ} {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x : E3, ‖x‖ = r1 ∨ ‖x‖ = r2 → u x = 0) (x : E3) (hx : ‖x‖ = r1 ∨ ‖x‖ = r2)
    (i j : Fin 3) (hij : i ≠ j) : w u i j x = 0 :=
  tang hu x (fun y hy => hb y (by rw [hy]; exact hx)) i j hij

theorem IZ_Dv (r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x : E3, ‖x‖ = r1 ∨ ‖x‖ = r2 → u x = 0) (i j : Fin 3) (hij : i ≠ j) :
    IZ r1 r2 (Dv u i j) := by
  have hw := sm_w hu i j
  have hwz := w_zero hu hb
  have a : ∀ k : Fin 3, IZ r1 r2 (pd k (fun y => w u i j y * pd k (w u i j) y)) := fun k =>
    IZ_pd r1 r2 h1 h12 (hw.mul (sm_pd hw k)) (fun x hx => by simp [hwz x hx i j hij]) k
  have b : IZ r1 r2 (pd j (fun y => y i * (w u i j y * lap u y))) :=
    IZ_pd r1 r2 h1 h12 ((sm_X i).mul (hw.mul (sm_lap hu))) (fun x hx => by simp [hwz x hx i j hij]) j
  have c : IZ r1 r2 (pd i (fun y => y j * (w u i j y * lap u y))) :=
    IZ_pd r1 r2 h1 h12 ((sm_X j).mul (hw.mul (sm_lap hu))) (fun x hx => by simp [hwz x hx i j hij]) i
  exact IZ_add (IZ_sub (IZ_add (IZ_add (a 0) (a 1)) (a 2)) b) c

noncomputable def Kc (r1 r2 : ℝ) : ℝ :=
  (r2^2 + 2 + 48*(r1^2)⁻¹) * r2^2 + 144*(r1^2)⁻¹*r2^2 + 8*r2^2*(r1^2)⁻¹

noncomputable def Zf (r1 r2 : ℝ) (u : E3 → ℝ) : E3 → ℝ := fun x =>
  2 * D2 u x + (r2^2 + 2 + 48*(r1^2)⁻¹) * (4 * D1 u x + 2 * (r2^2)⁻¹ * D2 u x)
    + 96 * (r1^2)⁻¹ * D3 u x

theorem IZ_Zf (r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x : E3, ‖x‖ = r1 ∨ ‖x‖ = r2 → u x = 0) : IZ r1 r2 (Zf r1 r2 u) := by
  have z1 : ∀ k : Fin 3, IZ r1 r2 (pd k (fun y => u y * pd k u y)) := fun k =>
    IZ_pd r1 r2 h1 h12 (hu.mul (sm_pd hu k)) (fun x hx => by simp [hb x hx]) k
  have z2 : ∀ k : Fin 3, IZ r1 r2 (pd k (fun y => u y * u y * y k)) := fun k =>
    IZ_pd r1 r2 h1 h12 ((hu.mul hu).mul (sm_X k)) (fun x hx => by simp [hb x hx]) k
  have hD1 : IZ r1 r2 (D1 u) := IZ_add (IZ_add (z1 0) (z1 1)) (z1 2)
  have hD2 : IZ r1 r2 (D2 u) := IZ_add (IZ_add (z2 0) (z2 1)) (z2 2)
  have hD3 : IZ r1 r2 (D3 u) :=
    IZ_add (IZ_add (IZ_Dv r1 r2 h1 h12 hu hb 0 1 (by decide)) (IZ_Dv r1 r2 h1 h12 hu hb 0 2 (by decide)))
      (IZ_Dv r1 r2 h1 h12 hu hb 1 2 (by decide))
  exact IZ_add (IZ_add (IZ_mul 2 hD2) (IZ_mul _ (IZ_add (IZ_mul 4 hD1) (IZ_mul _ hD2))))
    (IZ_mul _ hD3)

theorem pw (r1 r2 : ℝ) (h1 : 0 < r1) {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E3)
    (hx : x ∈ annulus r1 r2) :
    4 * (u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2) ≤
      Kc r1 r2 * lap u x ^ 2 + Zf r1 r2 u x := by
  have hρ : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hρ1 : r1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [← hρ]; exact pow_le_pow_left₀ h1.le hx.1 2
  have hρ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ r2 ^ 2 := by
    rw [← hρ]; exact pow_le_pow_left₀ (norm_nonneg _) hx.2 2
  have s10 : pd 1 (pd 0 u) x = pd 0 (pd 1 u) x := congrFun (pd_comm hu 1 0) x
  have s20 : pd 2 (pd 0 u) x = pd 0 (pd 2 u) x := congrFun (pd_comm hu 2 0) x
  have s21 : pd 2 (pd 1 u) x = pd 1 (pd 2 u) x := congrFun (pd_comm hu 2 1) x
  have d01 : dl 0 1 = 0 := dl_ne (by decide)
  have d02 : dl 0 2 = 0 := dl_ne (by decide)
  have d10 : dl 1 0 = 0 := dl_ne (by decide)
  have d12 : dl 1 2 = 0 := dl_ne (by decide)
  have d20 : dl 2 0 = 0 := dl_ne (by decide)
  have d21 : dl 2 1 = 0 := dl_ne (by decide)
  have hD1 : D1 u x = u x * lap u x + (pd 0 u x ^ 2 + pd 1 u x ^ 2 + pd 2 u x ^ 2) := by
    rw [D1_eq hu, lap_eq]
  have hE01 := Dv_eq hu 0 1 (by decide) x
  have hE02 := Dv_eq hu 0 2 (by decide) x
  have hE12 := Dv_eq hu 1 2 (by decide) x
  rw [Fin.sum_univ_three] at hE01 hE02 hE12
  have core := pw_core r1 r2 (x 0) (x 1) (x 2) (u x) (pd 0 u x) (pd 1 u x) (pd 2 u x)
    (pd 0 (pd 0 u) x) (pd 0 (pd 1 u) x) (pd 0 (pd 2 u) x) (pd 1 (pd 1 u) x) (pd 1 (pd 2 u) x)
    (pd 2 (pd 2 u) x) (lap u x) (D1 u x) (D2 u x) (Dv u 0 1 x) (Dv u 0 2 x) (Dv u 1 2 x)
    (pd 0 (w u 0 1) x) (pd 1 (w u 0 1) x) (pd 2 (w u 0 1) x)
    (pd 0 (w u 0 2) x) (pd 1 (w u 0 2) x) (pd 2 (w u 0 2) x)
    (pd 0 (w u 1 2) x) (pd 1 (w u 1 2) x) (pd 2 (w u 1 2) x)
    h1 hρ1 hρ2 (lap_eq u x) hD1 (D2_eq hu x) hE01 hE02 hE12
    (by rw [pd_w_apply hu, dl_self, d10]; ring)
    (by rw [pd_w_apply hu, d01, dl_self, s10]; ring)
    (by rw [pd_w_apply hu, d02, d12, s20, s21]; ring)
    (by rw [pd_w_apply hu, dl_self, d20]; ring)
    (by rw [pd_w_apply hu, d01, d21, s10]; ring)
    (by rw [pd_w_apply hu, d02, dl_self, s20]; ring)
    (by rw [pd_w_apply hu, d10, d20]; ring)
    (by rw [pd_w_apply hu, dl_self, d21]; ring)
    (by rw [pd_w_apply hu, d12, dl_self, s21]; ring)
  simp only [Zf, Kc, D3, Fin.sum_univ_three]
  rw [s10, s20, s21]
  linarith [core]

theorem key_ineq (r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) (u : E3 → ℝ) (hu : ContDiff ℝ ∞ u)
    (hb : ∀ x : E3, ‖x‖ = r1 ∨ ‖x‖ = r2 → u x = 0) :
    4 * H2NormSq (annulus r1 r2) u ≤ Kc r1 r2 * L2NormSq (annulus r1 r2) (lap u) := by
  have hU : MeasurableSet (annulus r1 r2) := (isClosed_ann r1 r2).measurableSet
  have hZ := IZ_Zf r1 r2 h1 h12 hu hb
  have hcI : Continuous (fun x => u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2) :=
    ((hu.continuous.pow 2).add (continuous_finset_sum _ fun i _ => (sm_pd hu i).continuous.pow 2)).add
      (continuous_finset_sum _ fun i _ =>
        continuous_finset_sum _ fun j _ => (sm_pd (sm_pd hu j) i).continuous.pow 2)
  have hcT : Continuous (fun x => lap u x ^ 2) := (sm_lap hu).continuous.pow 2
  unfold H2NormSq L2NormSq
  calc 4 * ∫ x in annulus r1 r2, (u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2)
      = ∫ x in annulus r1 r2, 4 * (u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2) :=
        (integral_const_mul 4 _).symm
    _ ≤ ∫ x in annulus r1 r2, (Kc r1 r2 * lap u x ^ 2 + Zf r1 r2 u x) :=
        setIntegral_mono_on (ion (continuous_const.mul hcI) r1 r2)
          (ion ((continuous_const.mul hcT).add hZ.1) r1 r2) hU (fun x hx => pw r1 r2 h1 hu x hx)
    _ = Kc r1 r2 * ∫ x in annulus r1 r2, lap u x ^ 2 := by
        rw [integral_add (f := fun x => Kc r1 r2 * lap u x ^ 2) (g := Zf r1 r2 u)
          (ion (F := fun x => Kc r1 r2 * lap u x ^ 2) (continuous_const.mul hcT) r1 r2) (ion hZ.1 r1 r2), hZ.2, add_zero, integral_const_mul]

theorem Kc_nonneg (r1 r2 : ℝ) : 0 ≤ Kc r1 r2 := by
  unfold Kc
  positivity

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_388876.main := by
  intro r1 r2 h1 h12
  refine ⟨Real.sqrt (Sol.Kc r1 r2), fun u hu hb => ?_⟩
  have key := Sol.key_ineq r1 r2 h1 h12 u hu hb
  have hK := Sol.Kc_nonneg r1 r2
  have hH : 0 ≤ OMA.S_mo_388876.H2NormSq (OMA.S_mo_388876.annulus r1 r2) u :=
    MeasureTheory.setIntegral_nonneg (Sol.isClosed_ann r1 r2).measurableSet
      (fun x _ => by positivity)
  have hL : 0 ≤ OMA.S_mo_388876.L2NormSq (OMA.S_mo_388876.annulus r1 r2) (OMA.S_mo_388876.lap u) :=
    MeasureTheory.setIntegral_nonneg (Sol.isClosed_ann r1 r2).measurableSet
      (fun x _ => by positivity)
  rw [← Real.sqrt_mul hK]
  apply Real.sqrt_le_sqrt
  nlinarith
