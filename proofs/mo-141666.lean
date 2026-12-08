import OMAStatements.S_mo_141666

namespace TwinPrimeZerosProof

open OMA.S_mo_141666
open Asymptotics Filter
open scoped Topology

private noncomputable def phase (n : ℕ) (x : ℝ) : ℝ :=
  Real.pi * (Real.Gamma x + 1) / (n : ℝ)

private noncomputable def branch (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (phase n x)

private noncomputable def branchProduct (n : ℕ) (x : ℝ) : ℝ :=
  branch n x * branch (n + 2) (x + 2)

private theorem f_eq_branch {n : ℕ} {x : ℝ}
    (hlo : (n : ℝ) ≤ x) (hhi : x < (n : ℝ) + 1) : f x = branch n x := by
  have hfloor : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr (by
    simpa only [Int.cast_natCast] using And.intro hlo hhi)
  simp only [f, branch, phase, hfloor, Int.cast_natCast]

private theorem t_eq_branchProduct {n : ℕ} {x : ℝ}
    (hlo : (n : ℝ) ≤ x) (hhi : x < (n : ℝ) + 1) : t x = branchProduct n x := by
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
  have hlo' : ((n + 2 : ℕ) : ℝ) ≤ x + 2 := by rw [hcast]; linarith
  have hhi' : x + 2 < ((n + 2 : ℕ) : ℝ) + 1 := by rw [hcast]; linarith
  unfold t branchProduct
  rw [f_eq_branch hlo hhi, f_eq_branch hlo' hhi']

private theorem gamma_nat {n : ℕ} (hn : 0 < n) :
    Real.Gamma (n : ℝ) = (Nat.factorial (n - 1) : ℝ) := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  simpa only [hcast] using Real.Gamma_nat_eq_factorial (n - 1)

private theorem sin_nat_ratio_zero_iff (n a : ℕ) (hn : 0 < n) :
    Real.sin (Real.pi * (a : ℝ) / (n : ℝ)) = 0 ↔ n ∣ a := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
    have hmul := (eq_div_iff hnR.ne').mp hk
    have hreal : (a : ℝ) = (n : ℝ) * (k : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc
        Real.pi * (a : ℝ) = (k : ℝ) * Real.pi * (n : ℝ) := hmul.symm
        _ = Real.pi * ((n : ℝ) * (k : ℝ)) := by ring
    have hint : (a : ℤ) = (n : ℤ) * k := by
      apply Int.cast_injective (α := ℝ)
      simpa only [Int.cast_mul, Int.cast_natCast] using hreal
    exact Int.natCast_dvd_natCast.mp ⟨k, hint⟩
  · rintro ⟨k, hk⟩
    apply Real.sin_eq_zero_iff.mpr
    refine ⟨(k : ℤ), (eq_div_iff hnR.ne').mpr ?_⟩
    rw [hk, Nat.cast_mul, Int.cast_natCast]
    ring

private theorem branch_zero_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    branch n (n : ℝ) = 0 ↔ n.Prime := by
  have hpos : 0 < n := by omega
  have hw : n.Prime ↔ n ∣ Nat.factorial (n - 1) + 1 := by
    rw [Nat.prime_iff_fac_equiv_neg_one (n := n) (by omega),
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, eq_neg_iff_add_eq_zero]
  simpa only [branch, phase, gamma_nat hpos, Nat.cast_add, Nat.cast_one] using
    (sin_nat_ratio_zero_iff n (Nat.factorial (n - 1) + 1) hpos).trans hw.symm

private theorem gamma_differentiable {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x := by
  apply Real.differentiableAt_Gamma
  intro m
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  exact (show -(m : ℝ) < x by linarith).ne'

private theorem gamma_deriv_positive {n : ℕ} (hn : 2 ≤ n) :
    0 < deriv Real.Gamma (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := by linarith
  have hsqrt : Real.sqrt Real.pi < 2 := by
    calc
      Real.sqrt Real.pi < Real.sqrt 4 :=
        (Real.sqrt_lt_sqrt_iff Real.pi_pos.le).mpr Real.pi_lt_four
      _ = 2 := by norm_num
  have hmid : Real.Gamma (3 / 2 : ℝ) < 1 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    linarith
  have hfact : 1 ≤ Nat.factorial (n - 1) := Nat.factorial_pos _
  have hgamma : (1 : ℝ) ≤ Real.Gamma (n : ℝ) := by
    rw [gamma_nat (by omega : 0 < n)]
    exact_mod_cast hfact
  have hmidPos : (3 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    change (0 : ℝ) < 3 / 2
    norm_num
  have hlt : (3 / 2 : ℝ) < (n : ℝ) := by linarith
  have hslope := Real.convexOn_Gamma.slope_le_deriv hmidPos (Set.mem_Ioi.mpr hnPos) hlt
    (gamma_differentiable hnPos)
  refine lt_of_lt_of_le ?_ hslope
  rw [slope_def_field]
  exact div_pos (sub_pos.mpr (hmid.trans_le hgamma)) (sub_pos.mpr hlt)

private theorem branch_derivative {n : ℕ} (hn : 2 ≤ n) :
    ∃ d : ℝ, HasDerivAt (branch n) d (n : ℝ) ∧ (branch n (n : ℝ) = 0 → d ≠ 0) := by
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
  have hGamma := (gamma_differentiable hnPos).hasDerivAt
  have hphase : HasDerivAt (phase n) (Real.pi * deriv Real.Gamma (n : ℝ) / (n : ℝ))
      (n : ℝ) :=
    ((hGamma.add_const 1).const_mul Real.pi).div_const (n : ℝ)
  refine ⟨_, hphase.sin, ?_⟩
  intro hz
  have hcos : Real.cos (phase n (n : ℝ)) ≠ 0 := by
    have hsin : Real.sin (phase n (n : ℝ)) = 0 := hz
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with h | h <;> rw [h] <;> norm_num
  exact mul_ne_zero hcos
    (div_ne_zero (mul_ne_zero Real.pi_ne_zero (gamma_deriv_positive hn).ne') hnPos.ne')

private theorem right_quadratic_iff (g : ℝ → ℝ) (a : ℝ) :
    (g =O[𝓝[>] a] fun x => (x - a) ^ 2) ↔
      ∃ C δ : ℝ, 0 < δ ∧ ∀ x : ℝ, a < x → x < a + δ → |g x| ≤ C * (x - a) ^ 2 := by
  rw [isBigO_iff]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨b, hb, hbound⟩ := (nhdsGT_basis a).eventually_iff.mp hC
    refine ⟨C, b - a, sub_pos.mpr hb, ?_⟩
    intro x hx hxb
    have hmem : x ∈ Set.Ioo a b := ⟨hx, by linarith⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x - a))] using hbound hmem
  · rintro ⟨C, δ, hδ, hbound⟩
    refine ⟨C, (nhdsGT_basis a).eventually_iff.mpr ⟨a + δ, by linarith, ?_⟩⟩
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x - a))] using hbound x hx.1 hx.2

private theorem right_deriv_zero {g : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt g d a)
    (hz : g a = 0) (hbig : g =O[𝓝[>] a] fun x => (x - a) ^ 2) : d = 0 := by
  have hnorm : g =O[𝓝[>] a] fun x => ‖x - a‖ ^ 2 := by
    simpa only [← norm_pow] using hbig.norm_right
  have hsmall := hnorm.trans_isLittleO
    ((isLittleO_pow_sub_sub (m := 2) a (by decide)).mono nhdsWithin_le_nhds)
  have hzero : HasDerivWithinAt g 0 (Set.Ioi a) a := by
    apply hasDerivWithinAt_iff_isLittleO.mpr
    simpa only [hz, sub_zero, smul_zero] using hsmall
  exact UniqueDiffWithinAt.eq_deriv (Set.Ioi a) (uniqueDiffWithinAt_Ioi a)
    hd.hasDerivWithinAt hzero

theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    ((t n = 0 ∧ ∃ C δ : ℝ, 0 < δ ∧ ∀ x : ℝ, (n : ℝ) < x → x < n + δ →
        |t x| ≤ C * (x - n) ^ 2) ↔ (n.Prime ∧ (n + 2).Prime)) := by
  intro n hn
  have hn₂ : 2 ≤ n + 2 := by omega
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
  have hfirst := branch_zero_iff_prime hn
  have hsecond : branch (n + 2) ((n : ℝ) + 2) = 0 ↔ (n + 2).Prime := by
    simpa only [hcast] using branch_zero_iff_prime hn₂
  have hvalue : t (n : ℝ) = branchProduct n (n : ℝ) :=
    t_eq_branchProduct le_rfl (by linarith)
  have heq : t =ᶠ[𝓝[>] (n : ℝ)] branchProduct n := by
    refine (nhdsGT_basis (n : ℝ)).eventually_iff.mpr ⟨(n : ℝ) + 1, by linarith, ?_⟩
    intro x hx
    exact t_eq_branchProduct hx.1.le hx.2
  obtain ⟨d₁, hd₁, hne₁⟩ := branch_derivative hn
  obtain ⟨d₂, hd₂, hne₂⟩ := branch_derivative hn₂
  have hshift : HasDerivAt (fun x : ℝ => x + 2) 1 (n : ℝ) :=
    (hasDerivAt_id' (n : ℝ)).add_const 2
  have hd₂' : HasDerivAt (fun x : ℝ => branch (n + 2) (x + 2)) d₂ (n : ℝ) := by
    simpa only [Function.comp_def, mul_one] using hd₂.comp_of_eq (n : ℝ) hshift hcast
  constructor
  · rintro ⟨hz, hquad⟩
    have hz' := hvalue.symm.trans hz
    have hbig := (right_quadratic_iff t (n : ℝ)).mpr hquad
    have hdProduct : HasDerivAt (branchProduct n)
        (d₁ * branch (n + 2) ((n : ℝ) + 2) + branch n (n : ℝ) * d₂) (n : ℝ) :=
      hd₁.fun_mul hd₂'
    have hlinear := right_deriv_zero hdProduct hz' (heq.symm.trans_isBigO hbig)
    change branch n (n : ℝ) * branch (n + 2) ((n : ℝ) + 2) = 0 at hz'
    rcases mul_eq_zero.mp hz' with h₁ | h₂
    · rw [h₁, zero_mul, add_zero] at hlinear
      have h₂ := (mul_eq_zero.mp hlinear).resolve_left (hne₁ h₁)
      exact ⟨hfirst.mp h₁, hsecond.mp h₂⟩
    · rw [h₂, mul_zero, zero_add] at hlinear
      have h₂' : branch (n + 2) ((n + 2 : ℕ) : ℝ) = 0 := by
        rw [hcast]
        exact h₂
      have h₁ := (mul_eq_zero.mp hlinear).resolve_right (hne₂ h₂')
      exact ⟨hfirst.mp h₁, hsecond.mp h₂⟩
  · rintro ⟨hp₁, hp₂⟩
    have hz₁ := hfirst.mpr hp₁
    have hz₂ := hsecond.mpr hp₂
    have hupper₁ : branch n =O[𝓝 (n : ℝ)] fun x : ℝ => x - (n : ℝ) := by
      simpa only [hz₁, sub_zero] using hd₁.isBigO_sub
    have hupper₂ : (fun x : ℝ => branch (n + 2) (x + 2)) =O[𝓝 (n : ℝ)]
        fun x : ℝ => x - (n : ℝ) := by
      simpa only [hz₂, sub_zero] using hd₂'.isBigO_sub
    have hupper : branchProduct n =O[𝓝 (n : ℝ)] fun x : ℝ => (x - (n : ℝ)) ^ 2 := by
      change (fun x : ℝ => branch n x * branch (n + 2) (x + 2)) =O[𝓝 (n : ℝ)]
        fun x : ℝ => (x - (n : ℝ)) ^ 2
      simpa only [pow_two] using hupper₁.mul hupper₂
    refine ⟨?_, (right_quadratic_iff t (n : ℝ)).mp ?_⟩
    · simp only [hvalue, branchProduct, hz₁, zero_mul]
    · exact heq.trans_isBigO (hupper.mono nhdsWithin_le_nhds)

end TwinPrimeZerosProof

theorem OMA.solution : type_of% @OMA.S_mo_141666.main := TwinPrimeZerosProof.main_proof
