import OMAStatements.S_mo_231938_c2

namespace OMA.S_mo_231938_c2

noncomputable section

open scoped ComplexConjugate

/- Finite sums of exponentials with real exponents. -/

private def wave (a : ℝ) (z : ℂ) : ℂ := Complex.exp (a * z)

private def waves : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range wave)

private lemma wave_mem (a : ℝ) : wave a ∈ waves :=
  Submodule.subset_span (R := ℂ) (s := Set.range wave) (Set.mem_range_self a)

private lemma const_mem (c : ℂ) : (fun _ : ℂ => c) ∈ waves := by
  have he : (fun _ : ℂ => c) = c • wave 0 := by
    funext z
    change c = c * Complex.exp ((↑(0 : ℝ) : ℂ) * z)
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [he]
  exact waves.smul_mem c (wave_mem 0)

private lemma waves_mul {f g : ℂ → ℂ} (hf : f ∈ waves) (hg : g ∈ waves) :
    f * g ∈ waves := by
  refine Submodule.span_induction₂ (R := ℂ) (s := Set.range wave) (t := Set.range wave)
    (p := fun x y _ _ => x * y ∈ waves) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have he : wave a * wave b = wave (a + b) := by
      funext z
      change wave a z * wave b z = wave (a + b) z
      simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [he]
    exact wave_mem _
  · intro y _
    rw [zero_mul]
    exact waves.zero_mem
  · intro x _
    rw [mul_zero]
    exact waves.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact waves.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact waves.add_mem hy hz
  · intro c x y _ _ h
    rw [smul_mul_assoc]
    exact waves.smul_mem c h
  · intro c x y _ _ h
    rw [mul_smul_comm]
    exact waves.smul_mem c h

private lemma waves_eval {σ : Type} (v : ℂ → σ → ℂ)
    (hv : ∀ i, (fun z => v z i) ∈ waves) (P : MvPolynomial σ ℂ) :
    (fun z => MvPolynomial.eval (v z) P) ∈ waves := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact const_mem c
  | add P Q ih jh =>
    simp only [map_add]
    exact waves.add_mem ih jh
  | mul_X P i ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact waves_mul ih (hv i)

/- A restriction which separates the characters detects every such sum. -/
set_option maxHeartbeats 400000 in
private lemma waves_zero {D : Type} [Monoid D] (t : D → ℂ)
    (ht : t 1 = 0) (hm : ∀ x y, t (x * y) = t x + t y)
    (sep : ∀ a b, (∀ x, wave a (t x) = wave b (t x)) → a = b)
    {f : ℂ → ℂ} (hf : f ∈ waves) (hz : ∀ x, f (t x) = 0) : f = 0 := by
  let χ : ℝ → D →* ℂ := fun a =>
    { toFun := fun x => wave a (t x)
      map_one' := by simp only [wave, ht, mul_zero, Complex.exp_zero]
      map_mul' := by
        intro x y
        simp only [wave, hm, mul_add, Complex.exp_add] }
  have hinj : Function.Injective χ := by
    intro a b e
    exact sep a b (fun x => congrArg (fun u : D →* ℂ => u x) e)
  let L : (ℂ → ℂ) →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun g x => g (t x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hli : LinearIndependent ℂ (L ∘ wave) :=
    (linearIndependent_monoidHom D ℂ).comp χ hinj
  change f ∈ Submodule.span ℂ (Set.range wave) at hf
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  change Finsupp.linearCombination ℂ wave c = f at hc
  have hL : L f = 0 := funext hz
  have hc0 : c = 0 := by
    apply (linearIndependent_iff.mp hli) c
    rw [← Finsupp.apply_linearCombination, hc, hL]
  rw [← hc, hc0, map_zero]

private lemma waves_nat {f : ℂ → ℂ} (hf : f ∈ waves)
    (hz : ∀ m : ℕ, f m = 0) : f = 0 := by
  refine waves_zero (fun x : Multiplicative ℕ => (x.toAdd : ℂ)) ?_ ?_ ?_ hf
    (fun x => hz x.toAdd)
  · rw [toAdd_one, Nat.cast_zero]
  · intro x y
    rw [toAdd_mul, Nat.cast_add]
  · intro a b h
    have e := h (Multiplicative.ofAdd 1)
    simp only [toAdd_ofAdd, Nat.cast_one, wave, mul_one,
      ← Complex.ofReal_exp, Complex.ofReal_inj] at e
    exact Real.exp_injective e

private lemma wave_separate (a b : ℝ)
    (h : ∀ r : ℝ, wave a (r * Complex.I) = wave b (r * Complex.I)) : a = b := by
  by_contra hab
  let r := Real.pi / (a - b)
  have hr : (a - b) * r = Real.pi := mul_div_cancel₀ _ (sub_ne_zero.mpr hab)
  have he : (a : ℂ) * (r * Complex.I) - (b : ℂ) * (r * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by
    rw [← sub_mul, ← mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hr]
  have he' := congrArg Complex.exp he
  have eq := h r
  unfold wave at eq
  rw [Complex.exp_sub, eq, div_self (Complex.exp_ne_zero _), Complex.exp_pi_mul_I] at he'
  have hreal := congrArg Complex.re he'
  rw [Complex.one_re, Complex.neg_re, Complex.one_re] at hreal
  norm_num at hreal

private lemma waves_imag {f g : ℂ → ℂ} (hf : f ∈ waves) (hg : g ∈ waves)
    (h : ∀ r : ℝ, f (r * Complex.I) = g (r * Complex.I)) : f = g := by
  apply sub_eq_zero.mp
  refine waves_zero (fun x : Multiplicative ℝ => (x.toAdd : ℂ) * Complex.I)
    ?_ ?_ ?_ (waves.sub_mem hf hg) ?_
  · rw [toAdd_one, Complex.ofReal_zero, zero_mul]
  · intro x y
    rw [toAdd_mul, Complex.ofReal_add, add_mul]
  · intro a b e
    exact wave_separate a b (fun r => e (Multiplicative.ofAdd r))
  · intro x
    exact sub_eq_zero.mpr (h x.toAdd)


private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Gen (n : ℕ) := GL (Fin n) ℂ

variable {n : ℕ}

private def HasWaves (F : ℂ → Mat n) : Prop :=
  ∀ i j, (fun z => F z i j) ∈ waves

private lemma fixed_matrix (A : Mat n) : HasWaves (fun _ => A) :=
  fun i j => const_mem (A i j)

private lemma matrix_product {F B : ℂ → Mat n} (hF : HasWaves F) (hB : HasWaves B) :
    HasWaves (fun z => F z * B z) := by
  intro i j
  have h : (∑ k : Fin n, (fun z => F z i k) * (fun z => B z k j)) ∈ waves :=
    waves.sum_mem fun k _ => waves_mul (hF i k) (hB k j)
  rw [Finset.sum_fn] at h
  exact h

private lemma matrix_eq_imag {F B : ℂ → Mat n} (hF : HasWaves F) (hB : HasWaves B)
    (h : ∀ r : ℝ, F (r * Complex.I) = B (r * Complex.I)) (z : ℂ) : F z = B z := by
  apply Matrix.ext
  intro i j
  have e := waves_imag (hF i j) (hB i j)
    (fun r => congrArg (fun M : Mat n => M i j) (h r))
  exact congrFun e z

/- Exponentiate a real diagonal in a fixed orthonormal basis. -/
private def pathMat (U : unitary (Mat n)) (a : Fin n → ℝ) (z : ℂ) : Mat n :=
  Unitary.conjStarAlgAut ℂ (Mat n) U (Matrix.diagonal fun i => wave (a i) z)

private lemma path_zero (U : unitary (Mat n)) (a : Fin n → ℝ) : pathMat U a 0 = 1 := by
  simp only [pathMat, wave, mul_zero, Complex.exp_zero, Matrix.diagonal_one, map_one]

private lemma path_add (U : unitary (Mat n)) (a : Fin n → ℝ) (z w : ℂ) :
    pathMat U a (z + w) = pathMat U a z * pathMat U a w := by
  unfold pathMat
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  simp only [wave, mul_add, Complex.exp_add]

private lemma path_star (U : unitary (Mat n)) (a : Fin n → ℝ) (z : ℂ) :
    star (pathMat U a z) = pathMat U a (conj z) := by
  unfold pathMat
  rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  apply congrArg (Unitary.conjStarAlgAut ℂ (Mat n) U)
  apply congrArg Matrix.diagonal
  funext i
  change conj (Complex.exp ((a i : ℂ) * z)) = Complex.exp ((a i : ℂ) * conj z)
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma path_entries (U : unitary (Mat n)) (a : Fin n → ℝ) :
    HasWaves (pathMat U a) := by
  have hd : HasWaves (fun z => Matrix.diagonal fun i => wave (a i) z) := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact wave_mem _
    · simp only [Matrix.diagonal_apply, if_neg hij]
      exact const_mem 0
  change HasWaves (fun z => pathMat U a z)
  simp only [pathMat, Unitary.conjStarAlgAut_apply]
  exact matrix_product (matrix_product (fixed_matrix U.val) hd) (fixed_matrix (star U.val))

private structure Flow (n : ℕ) where
  p : ℂ → Gen n
  zero : p 0 = 1
  add : ∀ z w, p (z + w) = p z * p w
  adj : ∀ z, star (p z) = p (conj z)
  entries : HasWaves (fun z => (p z).val)

private def spectralFlow (U : unitary (Mat n)) (a : Fin n → ℝ) : Flow n where
  p z := ⟨pathMat U a z, pathMat U a (-z),
    by rw [← path_add, add_neg_cancel, path_zero],
    by rw [← path_add, neg_add_cancel, path_zero]⟩
  zero := Units.ext (path_zero U a)
  add z w := Units.ext (path_add U a z w)
  adj z := Units.ext (path_star U a z)
  entries := path_entries U a

open scoped ComplexOrder in
set_option maxHeartbeats 400000 in
private lemma spectral_flow_exists (b : Gen n) : ∃ f : Flow n, f.p 1 = star b * b := by
  have hp : (star b.val * b.val).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (x := (1 : Mat n)) b.isUnit).mpr Matrix.PosDef.one
    rwa [mul_one] at h
  let a := fun i => Real.log (hp.1.eigenvalues i)
  refine ⟨spectralFlow hp.1.eigenvectorUnitary a, Units.ext ?_⟩
  change pathMat hp.1.eigenvectorUnitary a 1 = star b.val * b.val
  have he : (fun i => wave (a i) 1) = (RCLike.ofReal (K := ℂ) ∘ hp.1.eigenvalues) := by
    funext i
    change Complex.exp ((Real.log (hp.1.eigenvalues i) : ℂ) * 1) =
      (hp.1.eigenvalues i : ℂ)
    rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (hp.eigenvalues_pos i)]
  unfold pathMat
  rw [he]
  exact hp.1.spectral_theorem.symm

private lemma flow_nat (f : Flow n) (m : ℕ) : f.p m = f.p 1 ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, f.zero, pow_zero]
  | succ m ih => rw [Nat.cast_succ, f.add, ih, pow_succ]

private lemma flow_unitary (f : Flow n) (r : ℝ) :
    star (f.p (r * Complex.I)) * f.p (r * Complex.I) = 1 := by
  rw [f.adj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← f.add,
    neg_add_cancel, f.zero]

private lemma flow_commute (f : Flow n) (y : Gen n)
    (h : ∀ r : ℝ, f.p (r * Complex.I) * y = y * f.p (r * Complex.I))
    (z : ℂ) : f.p z * y = y * f.p z := by
  apply Units.ext
  exact matrix_eq_imag (matrix_product f.entries (fixed_matrix y.val))
    (matrix_product (fixed_matrix y.val) f.entries)
    (fun r => congrArg Units.val (h r)) z


/- Work with the original abstract group throughout, using a conjugated
   representation to put the adjoint and the polynomial equations together. -/
private def rep (G : Subgroup (Gen n)) (h : Gen n) : G →* Gen n :=
  (MulAut.conj h).toMonoidHom.comp G.subtype

private lemma algebraic_closed {G : Subgroup (Gen n)} (hG : IsAlgebraic G) :
    IsClosed (G : Set (Gen n)) := by
  obtain ⟨S, hS⟩ := hG
  have he : (G : Set (Gen n)) = ⋂ P ∈ S, {x : Gen n |
      MvPolynomial.eval (fun ij => x.val ij.1 ij.2) P = 0} := by
    apply Set.ext
    intro x
    rw [Set.mem_iInter₂]
    exact hS x
  rw [he]
  apply isClosed_biInter
  intro P _
  have hv : Continuous (fun x : Gen n => x.val) := Units.continuous_val
  have hc : Continuous (fun x : Gen n => fun ij : Fin n × Fin n => x.val ij.1 ij.2) :=
    continuous_pi fun ij => hv.matrix_elem ij.1 ij.2
  exact isClosed_eq ((MvPolynomial.continuous_eval P).comp hc) continuous_const

private lemma rep_closed {G : Subgroup (Gen n)} (hG : IsAlgebraic G) (h : Gen n) :
    Topology.IsClosedEmbedding (rep G h) :=
  (Homeomorph.mulRight h⁻¹).isClosedEmbedding.comp
    ((Homeomorph.mulLeft h).isClosedEmbedding.comp
      (algebraic_closed hG).isClosedEmbedding_subtypeVal)

private lemma in_rep {G : Subgroup (Gen n)} {h y : Gen n} :
    (∃ x : G, rep G h x = y) ↔ (MulAut.conj h).symm y ∈ G := by
  constructor
  · rintro ⟨x, rfl⟩
    change (MulAut.conj h).symm ((MulAut.conj h) x.val) ∈ G
    rw [MulEquiv.symm_apply_apply]
    exact x.property
  · intro hy
    exact ⟨⟨_, hy⟩, (MulAut.conj h).apply_symm_apply y⟩

set_option maxHeartbeats 400000 in
private lemma algebraic_flow {G : Subgroup (Gen n)} (hG : IsAlgebraic G)
    (h : Gen n) (f : Flow n) (hf : ∃ x : G, rep G h x = f.p 1) (z : ℂ) :
    ∃ x : G, rep G h x = f.p z := by
  have h1 := in_rep.mp hf
  have hm (m : ℕ) : (MulAut.conj h).symm (f.p m) ∈ G := by
    rw [flow_nat, map_pow]
    exact G.pow_mem h1 m
  obtain ⟨S, hS⟩ := hG
  let F := fun w => ((MulAut.conj h).symm (f.p w)).val
  have hF : HasWaves F :=
    matrix_product (matrix_product (fixed_matrix (h⁻¹).val) f.entries) (fixed_matrix h.val)
  let v := fun w (ij : Fin n × Fin n) => F w ij.1 ij.2
  apply in_rep.mpr
  apply (hS _).mpr
  intro P hP
  have he := waves_nat (waves_eval v (fun ij => hF ij.1 ij.2) P)
    (fun m => (hS _).mp (hm m) P hP)
  exact congrFun he z

private def HasRoots {A : Type} [Group A] (ρ : A →* Gen n) : Prop :=
  ∀ b : A, ∃ q : A, star (ρ q) = ρ q ∧ ρ q * ρ q = star (ρ b) * ρ b ∧
    (∃ r : A, star (ρ r) * ρ r = ρ q) ∧
    ∀ y : Gen n, (∀ u : A, star (ρ u) * ρ u = 1 → ρ u * y = y * ρ u) →
      ρ q * y = y * ρ q

set_option maxHeartbeats 400000 in
private lemma rep_roots {G : Subgroup (Gen n)} (hG : IsAlgebraic G) (h : Gen n)
    (hs : ∀ g ∈ G, ∃ g' ∈ G, h * g' * h⁻¹ = star (h * g * h⁻¹)) :
    HasRoots (rep G h) := by
  intro b
  obtain ⟨f, hf⟩ := spectral_flow_exists (rep G h b)
  obtain ⟨b', hb', eb⟩ := hs b.val b.property
  have he : rep G h ⟨b', hb'⟩ = star (rep G h b) := eb
  have h1 : ∃ x : G, rep G h x = f.p 1 := by
    refine ⟨(⟨b', hb'⟩ : G) * b, ?_⟩
    rw [map_mul, he, hf]
  have hall := algebraic_flow hG h f h1
  let t : ℝ := 1 / 2
  obtain ⟨q, hq⟩ := hall t
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [hq, f.adj, Complex.conj_ofReal]
  · have ht : (t : ℂ) + t = 1 := by
      have h2 : t + t = 1 := by norm_num [t]
      rw [← Complex.ofReal_add, h2, Complex.ofReal_one]
    rw [hq, ← f.add, ht, hf]
  · let s : ℝ := 1 / 4
    have h2 : s + s = t := by norm_num [s, t]
    obtain ⟨r, hr⟩ := hall s
    refine ⟨r, ?_⟩
    rw [hr, f.adj, Complex.conj_ofReal, ← f.add, ← Complex.ofReal_add, h2, hq]
  · intro y hy
    rw [hq]
    apply flow_commute
    intro r
    obtain ⟨u, hu⟩ := hall (r * Complex.I)
    rw [← hu]
    apply hy
    rw [hu]
    exact flow_unitary f r

private lemma roots_centralize {A : Type} [Group A] {ρ : A →* Gen n}
    (hr : HasRoots ρ) (y : Gen n)
    (hy : ∀ u : A, star (ρ u) * ρ u = 1 → ρ u * y = y * ρ u)
    (b : A) : ρ b * y = y * ρ b := by
  obtain ⟨q, hq, he, _, hc⟩ := hr b
  have hu : star (ρ (b * q⁻¹)) * ρ (b * q⁻¹) = 1 := by
    rw [map_mul, map_inv, star_mul, star_inv, hq, mul_assoc, ← mul_assoc (star (ρ b)),
      ← he, mul_inv_cancel_right, inv_mul_cancel]
  have h1 := hy _ hu
  have h2 := hc y hy
  calc
    ρ b * y = (ρ (b * q⁻¹) * ρ q) * y := by
      rw [← map_mul, inv_mul_cancel_right]
    _ = y * (ρ (b * q⁻¹) * ρ q) := by rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    _ = y * ρ b := by rw [← map_mul, inv_mul_cancel_right]


/- A proper energy on GL. Its second summand is the same squared norm
   in the contragredient representation. -/
private def sqSize (M : Mat n) : ℝ := (Matrix.trace (star M * M)).re

private lemma sqSize_eq (M : Mat n) :
    sqSize M = ∑ j, ∑ i, Complex.normSq (M i j) := by
  simp only [sqSize, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re]

private lemma sqSize_nonneg (M : Mat n) : 0 ≤ sqSize M := by
  rw [sqSize_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma entry_bound (M : Mat n) (i j : Fin n) :
    Complex.normSq (M i j) ≤ sqSize M := by
  rw [sqSize_eq]
  calc
    _ ≤ ∑ k, Complex.normSq (M k j) :=
      Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ l, ∑ k, Complex.normSq (M k l) :=
      Finset.single_le_sum (f := fun l => ∑ k, Complex.normSq (M k l))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j)

private lemma sqSize_pos {M : Mat n} (hM : M ≠ 0) : 0 < sqSize M := by
  apply lt_of_not_ge
  intro h
  apply hM
  apply Matrix.ext
  intro i j
  change M i j = 0
  exact Complex.normSq_eq_zero.mp
    (le_antisymm ((entry_bound M i j).trans h) (Complex.normSq_nonneg _))

private lemma sqSize_star (M : Mat n) : sqSize (star M) = sqSize M := by
  unfold sqSize
  rw [star_star, Matrix.trace_mul_comm]

private lemma sqSize_cont : Continuous (sqSize (n := n)) := by
  have hi : Continuous (fun M : Mat n => M) := continuous_id
  have hc : Continuous (fun M : Mat n => star M * M) := hi.star.mul hi
  exact Complex.continuous_re.comp hc.matrix_trace

private def dualGL : Gen n →* Gen n where
  toFun x := star x⁻¹
  map_one' := by rw [inv_one, star_one]
  map_mul' x y := by rw [mul_inv_rev, star_mul]

private lemma dual_star (x : Gen n) : dualGL (star x) = star (dualGL x) := by
  change star ((star x)⁻¹) = star (star x⁻¹)
  rw [star_inv, star_star, star_star]

private def energy (x : Gen n) : ℝ := sqSize x.val + sqSize (dualGL x).val

private lemma energy_cont : Continuous (energy (n := n)) := by
  have hv : Continuous (fun x : Gen n => x.val) := Units.continuous_val
  have hd : Continuous (fun x : Gen n => star x⁻¹) := continuous_inv.star
  exact (sqSize_cont.comp hv).add (sqSize_cont.comp (hv.comp hd))

private def box (n : ℕ) (c : ℝ) : Set (Mat n) :=
  (Metric.closedBall (0 : ℂ) (Real.sqrt c)).matrix

private lemma box_compact (n : ℕ) (c : ℝ) : IsCompact (box n c) :=
  (isCompact_closedBall (0 : ℂ) (Real.sqrt c)).matrix (m := Fin n) (n := Fin n)

private lemma in_box {M : Mat n} {c : ℝ} (h : sqSize M ≤ c) : M ∈ box n c := by
  intro i j
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def]
  exact Real.sqrt_le_sqrt ((entry_bound M i j).trans h)

set_option maxHeartbeats 400000 in
private lemma energy_compact (c : ℝ) :
    IsCompact {x : Gen n | energy x ≤ c} := by
  have hk := box_compact n c
  have hp := hk.prod (hk.image MulOpposite.continuous_op)
  have ht := Units.isClosedEmbedding_embedProduct.isCompact_preimage hp
  refine ht.of_isClosed_subset (isClosed_le energy_cont continuous_const) ?_
  intro x hx
  change sqSize x.val + sqSize (star (x⁻¹).val) ≤ c at hx
  rw [sqSize_star] at hx
  have h1 := sqSize_nonneg x.val
  have h2 := sqSize_nonneg (x⁻¹).val
  have h3 : sqSize x.val ≤ c := by linarith only [hx, h2]
  have h4 : sqSize (x⁻¹).val ≤ c := by linarith only [hx, h1]
  exact ⟨in_box h3, ⟨(x⁻¹).val, in_box h4, rfl⟩⟩


/- The midpoint identity, with the defect written as a square. -/
private def pairing (x y : Gen n) : ℝ := (Matrix.trace (star x * y).val).re

private lemma norm_diff (u v : Gen n) :
    sqSize (u.val - v.val) = pairing u u - pairing v u - (pairing u v - pairing v v) := by
  change (Matrix.trace (star (u.val - v.val) * (u.val - v.val))).re =
    (Matrix.trace (star u.val * u.val)).re - (Matrix.trace (star v.val * u.val)).re -
      ((Matrix.trace (star u.val * v.val)).re - (Matrix.trace (star v.val * v.val)).re)
  rw [star_sub, mul_sub, sub_mul, sub_mul]
  simp only [Matrix.trace_sub, Complex.sub_re]

private lemma pair_eq {u v a b : Gen n} (h : star u * v = star a * b) :
    pairing u v = pairing a b :=
  congrArg (fun x : Gen n => (Matrix.trace x.val).re) h

private lemma defect (b q r x : Gen n) (hq : star q = q)
    (hb : q * q = star b * b) (hr : star r * r = q) :
    sqSize ((q * x).val - x.val) =
      sqSize (b * x).val - sqSize (r * x).val - (sqSize (r * x).val - sqSize x.val) := by
  have h1 : pairing (q * x) (q * x) = pairing (b * x) (b * x) := by
    apply pair_eq
    rw [star_mul, hq, star_mul, mul_assoc, mul_assoc (star x) (star b),
      ← mul_assoc q, hb, mul_assoc (star b)]
  have h2 : pairing x (q * x) = pairing (r * x) (r * x) := by
    apply pair_eq
    rw [star_mul, mul_assoc (star x) (star r), ← mul_assoc (star r), hr]
  have h3 : pairing (q * x) x = pairing x (q * x) := by
    apply pair_eq
    rw [star_mul, hq, mul_assoc]
  rw [norm_diff, h1, h3, h2] <;> rfl

set_option maxHeartbeats 400000 in
private lemma energy_drop (b q r x : Gen n) (hq : star q = q)
    (hb : q * q = star b * b) (hr : star r * r = q) (hne : star b * b ≠ 1) :
    2 * energy (r * x) < energy (b * x) + energy x := by
  have hd : (q * x).val - x.val ≠ 0 := by
    intro he
    have eq : q * x = x := Units.ext (sub_eq_zero.mp he)
    have hq1 : q = 1 := mul_right_cancel (eq.trans (one_mul x).symm)
    apply hne
    rw [← hb, hq1, one_mul]
  have h1 := sqSize_pos hd
  rw [defect b q r x hq hb hr] at h1
  have hq' : star (dualGL q) = dualGL q := by rw [← dual_star, hq]
  have hb' : dualGL q * dualGL q = star (dualGL b) * dualGL b := by
    rw [← map_mul, hb, map_mul, dual_star]
  have hr' : star (dualGL r) * dualGL r = dualGL q := by
    rw [← dual_star, ← map_mul, hr]
  have h2 := sqSize_nonneg ((dualGL q * dualGL x).val - (dualGL x).val)
  rw [defect _ _ _ _ hq' hb' hr'] at h2
  simp only [energy, map_mul]
  linarith only [h1, h2]

private lemma unitary_energy (x : Gen n) (hx : star x * x = 1) :
    energy x = energy (1 : Gen n) := by
  have hd : dualGL x = x := by
    change star x⁻¹ = x
    rw [inv_eq_of_mul_eq_one_left hx, star_star]
  have he : pairing x x = pairing (1 : Gen n) 1 := by
    apply pair_eq
    rw [hx, star_one, one_mul]
  change sqSize x.val = sqSize (1 : Gen n).val at he
  unfold energy
  rw [hd, map_one, he]

private def unitPart (n : ℕ) : Subgroup (Gen n) where
  carrier := {x | star x * x = 1}
  one_mem' := by change star (1 : Gen n) * 1 = 1; rw [star_one, one_mul]
  mul_mem' := by
    intro x y hx hy
    change star x * x = 1 at hx
    change star (x * y) * (x * y) = 1
    rw [star_mul, mul_assoc, ← mul_assoc (star x), hx, one_mul]
    exact hy
  inv_mem' := by
    intro x hx
    change star x * x = 1 at hx
    change star x⁻¹ * x⁻¹ = 1
    have hs : star x = x⁻¹ := eq_inv_of_mul_eq_one_left hx
    rw [star_inv, hs, inv_inv, mul_inv_cancel]

private lemma unitPart_compact (n : ℕ) : IsCompact (unitPart n : Set (Gen n)) := by
  have hi : Continuous (fun x : Gen n => x) := continuous_id
  have hc : IsClosed {x : Gen n | star x * x = 1} :=
    isClosed_eq (hi.star.mul hi) continuous_const
  refine (energy_compact (n := n) (energy (1 : Gen n))).of_isClosed_subset hc ?_
  intro x hx
  exact (unitary_energy x hx).le


section AbstractGroup

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {K : Subgroup A}

private def peakSet (K : Subgroup A) (F : A → ℝ) : Set A :=
  {g | ∀ k ∈ K, F (g * k) ≤ F g}

private lemma peak_closed {F : A → ℝ} (hF : Continuous F) :
    IsClosed (peakSet K F) := by
  have he : peakSet K F = ⋂ k ∈ (K : Set A), {g | F (g * k) ≤ F g} := by
    apply Set.ext
    intro g
    rw [Set.mem_iInter₂] <;> rfl
  rw [he]
  apply isClosed_biInter
  intro k _
  have hc : Continuous (fun g : A => g * k) := continuous_mul_const k
  exact isClosed_le (hF.comp hc) hF

private lemma peak_exists {F : A → ℝ} (hF : Continuous F)
    (hK : IsCompact (K : Set A)) (g : A) :
    ∃ k ∈ K, g * k ∈ peakSet K F := by
  have hc : Continuous (fun k : A => g * k) := continuous_const_mul g
  obtain ⟨k, hk, hm⟩ := hK.exists_isMaxOn ⟨1, K.one_mem⟩ (hF.comp hc).continuousOn
  refine ⟨k, hk, ?_⟩
  intro l hl
  rw [mul_assoc]
  exact (isMaxOn_iff.mp hm) _ (K.mul_mem hk hl)

/- Minimize among representatives that maximize F on their own right coset. -/
private lemma minimax {F : A → ℝ} (hF : Continuous F)
    (hp : ∀ c, IsCompact {x | F x ≤ c}) (hK : IsCompact (K : Set A)) :
    ∃ g : A, (∀ k ∈ K, F (g * k) ≤ F g) ∧ ∀ a : A, ∃ k ∈ K, F g ≤ F (a * k) := by
  obtain ⟨k₀, _, h₀⟩ := peak_exists hF hK 1
  let v := 1 * k₀
  have hc := (hp (F v)).inter_right (peak_closed (K := K) hF)
  have hv : v ∈ {x | F x ≤ F v} ∩ peakSet K F := ⟨by show F v ≤ F v; exact le_rfl, h₀⟩
  obtain ⟨g, hg, hm⟩ := hc.exists_isMinOn ⟨v, hv⟩ hF.continuousOn
  refine ⟨g, hg.2, ?_⟩
  intro a
  obtain ⟨k, hk, hk'⟩ := peak_exists hF hK a
  refine ⟨k, hk, ?_⟩
  rcases le_total (F (a * k)) (F v) with h | h
  · exact (isMinOn_iff.mp hm) _ ⟨h, hk'⟩
  · exact le_trans (isMinOn_iff.mp hm v hv) h

variable {ρ : A →* Gen n}

private lemma descent (hr : HasRoots ρ) (b : A) (hne : star (ρ b) * ρ b ≠ 1) :
    ∃ r : A, ∀ x : A,
      2 * energy (ρ (r * x)) < energy (ρ (b * x)) + energy (ρ x) := by
  obtain ⟨q, hq, hb, ⟨r, he'⟩, _⟩ := hr b
  refine ⟨r, fun x => ?_⟩
  rw [map_mul, map_mul]
  exact energy_drop _ _ _ _ hq hb he' hne

private lemma unitarize (he : Topology.IsClosedEmbedding ρ) (hr : HasRoots ρ)
    (hK : IsCompact (K : Set A)) :
    ∃ g : A, ∀ k ∈ K, star (ρ (MulAut.conj g k)) * ρ (MulAut.conj g k) = 1 := by
  let F : A → ℝ := fun x => energy (ρ x)
  have hf : Continuous F := energy_cont.comp he.continuous
  have hp : ∀ c, IsCompact {x | F x ≤ c} := fun c =>
    he.isCompact_preimage (energy_compact c)
  obtain ⟨g, hmax, hmin⟩ := minimax hf hp hK
  refine ⟨g, ?_⟩
  intro k hk
  by_contra hn
  obtain ⟨r, hr'⟩ := descent hr (MulAut.conj g k) hn
  obtain ⟨l, hl, hlow⟩ := hmin (r * g)
  have hd : 2 * F (r * (g * l)) < F (MulAut.conj g k * (g * l)) + F (g * l) :=
    hr' (g * l)
  rw [MulAut.conj_apply, mul_assoc (g * k), inv_mul_cancel_left, mul_assoc g k] at hd
  rw [mul_assoc] at hlow
  linarith only [hd, hlow, hmax l hl, hmax _ (K.mul_mem hk hl)]

private lemma conjugation_closed (g : A) : Topology.IsClosedEmbedding (MulAut.conj g) :=
  (Homeomorph.mulRight g⁻¹).isClosedEmbedding.comp (Homeomorph.mulLeft g).isClosedEmbedding

private lemma maximal_unitary (he : Topology.IsClosedEmbedding ρ) (hr : HasRoots ρ)
    (hK : IsMaximalCompact K) :
    ∃ g : A, ∀ u : A, star (ρ u) * ρ u = 1 → (MulAut.conj g).symm u ∈ K := by
  obtain ⟨g, hg⟩ := unitarize he hr (K := K) hK.1
  let ψ : A →* Gen n := ρ.comp (MulAut.conj g).toMonoidHom
  let L := (unitPart n).comap ψ
  have hψ : Topology.IsClosedEmbedding ψ := he.comp (conjugation_closed g)
  have hc : IsCompact (L : Set A) := hψ.isCompact_preimage (unitPart_compact n)
  have hle : K ≤ L := fun k hk => hg k hk
  have hback : L ≤ K := hK.2 hc hle
  refine ⟨g, ?_⟩
  intro u hu
  apply hback
  change star (ρ (MulAut.conj g ((MulAut.conj g).symm u))) *
    ρ (MulAut.conj g ((MulAut.conj g).symm u)) = 1
  rw [MulEquiv.apply_symm_apply]
  exact hu

private lemma compact_centralizer (he : Topology.IsClosedEmbedding ρ) (hr : HasRoots ρ)
    (hK : IsMaximalCompact K) :
    Subgroup.centralizer (K : Set A) = Subgroup.center A := by
  obtain ⟨g, hg⟩ := maximal_unitary he hr hK
  refine le_antisymm ?_ (Subgroup.center_le_centralizer _)
  intro y hy
  let e := MulAut.conj g
  have hu : ∀ u : A, star (ρ u) * ρ u = 1 → ρ u * ρ (e y) = ρ (e y) * ρ u := by
    intro u h
    have hcomm := Subgroup.mem_centralizer_iff.mp hy (e.symm u) (hg u h)
    have heq := congrArg e hcomm
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at heq
    rw [← map_mul, ← map_mul, heq]
  apply Subgroup.mem_center_iff.mpr
  intro b
  apply e.injective
  apply he.injective
  rw [map_mul e, map_mul e, map_mul ρ, map_mul ρ]
  exact roots_centralize hr _ hu _

private lemma dense_centralizer [T2Space A] {H : Subgroup A} (hle : H ≤ K)
    (hd : (K : Set A) ⊆ closure (H : Set A)) :
    Subgroup.centralizer (H : Set A) = Subgroup.centralizer (K : Set A) := by
  refine le_antisymm ?_ (Subgroup.centralizer_le hle)
  intro y hy
  have hc : IsClosed {x : A | x * y = y * x} :=
    isClosed_eq (continuous_mul_const y) (continuous_const_mul y)
  have hs : (H : Set A) ⊆ {x : A | x * y = y * x} :=
    fun x hx => Subgroup.mem_centralizer_iff.mp hy x hx
  exact Subgroup.mem_centralizer_iff.mpr fun _ hk => closure_minimal hs hc (hd hk)

end AbstractGroup

end

theorem main_proof :
    ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℂ)), IsReductive G →
      ∀ K : Subgroup G, IsMaximalCompact K →
        ∀ H : Subgroup G, H ≤ K → (K : Set G) ⊆ closure (H : Set G) →
          Subgroup.centralizer (H : Set G) = Subgroup.centralizer (K : Set G) ∧
            Subgroup.centralizer (K : Set G) = Subgroup.center G := by
  intro n G hG K hK H hle hd
  obtain ⟨ha, h, hs⟩ := hG
  exact ⟨dense_centralizer hle hd,
    compact_centralizer (rep_closed ha h) (rep_roots ha h hs) hK⟩

end OMA.S_mo_231938_c2

theorem OMA.solution : type_of% @OMA.S_mo_231938_c2.main := OMA.S_mo_231938_c2.main_proof
