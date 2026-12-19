import OMAStatements.S_mo_497694
import Mathlib

open MvPolynomial

namespace Sol

open OMA.S_mo_497694

section Basic

variable {k : Type} [Field k]

/-- `w` is a nonzero vector representing the point `p`. -/
def Rp (p : P2 k) (w : Fin 3 → k) : Prop := ∃ hw : w ≠ 0, p = mkP2 w hw

theorem rp_mk_iff (u : P2Vec k) (w : Fin 3 → k) :
    Rp (Quotient.mk (P2Setoid k) u) w ↔ ∃ c : k, c ≠ 0 ∧ ∀ i, w i = c * u.1 i := by
  constructor
  · rintro ⟨hw, h⟩
    exact (Quotient.exact h : P2Rel u ⟨w, hw⟩)
  · rintro ⟨c, hc, h⟩
    have hw : w ≠ 0 := by
      intro h0
      apply u.2
      funext i
      have h1 := h i
      rw [h0] at h1
      simp only [Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hc
    refine ⟨hw, ?_⟩
    apply Quotient.sound
    exact ⟨c, hc, h⟩

theorem rp_cross {p : P2 k} {w w' : Fin 3 → k} (h : Rp p w) (h' : Rp p w') (i j : Fin 3) :
    w i * w' j = w j * w' i := by
  obtain ⟨hw, rfl⟩ := h
  obtain ⟨hw', he⟩ := h'
  obtain ⟨c, -, hc⟩ := (Quotient.exact he : P2Rel ⟨w, hw⟩ ⟨w', hw'⟩)
  have h1 : w' i = c * w i := hc i
  have h2 : w' j = c * w j := hc j
  rw [h1, h2]; ring

theorem rp_smul {p : P2 k} {w : Fin 3 → k} {c : k} (h : Rp p (fun i => c * w i)) : Rp p w := by
  obtain ⟨hcw, rfl⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl; apply hcw; funext i; simp
  have hw : w ≠ 0 := by
    rintro rfl; apply hcw; funext i; simp
  refine ⟨hw, ?_⟩
  apply Quotient.sound
  refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
  show w i = c⁻¹ * (c * w i)
  rw [inv_mul_cancel_left₀ hc]

theorem mk_eq_iff (u : P2Vec k) (w : Fin 3 → k) (hw : w ≠ 0) :
    @Eq (P2 k) (Quotient.mk (P2Setoid k) u) (mkP2 w hw) ↔ ∀ i j, u.1 i * w j = u.1 j * w i := by
  constructor
  · intro h i j
    obtain ⟨c, -, hc⟩ := (Quotient.exact h : P2Rel u ⟨w, hw⟩)
    have h1 : w i = c * u.1 i := hc i
    have h2 : w j = c * u.1 j := hc j
    rw [h1, h2]; ring
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, u.1 j ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact u.2 (funext hcon)
    have hwj : w j ≠ 0 := by
      intro hwj
      apply hw
      funext i
      have h1 := h j i
      rw [hwj, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hj
    apply Quotient.sound
    refine ⟨w j / u.1 j, div_ne_zero hwj hj, fun i => ?_⟩
    have h1 := h j i
    show w i = w j / u.1 j * u.1 i
    rw [div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination h1

theorem mk_eq_pt100 (u : P2Vec k) :
    @Eq (P2 k) (Quotient.mk (P2Setoid k) u) (pt100 k) ↔ u.1 1 = 0 ∧ u.1 2 = 0 := by
  unfold pt100
  rw [mk_eq_iff]
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 2 0
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem mk_eq_pt010 (u : P2Vec k) :
    @Eq (P2 k) (Quotient.mk (P2Setoid k) u) (pt010 k) ↔ u.1 0 = 0 ∧ u.1 2 = 0 := by
  unfold pt010
  rw [mk_eq_iff]
  constructor
  · intro h
    have h1 := h 0 1
    have h2 := h 2 1
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem mk_eq_pt110 (u : P2Vec k) :
    @Eq (P2 k) (Quotient.mk (P2Setoid k) u) (pt110 k) ↔ u.1 0 = u.1 1 ∧ u.1 2 = 0 := by
  unfold pt110
  rw [mk_eq_iff]
  constructor
  · intro h
    have h1 := h 0 1
    have h2 := h 2 0
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem mk_eq_pt001 (u : P2Vec k) :
    @Eq (P2 k) (Quotient.mk (P2Setoid k) u) (pt001 k) ↔ u.1 0 = 0 ∧ u.1 1 = 0 := by
  unfold pt001
  rw [mk_eq_iff]
  constructor
  · intro h
    have h1 := h 0 2
    have h2 := h 1 2
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem memX_of_two (u : P2Vec k) (h : u.1 2 ≠ 0) :
    Quotient.mk (P2Setoid k) u ∈ X_collinear k := by
  intro hmem
  rcases hmem with h' | h' | h'
  · exact h ((mk_eq_pt100 u).mp h').2
  · exact h ((mk_eq_pt010 u).mp h').2
  · exact h ((mk_eq_pt110 u).mp h').2

theorem two_of_not_memX (u : P2Vec k) (h : Quotient.mk (P2Setoid k) u ∉ X_collinear k) :
    u.1 2 = 0 := by
  by_contra h2
  exact h (memX_of_two u h2)

theorem memX_of_ne (u : P2Vec k) (h0 : u.1 0 ≠ 0) (h1 : u.1 1 ≠ 0) (h01 : u.1 0 ≠ u.1 1) :
    Quotient.mk (P2Setoid k) u ∈ X_collinear k := by
  intro hmem
  rcases hmem with h' | h' | h'
  · exact h1 ((mk_eq_pt100 u).mp h').1
  · exact h0 ((mk_eq_pt010 u).mp h').1
  · exact h01 ((mk_eq_pt110 u).mp h').1

theorem memY_of_ne (u : P2Vec k) (h0 : u.1 0 ≠ 0) (h1 : u.1 1 ≠ 0) :
    Quotient.mk (P2Setoid k) u ∈ Y_noncollinear k := by
  intro hmem
  rcases hmem with h' | h' | h'
  · exact h1 ((mk_eq_pt100 u).mp h').1
  · exact h0 ((mk_eq_pt010 u).mp h').1
  · exact h0 ((mk_eq_pt001 u).mp h').1

theorem pt001_memX : pt001 k ∈ X_collinear k :=
  memX_of_two ⟨![0, 0, 1], fun h => one_ne_zero (congrFun h 2)⟩ (by simp)

theorem pt110_memY : pt110 k ∈ Y_noncollinear k :=
  memY_of_ne ⟨![1, 1, 0], fun h => one_ne_zero (congrFun h 0)⟩ (by simp) (by simp)

theorem not_memY_of_axis (c : Fin 3) (w : P2Vec k) (hw : ∀ i, i ≠ c → w.1 i = 0) :
    Quotient.mk (P2Setoid k) w ∉ Y_noncollinear k := by
  intro hmem
  have hmem' : ¬ ((Quotient.mk (P2Setoid k) w : P2 k) ∈
      ({pt100 k, pt010 k, pt001 k} : Set (P2 k))) := hmem
  fin_cases c
  · exact hmem' (Or.inl ((mk_eq_pt100 w).mpr ⟨hw 1 (by decide), hw 2 (by decide)⟩))
  · exact hmem' (Or.inr (Or.inl ((mk_eq_pt010 w).mpr ⟨hw 0 (by decide), hw 2 (by decide)⟩)))
  · exact hmem' (Or.inr (Or.inr ((mk_eq_pt001 w).mpr ⟨hw 0 (by decide), hw 1 (by decide)⟩)))

/-! Homogeneous polynomials -/

theorem eval_smul_homog {f : MvPolynomial (Fin 3) k} {n : ℕ} (hf : f.IsHomogeneous n)
    (c : k) (v : Fin 3 → k) :
    eval (fun i => c * v i) f = c ^ n * eval v f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [eval_monomial, eval_monomial, hf.degree_eq_sum_deg_support hd]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem vanishesAt_mk {f : MvPolynomial (Fin 3) k} {n : ℕ} (hf : f.IsHomogeneous n)
    (u : P2Vec k) :
    VanishesAt f (Quotient.mk (P2Setoid k) u) ↔ eval u.1 f = 0 := by
  constructor
  · intro h; exact h u rfl
  · intro h v hv
    obtain ⟨c, hc, hcv⟩ := (Quotient.exact hv : P2Rel v u)
    have hv' : v.1 = fun i => c⁻¹ * u.1 i := by
      funext i; rw [hcv i, inv_mul_cancel_left₀ hc]
    rw [hv', eval_smul_homog hf, h, mul_zero]

theorem eval_zero_homog_one {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 1) :
    eval 0 f = 0 := by
  have h := eval_smul_homog hf 0 0
  have h0 : (fun i => (0 : k) * (0 : Fin 3 → k) i) = 0 := by funext i; simp
  rw [h0, pow_one, zero_mul] at h
  exact h

theorem eval_add_homog_one {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 1)
    (v w : Fin 3 → k) :
    eval (v + w) f = eval v f + eval w f := by
  rw [f.as_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : d.degree = 1 := by
    rw [Finsupp.degree_apply]; exact (hf.degree_eq_sum_deg_support hd).symm
  obtain ⟨i, rfl⟩ : d ∈ Set.range (fun a : Fin 3 => Finsupp.single a 1) := by
    rw [Finsupp.range_single_one]; exact h1
  simp only [eval_monomial, Finsupp.prod_single_index, pow_one, pow_zero, Pi.add_apply]
  ring

/-- Standard basis vectors. -/
def E (c : Fin 3) : Fin 3 → k := fun j => if j = c then 1 else 0

theorem eval_lin {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 1) (w : Fin 3 → k) :
    eval w f = ∑ j, w j * eval (E j) f := by
  have hw : w = ((fun i => w 0 * E 0 i) + (fun i => w 1 * E 1 i)) + (fun i => w 2 * E 2 i) := by
    funext i; fin_cases i <;> simp [E]
  conv_lhs => rw [hw]
  rw [eval_add_homog_one hf, eval_add_homog_one hf, eval_smul_homog hf, eval_smul_homog hf,
    eval_smul_homog hf, Fin.sum_univ_three]
  simp only [pow_one]

/-- The grading map `X i ↦ X i * T`. -/
noncomputable def theta : MvPolynomial (Fin 3) k →ₐ[k] Polynomial (MvPolynomial (Fin 3) k) :=
  aeval (fun i => Polynomial.C (X i) * Polynomial.X)

theorem theta_monomial (u : Fin 3 →₀ ℕ) (a : k) :
    theta (monomial u a) = Polynomial.C (monomial u a) * Polynomial.X ^ u.degree := by
  rw [theta, aeval_monomial, monomial_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Finsupp.degree_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul,
    map_prod, map_pow]
  ring

theorem theta_coeff (q : MvPolynomial (Fin 3) k) (m : ℕ) :
    (theta q).coeff m = homogeneousComponent m q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [theta_monomial, Polynomial.coeff_C_mul_X_pow,
      homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]

theorem homog_of_mul {p q : MvPolynomial (Fin 3) k} {n : ℕ} (h : (p * q).IsHomogeneous n)
    (h0 : p * q ≠ 0) : ∃ m, q.IsHomogeneous m := by
  have hT : theta (p * q) = Polynomial.C (p * q) * Polynomial.X ^ n := by
    refine Polynomial.ext fun j => ?_
    rw [theta_coeff, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_of_mem h]
  rw [map_mul] at hT
  have hne : Polynomial.C (p * q) * Polynomial.X ^ n ≠ 0 := by
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    intro h'
    exact h0 ((Polynomial.monomial_eq_zero_iff _ _).mp h')
  have hp : theta p ≠ 0 := fun h' => hne (by rw [← hT, h', zero_mul])
  have hq : theta q ≠ 0 := fun h' => hne (by rw [← hT, h', mul_zero])
  have hd := Polynomial.natDegree_mul hp hq
  have ht := Polynomial.natTrailingDegree_mul hp hq
  rw [hT, Polynomial.natDegree_C_mul_X_pow n _ h0] at hd
  rw [hT, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.natTrailingDegree_monomial h0] at ht
  have h1 := Polynomial.natTrailingDegree_le_natDegree (theta p)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (theta q)
  refine ⟨(theta q).natDegree, ?_⟩
  intro d hd'
  have key : (theta q).coeff d.degree ≠ 0 := by
    rw [theta_coeff]
    intro h'
    apply hd'
    have h3 := congrArg (MvPolynomial.coeff d) h'
    rw [coeff_homogeneousComponent, if_pos rfl] at h3
    simpa using h3
  have hle : d.degree ≤ (theta q).natDegree := Polynomial.le_natDegree_of_ne_zero key
  have hge : (theta q).natTrailingDegree ≤ d.degree :=
    Polynomial.natTrailingDegree_le_of_ne_zero key
  have hdeg : d.degree = (theta q).natDegree := by omega
  rw [Finsupp.degree_eq_weight_one] at hdeg
  exact hdeg

/-! Polynomial identities -/

theorem eq_zero_of_eval_eq_zero_on [Infinite k] (P a : MvPolynomial (Fin 3) k) (ha : a ≠ 0)
    (h : ∀ u : P2Vec k, eval u.1 a ≠ 0 → eval u.1 P = 0) : P = 0 := by
  have h3 : P * a * X 0 = 0 := by
    apply MvPolynomial.funext
    intro u
    simp only [map_mul, eval_X, map_zero]
    by_cases hu : u = 0
    · rw [hu]; simp
    · by_cases hau : eval u a = 0
      · rw [hau]; ring
      · rw [show eval u P = 0 from h ⟨u, hu⟩ hau]; ring
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd h5 ha
  · exact absurd h4 (X_ne_zero 0)

theorem exists_eval_ne_zero [Infinite k] (a : MvPolynomial (Fin 3) k) (ha : a ≠ 0) :
    ∃ u : P2Vec k, eval u.1 a ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact one_ne_zero (eq_zero_of_eval_eq_zero_on (1 : MvPolynomial (Fin 3) k) a ha
    (fun u hu => absurd (hcon u) hu))

theorem eval_aeval_mv (F : Fin 3 → MvPolynomial (Fin 3) k) (Q : MvPolynomial (Fin 3) k)
    (u : Fin 3 → k) :
    eval u (aeval F Q) = eval (fun j => eval u (F j)) Q := by
  have h := MvPolynomial.comp_aeval_apply (R := k) (f := F) (aeval u) Q
  exact h

theorem eval_aeval_poly (L : Fin 3 → Polynomial k) (Q : MvPolynomial (Fin 3) k) (s : k) :
    (aeval L Q).eval s = eval (fun j => (L j).eval s) Q := by
  have h := MvPolynomial.comp_aeval_apply (R := k) (f := L) (Polynomial.aeval s) Q
  exact h

/-! Unique factorisation -/

theorem coprime_div (f g : Fin 3 → MvPolynomial (Fin 3) k)
    (hf : ∀ π : MvPolynomial (Fin 3) k, Prime π → ¬ ∀ i, π ∣ f i)
    (hfg : ∀ i j, f i * g j = f j * g i) (j0 : Fin 3) (hj0 : f j0 ≠ 0) :
    ∃ h : MvPolynomial (Fin 3) k, ∀ i, g i = h * f i := by
  have key : ∀ b a : MvPolynomial (Fin 3) k, b ≠ 0 → (∀ i, a * f i = b * g i) →
      ∃ h : MvPolynomial (Fin 3) k, ∀ i, g i = h * f i := by
    intro b
    induction b using WfDvdMonoid.induction_on_irreducible with
    | zero => intro a h0; exact absurd rfl h0
    | unit u hu =>
      intro a _ hau
      obtain ⟨v, rfl⟩ := hu
      refine ⟨↑v⁻¹ * a, fun i => ?_⟩
      rw [mul_assoc, hau i, Units.inv_mul_cancel_left]
    | mul b π hb hπ ih =>
      intro a _ hab
      have hπp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
      by_cases hdvd : π ∣ a
      · obtain ⟨a', rfl⟩ := hdvd
        apply ih a' hb
        intro i
        have h1 := hab i
        rw [mul_assoc, mul_assoc] at h1
        exact mul_left_cancel₀ hπp.ne_zero h1
      · exfalso
        apply hf π hπp
        intro i
        have h1 : π ∣ a * f i := by
          rw [hab i, mul_assoc]; exact dvd_mul_right _ _
        exact (hπp.dvd_or_dvd h1).resolve_left hdvd
  apply key (f j0) (g j0) hj0
  intro i
  rw [mul_comm]
  exact hfg i j0

/-! Local and global representations of regular maps -/

/-- On the vectors where `a` does not vanish, `φ` is represented by `f`. -/
def RepOn (U : Set (P2 k)) (φ : U → P2 k) (a : MvPolynomial (Fin 3) k)
    (f : Fin 3 → MvPolynomial (Fin 3) k) : Prop :=
  ∀ v : P2Vec k, eval v.1 a ≠ 0 →
    ∃ hq : Quotient.mk (P2Setoid k) v ∈ U, Rp (φ ⟨_, hq⟩) (fun i => eval v.1 (f i))

theorem open_nbhd {W : Set (P2 k)} (hW : IsZariskiOpen W) {p : P2 k} (hp : p ∈ W) :
    ∃ a : MvPolynomial (Fin 3) k, a ≠ 0 ∧
      ∀ v : P2Vec k, eval v.1 a ≠ 0 → Quotient.mk (P2Setoid k) v ∈ W := by
  obtain ⟨S, -, hS⟩ := hW
  have hp' : p ∉ {p : P2 k | ∀ f ∈ S, VanishesAt f p} := by
    rw [← hS]; exact fun h => h hp
  rw [Set.mem_setOf_eq] at hp'
  push_neg at hp'
  obtain ⟨a, haS, hva⟩ := hp'
  unfold VanishesAt at hva
  push_neg at hva
  obtain ⟨v, -, hv⟩ := hva
  refine ⟨a, fun h0 => hv (by rw [h0, map_zero]), fun u hu => ?_⟩
  by_contra hcon
  have h2 : Quotient.mk (P2Setoid k) u ∈ Wᶜ := hcon
  rw [hS] at h2
  have h3 : ∀ f ∈ S, VanishesAt f (Quotient.mk (P2Setoid k) u) := h2
  exact hu (h3 a haS u rfl)

theorem loc_of_regular {U V : Set (P2 k)} {φ : U → V} (hφ : IsRegularMorphism U V φ) :
    ∀ p : U, ∃ (a : MvPolynomial (Fin 3) k) (d : ℕ) (f : Fin 3 → MvPolynomial (Fin 3) k),
      a ≠ 0 ∧ (∀ i, (f i).IsHomogeneous d) ∧ RepOn U (fun x => (φ x).1) a f ∧
      ∀ v : P2Vec k, Quotient.mk (P2Setoid k) v = p.1 →
        Rp (φ p).1 (fun i => eval v.1 (f i)) := by
  intro p
  obtain ⟨W, hW, d, f, hWo, hpW, hf, hrep⟩ := hφ p
  obtain ⟨a, ha, haW⟩ := open_nbhd hWo hpW
  refine ⟨a, d, f, ha, hf, ?_, ?_⟩
  · intro v hv
    have hvW := haW v hv
    exact ⟨hW hvW, hrep _ hvW v rfl⟩
  · intro v hv
    exact hrep p.1 hpW v hv

theorem global_rep [Infinite k] (U : Set (P2 k)) (φ : U → P2 k)
    (hloc : ∀ p : U, ∃ (a : MvPolynomial (Fin 3) k) (d : ℕ) (f : Fin 3 → MvPolynomial (Fin 3) k),
      a ≠ 0 ∧ (∀ i, (f i).IsHomogeneous d) ∧ RepOn U φ a f ∧
      ∀ v : P2Vec k, Quotient.mk (P2Setoid k) v = p.1 → Rp (φ p) (fun i => eval v.1 (f i)))
    (p0 : U) :
    ∃ (d : ℕ) (F : Fin 3 → MvPolynomial (Fin 3) k), (∀ i, (F i).IsHomogeneous d) ∧
      ∀ (p : U) (v : P2Vec k), Quotient.mk (P2Setoid k) v = p.1 →
        Rp (φ p) (fun i => eval v.1 (F i)) := by
  classical
  have hex : ∃ d, ∃ (a : MvPolynomial (Fin 3) k) (f : Fin 3 → MvPolynomial (Fin 3) k),
      a ≠ 0 ∧ (∀ i, (f i).IsHomogeneous d) ∧ RepOn U φ a f := by
    obtain ⟨a, d, f, ha, hf, hr, -⟩ := hloc p0
    exact ⟨d, a, f, ha, hf, hr⟩
  obtain ⟨a0, f0, ha0, hf0, hr0⟩ := Nat.find_spec hex
  obtain ⟨v0, hv0⟩ := exists_eval_ne_zero a0 ha0
  obtain ⟨hq0, hw0, he0⟩ := hr0 v0 hv0
  obtain ⟨j0, hj0⟩ : ∃ j, f0 j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hw0
    funext i
    simp [hcon i]
  have hcop : ∀ π : MvPolynomial (Fin 3) k, Prime π → ¬ ∀ i, π ∣ f0 i := by
    intro π hπ hdiv
    have hdiv' : ∀ i, ∃ q, f0 i = π * q := fun i => hdiv i
    choose q hq using hdiv'
    have hqj0 : q j0 ≠ 0 := by
      intro h; apply hj0; rw [hq j0, h, mul_zero]
    have hπj : (q j0 * π).IsHomogeneous (Nat.find hex) := by
      rw [mul_comm, ← hq j0]; exact hf0 j0
    have hπj' : q j0 * π ≠ 0 := by
      rw [mul_comm, ← hq j0]; exact hj0
    obtain ⟨s, hs⟩ := homog_of_mul hπj hπj'
    have hsum : ∀ i, q i ≠ 0 → ∃ t, (q i).IsHomogeneous t ∧ s + t = Nat.find hex := by
      intro i hqi
      have h1 : (π * q i).IsHomogeneous (Nat.find hex) := by rw [← hq i]; exact hf0 i
      have hne : π * q i ≠ 0 := mul_ne_zero hπ.ne_zero hqi
      obtain ⟨t, ht⟩ := homog_of_mul h1 hne
      exact ⟨t, ht, (hs.mul ht).inj_right h1 hne⟩
    obtain ⟨t0, -, ht0⟩ := hsum j0 hqj0
    have hqi : ∀ i, (q i).IsHomogeneous (Nat.find hex - s) := by
      intro i
      by_cases hqi0 : q i = 0
      · rw [hqi0]; exact isHomogeneous_zero (σ := Fin 3) (R := k) _
      · obtain ⟨t, ht, hst⟩ := hsum i hqi0
        have h' : Nat.find hex - s = t := by omega
        rw [h']; exact ht
    have hrep : RepOn U φ a0 q := by
      intro v hv
      obtain ⟨hq', hR⟩ := hr0 v hv
      refine ⟨hq', rp_smul (c := eval v.1 π) ?_⟩
      have h' : (fun i => eval v.1 π * eval v.1 (q i)) = fun i => eval v.1 (f0 i) := by
        funext i; rw [hq i, map_mul]
      rw [h']; exact hR
    have hmin := Nat.find_min' hex ⟨a0, q, ha0, hqi, hrep⟩
    have hs0 : s = 0 := by omega
    rw [hs0] at hs
    have hdeg : π.totalDegree = 0 := Nat.le_zero.mp hs.totalDegree_le
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hc : coeff 0 π ≠ 0 := by
      intro h; apply hπ.ne_zero; rw [hC, h, map_zero]
    apply hπ.not_unit
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  refine ⟨Nat.find hex, f0, hf0, ?_⟩
  intro p v hv
  obtain ⟨b, e, g, hb, -, hrg, hpg⟩ := hloc p
  have hcross : ∀ i j, f0 i * g j = f0 j * g i := by
    intro i j
    have h0 := eq_zero_of_eval_eq_zero_on (f0 i * g j - f0 j * g i) (a0 * b)
      (mul_ne_zero ha0 hb) ?_
    · exact sub_eq_zero.mp h0
    intro u hu
    rw [map_mul] at hu
    obtain ⟨hq1, h1⟩ := hr0 u (left_ne_zero_of_mul hu)
    obtain ⟨hq2, h2⟩ := hrg u (right_ne_zero_of_mul hu)
    have h3 := rp_cross h1 h2 i j
    simp only [map_sub, map_mul]
    rw [h3]; ring
  obtain ⟨h, hh⟩ := coprime_div f0 g hcop hcross j0 hj0
  apply rp_smul (c := eval v.1 h)
  have h' : (fun i => eval v.1 h * eval v.1 (f0 i)) = fun i => eval v.1 (g i) := by
    funext i; rw [hh i, map_mul]
  rw [h']; exact hpg v hv

theorem comp_rep {A B : Set (P2 k)} (φ : A → B) (ψ : B → A) (h1 : ∀ x, ψ (φ x) = x)
    (F G : Fin 3 → MvPolynomial (Fin 3) k)
    (hF : ∀ (p : A) (v : P2Vec k), Quotient.mk (P2Setoid k) v = p.1 →
      Rp (φ p).1 (fun i => eval v.1 (F i)))
    (hG : ∀ (p : B) (v : P2Vec k), Quotient.mk (P2Setoid k) v = p.1 →
      Rp (ψ p).1 (fun i => eval v.1 (G i)))
    (u : P2Vec k) (hu : Quotient.mk (P2Setoid k) u ∈ A) :
    ∃ c : k, c ≠ 0 ∧ ∀ i, eval u.1 (aeval F (G i)) = c * u.1 i := by
  obtain ⟨hw, hpw⟩ := hF ⟨_, hu⟩ u rfl
  have h2 := hG (φ ⟨_, hu⟩) ⟨_, hw⟩ hpw.symm
  rw [h1] at h2
  obtain ⟨c, hc, hcv⟩ := (rp_mk_iff u _).mp h2
  refine ⟨c, hc, fun i => ?_⟩
  rw [eval_aeval_mv]
  exact hcv i

end Basic

section Main

variable {k : Type} [Field k]

theorem isOpen_X : IsZariskiOpen (X_collinear k) := by
  have hA : (X 2 : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X (R := k) 2
  have hB : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1 + 1) :=
    ((isHomogeneous_X (R := k) 0).mul (isHomogeneous_X (R := k) 1)).mul
      ((isHomogeneous_X (R := k) 0).sub (isHomogeneous_X (R := k) 1))
  refine ⟨{X 2, X 0 * X 1 * (X 0 - X 1)}, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact ⟨_, hA⟩
    · exact ⟨_, hB⟩
  · ext p
    simp only [X_collinear, compl_compl, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq, forall_eq_or_imp, forall_eq]
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    rw [vanishesAt_mk hA u, vanishesAt_mk hB u, mk_eq_pt100, mk_eq_pt010, mk_eq_pt110]
    simp only [map_mul, map_sub, eval_X, mul_eq_zero, sub_eq_zero]
    tauto

theorem isOpen_Y : IsZariskiOpen (Y_noncollinear k) := by
  have hA : (X 0 * X 1 : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1) :=
    (isHomogeneous_X (R := k) 0).mul (isHomogeneous_X (R := k) 1)
  have hB : (X 0 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1) :=
    (isHomogeneous_X (R := k) 0).mul (isHomogeneous_X (R := k) 2)
  have hC : (X 1 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1) :=
    (isHomogeneous_X (R := k) 1).mul (isHomogeneous_X (R := k) 2)
  refine ⟨{X 0 * X 1, X 0 * X 2, X 1 * X 2}, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, hA⟩
    · exact ⟨_, hB⟩
    · exact ⟨_, hC⟩
  · ext p
    simp only [Y_noncollinear, compl_compl, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq, forall_eq_or_imp, forall_eq]
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    rw [vanishesAt_mk hA u, vanishesAt_mk hB u, vanishesAt_mk hC u, mk_eq_pt100, mk_eq_pt010,
      mk_eq_pt001]
    simp only [map_mul, eval_X, mul_eq_zero]
    tauto

theorem isOpen_U : IsZariskiOpen (U_common k) := by
  have hA : (X 0 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1) :=
    (isHomogeneous_X (R := k) 0).mul (isHomogeneous_X (R := k) 2)
  have hB : (X 1 * X 2 : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1) :=
    (isHomogeneous_X (R := k) 1).mul (isHomogeneous_X (R := k) 2)
  have hC : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 3) k).IsHomogeneous (1 + 1 + 1) :=
    ((isHomogeneous_X (R := k) 0).mul (isHomogeneous_X (R := k) 1)).mul
      ((isHomogeneous_X (R := k) 0).sub (isHomogeneous_X (R := k) 1))
  refine ⟨{X 0 * X 2, X 1 * X 2, X 0 * X 1 * (X 0 - X 1)}, ?_, ?_⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨_, hA⟩
    · exact ⟨_, hB⟩
    · exact ⟨_, hC⟩
  · ext p
    simp only [U_common, compl_compl, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq, forall_eq_or_imp, forall_eq]
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    rw [vanishesAt_mk hA u, vanishesAt_mk hB u, vanishesAt_mk hC u, mk_eq_pt100, mk_eq_pt010,
      mk_eq_pt110, mk_eq_pt001]
    simp only [map_mul, map_sub, eval_X, mul_eq_zero, sub_eq_zero]
    tauto

theorem U_sub_X : U_common k ⊆ X_collinear k := by
  apply Set.compl_subset_compl.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  tauto

theorem U_sub_Y : U_common k ⊆ Y_noncollinear k := by
  apply Set.compl_subset_compl.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  tauto

theorem diff_X : X_collinear k \ U_common k = {pt001 k} := by
  have h := pt001_memX (k := k)
  simp only [X_collinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  ext p
  simp only [X_collinear, U_common, Set.mem_diff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    tauto
  · rintro rfl
    tauto

theorem diff_Y : Y_noncollinear k \ U_common k = {pt110 k} := by
  have h := pt110_memY (k := k)
  simp only [Y_noncollinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  ext p
  simp only [Y_noncollinear, U_common, Set.mem_diff, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    tauto
  · rintro rfl
    tauto

theorem iso_self : AreIsomorphic (U_common k) (U_common k) := by
  have hreg : IsRegularMorphism (U_common k) (U_common k) id := by
    intro p
    refine ⟨U_common k, subset_rfl, 1, X, isOpen_U, p.2, fun i => isHomogeneous_X (R := k) i, ?_⟩
    intro q hq v hv
    have hfun : (fun i => eval v.1 (X i : MvPolynomial (Fin 3) k)) = v.1 := by
      funext i; simp
    have hne : (fun i => eval v.1 (X i : MvPolynomial (Fin 3) k)) ≠ 0 := by
      rw [hfun]; exact v.2
    refine ⟨hne, ?_⟩
    show q = _
    rw [← hv]
    apply Quotient.sound
    exact ⟨1, one_ne_zero, fun i => by simp⟩
  exact ⟨id, id, hreg, hreg, fun _ => rfl, fun _ => rfl⟩

theorem no_zero_degree (P : Fin 3 → MvPolynomial (Fin 3) k) (hP : ∀ i, (P i).IsHomogeneous 0)
    (hrep : ∀ u : P2Vec k, Quotient.mk (P2Setoid k) u ∈ X_collinear k →
      ∃ c : k, c ≠ 0 ∧ ∀ i, eval u.1 (P i) = c * u.1 i) : False := by
  have hconst : ∀ u v : Fin 3 → k, eval u (P 0) = eval v (P 0) := by
    intro u v
    have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hP 0).totalDegree_le)
    rw [h, eval_C, eval_C]
  obtain ⟨l1, -, h1⟩ := hrep ⟨![0, 0, 1], fun h => one_ne_zero (congrFun h 2)⟩
    (memX_of_two _ (by simp))
  obtain ⟨l2, hl2, h2⟩ := hrep ⟨![1, 0, 1], fun h => one_ne_zero (congrFun h 0)⟩
    (memX_of_two _ (by simp))
  have e1 : eval ![0, 0, 1] (P 0) = 0 := by simpa using h1 0
  have e2 : eval ![1, 0, 1] (P 0) = l2 := by simpa using h2 0
  rw [hconst ![0, 0, 1] ![1, 0, 1], e2] at e1
  exact hl2 e1

theorem no_high_degree [IsAlgClosed k] (P : Fin 3 → MvPolynomial (Fin 3) k) (N : ℕ) (hN : 2 ≤ N)
    (hP : ∀ i, (P i).IsHomogeneous N)
    (hrep : ∀ u : P2Vec k, Quotient.mk (P2Setoid k) u ∈ X_collinear k →
      ∃ c : k, c ≠ 0 ∧ ∀ i, eval u.1 (P i) = c * u.1 i) : False := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  have hc1 : c ≠ 1 := fun h => hc (by simp [h])
  have hnz : ∀ s : k, eval ![s, c * s, 1] (P 2) ≠ 0 := by
    intro s
    obtain ⟨l, hl, hlv⟩ := hrep ⟨![s, c * s, 1], fun h => one_ne_zero (congrFun h 2)⟩
      (memX_of_two _ (by simp))
    have e2 : eval ![s, c * s, 1] (P 2) = l := by simpa using hlv 2
    rw [e2]; exact hl
  have hr : ∀ s, (aeval ![Polynomial.X, Polynomial.C c * Polynomial.X, 1] (P 2)).eval s =
      eval ![s, c * s, 1] (P 2) := by
    intro s
    rw [eval_aeval_poly]
    have hv : (fun j => Polynomial.eval s
        ((![Polynomial.X, Polynomial.C c * Polynomial.X, 1] : Fin 3 → Polynomial k) j)) =
        ![s, c * s, 1] := by
      funext i; fin_cases i <;> simp
    rw [hv]
  have hdeg : (aeval ![Polynomial.X, Polynomial.C c * Polynomial.X, 1] (P 2)).degree = 0 := by
    by_contra h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ h
    exact hnz s (by rw [← hr]; exact hs)
  have hconst : ∀ s : k, eval ![s, c * s, 1] (P 2) = eval ![0, 0, 1] (P 2) := by
    intro s
    have h1 : ∀ t, (aeval ![Polynomial.X, Polynomial.C c * Polynomial.X, 1] (P 2)).eval t =
        (aeval ![Polynomial.X, Polynomial.C c * Polynomial.X, 1] (P 2)).coeff 0 := by
      intro t
      conv_lhs => rw [Polynomial.eq_C_of_degree_eq_zero hdeg]
      exact Polynomial.eval_C
    rw [← hr, h1, ← h1 0, hr]
    simp
  have hscale : ∀ t : k, t ≠ 0 → eval ![1, c, t] (P 2) = t ^ N * eval ![0, 0, 1] (P 2) := by
    intro t ht
    have hv : (![1, c, t] : Fin 3 → k) = fun i => t * (![t⁻¹, c * t⁻¹, 1] : Fin 3 → k) i := by
      funext i; fin_cases i <;> simp [ht] <;> field_simp
    rw [hv, eval_smul_homog (hP 2), hconst t⁻¹]
  have hP0 : ∀ t : k, t ≠ 0 → eval ![1, c, t] (P 0) = t ^ (N - 1) * eval ![0, 0, 1] (P 2) := by
    intro t ht
    obtain ⟨l, hl, hlv⟩ := hrep ⟨![1, c, t], fun h => one_ne_zero (congrFun h 0)⟩
      (memX_of_two _ (by simpa using ht))
    have e0 : eval ![1, c, t] (P 0) = l := by simpa using hlv 0
    have e2 : eval ![1, c, t] (P 2) = l * t := by simpa using hlv 2
    rw [hscale t ht] at e2
    rw [e0]
    have hN1 : N = (N - 1) + 1 := by omega
    rw [hN1, pow_succ] at e2
    apply mul_right_cancel₀ ht
    rw [← e2]; ring
  have hq : ∀ t, (aeval ![1, Polynomial.C c, Polynomial.X] (P 0) -
      Polynomial.C (eval ![0, 0, 1] (P 2)) * Polynomial.X ^ (N - 1)).eval t =
      eval ![1, c, t] (P 0) - eval ![0, 0, 1] (P 2) * t ^ (N - 1) := by
    intro t
    rw [Polynomial.eval_sub, eval_aeval_poly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hv : (fun j => Polynomial.eval t
        ((![1, Polynomial.C c, Polynomial.X] : Fin 3 → Polynomial k) j)) = ![1, c, t] := by
      funext i; fin_cases i <;> simp
    rw [hv]
  have hq0 : aeval ![1, Polynomial.C c, Polynomial.X] (P 0) -
      Polynomial.C (eval ![0, 0, 1] (P 2)) * Polynomial.X ^ (N - 1) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : k)).infinite_compl
    intro t ht
    have ht' : t ≠ 0 := ht
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, hq, hP0 t ht']
    ring
  have h0 := hq 0
  rw [hq0, Polynomial.eval_zero, zero_pow (by omega), mul_zero, sub_zero] at h0
  obtain ⟨l, hl, hlv⟩ := hrep ⟨![1, c, 0], fun h => one_ne_zero (congrFun h 0)⟩
    (memX_of_ne _ (by simp) (by simpa using hc0) (by simpa using hc1.symm))
  have e0 : eval ![1, c, 0] (P 0) = l := by simpa using hlv 0
  rw [e0] at h0
  exact hl h0.symm

theorem linear_case [Infinite k] (φ : X_collinear k → Y_noncollinear k)
    (F G : Fin 3 → MvPolynomial (Fin 3) k)
    (hF : ∀ i, (F i).IsHomogeneous 1) (hG : ∀ i, (G i).IsHomogeneous 1)
    (hFrep : ∀ (p : X_collinear k) (v : P2Vec k), Quotient.mk (P2Setoid k) v = p.1 →
      Rp (φ p).1 (fun i => eval v.1 (F i)))
    (hPrep : ∀ u : P2Vec k, Quotient.mk (P2Setoid k) u ∈ X_collinear k →
      ∃ c : k, c ≠ 0 ∧ ∀ i, eval u.1 (aeval F (G i)) = c * u.1 i)
    (hQrep : ∀ u : P2Vec k, Quotient.mk (P2Setoid k) u ∈ Y_noncollinear k →
      ∃ c : k, c ≠ 0 ∧ ∀ i, eval u.1 (aeval G (F i)) = c * u.1 i) : False := by
  have hQ : ∀ i, (aeval G (F i)).IsHomogeneous 1 := fun i => (hF i).aeval G hG
  have hQid : ∀ i j, aeval G (F i) * X j = aeval G (F j) * X i := by
    intro i j
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_eq_zero_on _ (X 0 * X 1) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    intro u hu
    simp only [map_mul, eval_X] at hu
    obtain ⟨c, -, hc⟩ := hQrep u (memY_of_ne u (left_ne_zero_of_mul hu) (right_ne_zero_of_mul hu))
    simp only [map_sub, map_mul, eval_X, hc]
    ring
  have hQE : ∀ c i, i ≠ c → eval (E c) (aeval G (F i)) = 0 := by
    intro c i hic
    have h1 := congrArg (eval (E c)) (hQid i c)
    simp only [map_mul, eval_X] at h1
    simpa [E, hic] using h1
  obtain ⟨κ, hκ, hκv⟩ := hQrep ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩
    (memY_of_ne _ (by simp) (by simp))
  have hQc : ∀ c, eval (E c) (aeval G (F c)) ≠ 0 := by
    intro c
    have h1 := hκv c
    rw [eval_lin (hQ c), Finset.sum_eq_single c] at h1
    · simp only [one_mul, mul_one] at h1
      rw [h1]; exact hκ
    · intro j _ hjc
      rw [hQE j c (Ne.symm hjc), mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hG2 : ∀ c, eval (E c) (G 2) = 0 := by
    intro c
    by_contra hne
    set u : Fin 3 → k := fun j => eval (E c) (G j) with hu_def
    have hFu : ∀ i, eval u (F i) = eval (E c) (aeval G (F i)) := fun i =>
      (eval_aeval_mv G (F i) (E c)).symm
    have hu0 : u ≠ 0 := by
      intro h0
      apply hQc c
      rw [← hFu c, h0]
      exact eval_zero_homog_one (hF c)
    have hmem : Quotient.mk (P2Setoid k) ⟨u, hu0⟩ ∈ X_collinear k := by
      by_contra hnot
      exact hne (two_of_not_memX ⟨u, hu0⟩ hnot)
    obtain ⟨hw, hpw⟩ := hFrep ⟨_, hmem⟩ ⟨u, hu0⟩ rfl
    have hY := (φ ⟨_, hmem⟩).2
    rw [hpw] at hY
    refine not_memY_of_axis c ⟨_, hw⟩ (fun i hi => ?_) hY
    show eval u (F i) = 0
    rw [hFu]
    exact hQE c i hi
  obtain ⟨l, hl, hlv⟩ := hPrep ⟨![0, 0, 1], fun h => one_ne_zero (congrFun h 2)⟩
    (memX_of_two _ (by simp))
  have h3 := hlv 2
  rw [eval_aeval_mv, eval_lin (hG 2)] at h3
  apply hl
  simpa [hG2] using h3.symm

theorem not_iso (k : Type) [Field k] [IsAlgClosed k] :
    ¬ AreIsomorphic (X_collinear k) (Y_noncollinear k) := by
  rintro ⟨φ, ψ, hφ, hψ, h1, h2⟩
  obtain ⟨d, F, hF, hFrep⟩ := global_rep (X_collinear k) (fun x => (φ x).1)
    (loc_of_regular hφ) ⟨pt001 k, pt001_memX⟩
  obtain ⟨e, G, hG, hGrep⟩ := global_rep (Y_noncollinear k) (fun y => (ψ y).1)
    (loc_of_regular hψ) ⟨pt110 k, pt110_memY⟩
  have hPrep := comp_rep φ ψ h1 F G hFrep hGrep
  have hQrep := comp_rep ψ φ h2 G F hGrep hFrep
  have hP : ∀ i, (aeval F (G i)).IsHomogeneous (d * e) := fun i => (hG i).aeval F hF
  rcases Nat.lt_or_ge (d * e) 2 with hlt | hge
  · rcases Nat.lt_or_ge (d * e) 1 with h0 | h1'
    · have hde : d * e = 0 := by omega
      exact no_zero_degree _ (fun i => by rw [← hde]; exact hP i) hPrep
    · have hde : d * e = 1 := by omega
      have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right hde
      have he1 : e = 1 := Nat.eq_one_of_mul_eq_one_left hde
      subst hd1 he1
      exact linear_case φ F G hF hG hFrep hPrep hQrep
  · exact no_high_degree _ (d * e) hge hP hPrep

end Main

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_497694.main := by
  intro k _ _
  exact ⟨Sol.isOpen_X, Sol.isOpen_Y, Sol.isOpen_U, Sol.U_sub_X, Sol.U_sub_Y, Sol.diff_X,
    Sol.diff_Y, Sol.iso_self, Sol.not_iso k⟩
