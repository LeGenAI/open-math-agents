import OMAStatements.S_mo_272861
import Mathlib

namespace Sol

open OMA.S_mo_272861

/-! Pillar 1 -/

abbrev grp (G : GroupData) : Group G.carrier :=
  @Group.ofLeftAxioms G.carrier ⟨G.mul⟩ ⟨G.inv⟩ ⟨G.one⟩ G.mul_assoc G.one_mul G.inv_mul

section P1

variable {G : Type} [Group G]

abbrev NG (inT : G → Prop) (n : G) : Prop :=
  ∀ t, inT t → inT (n * t * n⁻¹) ∧ inT (n⁻¹ * t * n)

abbrev NK (θ : G → G) (inT : G → Prop) (k : G) : Prop :=
  θ k = k ∧ ∀ t, (inT t ∧ θ t = t) →
    (inT (k * t * k⁻¹) ∧ θ (k * t * k⁻¹) = k * t * k⁻¹) ∧
    (inT (k⁻¹ * t * k) ∧ θ (k⁻¹ * t * k) = k⁻¹ * t * k)

theorem p1core (θ : G → G) (hθm : ∀ a b, θ (a * b) = θ a * θ b) (hθθ : ∀ a, θ (θ a) = a)
    (inP : G → Prop) (hPθ : ∀ p, inP p → θ p = p⁻¹)
    (hPsq : ∀ p q, inP p → inP q → p * p = q * q → p = q)
    (hpolar : ∀ g, ∃ k p, θ k = k ∧ inP p ∧ g = k * p)
    (inT : G → Prop) (_hT1 : inT 1) (hTm : ∀ a b, inT a → inT b → inT (a * b))
    (hTi : ∀ a, inT a → inT a⁻¹) (hTθ : ∀ t, inT t → inT (θ t))
    (hnormK : ∀ k, θ k = k →
      (∀ t, inT t → θ t = t → inT (k * t * k⁻¹) ∧ inT (k⁻¹ * t * k)) →
      (∀ t, inT t → inT (k * t * k⁻¹) ∧ inT (k⁻¹ * t * k)))
    (hpos : ∀ p, inP p →
      (∀ t, inT t → inT (p * p * t * (p * p)⁻¹) ∧ inT ((p * p)⁻¹ * t * (p * p))) → inT p) :
    (∀ k1 p1 k2 p2, θ k1 = k1 → inP p1 → θ k2 = k2 → inP p2 → k1 * p1 = k2 * p2 →
      k1 = k2 ∧ p1 = p2) ∧
    (∀ k, NK θ inT k → NG inT k) ∧
    (∀ k1 k2, NK θ inT k1 → NK θ inT k2 →
      ((inT (k1⁻¹ * k2) ∧ θ (k1⁻¹ * k2) = k1⁻¹ * k2) ↔ inT (k1⁻¹ * k2))) ∧
    (∀ n, NG inT n → ∃ k p, NK θ inT k ∧ inP p ∧ inT p ∧ n = k * p ∧ inT (n⁻¹ * k)) ∧
    (∀ k1 k2, NK θ inT k1 → NK θ inT k2 → NK θ inT (k1 * k2)) ∧
    (∀ n1 n2 k1 k2, NG inT n1 → NG inT n2 → NK θ inT k1 → NK θ inT k2 →
      inT (n1⁻¹ * k1) → inT (n2⁻¹ * k2) → inT ((n1 * n2)⁻¹ * (k1 * k2))) := by
  have hθ1 : θ 1 = 1 := by
    have h := hθm 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hθinv : ∀ a, θ a⁻¹ = (θ a)⁻¹ := fun a =>
    eq_inv_of_mul_eq_one_left (by rw [← hθm, inv_mul_cancel, hθ1])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k1 p1 k2 p2 hk1 hp1 hk2 hp2 h
    have e1 : (θ (k1 * p1))⁻¹ * (k1 * p1) = p1 * p1 := by
      rw [hθm, hk1, hPθ p1 hp1]; group
    have e2 : (θ (k2 * p2))⁻¹ * (k2 * p2) = p2 * p2 := by
      rw [hθm, hk2, hPθ p2 hp2]; group
    rw [h] at e1
    have hp : p1 = p2 := hPsq p1 p2 hp1 hp2 (e1.symm.trans e2)
    subst hp
    exact ⟨mul_right_cancel h, rfl⟩
  · intro k hk
    exact hnormK k hk.1 (fun t ht hθt => ⟨((hk.2 t ⟨ht, hθt⟩).1).1, ((hk.2 t ⟨ht, hθt⟩).2).1⟩)
  · intro k1 k2 hk1 hk2
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rw [hθm, hθinv, hk1.1, hk2.1]
  · intro n hn
    obtain ⟨k, p, hk, hp, rfl⟩ := hpolar n
    have hθn : NG inT (θ (k * p)) := by
      intro t ht
      constructor
      · have e : θ (k * p) * t * (θ (k * p))⁻¹ = θ (k * p * θ t * (k * p)⁻¹) := by
          simp only [hθm, hθinv, hθθ]
        rw [e]; exact hTθ _ (hn (θ t) (hTθ t ht)).1
      · have e : (θ (k * p))⁻¹ * t * θ (k * p) = θ ((k * p)⁻¹ * θ t * (k * p)) := by
          simp only [hθm, hθinv, hθθ]
        rw [e]; exact hTθ _ (hn (θ t) (hTθ t ht)).2
    have hpp : p * p = (θ (k * p))⁻¹ * (k * p) := by
      rw [hθm, hk, hPθ p hp]; group
    have hpT : inT p := by
      apply hpos p hp
      intro t ht
      rw [hpp]
      constructor
      · have e : (θ (k * p))⁻¹ * (k * p) * t * ((θ (k * p))⁻¹ * (k * p))⁻¹ =
            (θ (k * p))⁻¹ * (k * p * t * (k * p)⁻¹) * θ (k * p) := by group
        rw [e]; exact (hθn _ (hn t ht).1).2
      · have e : ((θ (k * p))⁻¹ * (k * p))⁻¹ * t * ((θ (k * p))⁻¹ * (k * p)) =
            (k * p)⁻¹ * (θ (k * p) * t * (θ (k * p))⁻¹) * (k * p) := by group
        rw [e]; exact (hn _ (hθn t ht).1).2
    refine ⟨k, p, ⟨hk, fun t ht => ?_⟩, hp, hpT, rfl, ?_⟩
    · have h1 : inT (k * t * k⁻¹) := by
        have e : k * t * k⁻¹ = (k * p) * (p⁻¹ * t * p) * (k * p)⁻¹ := by group
        rw [e]; exact (hn _ (hTm _ _ (hTm _ _ (hTi p hpT) ht.1) hpT)).1
      have h2 : inT (k⁻¹ * t * k) := by
        have e : k⁻¹ * t * k = p * ((k * p)⁻¹ * t * (k * p)) * p⁻¹ := by group
        rw [e]; exact hTm _ _ (hTm _ _ hpT (hn t ht.1).2) (hTi p hpT)
      refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
      · simp only [hθm, hθinv, hk, ht.2]
      · simp only [hθm, hθinv, hk, ht.2]
    · have e : (k * p)⁻¹ * k = p⁻¹ := by group
      rw [e]; exact hTi p hpT
  · intro k1 k2 hk1 hk2
    refine ⟨by rw [hθm, hk1.1, hk2.1], fun t ht => ?_⟩
    have e1 : k1 * k2 * t * (k1 * k2)⁻¹ = k1 * (k2 * t * k2⁻¹) * k1⁻¹ := by group
    have e2 : (k1 * k2)⁻¹ * t * (k1 * k2) = k2⁻¹ * (k1⁻¹ * t * k1) * k2 := by group
    rw [e1, e2]
    exact ⟨(hk1.2 _ (hk2.2 t ht).1).1, (hk2.2 _ (hk1.2 t ht).2).2⟩
  · intro n1 n2 k1 k2 _ hn2 _ _ h1 h2
    have e : (n1 * n2)⁻¹ * (k1 * k2) = (n2⁻¹ * (n1⁻¹ * k1) * n2) * (n2⁻¹ * k2) := by group
    rw [e]
    exact hTm _ _ (hn2 _ h1).2 h2

end P1

/-! Pillar 2 -/

theorem finSumQ_const (A : GradedQAlg) (d : ℕ) : ∀ (n : ℕ) (y : A.deg d),
    finSumQ (A := A) (d := d) (fun _ : Fin n => y) = A.smul d (n : ℚ) y
  | 0, y => by rw [Nat.cast_zero, A.zero_smul]; rfl
  | n + 1, y => by
    show A.add d (finSumQ (A := A) (d := d) (fun _ : Fin n => y)) y = _
    rw [finSumQ_const A d n y, Nat.cast_succ, A.add_smul, A.one_smul]

theorem p2D (D : CompactTransferData) :
    (∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2) ∧
    (∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y) := by
  have hn : (D.WK.card : ℚ) ≠ 0 := by
    have := D.WK.card_pos
    exact_mod_cast this.ne'
  refine ⟨fun d x1 x2 h => ?_, fun d y => ⟨?_, fun hy => ?_⟩⟩
  · have h2 := congrArg (D.tau d) h
    rw [D.tau_rho, D.tau_rho] at h2
    have h3 := congrArg (D.HBK.smul d (D.WK.card : ℚ)⁻¹) h2
    rwa [← D.HBK.smul_mul, ← D.HBK.smul_mul, inv_mul_cancel₀ hn, D.HBK.one_smul,
      D.HBK.one_smul] at h3
  · rintro ⟨x, rfl⟩
    exact D.rho_inv d x
  · refine ⟨D.HBK.smul d (D.WK.card : ℚ)⁻¹ (D.tau d y), ?_⟩
    rw [D.rhoK.map_smul, D.rho_tau]
    have hf : (fun w : Fin D.WK.card => D.actK.act d w y) = fun _ => y := funext hy
    rw [hf, finSumQ_const, ← D.HBTK.smul_mul, inv_mul_cancel₀ hn, D.HBTK.one_smul]

theorem p2R (D : CompactTransferData) (R : ReductiveRetraction D) :
    (∀ d x1 x2, R.rhoG.toFun d x1 = R.rhoG.toFun d x2 → x1 = x2) ∧
    (∀ d (y : R.HBT.deg d), (∃ x, R.rhoG.toFun d x = y) ↔ IsWInvariant R.actG y) := by
  obtain ⟨hinj, himg⟩ := p2D D
  refine ⟨fun d x1 x2 h => ?_, fun d y => ⟨?_, fun hy => ?_⟩⟩
  · have h2 := congrArg (R.alphaT.toFun d) h
    rw [R.comm_sq, R.comm_sq] at h2
    have h3 := congrArg (R.alphaGInv.toFun d) (hinj d _ _ h2)
    rwa [R.alphaG_left, R.alphaG_left] at h3
  · rintro ⟨x, rfl⟩ w
    have key : R.alphaT.toFun d (R.actG.act d w (R.rhoG.toFun d x)) =
        R.alphaT.toFun d (R.rhoG.toFun d x) := by
      have e := R.alphaT_equiv d (R.isoWInv w) (R.rhoG.toFun d x)
      rw [R.isoW_right] at e
      rw [e, R.comm_sq]
      exact D.rho_inv d _ (R.isoWInv w)
    have h3 := congrArg (R.alphaTInv.toFun d) key
    rwa [R.alphaT_left, R.alphaT_left] at h3
  · have hy' : IsWInvariant D.actK (R.alphaT.toFun d y) := by
      intro w
      rw [← R.alphaT_equiv, hy (R.isoW w)]
    obtain ⟨x', hx'⟩ := (himg d _).mpr hy'
    refine ⟨R.alphaGInv.toFun d x', ?_⟩
    have h3 : R.alphaT.toFun d (R.rhoG.toFun d (R.alphaGInv.toFun d x')) =
        R.alphaT.toFun d y := by
      rw [R.comm_sq, R.alphaG_right, hx']
    have h4 := congrArg (R.alphaTInv.toFun d) h3
    rwa [R.alphaT_left, R.alphaT_left] at h4

/-! Pillar 3, monomial group -/

theorem m2ext {a b : Monom2} (h1 : a.swap = b.swap) (h2 : a.d1 = b.d1) (h3 : a.d2 = b.d2) :
    a = b := by
  rcases a with ⟨s, x, y, hx, hy⟩
  rcases b with ⟨s', x', y', hx', hy'⟩
  cases h1
  cases h2
  cases h3
  rfl

def mG : GroupData where
  carrier := Monom2
  one := monom2One
  mul := monom2Mul
  inv := monom2Inv
  mul_assoc := by
    intro a b c
    rcases a with ⟨_ | _, a1, a2, ha1, ha2⟩ <;> rcases b with ⟨_ | _, b1, b2, hb1, hb2⟩ <;>
      rcases c with ⟨_ | _, c1, c2, hc1, hc2⟩ <;> refine m2ext rfl ?_ ?_ <;>
      simp only [monom2Mul, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor,
        Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false] <;> ring
  one_mul := by
    intro a
    rcases a with ⟨_ | _, a1, a2, ha1, ha2⟩ <;> refine m2ext rfl ?_ ?_ <;>
      simp only [monom2Mul, monom2One, Bool.false_eq_true, ↓reduceIte, one_mul]
  mul_one := by
    intro a
    rcases a with ⟨_ | _, a1, a2, ha1, ha2⟩ <;> refine m2ext rfl ?_ ?_ <;>
      simp only [monom2Mul, monom2One, Bool.false_eq_true, ↓reduceIte, mul_one]
  inv_mul := by
    intro a
    rcases a with ⟨_ | _, a1, a2, ha1, ha2⟩ <;> refine m2ext rfl ?_ ?_ <;>
      simp only [monom2Mul, monom2Inv, monom2One, Bool.false_eq_true, ↓reduceIte,
        inv_mul_cancel₀ ha1, inv_mul_cancel₀ ha2]
  mul_inv := by
    intro a
    rcases a with ⟨_ | _, a1, a2, ha1, ha2⟩ <;> refine m2ext rfl ?_ ?_ <;>
      simp only [monom2Mul, monom2Inv, monom2One, Bool.false_eq_true, ↓reduceIte,
        mul_inv_cancel₀ ha1, mul_inv_cancel₀ ha2]

theorem sgn (x : ℚ) (hx : x ≠ 0) : ∃ s : ℚ, s ≠ 0 ∧ s⁻¹ = s ∧ s * s = 1 ∧ 0 < s * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨-1, by norm_num, by norm_num, by norm_num, by linarith⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by linarith⟩

def mC : CartanPolarPair where
  G := mG
  theta := monom2Theta
  theta_mul := by
    intro a b
    show monom2Theta (monom2Mul a b) = monom2Mul (monom2Theta a) (monom2Theta b)
    rcases a with ⟨_ | _, a1, a2, ha1, ha2⟩ <;> rcases b with ⟨_ | _, b1, b2, hb1, hb2⟩ <;>
      refine m2ext rfl ?_ ?_ <;>
      simp only [monom2Mul, monom2Theta, Bool.false_eq_true, ↓reduceIte] <;> ring
  theta_invol := by
    intro a
    exact m2ext rfl (inv_inv (Monom2.d1 a)) (inv_inv (Monom2.d2 a))
  inP := fun p => Monom2.swap p = false ∧ 0 < Monom2.d1 p ∧ 0 < Monom2.d2 p
  inP_one := ⟨rfl, by show (0 : ℚ) < 1; norm_num, by show (0 : ℚ) < 1; norm_num⟩
  inP_theta := by
    intro p hp
    rcases p with ⟨_ | _, p1, p2, h1, h2⟩
    · exact m2ext rfl rfl rfl
    · have h' : (true : Bool) = false := hp.1
      cases h'
  inP_sq_inj := by
    intro p q hp hq h
    rcases p with ⟨_ | _, p1, p2, hp1, hp2⟩
    · rcases q with ⟨_ | _, q1, q2, hq1, hq2⟩
      · have e1 : p1 * p1 = q1 * q1 := congrArg Monom2.d1 h
        have e2 : p2 * p2 = q2 * q2 := congrArg Monom2.d2 h
        have a1 : (0 : ℚ) < p1 := hp.2.1
        have a2 : (0 : ℚ) < p2 := hp.2.2
        have b1 : (0 : ℚ) < q1 := hq.2.1
        have b2 : (0 : ℚ) < q2 := hq.2.2
        have f1 : p1 = q1 :=
          (mul_self_eq_mul_self_iff.mp e1).resolve_right (fun h' => by linarith)
        have f2 : p2 = q2 :=
          (mul_self_eq_mul_self_iff.mp e2).resolve_right (fun h' => by linarith)
        exact m2ext rfl f1 f2
      · have h' : (true : Bool) = false := hq.1
        cases h'
    · have h' : (true : Bool) = false := hp.1
      cases h'
  polar_exists := by
    intro g
    rcases g with ⟨_ | _, g1, g2, hg1, hg2⟩
    · obtain ⟨s1, hs1, hi1, hss1, hp1⟩ := sgn g1 hg1
      obtain ⟨s2, hs2, hi2, hss2, hp2⟩ := sgn g2 hg2
      refine ⟨⟨false, s1, s2, hs1, hs2⟩, ⟨false, s1 * g1, s2 * g2, hp1.ne', hp2.ne'⟩,
        m2ext rfl hi1 hi2, ⟨rfl, hp1, hp2⟩, m2ext rfl ?_ ?_⟩
      · show g1 = s1 * (s1 * g1)
        linear_combination (-g1) * hss1
      · show g2 = s2 * (s2 * g2)
        linear_combination (-g2) * hss2
    · obtain ⟨s1, hs1, hi1, hss1, hp1⟩ := sgn g1 hg1
      obtain ⟨s2, hs2, hi2, hss2, hp2⟩ := sgn g2 hg2
      refine ⟨⟨true, s1, s2, hs1, hs2⟩, ⟨false, s2 * g2, s1 * g1, hp2.ne', hp1.ne'⟩,
        m2ext rfl hi1 hi2, ⟨rfl, hp2, hp1⟩, m2ext rfl ?_ ?_⟩
      · show g1 = s1 * (s1 * g1)
        linear_combination (-g1) * hss1
      · show g2 = s2 * (s2 * g2)
        linear_combination (-g2) * hss2
  inT := fun t => Monom2.swap t = false
  inT_one := rfl
  inT_mul := by
    intro a b ha hb
    have ha' : Monom2.swap a = false := ha
    have hb' : Monom2.swap b = false := hb
    show xor (Monom2.swap a) (Monom2.swap b) = false
    rw [ha', hb', Bool.xor_false]
  inT_inv := fun a ha => ha
  inT_theta := fun t ht => ht
  normK_preserves_T := by
    intro k _ _ t ht
    have ht' : Monom2.swap t = false := ht
    constructor
    · show xor (xor (Monom2.swap k) (Monom2.swap t)) (Monom2.swap k) = false
      rw [ht', Bool.xor_false, Bool.xor_self]
    · show xor (xor (Monom2.swap k) (Monom2.swap t)) (Monom2.swap k) = false
      rw [ht', Bool.xor_false, Bool.xor_self]
  pos_norm_in_T := fun p hp _ => hp.1

theorem swapNK : InNormK mC monom2Swap := by
  refine ⟨m2ext rfl inv_one inv_one, fun t ht => ?_⟩
  obtain ⟨ht1, ht2⟩ := ht
  rcases t with ⟨_ | _, t1, t2, h1, h2⟩
  · have e1 : t1⁻¹ = t1 := congrArg Monom2.d1 ht2
    have e2 : t2⁻¹ = t2 := congrArg Monom2.d2 ht2
    refine ⟨⟨rfl, m2ext rfl ?_ ?_⟩, ⟨rfl, m2ext rfl ?_ ?_⟩⟩ <;>
      simp only [mC, mG, monom2Mul, monom2Inv, monom2Theta, monom2Swap, Bool.false_eq_true,
        ↓reduceIte, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false, inv_one,
        one_mul, mul_one, e1, e2]
  · have h' : (true : Bool) = false := ht1
    cases h'

theorem swapNT : ¬ mC.inT monom2Swap := by
  show ¬ (monom2Swap.swap = false)
  decide

/-! Pillar 3, symmetric polynomials -/

theorem finSumRat_eq (n : ℕ) (f : Fin n → ℚ) : finSumRat f = ∑ i, f i := by
  induction n with
  | zero => rw [Fin.sum_univ_zero]; rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

def ext {d : ℕ} (f : HomogPoly2 d) (m : ℕ) : ℚ := if h : m < d + 1 then f ⟨m, h⟩ else 0

theorem ext_mk {e : ℕ} (f : HomogPoly2 e) (m : ℕ) (h : m < e + 1) : f ⟨m, h⟩ = ext f m := by
  unfold ext
  rw [dif_pos h]

theorem sumv (n : ℕ) (g : Fin n → ℚ) (m : ℕ) :
    ∑ i : Fin n, (if i.val = m then g i else 0) = if h : m < n then g ⟨m, h⟩ else 0 := by
  by_cases h : m < n
  · rw [dif_pos h, Finset.sum_eq_single ⟨m, h⟩]
    · exact if_pos rfl
    · intro b _ hb
      rw [if_neg]
      intro hb'
      exact hb (Fin.ext hb')
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hi
    have := i.isLt
    exact h (by omega)

theorem pt1s (d : ℕ) (f : HomogPoly2 d) (m : ℕ) (i : Fin (d + 1)) :
    (if h : i.val ≤ m + 1 ∧ m + 1 - i.val < 1 + 1 then f i * poly2C1 ⟨m + 1 - i.val, h.2⟩
      else 0) = (if i.val = m + 1 then f i else 0) + (if i.val = m then f i else 0) := by
  split_ifs <;> first | omega | simp [poly2C1]

theorem pt1z (d : ℕ) (f : HomogPoly2 d) (i : Fin (d + 1)) :
    (if h : i.val ≤ 0 ∧ 0 - i.val < 1 + 1 then f i * poly2C1 ⟨0 - i.val, h.2⟩ else 0) =
      (if i.val = 0 then f i else 0) := by
  split_ifs <;> first | omega | simp [poly2C1]

theorem pt2s (d : ℕ) (f : HomogPoly2 d) (m : ℕ) (i : Fin (d + 1)) :
    (if h : i.val ≤ m + 1 ∧ m + 1 - i.val < 2 + 1 then f i * poly2C2 ⟨m + 1 - i.val, h.2⟩
      else 0) = (if i.val = m then f i else 0) := by
  simp only [poly2C2]
  split_ifs <;> first | omega | simp

theorem pt2z (d : ℕ) (f : HomogPoly2 d) (i : Fin (d + 1)) :
    (if h : i.val ≤ 0 ∧ 0 - i.val < 2 + 1 then f i * poly2C2 ⟨0 - i.val, h.2⟩ else 0) = 0 := by
  simp only [poly2C2]
  split_ifs <;> first | omega | simp

theorem extC1s (d : ℕ) (f : HomogPoly2 d) (m : ℕ) :
    ext (poly2Mul f poly2C1) (m + 1) = ext f (m + 1) + ext f m := by
  unfold ext
  by_cases hm : m + 1 < d + 1 + 1
  · rw [dif_pos hm]
    refine (finSumRat_eq _ _).trans ((Finset.sum_congr rfl (fun i _ => pt1s d f m i)).trans ?_)
    rw [Finset.sum_add_distrib, sumv, sumv]
  · rw [dif_neg hm, dif_neg (show ¬ (m + 1 < d + 1) by omega),
      dif_neg (show ¬ (m < d + 1) by omega), add_zero]

theorem extC1z (d : ℕ) (f : HomogPoly2 d) : ext (poly2Mul f poly2C1) 0 = ext f 0 := by
  unfold ext
  rw [dif_pos (show 0 < d + 1 + 1 by omega)]
  exact (finSumRat_eq _ _).trans
    ((Finset.sum_congr rfl (fun i _ => pt1z d f i)).trans (sumv _ _ _))

theorem extC2s (d : ℕ) (f : HomogPoly2 d) (m : ℕ) :
    ext (poly2Mul f poly2C2) (m + 1) = ext f m := by
  unfold ext
  by_cases hm : m + 1 < d + 2 + 1
  · rw [dif_pos hm]
    exact (finSumRat_eq _ _).trans
      ((Finset.sum_congr rfl (fun i _ => pt2s d f m i)).trans (sumv _ _ _))
  · rw [dif_neg hm, dif_neg (show ¬ (m < d + 1) by omega)]

theorem extC2z (d : ℕ) (f : HomogPoly2 d) : ext (poly2Mul f poly2C2) 0 = 0 := by
  unfold ext
  rw [dif_pos (show 0 < d + 2 + 1 by omega)]
  exact (finSumRat_eq _ _).trans
    ((Finset.sum_congr rfl (fun i _ => pt2z d f i)).trans Finset.sum_const_zero)

theorem extPow (a : ℕ) : ∀ m : ℕ, ext (poly2C1Pow a) m = (Nat.choose a m : ℚ) := by
  induction a with
  | zero =>
    intro m
    unfold ext
    cases m with
    | zero =>
      rw [dif_pos (show 0 < 0 + 1 by omega)]
      simp [poly2C1Pow]
    | succ m =>
      rw [dif_neg (show ¬ (m + 1 < 0 + 1) by omega)]
      simp
  | succ a ih =>
    intro m
    show ext (poly2Mul (poly2C1Pow a) poly2C1) m = _
    cases m with
    | zero =>
      rw [extC1z, ih]
      simp
    | succ m =>
      rw [extC1s, ih, ih, Nat.choose_succ_succ']
      push_cast
      ring

theorem extCM (a b : ℕ) : ∀ m : ℕ,
    ext (poly2ChernMonom a b) m = if b ≤ m then (Nat.choose a (m - b) : ℚ) else 0 := by
  induction b with
  | zero =>
    intro m
    show ext (poly2C1Pow a) m = _
    rw [extPow, if_pos (Nat.zero_le m), Nat.sub_zero]
  | succ b ih =>
    intro m
    show ext (poly2Mul (poly2ChernMonom a b) poly2C2) m = _
    cases m with
    | zero =>
      rw [extC2z, if_neg (show ¬ (b + 1 ≤ 0) by omega)]
    | succ m =>
      rw [extC2s, ih, show m + 1 - (b + 1) = m - b by omega]
      by_cases h : b ≤ m
      · rw [if_pos h, if_pos (show b + 1 ≤ m + 1 by omega)]
      · rw [if_neg h, if_neg (show ¬ (b + 1 ≤ m + 1) by omega)]

def cb (d j m : ℕ) : ℚ := if j ≤ m then (Nat.choose (d - 2 * j) (m - j) : ℚ) else 0

theorem cbasis (d : ℕ) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) :
    chernBasisInPoly2 d j i = cb d j.val i.val := by
  have hj := j.isLt
  have hi := i.isLt
  exact (ext_mk (poly2ChernMonom (d - 2 * j.val) j.val) i.val (by omega)).trans
    (extCM _ _ _)

def S (d : ℕ) (p : Fin (d / 2 + 1) → ℚ) (m : ℕ) : ℚ :=
  ∑ j : Fin (d / 2 + 1), cb d j.val m * p j

theorem cs_pt (d : ℕ) (p : ChernPoly2 d) (i : Fin (d + 1)) (j : Fin (d / 2 + 1)) :
    p j * chernBasisInPoly2 d j i = cb d j.val i.val * p j := by
  rw [cbasis, mul_comm]

theorem cs_eq (d : ℕ) (p : ChernPoly2 d) (i : Fin (d + 1)) :
    chernSplit d p i = S d p i.val :=
  (finSumRat_eq _ _).trans (Finset.sum_congr rfl (fun j _ => cs_pt d p i j))

theorem cb_symm (d j m : ℕ) (hj : 2 * j ≤ d) (hm : m ≤ d) : cb d j (d - m) = cb d j m := by
  unfold cb
  by_cases h1 : j ≤ d - m <;> by_cases h2 : j ≤ m
  · rw [if_pos h1, if_pos h2,
      Nat.choose_symm_of_eq_add (show d - 2 * j = (d - m - j) + (m - j) by omega)]
  · rw [if_pos h1, if_neg h2,
      Nat.choose_eq_zero_of_lt (show d - 2 * j < d - m - j by omega), Nat.cast_zero]
  · rw [if_neg h1, if_pos h2,
      Nat.choose_eq_zero_of_lt (show d - 2 * j < m - j by omega), Nat.cast_zero]
  · rw [if_neg h1, if_neg h2]

theorem S_symm (d : ℕ) (p : Fin (d / 2 + 1) → ℚ) (m : ℕ) (hm : m ≤ d) :
    S d p (d - m) = S d p m := by
  unfold S
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := j.isLt
  rw [cb_symm d j.val m (by omega) hm]

theorem S_sub (d : ℕ) (p1 p2 : Fin (d / 2 + 1) → ℚ) (m : ℕ) :
    S d (fun j => p1 j - p2 j) m = S d p1 m - S d p2 m := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => mul_sub _ _ _)

theorem cb_self (d j : ℕ) : cb d j j = 1 := by
  unfold cb
  rw [if_pos le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]

theorem cb_zero_of_lt (d j m : ℕ) (h : m < j) : cb d j m = 0 := by
  unfold cb
  rw [if_neg (show ¬ (j ≤ m) by omega)]

theorem tri_inj (d : ℕ) (q : Fin (d / 2 + 1) → ℚ)
    (hq : ∀ i : Fin (d / 2 + 1), S d q i.val = 0) : ∀ j, q j = 0 := by
  have key : ∀ m : ℕ, ∀ j : Fin (d / 2 + 1), j.val = m → q j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      have hs := hq j
      unfold S at hs
      rw [Finset.sum_eq_single j] at hs
      · rwa [cb_self, one_mul] at hs
      · intro j' _ hne
        have hne' : j'.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · rw [ih j'.val (by omega) j' rfl, mul_zero]
        · rw [cb_zero_of_lt d j'.val j.val hgt, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
  intro j
  exact key j.val j rfl

theorem p3ii (d : ℕ) :
    (∀ p1 p2 : ChernPoly2 d, chernSplit d p1 = chernSplit d p2 → p1 = p2) ∧
    (∀ f : HomogPoly2 d, (∃ p : ChernPoly2 d, chernSplit d p = f) ↔ poly2Swap f = f) := by
  have hinjS : ∀ p1 p2 : Fin (d / 2 + 1) → ℚ,
      (∀ i : Fin (d / 2 + 1), S d p1 i.val = S d p2 i.val) → p1 = p2 := by
    intro p1 p2 h
    have hz := tri_inj d (fun j => p1 j - p2 j) (fun i => by rw [S_sub, h i, sub_self])
    funext j
    exact sub_eq_zero.mp (hz j)
  refine ⟨fun p1 p2 h => hinjS p1 p2 (fun i => ?_), fun f => ⟨?_, fun hf => ?_⟩⟩
  · have hi := i.isLt
    have := congrFun h ⟨i.val, by omega⟩
    rwa [cs_eq, cs_eq] at this
  · rintro ⟨p, rfl⟩
    funext i
    have hi := i.isLt
    show chernSplit d p ⟨d - i.val, by omega⟩ = chernSplit d p i
    rw [cs_eq, cs_eq]
    exact S_symm d p i.val (by omega)
  · let M : Matrix (Fin (d / 2 + 1)) (Fin (d / 2 + 1)) ℚ := Matrix.of fun i j => cb d j.val i.val
    have hM : ∀ v i, M.mulVec v i = S d v i.val := fun v i => rfl
    have hinj : Function.Injective M.mulVec := fun v1 v2 h =>
      hinjS v1 v2 (fun i => (hM v1 i).symm.trans ((congrFun h i).trans (hM v2 i)))
    obtain ⟨p, hp⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp hinj))
      (fun i => f ⟨i.val, by have := i.isLt; omega⟩)
    have hlow : ∀ m (hm : m ≤ d / 2), S d p m = f ⟨m, by omega⟩ := fun m hm =>
      (hM p ⟨m, by omega⟩).symm.trans (congrFun hp ⟨m, by omega⟩)
    refine ⟨p, funext fun i => ?_⟩
    have hi := i.isLt
    rw [cs_eq]
    by_cases hi2 : i.val ≤ d / 2
    · exact hlow i.val hi2
    · calc S d p i.val = S d p (d - (d - i.val)) := by rw [Nat.sub_sub_self (by omega : i.val ≤ d)]
        _ = S d p (d - i.val) := S_symm d p (d - i.val) (by omega)
        _ = f ⟨d - i.val, by omega⟩ := hlow _ (by omega)
        _ = poly2Swap f ⟨d - i.val, by omega⟩ := by rw [hf]
        _ = f i := congrArg f (Fin.ext (show d - (d - i.val) = i.val by omega))

/-! Pillar 3, concrete transfer data -/

def W2 : FinGrp where
  card := 2
  card_pos := by decide
  one := 0
  mul := fun a b => a + b
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def Hp : GradedQAlg where
  deg := HomogPoly2
  zero := fun d => (0 : HomogPoly2 d)
  add := fun d (x y : HomogPoly2 d) => x + y
  neg := fun d (x : HomogPoly2 d) => -x
  smul := fun d (q : ℚ) (x : HomogPoly2 d) => q • x
  one := fun _ => (1 : ℚ)
  mul := fun x y => poly2Mul x y
  add_comm := fun d (x y : HomogPoly2 d) => add_comm x y
  add_assoc := fun d (x y z : HomogPoly2 d) => add_assoc x y z
  zero_add := fun d (x : HomogPoly2 d) => zero_add x
  add_neg_cancel := fun d (x : HomogPoly2 d) => add_neg_cancel x
  smul_add := fun d (q : ℚ) (x y : HomogPoly2 d) => smul_add q x y
  add_smul := fun d (q r : ℚ) (x : HomogPoly2 d) => add_smul q r x
  smul_mul := fun d (q r : ℚ) (x : HomogPoly2 d) => mul_smul q r x
  one_smul := fun d (x : HomogPoly2 d) => one_smul ℚ x
  zero_smul := fun d (x : HomogPoly2 d) => zero_smul ℚ x

def idHom (A : GradedQAlg) : GradedQAlgHom A A where
  toFun := fun _ x => x
  map_zero := fun _ => rfl
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl

def trivAct (W : FinGrp) (A : GradedQAlg) : GradedWAction W A where
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_add := fun _ _ _ _ => rfl
  act_smul := fun _ _ _ _ => rfl
  act_zero := fun _ _ => rfl

def Dex : CompactTransferData where
  WK := W2
  HBK := Hp
  HBTK := Hp
  actK := trivAct W2 Hp
  rhoK := idHom Hp
  tau := fun d y => Hp.smul d (W2.card : ℚ) y
  tau_smul := fun d (q : ℚ) (y : HomogPoly2 d) => smul_comm ((W2.card : ℕ) : ℚ) q y
  tau_rho := fun _ _ => rfl
  rho_tau := fun d y => (finSumQ_const Hp d W2.card y).symm
  rho_inv := fun _ _ _ => rfl

def Rex : ReductiveRetraction Dex where
  WG := W2
  HBG := Hp
  HBT := Hp
  actG := trivAct W2 Hp
  rhoG := idHom Hp
  isoW := fun w => w
  isoWInv := fun w => w
  isoW_left := fun _ => rfl
  isoW_right := fun _ => rfl
  alphaG := idHom Hp
  alphaGInv := idHom Hp
  alphaG_left := fun _ _ => rfl
  alphaG_right := fun _ _ => rfl
  alphaT := idHom Hp
  alphaTInv := idHom Hp
  alphaT_left := fun _ _ => rfl
  alphaT_right := fun _ _ => rfl
  comm_sq := fun _ _ => rfl
  alphaT_equiv := fun _ _ _ => rfl

theorem p1 (C : CartanPolarPair) :
    (∀ k1 p1 k2 p2, InK C k1 → C.inP p1 → InK C k2 → C.inP p2 →
        C.G.mul k1 p1 = C.G.mul k2 p2 → k1 = k2 ∧ p1 = p2) ∧
      (∀ k, InNormK C k → InNormG C k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → (SameCosetTK C k1 k2 ↔ SameCosetT C k1 k2)) ∧
      (∀ n, InNormG C n → ∃ k p, InNormK C k ∧ C.inP p ∧ C.inT p ∧
        n = C.G.mul k p ∧ SameCosetT C n k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → InNormK C (C.G.mul k1 k2)) ∧
      (∀ n1 n2 k1 k2, InNormG C n1 → InNormG C n2 → InNormK C k1 → InNormK C k2 →
        SameCosetT C n1 k1 → SameCosetT C n2 k2 →
        SameCosetT C (C.G.mul n1 n2) (C.G.mul k1 k2)) := by
  letI : Group C.G.carrier := grp C.G
  exact p1core C.theta C.theta_mul C.theta_invol C.inP C.inP_theta C.inP_sq_inj C.polar_exists
    C.inT C.inT_one C.inT_mul C.inT_inv C.inT_theta C.normK_preserves_T C.pos_norm_in_T

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_272861.main := by
  refine ⟨fun C => Sol.p1 C, fun D => ⟨(Sol.p2D D).1, (Sol.p2D D).2, fun R => Sol.p2R D R⟩,
    ⟨Sol.mC, rfl, rfl, fun a => rfl, fun a b => rfl, fun a => rfl, rfl, Sol.swapNK, Sol.swapNT⟩,
    Sol.p3ii, ⟨Sol.Dex, Sol.Rex, rfl, rfl, rfl⟩⟩
