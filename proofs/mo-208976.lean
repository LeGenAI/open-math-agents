import OMAStatements.S_mo_208976
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Sol
open OMA.S_mo_208976

theorem cpx_ext : ∀ (z w : Cpx), z.re = w.re → z.im = w.im → z = w
  | ⟨a, b⟩, ⟨c, d⟩, h1, h2 => by
    change a = c at h1
    change b = d at h2
    subst h1
    subst h2
    rfl

theorem cpx_mk (z : Cpx) (a b : ℝ) (h1 : z.re = a) (h2 : z.im = b) : z = ⟨a, b⟩ :=
  cpx_ext z ⟨a, b⟩ h1 h2

theorem tri (z w : Cpx) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : Cpx.absSq z ≤ a * a) (hw : Cpx.absSq w ≤ b * b) :
    Cpx.absSq (Cpx.add z (Cpx.neg w)) ≤ (a + b) * (a + b) := by
  simp only [Cpx.absSq, Cpx.add, Cpx.neg] at hz hw ⊢
  have hw0 : 0 ≤ w.re * w.re + w.im * w.im := by
    nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
  have e : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im)
      + (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re)
      = (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) := by ring
  have h3 : (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) ≤ (a * a) * (b * b) :=
    mul_le_mul hz hw hw0 (by positivity)
  have h1 : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ (a * b) * (a * b) := by
    nlinarith [mul_self_nonneg (z.re * w.im - z.im * w.re)]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have h2 : -(z.re * w.re + z.im * w.im) ≤ a * b := by
    nlinarith
  nlinarith

theorem subnorm_unique (A : CStarAlgebra) (B : A.Carrier → Prop) (f g : A.Carrier → Cpx)
    (N1 N2 : ℝ) (h1 : HasSubNorm A B f N1) (h2 : HasSubNorm A B g N2)
    (hfg : ∀ x, B x → f x = g x) : N1 = N2 := by
  obtain ⟨h1a, h1b, h1c⟩ := h1
  obtain ⟨h2a, h2b, h2c⟩ := h2
  apply le_antisymm
  · exact h1c N2 h2a (fun x hx hn => by rw [hfg x hx]; exact h2b x hx hn)
  · exact h2c N1 h1a (fun x hx hn => by rw [← hfg x hx]; exact h1b x hx hn)

theorem subnorm_super (A : CStarAlgebra) (B B' : A.Carrier → Prop) (f : A.Carrier → Cpx)
    (N : ℝ) (hBB : ∀ x, B x → B' x) (hB : HasSubNorm A B f N) (hA : HasNorm A f N) :
    HasSubNorm A B' f N :=
  ⟨hA.1, fun x _ hn => hA.2.1 x hn, fun M hM hb => hB.2.2 M hM (fun x hx hn => hb x (hBB x hx) hn)⟩

theorem le_global (A : CStarAlgebra) (B : A.Carrier → Prop) (f : A.Carrier → Cpx) (N N' : ℝ)
    (hA : HasNorm A f N) (hB : HasSubNorm A B f N') : N' ≤ N :=
  hB.2.2 N hA.1 (fun x _ hn => hA.2.1 x hn)

theorem toTrueNorm (A : CStarAlgebra) (f : A.Carrier → Cpx) (N : ℝ) (h : HasNorm A f N) :
    HasSubNorm A (fun _ => True) f N :=
  ⟨h.1, fun x _ hn => h.2.1 x hn, fun M hM hb => h.2.2 M hM (fun x hn => hb x trivial hn)⟩

theorem ofTrueNorm (A : CStarAlgebra) (f : A.Carrier → Cpx) (N : ℝ)
    (h : HasSubNorm A (fun _ => True) f N) : HasNorm A f N :=
  ⟨h.1, fun x hn => h.2.1 x trivial hn, fun M hM hb => h.2.2 M hM (fun x _ hn => hb x hn)⟩

theorem toTrue (A : CStarAlgebra) (φ p m : A.Carrier → Cpx) (N Np Nm : ℝ)
    (h : IsJordanDecomp A φ p m N Np Nm) : IsJordanDecompOn A (fun _ => True) φ p m N Np Nm := by
  obtain ⟨hpl, hml, hpp, hmp, hdec, hN, hNp, hNm, hs⟩ := h
  exact ⟨⟨fun x y _ _ => hpl.1 x y, fun c x _ => hpl.2 c x⟩,
    ⟨fun x y _ _ => hml.1 x y, fun c x _ => hml.2 c x⟩,
    fun x _ => hpp x, fun x _ => hmp x, fun x _ => hdec x,
    toTrueNorm A φ N hN, toTrueNorm A p Np hNp, toTrueNorm A m Nm hNm, hs⟩

theorem ofTrue (A : CStarAlgebra) (φ p m : A.Carrier → Cpx) (N Np Nm : ℝ)
    (h : IsJordanDecompOn A (fun _ => True) φ p m N Np Nm) : IsJordanDecomp A φ p m N Np Nm := by
  obtain ⟨hpl, hml, hpp, hmp, hdec, hN, hNp, hNm, hs⟩ := h
  exact ⟨⟨fun x y => hpl.1 x y trivial trivial, fun c x => hpl.2 c x trivial⟩,
    ⟨fun x y => hml.1 x y trivial trivial, fun c x => hml.2 c x trivial⟩,
    fun x => hpp x trivial, fun x => hmp x trivial, fun x => hdec x trivial,
    ofTrueNorm A φ N hN, ofTrueNorm A p Np hNp, ofTrueNorm A m Nm hNm, hs⟩

theorem restrict (A : CStarAlgebra) (B B' : A.Carrier → Prop) (φ p m : A.Carrier → Cpx)
    (N' Np Nm N0 : ℝ) (hBB : ∀ x, B x → B' x)
    (hD : IsJordanDecompOn A B' φ p m N' Np Nm) (hB : HasSubNorm A B φ N0) (hle : N' ≤ N0) :
    IsJordanDecompOn A B φ p m N0 Np Nm := by
  obtain ⟨hpl, hml, hpp, hmp, hdec, hN', hNp, hNm, hsum⟩ := hD
  have hNp0 : 0 ≤ Np := hNp.1
  have hNm0 : 0 ≤ Nm := hNm.1
  refine ⟨⟨fun x y hx hy => hpl.1 x y (hBB x hx) (hBB y hy), fun c x hx => hpl.2 c x (hBB x hx)⟩,
    ⟨fun x y hx hy => hml.1 x y (hBB x hx) (hBB y hy), fun c x hx => hml.2 c x (hBB x hx)⟩,
    fun x hx => hpp x (hBB x hx), fun x hx => hmp x (hBB x hx),
    fun x hx => hdec x (hBB x hx), hB, ?_, ?_, ?_⟩
  · refine ⟨hNp0, fun x hx hn => hNp.2.1 x (hBB x hx) hn, fun M hM hb => ?_⟩
    have h : N0 ≤ M + Nm := hB.2.2 (M + Nm) (by linarith) (fun x hx hn => by
      rw [hdec x (hBB x hx)]
      exact tri _ _ M Nm hM hNm0 (hb x hx hn) (hNm.2.1 x (hBB x hx) hn))
    linarith
  · refine ⟨hNm0, fun x hx hn => hNm.2.1 x (hBB x hx) hn, fun M hM hb => ?_⟩
    have h : N0 ≤ Np + M := hB.2.2 (Np + M) (by linarith) (fun x hx hn => by
      rw [hdec x (hBB x hx)]
      exact tri _ _ Np M hNp0 hM (hNp.2.1 x (hBB x hx) hn) (hb x hx hn))
    linarith
  · have h : N0 ≤ Np + Nm := hB.2.2 (Np + Nm) (by linarith) (fun x hx hn => by
      rw [hdec x (hBB x hx)]
      exact tri _ _ Np Nm hNp0 hNm0 (hNp.2.1 x (hBB x hx) hn) (hNm.2.1 x (hBB x hx) hn))
    linarith

theorem agree (S : SeparableJordanSystem) (B1 B2 : S.A.Carrier → Prop)
    (hB1 : S.InFamily B1) (hB2 : S.InFamily B2)
    (hN1 : HasSubNorm S.A B1 S.φ S.N) (hN2 : HasSubNorm S.A B2 S.φ S.N)
    (p1 m1 p2 m2 : S.A.Carrier → Cpx) (N1 Np1 Nm1 N2 Np2 Nm2 : ℝ)
    (hD1 : IsJordanDecompOn S.A B1 S.φ p1 m1 N1 Np1 Nm1)
    (hD2 : IsJordanDecompOn S.A B2 S.φ p2 m2 N2 Np2 Nm2) :
    (∀ x, B1 x → B2 x → p1 x = p2 x ∧ m1 x = m2 x) ∧ Np1 = Np2 ∧ Nm1 = Nm2 := by
  obtain ⟨B3, hB3, h13, h23⟩ := S.family_directed B1 B2 hB1 hB2
  obtain ⟨p3, m3, N3, Np3, Nm3, hD3⟩ := S.sep_exists B3 hB3
  have hN3 : N3 ≤ S.N := le_global S.A B3 S.φ S.N N3 S.φ_norm hD3.2.2.2.2.2.1
  have hR1 := restrict S.A B1 B3 S.φ p3 m3 N3 Np3 Nm3 S.N h13 hD3 hN1 hN3
  have hR2 := restrict S.A B2 B3 S.φ p3 m3 N3 Np3 Nm3 S.N h23 hD3 hN2 hN3
  have e1 : N1 = S.N :=
    subnorm_unique S.A B1 S.φ S.φ N1 S.N hD1.2.2.2.2.2.1 hN1 (fun _ _ => rfl)
  have e2 : N2 = S.N :=
    subnorm_unique S.A B2 S.φ S.φ N2 S.N hD2.2.2.2.2.2.1 hN2 (fun _ _ => rfl)
  rw [e1] at hD1
  rw [e2] at hD2
  have u1 := S.sep_unique B1 hB1 p1 m1 p3 m3 S.N Np1 Nm1 Np3 Nm3 hD1 hR1
  have u2 := S.sep_unique B2 hB2 p2 m2 p3 m3 S.N Np2 Nm2 Np3 Nm3 hD2 hR2
  have n1p : Np1 = Np3 := subnorm_unique S.A B1 p1 p3 Np1 Np3 hD1.2.2.2.2.2.2.1
    hR1.2.2.2.2.2.2.1 (fun x hx => (u1 x hx).1)
  have n1m : Nm1 = Nm3 := subnorm_unique S.A B1 m1 m3 Nm1 Nm3 hD1.2.2.2.2.2.2.2.1
    hR1.2.2.2.2.2.2.2.1 (fun x hx => (u1 x hx).2)
  have n2p : Np2 = Np3 := subnorm_unique S.A B2 p2 p3 Np2 Np3 hD2.2.2.2.2.2.2.1
    hR2.2.2.2.2.2.2.1 (fun x hx => (u2 x hx).1)
  have n2m : Nm2 = Nm3 := subnorm_unique S.A B2 m2 m3 Nm2 Nm3 hD2.2.2.2.2.2.2.2.1
    hR2.2.2.2.2.2.2.2.1 (fun x hx => (u2 x hx).2)
  exact ⟨fun x hx1 hx2 => ⟨(u1 x hx1).1.trans (u2 x hx2).1.symm,
    (u1 x hx1).2.trans (u2 x hx2).2.symm⟩, n1p.trans n2p.symm, n1m.trans n2m.symm⟩

theorem part1 (S : SeparableJordanSystem) : ∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
    IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
    (∀ (ψp ψm : S.A.Carrier → Cpx) (Mp Mm : ℝ),
      IsJordanDecomp S.A S.φ ψp ψm S.N Mp Mm →
      (∀ x, ψp x = φp x ∧ ψm x = φm x) ∧ Mp = Np ∧ Mm = Nm) ∧
    (∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
      ∀ (ψp ψm : S.A.Carrier → Cpx) (NB NpB NmB : ℝ),
        IsJordanDecompOn S.A B S.φ ψp ψm NB NpB NmB →
        ∀ x, B x → ψp x = φp x ∧ ψm x = φm x) := by
  choose Bx hBxF hBxx hBxN using S.family_cover_norm
  choose Pp Pm NBf NPf NMf hD using S.sep_exists
  obtain ⟨fp, hfp⟩ : ∃ f : S.A.Carrier → Cpx, ∀ x, f x = Pp (Bx x) (hBxF x) x := ⟨_, fun _ => rfl⟩
  obtain ⟨fm, hfm⟩ : ∃ f : S.A.Carrier → Cpx, ∀ x, f x = Pm (Bx x) (hBxF x) x := ⟨_, fun _ => rfl⟩
  obtain ⟨Np, hNp⟩ : ∃ r : ℝ, r = NPf (Bx S.A.zero) (hBxF S.A.zero) := ⟨_, rfl⟩
  obtain ⟨Nm, hNm⟩ : ∃ r : ℝ, r = NMf (Bx S.A.zero) (hBxF S.A.zero) := ⟨_, rfl⟩
  have key : ∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
      ∀ (ψp ψm : S.A.Carrier → Cpx) (NB' NpB NmB : ℝ),
        IsJordanDecompOn S.A B S.φ ψp ψm NB' NpB NmB →
        (∀ x, B x → ψp x = fp x ∧ ψm x = fm x) ∧ NpB = Np ∧ NmB = Nm := by
    intro B hB hBN ψp ψm NB' NpB NmB hψ
    have a0 := agree S B (Bx S.A.zero) hB (hBxF _) hBN (hBxN _) ψp ψm _ _ NB' NpB NmB _ _ _ hψ
      (hD _ (hBxF S.A.zero))
    refine ⟨fun x hx => ?_, a0.2.1.trans hNp.symm, a0.2.2.trans hNm.symm⟩
    have a1 := agree S B (Bx x) hB (hBxF x) hBN (hBxN x) ψp ψm _ _ NB' NpB NmB _ _ _ hψ
      (hD _ (hBxF x))
    rw [hfp, hfm]
    exact a1.1 x hx (hBxx x)
  have hsup : ∀ x y, ∃ B3, S.InFamily B3 ∧ HasSubNorm S.A B3 S.φ S.N ∧ B3 x ∧ B3 y := by
    intro x y
    obtain ⟨B3, hB3, h1, h2⟩ := S.family_directed (Bx x) (Bx y) (hBxF x) (hBxF y)
    exact ⟨B3, hB3, subnorm_super S.A (Bx x) B3 S.φ S.N h1 (hBxN x) S.φ_norm,
      h1 x (hBxx x), h2 y (hBxx y)⟩
  have hglob : IsJordanDecomp S.A S.φ fp fm S.N Np Nm := by
    refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, ⟨fun x y => ?_, fun c x => ?_⟩, fun x => ?_,
      fun x => ?_, fun x => ?_, S.φ_norm, ?_, ?_, ?_⟩
    · obtain ⟨B3, hB3, hB3N, hx, hy⟩ := hsup x y
      have k := (key B3 hB3 hB3N _ _ _ _ _ (hD B3 hB3)).1
      have hxy := (S.family_subalg B3 hB3).2.1 x y hx hy
      rw [← (k _ hxy).1, ← (k x hx).1, ← (k y hy).1]
      exact (hD B3 hB3).1.1 x y hx hy
    · have k := (key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hD _ (hBxF x))).1
      have hcx := (S.family_subalg _ (hBxF x)).2.2.1 c x (hBxx x)
      rw [← (k _ hcx).1, ← (k x (hBxx x)).1]
      exact (hD _ (hBxF x)).1.2 c x (hBxx x)
    · obtain ⟨B3, hB3, hB3N, hx, hy⟩ := hsup x y
      have k := (key B3 hB3 hB3N _ _ _ _ _ (hD B3 hB3)).1
      have hxy := (S.family_subalg B3 hB3).2.1 x y hx hy
      rw [← (k _ hxy).2, ← (k x hx).2, ← (k y hy).2]
      exact (hD B3 hB3).2.1.1 x y hx hy
    · have k := (key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hD _ (hBxF x))).1
      have hcx := (S.family_subalg _ (hBxF x)).2.2.1 c x (hBxx x)
      rw [← (k _ hcx).2, ← (k x (hBxx x)).2]
      exact (hD _ (hBxF x)).2.1.2 c x (hBxx x)
    · have k := (key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hD _ (hBxF x))).1
      have hsx := (S.family_subalg _ (hBxF x)).2.2.2.2 x (hBxx x)
      have hm := (S.family_subalg _ (hBxF x)).2.2.2.1 _ _ hsx (hBxx x)
      rw [← (k _ hm).1]
      exact (hD _ (hBxF x)).2.2.1 x (hBxx x)
    · have k := (key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hD _ (hBxF x))).1
      have hsx := (S.family_subalg _ (hBxF x)).2.2.2.2 x (hBxx x)
      have hm := (S.family_subalg _ (hBxF x)).2.2.2.1 _ _ hsx (hBxx x)
      rw [← (k _ hm).2]
      exact (hD _ (hBxF x)).2.2.2.1 x (hBxx x)
    · rw [hfp, hfm]
      exact (hD _ (hBxF x)).2.2.2.2.1 x (hBxx x)
    · refine ⟨?_, fun x hx => ?_, fun M0 hM0 hb => ?_⟩
      · rw [hNp]
        exact (hD _ (hBxF _)).2.2.2.2.2.2.1.1
      · have kk := key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hD _ (hBxF x))
        rw [← (kk.1 x (hBxx x)).1, ← kk.2.1]
        exact (hD _ (hBxF x)).2.2.2.2.2.2.1.2.1 x (hBxx x) hx
      · rw [hNp]
        have kk := key (Bx S.A.zero) (hBxF _) (hBxN _) _ _ _ _ _ (hD _ (hBxF S.A.zero))
        exact (hD _ (hBxF _)).2.2.2.2.2.2.1.2.2 M0 hM0
          (fun z hz hzn => by rw [(kk.1 z hz).1]; exact hb z hzn)
    · refine ⟨?_, fun x hx => ?_, fun M0 hM0 hb => ?_⟩
      · rw [hNm]
        exact (hD _ (hBxF _)).2.2.2.2.2.2.2.1.1
      · have kk := key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hD _ (hBxF x))
        rw [← (kk.1 x (hBxx x)).2, ← kk.2.2]
        exact (hD _ (hBxF x)).2.2.2.2.2.2.2.1.2.1 x (hBxx x) hx
      · rw [hNm]
        have kk := key (Bx S.A.zero) (hBxF _) (hBxN _) _ _ _ _ _ (hD _ (hBxF S.A.zero))
        exact (hD _ (hBxF _)).2.2.2.2.2.2.2.1.2.2 M0 hM0
          (fun z hz hzn => by rw [(kk.1 z hz).2]; exact hb z hzn)
    · have e : NBf (Bx S.A.zero) (hBxF S.A.zero) = S.N :=
        subnorm_unique S.A _ S.φ S.φ _ _ (hD _ (hBxF S.A.zero)).2.2.2.2.2.1 (hBxN _)
          (fun _ _ => rfl)
      have hs := (hD _ (hBxF S.A.zero)).2.2.2.2.2.2.2.2
      rw [hNp, hNm]
      linarith
  refine ⟨fp, fm, Np, Nm, hglob, ?_, ?_⟩
  · intro ψp ψm Mp Mm hψ
    have hψT := toTrue S.A S.φ ψp ψm S.N Mp Mm hψ
    have r : ∀ x, IsJordanDecompOn S.A (Bx x) S.φ ψp ψm S.N Mp Mm := fun x =>
      restrict S.A (Bx x) (fun _ => True) S.φ ψp ψm S.N Mp Mm S.N (fun _ _ => trivial) hψT
        (hBxN x) le_rfl
    have k0 := key _ (hBxF S.A.zero) (hBxN _) _ _ _ _ _ (r S.A.zero)
    exact ⟨fun x => (key (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (r x)).1 x (hBxx x), k0.2.1, k0.2.2⟩
  · intro B hB hBN ψp ψm NB' NpB NmB hψ x hx
    exact (key B hB hBN ψp ψm NB' NpB NmB hψ).1 x hx

theorem part2 (A : CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ) (hN : HasNorm A φ N) :
    (∃ a : Nat → A.Carrier, IsNormAttainingSeq A φ N a) ∧
    (∀ (a : Nat → A.Carrier) (B : A.Carrier → Prop),
      IsNormAttainingSeq A φ N a → (∀ n, B (a n)) → HasSubNorm A B φ N) := by
  have big : ∀ M : ℝ, 0 ≤ M → M < N → ∃ x, A.norm x ≤ 1 ∧ M * M < Cpx.absSq (φ x) := by
    intro M hM hMN
    by_contra hc
    push_neg at hc
    have := hN.2.2 M hM hc
    linarith
  refine ⟨?_, ?_⟩
  · by_cases hN0 : N ≤ 0
    · refine ⟨fun _ => A.zero, fun _ => A.norm_zero.le.trans zero_le_one, fun M hM hMN => ?_⟩
      exfalso
      linarith
    · push_neg at hN0
      have h : ∀ n : ℕ, ∃ x, A.norm x ≤ 1 ∧
          max 0 (N - 1 / ((n : ℝ) + 1)) * max 0 (N - 1 / ((n : ℝ) + 1)) < Cpx.absSq (φ x) := by
        intro n
        apply big
        · exact le_max_left _ _
        · apply max_lt hN0
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      choose a ha1 ha2 using h
      refine ⟨a, ha1, fun M hM hMN => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hMN)
      refine ⟨n, lt_of_le_of_lt ?_ (ha2 n)⟩
      have h1 : M ≤ max 0 (N - 1 / ((n : ℝ) + 1)) := le_trans (by linarith) (le_max_right _ _)
      exact mul_self_le_mul_self hM h1
  · intro a B ha hB
    refine ⟨hN.1, fun x _ hx => hN.2.1 x hx, fun M hM hb => ?_⟩
    by_contra hc
    push_neg at hc
    obtain ⟨n, hn⟩ := ha.2 M hM hc
    have := hb (a n) (hB n) (ha.1 n)
    linarith

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def toC (z : Cpx) : ℂ := ⟨z.re, z.im⟩

def ofC (z : ℂ) : Cpx := ⟨z.re, z.im⟩

theorem toC_one : toC Cpx.one = 1 := Complex.ext (by simp [toC, Cpx.one]) (by simp [toC, Cpx.one])

theorem toC_mul (a b : Cpx) : toC (Cpx.mul a b) = toC a * toC b :=
  Complex.ext (by simp [toC, Cpx.mul, Complex.mul_re]) (by simp [toC, Cpx.mul, Complex.mul_im])

theorem toC_add (a b : Cpx) : toC (Cpx.add a b) = toC a + toC b :=
  Complex.ext (by simp [toC, Cpx.add]) (by simp [toC, Cpx.add])

theorem cstar_re (z : ℂ) : (star z).re = z.re := rfl

theorem cstar_im (z : ℂ) : (star z).im = -z.im := rfl

theorem toC_conj (c : Cpx) : toC (Cpx.conj c) = star (toC c) :=
  Complex.ext (by simp only [toC, Cpx.conj, cstar_re]) (by simp only [toC, Cpx.conj, cstar_im])

noncomputable def nrm (X : M2) : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X‖

theorem nrm_nonneg (X : M2) : 0 ≤ nrm X := norm_nonneg _

theorem nrm_add (X Y : M2) : nrm (X + Y) ≤ nrm X + nrm Y := by
  unfold nrm
  rw [map_add]
  exact norm_add_le _ _

theorem nrm_mul (X Y : M2) : nrm (X * Y) ≤ nrm X * nrm Y := by
  unfold nrm
  rw [map_mul]
  exact norm_mul_le _ _

theorem nrm_star (X : M2) : nrm (star X) = nrm X := by
  unfold nrm
  rw [map_star]
  exact ContinuousLinearMap.adjoint.norm_map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X)

theorem nrm_cstar (X : M2) : nrm (star X * X) = nrm X * nrm X := by
  unfold nrm
  rw [map_mul, map_star]
  exact ContinuousLinearMap.norm_adjoint_comp_self (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X)

theorem nrm_zero : nrm 0 = 0 := by
  unfold nrm
  rw [map_zero, norm_zero]

theorem nrm_eq_zero (X : M2) : nrm X = 0 ↔ X = 0 := by
  unfold nrm
  rw [norm_eq_zero]
  constructor
  · intro h
    exact EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
      (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

theorem nrm_smul (c : Cpx) (X : M2) :
    nrm (toC c • X) * nrm (toC c • X) = Cpx.absSq c * (nrm X * nrm X) := by
  unfold nrm
  rw [map_smul, norm_smul]
  have h : ‖toC c‖ * ‖toC c‖ = Cpx.absSq c := by
    rw [← sq, Complex.sq_norm, Complex.normSq_apply]
    rfl
  rw [← h]
  ring

noncomputable def MA : CStarAlgebra where
  Carrier := M2
  zero := 0
  add := fun X Y => X + Y
  neg := fun X => -X
  smul := fun c X => toC c • X
  mul := fun X Y => X * Y
  star := fun X => star X
  norm := nrm
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  neg_add_cancel := fun x => neg_add_cancel x
  one_smul := fun x => by
    show toC Cpx.one • x = x
    rw [toC_one, one_smul]
  mul_smul := fun a b x => by
    show toC (Cpx.mul a b) • x = toC a • toC b • x
    rw [toC_mul, mul_smul]
  smul_add := fun a x y => smul_add (toC a) x y
  add_smul := fun a b x => by
    show toC (Cpx.add a b) • x = toC a • x + toC b • x
    rw [toC_add, add_smul]
  mul_assoc := fun x y z => Matrix.mul_assoc x y z
  left_distrib := fun x y z => Matrix.mul_add x y z
  right_distrib := fun x y z => Matrix.add_mul x y z
  smul_mul := fun c x y => Matrix.smul_mul (toC c) x y
  mul_smul_right := fun c x y => Matrix.mul_smul x (toC c) y
  star_invol := fun x => star_star x
  star_add := fun x y => star_add x y
  star_smul := fun c x => by
    show star (toC c • x) = toC (Cpx.conj c) • star x
    rw [toC_conj, star_smul]
  star_mul := fun x y => star_mul x y
  norm_nonneg := nrm_nonneg
  norm_zero := nrm_zero
  norm_eq_zero_iff := nrm_eq_zero
  norm_add_le := nrm_add
  norm_smul := nrm_smul
  norm_submult := nrm_mul
  norm_star := nrm_star
  norm_cstar := nrm_cstar

theorem MA_zero : MA.zero = (0 : M2) := rfl

theorem MA_add (X Y : M2) : MA.add X Y = X + Y := rfl

theorem MA_smul (c : Cpx) (X : M2) : MA.smul c X = toC c • X := rfl

theorem MA_mul (X Y : M2) : MA.mul X Y = X * Y := rfl

theorem MA_star (X : M2) : MA.star X = star X := rfl

def E00 : M2 := !![1, 0; 0, 0]

def E01 : M2 := !![0, 1; 0, 0]

def E10 : M2 := !![0, 0; 1, 0]

def E11 : M2 := !![0, 0; 0, 1]

def Dg : M2 := !![1, 0; 0, -1]

def pf (X : M2) : Cpx := ofC (X 0 0)

def mf (X : M2) : Cpx := ofC (X 1 1)

def phf (X : M2) : Cpx := Cpx.add (pf X) (Cpx.neg (mf X))

theorem pf_add (X Y : M2) : pf (X + Y) = Cpx.add (pf X) (pf Y) := by
  apply cpx_ext <;> simp [pf, ofC, Cpx.add]

theorem mf_add (X Y : M2) : mf (X + Y) = Cpx.add (mf X) (mf Y) := by
  apply cpx_ext <;> simp [mf, ofC, Cpx.add]

theorem pf_smul (c : Cpx) (X : M2) : pf (toC c • X) = Cpx.mul c (pf X) := by
  apply cpx_ext <;> simp [pf, ofC, toC, Cpx.mul]

theorem mf_smul (c : Cpx) (X : M2) : mf (toC c • X) = Cpx.mul c (mf X) := by
  apply cpx_ext <;> simp [mf, ofC, toC, Cpx.mul]

theorem phf_add (X Y : M2) : phf (X + Y) = Cpx.add (phf X) (phf Y) := by
  apply cpx_ext <;> simp [phf, pf, mf, ofC, Cpx.add, Cpx.neg] <;> ring

theorem phf_smul (c : Cpx) (X : M2) : phf (toC c • X) = Cpx.mul c (phf X) := by
  apply cpx_ext <;> simp [phf, pf, mf, ofC, toC, Cpx.add, Cpx.neg, Cpx.mul] <;> ring

theorem phf_star (X : M2) : phf (star X) = Cpx.conj (phf X) := by
  apply cpx_ext <;>
    simp [phf, pf, mf, ofC, Cpx.add, Cpx.neg, Cpx.conj, Matrix.star_apply, cstar_re, cstar_im] <;>
    ring

theorem pf_pos (X : M2) : 0 ≤ (pf (star X * X)).re ∧ (pf (star X * X)).im = 0 := by
  simp only [pf, ofC]
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, cstar_re, cstar_im]
  constructor
  · nlinarith [mul_self_nonneg (X 0 0).re, mul_self_nonneg (X 0 0).im,
      mul_self_nonneg (X 1 0).re, mul_self_nonneg (X 1 0).im]
  · ring

theorem mf_pos (X : M2) : 0 ≤ (mf (star X * X)).re ∧ (mf (star X * X)).im = 0 := by
  simp only [mf, ofC]
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, cstar_re, cstar_im]
  constructor
  · nlinarith [mul_self_nonneg (X 0 1).re, mul_self_nonneg (X 0 1).im,
      mul_self_nonneg (X 1 1).re, mul_self_nonneg (X 1 1).im]
  · ring

theorem norm_proj (A : CStarAlgebra) (P : A.Carrier) (hP : A.mul (A.star P) P = P)
    (hne : P ≠ A.zero) : A.norm P = 1 := by
  have h1 := A.norm_cstar P
  rw [hP] at h1
  have h2 : A.norm P ≠ 0 := fun h => hne ((A.norm_eq_zero_iff P).mp h)
  exact mul_left_cancel₀ h2 (h1.symm.trans (mul_one _).symm)

theorem norm_le_one_of (A : CStarAlgebra) (U P : A.Carrier) (hU : A.mul (A.star U) U = P)
    (hP : A.norm P ≤ 1) : A.norm U ≤ 1 := by
  have h1 := A.norm_cstar U
  rw [hU] at h1
  have h0 := A.norm_nonneg U
  nlinarith

theorem sandwich (A : CStarAlgebra) (P X : A.Carrier) (z : Cpx)
    (hY : A.mul (A.mul P X) P = A.smul z P) (hP : A.norm P = 1) :
    Cpx.absSq z ≤ A.norm X * A.norm X := by
  have h1 := A.norm_smul z P
  rw [← hY, hP] at h1
  have hA := A.norm_submult (A.mul P X) P
  have hB := A.norm_submult P X
  rw [hP] at hA hB
  have h2 : A.norm (A.mul (A.mul P X) P) ≤ A.norm X := by linarith
  have h3 := A.norm_nonneg (A.mul (A.mul P X) P)
  have h4 := mul_self_le_mul_self h3 h2
  linarith

theorem ss_one : MA.mul (MA.star (1 : M2)) (1 : M2) = (1 : M2) := by
  show star (1 : M2) * 1 = 1
  rw [star_one, one_mul]

theorem ss_E00 : MA.mul (MA.star E00) E00 = E00 := by
  show star E00 * E00 = E00
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E00, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem ss_E11 : MA.mul (MA.star E11) E11 = E11 := by
  show star E11 * E11 = E11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem ss_Dg : MA.mul (MA.star Dg) Dg = (1 : M2) := by
  show star Dg * Dg = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem add_E : MA.add E00 E11 = (1 : M2) := by
  show E00 + E11 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E00, E11]

theorem E00_ne : E00 ≠ MA.zero := by
  intro h
  have h' : E00 0 0 = (MA.zero : M2) 0 0 := by rw [h]
  simp [E00, MA_zero] at h'

theorem E11_ne : E11 ≠ MA.zero := by
  intro h
  have h' : E11 1 1 = (MA.zero : M2) 1 1 := by rw [h]
  simp [E11, MA_zero] at h'

theorem one_ne : (1 : M2) ≠ MA.zero := by
  intro h
  have h' : (1 : M2) 0 0 = (MA.zero : M2) 0 0 := by rw [h]
  simp [MA_zero] at h'

theorem nrm_one : MA.norm (1 : M2) = 1 := norm_proj MA (1 : M2) ss_one one_ne

theorem nrm_one_le : MA.norm (1 : M2) ≤ 1 := le_of_eq nrm_one

theorem nrm_E00 : MA.norm E00 = 1 := norm_proj MA E00 ss_E00 E00_ne

theorem nrm_E11 : MA.norm E11 = 1 := norm_proj MA E11 ss_E11 E11_ne

theorem nrm_Dg_le : MA.norm Dg ≤ 1 := norm_le_one_of MA Dg (1 : M2) ss_Dg nrm_one_le

theorem sand00 (X : M2) : MA.mul (MA.mul E00 X) E00 = MA.smul (pf X) E00 := by
  show E00 * X * E00 = X 0 0 • E00
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E00, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem sand11 (X : M2) : MA.mul (MA.mul E11 X) E11 = MA.smul (mf X) E11 := by
  show E11 * X * E11 = X 1 1 • E11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem pf_bd (X : M2) (hX : MA.norm X ≤ 1) : Cpx.absSq (pf X) ≤ 1 * 1 :=
  le_trans (sandwich MA E00 X (pf X) (sand00 X) nrm_E00)
    (mul_self_le_mul_self (MA.norm_nonneg X) hX)

theorem mf_bd (X : M2) (hX : MA.norm X ≤ 1) : Cpx.absSq (mf X) ≤ 1 * 1 :=
  le_trans (sandwich MA E11 X (mf X) (sand11 X) nrm_E11)
    (mul_self_le_mul_self (MA.norm_nonneg X) hX)

theorem phf_bd (X : M2) (hX : MA.norm X ≤ 1) : Cpx.absSq (phf X) ≤ 2 * 2 := by
  have h := tri (pf X) (mf X) 1 1 zero_le_one zero_le_one (pf_bd X hX) (mf_bd X hX)
  show Cpx.absSq (Cpx.add (pf X) (Cpx.neg (mf X))) ≤ 2 * 2
  linarith

theorem pf_one : pf (1 : M2) = ⟨1, 0⟩ := by
  apply cpx_ext <;> simp [pf, ofC]

theorem mf_one : mf (1 : M2) = ⟨1, 0⟩ := by
  apply cpx_ext <;> simp [mf, ofC]

theorem phf_Dg : phf Dg = ⟨2, 0⟩ := by
  apply cpx_ext <;> simp [phf, pf, mf, ofC, Dg, Cpx.add, Cpx.neg] <;> norm_num

theorem phf_E00 : phf E00 = ⟨1, 0⟩ := by
  apply cpx_ext <;> simp [phf, pf, mf, ofC, E00, Cpx.add, Cpx.neg]

theorem phf_E11 : phf E11 = ⟨-1, 0⟩ := by
  apply cpx_ext <;> simp [phf, pf, mf, ofC, E11, Cpx.add, Cpx.neg]

theorem subnorm_of (A : CStarAlgebra) (B : A.Carrier → Prop) (f : A.Carrier → Cpx) (N : ℝ)
    (hN : 0 ≤ N) (hb : ∀ x, A.norm x ≤ 1 → Cpx.absSq (f x) ≤ N * N)
    (x0 : A.Carrier) (hx0 : B x0) (hn0 : A.norm x0 ≤ 1) (hv : Cpx.absSq (f x0) = N * N) :
    HasSubNorm A B f N := by
  refine ⟨hN, fun x _ hx => hb x hx, fun M hM hbM => ?_⟩
  have h := hbM x0 hx0 hn0
  rw [hv] at h
  exact nonneg_le_nonneg_of_sq_le_sq hM h

theorem pf_sub (B : MA.Carrier → Prop) (h1 : B (1 : M2)) : HasSubNorm MA B pf 1 :=
  subnorm_of MA B pf 1 zero_le_one (fun x hx => pf_bd x hx) (1 : M2) h1 nrm_one_le
    (by rw [pf_one]; simp [Cpx.absSq])

theorem mf_sub (B : MA.Carrier → Prop) (h1 : B (1 : M2)) : HasSubNorm MA B mf 1 :=
  subnorm_of MA B mf 1 zero_le_one (fun x hx => mf_bd x hx) (1 : M2) h1 nrm_one_le
    (by rw [mf_one]; simp [Cpx.absSq])

theorem phf_sub (B : MA.Carrier → Prop) (hD : B Dg) : HasSubNorm MA B phf 2 :=
  subnorm_of MA B phf 2 (by norm_num) (fun x hx => phf_bd x hx) Dg hD nrm_Dg_le
    (by rw [phf_Dg]; simp [Cpx.absSq])

theorem canon (B : MA.Carrier → Prop) (h1 : B (1 : M2)) (hD : B Dg) :
    IsJordanDecompOn MA B phf pf mf 2 1 1 :=
  ⟨⟨fun x y _ _ => pf_add x y, fun c x _ => pf_smul c x⟩,
   ⟨fun x y _ _ => mf_add x y, fun c x _ => mf_smul c x⟩,
   fun x _ => pf_pos x, fun x _ => mf_pos x, fun x _ => rfl,
   phf_sub B hD, pf_sub B h1, mf_sub B h1, by norm_num⟩

theorem re_le (z : Cpx) (N : ℝ) (hN : 0 ≤ N) (h : Cpx.absSq z ≤ N * N) (him : z.im = 0) :
    z.re ≤ N := by
  simp only [Cpx.absSq, him] at h
  exact nonneg_le_nonneg_of_sq_le_sq hN (by linarith)

def Bd (X : M2) : Prop := X 0 1 = 0 ∧ X 1 0 = 0

theorem bd_one : Bd (1 : M2) := by simp [Bd]

theorem bd_Dg : Bd Dg := by simp [Bd, Dg]

theorem bd_E00 : Bd E00 := by simp [Bd, E00]

theorem bd_E11 : Bd E11 := by simp [Bd, E11]

theorem not_bd_E01 : ¬ Bd E01 := by simp [Bd, E01]

theorem bdS (c : Cpx) (X : M2) (h : Bd X) : Bd (MA.smul c X) := by
  obtain ⟨h1, h2⟩ := h
  show (toC c • X) 0 1 = 0 ∧ (toC c • X) 1 0 = 0
  simp [h1, h2]

theorem bd_add (X Y : M2) (hX : Bd X) (hY : Bd Y) : Bd (X + Y) := by
  obtain ⟨h1, h2⟩ := hX
  obtain ⟨h3, h4⟩ := hY
  show (X + Y) 0 1 = 0 ∧ (X + Y) 1 0 = 0
  simp [h1, h2, h3, h4]

theorem bd_mul (X Y : M2) (hX : Bd X) (hY : Bd Y) : Bd (X * Y) := by
  obtain ⟨h1, h2⟩ := hX
  obtain ⟨h3, h4⟩ := hY
  show (X * Y) 0 1 = 0 ∧ (X * Y) 1 0 = 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

theorem bd_star (X : M2) (hX : Bd X) : Bd (star X) := by
  obtain ⟨h1, h2⟩ := hX
  show (star X) 0 1 = 0 ∧ (star X) 1 0 = 0
  simp [Matrix.star_apply, h1, h2]

theorem bd_zero : Bd (0 : M2) := by simp [Bd]

theorem bd_sub : IsCStarSubalgebra MA Bd :=
  ⟨bd_zero, fun x y hx hy => bd_add x y hx hy, fun c x hx => bdS c x hx,
    fun x y hx hy => bd_mul x y hx hy, fun x hx => bd_star x hx⟩

theorem true_sub : IsCStarSubalgebra MA (fun _ => True) :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ => trivial⟩

theorem diag_vals (B : MA.Carrier → Prop) (h1 : B (1 : M2)) (h00 : B E00) (h11 : B E11)
    (hDg : B Dg) (p m : MA.Carrier → Cpx) (NB Np Nm : ℝ)
    (hD : IsJordanDecompOn MA B phf p m NB Np Nm) :
    p E00 = ⟨1, 0⟩ ∧ p E11 = ⟨0, 0⟩ ∧ m E00 = ⟨0, 0⟩ ∧ m E11 = ⟨1, 0⟩ := by
  obtain ⟨hpl, hml, hpp, hmp, hdec, hN, hNp, hNm, hs⟩ := hD
  have eN : NB = 2 := subnorm_unique MA B phf phf NB 2 hN (phf_sub B hDg) (fun _ _ => rfl)
  have pp1 := hpp _ h1
  have pp00 := hpp _ h00
  have pp11 := hpp _ h11
  have mp1 := hmp _ h1
  have mp00 := hmp _ h00
  have mp11 := hmp _ h11
  rw [ss_one] at pp1 mp1
  rw [ss_E00] at pp00 mp00
  rw [ss_E11] at pp11 mp11
  have lp := hpl.1 _ _ h00 h11
  have lm := hml.1 _ _ h00 h11
  rw [add_E] at lp lm
  have d00 := hdec _ h00
  have d11 := hdec _ h11
  rw [phf_E00] at d00
  rw [phf_E11] at d11
  have bp := re_le (p (1 : M2)) Np hNp.1 (hNp.2.1 _ h1 nrm_one_le) pp1.2
  have bm := re_le (m (1 : M2)) Nm hNm.1 (hNm.2.1 _ h1 nrm_one_le) mp1.2
  have r1 := congrArg Cpx.re lp
  have r2 := congrArg Cpx.re lm
  have r3 := congrArg Cpx.re d00
  have r4 := congrArg Cpx.re d11
  simp only [Cpx.add, Cpx.neg] at r1 r2 r3 r4
  have q1 := pp00.1
  have q2 := pp11.1
  have q3 := mp00.1
  have q4 := mp11.1
  refine ⟨cpx_mk _ _ _ ?_ pp00.2, cpx_mk _ _ _ ?_ pp11.2, cpx_mk _ _ _ ?_ mp00.2,
    cpx_mk _ _ _ ?_ mp11.2⟩ <;> linarith

theorem expand (f : MA.Carrier → Cpx) (hl : IsLinearOn MA (fun _ => True) f) (X : M2) :
    f X = Cpx.add (Cpx.add (Cpx.mul (ofC (X 0 0)) (f E00)) (Cpx.mul (ofC (X 0 1)) (f E01)))
      (Cpx.add (Cpx.mul (ofC (X 1 0)) (f E10)) (Cpx.mul (ofC (X 1 1)) (f E11))) := by
  have e : X = MA.add (MA.add (MA.smul (ofC (X 0 0)) E00) (MA.smul (ofC (X 0 1)) E01))
      (MA.add (MA.smul (ofC (X 1 0)) E10) (MA.smul (ofC (X 1 1)) E11)) := by
    show X = (X 0 0 • E00 + X 0 1 • E01) + (X 1 0 • E10 + X 1 1 • E11)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
  have h := congrArg f e
  rw [hl.1 _ _ trivial trivial, hl.1 _ _ trivial trivial, hl.1 _ _ trivial trivial,
    hl.2 (ofC (X 0 0)) E00 trivial, hl.2 (ofC (X 0 1)) E01 trivial,
    hl.2 (ofC (X 1 0)) E10 trivial, hl.2 (ofC (X 1 1)) E11 trivial] at h
  exact h

theorem expand_d (f : MA.Carrier → Cpx) (hl : IsLinearOn MA Bd f) (X : M2) (hX : Bd X) :
    f X = Cpx.add (Cpx.mul (ofC (X 0 0)) (f E00)) (Cpx.mul (ofC (X 1 1)) (f E11)) := by
  obtain ⟨hx1, hx2⟩ := hX
  have e : X = MA.add (MA.smul (ofC (X 0 0)) E00) (MA.smul (ofC (X 1 1)) E11) := by
    show X = X 0 0 • E00 + X 1 1 • E11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E00, E11, hx1, hx2]
  have h := congrArg f e
  rw [hl.1 _ _ (bdS (ofC (X 0 0)) E00 bd_E00) (bdS (ofC (X 1 1)) E11 bd_E11),
    hl.2 (ofC (X 0 0)) E00 bd_E00, hl.2 (ofC (X 1 1)) E11 bd_E11] at h
  exact h

theorem lin_zero (c : ℝ) (h : ∀ t : ℝ, 0 ≤ 1 + t * c) : c = 0 := by
  by_contra hc
  have h1 := h (-2 / c)
  rw [div_mul_cancel₀ _ hc] at h1
  linarith

theorem off_real (ar ai br bi : ℝ)
    (H : ∀ u v : ℝ, 0 ≤ 1 + (u * ar - v * ai) + (u * br + v * bi) ∧
      (u * ai + v * ar) + (u * bi - v * br) = 0) :
    ar = 0 ∧ ai = 0 ∧ br = 0 ∧ bi = 0 := by
  have c1 : ar + br = 0 := lin_zero _ (fun t => by have := (H t 0).1; linarith)
  have c2 : bi - ai = 0 := lin_zero _ (fun t => by have := (H 0 t).1; linarith)
  have c3 := (H 1 0).2
  have c4 := (H 0 1).2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem ms (Y : M2) : MA.mul (MA.star Y) Y = star Y * Y := rfl

theorem p_off (p : MA.Carrier → Cpx) (hl : IsLinearOn MA (fun _ => True) p)
    (hp : IsPositiveOn MA (fun _ => True) p)
    (h00 : p E00 = ⟨1, 0⟩) (h11 : p E11 = ⟨0, 0⟩) : p E01 = ⟨0, 0⟩ ∧ p E10 = ⟨0, 0⟩ := by
  have H : ∀ u v : ℝ, 0 ≤ 1 + (u * (p E01).re - v * (p E01).im) + (u * (p E10).re + v * (p E10).im) ∧
      (u * (p E01).im + v * (p E01).re) + (u * (p E10).im - v * (p E10).re) = 0 := by
    intro u v
    have hpos := hp (!![1, ⟨u, v⟩; 0, 0] : M2) trivial
    rw [ms, expand p hl, h00, h11] at hpos
    simp [Cpx.add, Cpx.mul, ofC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      cstar_re, cstar_im] at hpos
    constructor
    · linarith [hpos.1]
    · linarith [hpos.2]
  obtain ⟨e1, e2, e3, e4⟩ := off_real _ _ _ _ H
  exact ⟨cpx_mk _ _ _ e1 e2, cpx_mk _ _ _ e3 e4⟩

theorem m_off (m : MA.Carrier → Cpx) (hl : IsLinearOn MA (fun _ => True) m)
    (hp : IsPositiveOn MA (fun _ => True) m)
    (h00 : m E00 = ⟨0, 0⟩) (h11 : m E11 = ⟨1, 0⟩) : m E01 = ⟨0, 0⟩ ∧ m E10 = ⟨0, 0⟩ := by
  have H : ∀ u v : ℝ, 0 ≤ 1 + (u * (m E10).re - v * (m E10).im) + (u * (m E01).re + v * (m E01).im) ∧
      (u * (m E10).im + v * (m E10).re) + (u * (m E01).im - v * (m E01).re) = 0 := by
    intro u v
    have hpos := hp (!![0, 0; ⟨u, v⟩, 1] : M2) trivial
    rw [ms, expand m hl, h00, h11] at hpos
    simp [Cpx.add, Cpx.mul, ofC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      cstar_re, cstar_im] at hpos
    constructor
    · linarith [hpos.1]
    · linarith [hpos.2]
  obtain ⟨e1, e2, e3, e4⟩ := off_real _ _ _ _ H
  exact ⟨cpx_mk _ _ _ e3 e4, cpx_mk _ _ _ e1 e2⟩

theorem uniq_d (p m : MA.Carrier → Cpx) (NB Np Nm : ℝ)
    (hD : IsJordanDecompOn MA Bd phf p m NB Np Nm) (X : M2) (hX : Bd X) :
    p X = pf X ∧ m X = mf X := by
  obtain ⟨v1, v2, v3, v4⟩ := diag_vals Bd bd_one bd_E00 bd_E11 bd_Dg p m NB Np Nm hD
  obtain ⟨hpl, hml, -⟩ := hD
  rw [expand_d p hpl X hX, expand_d m hml X hX, v1, v2, v3, v4]
  constructor <;> apply cpx_ext <;> simp [Cpx.add, Cpx.mul, ofC, pf, mf]

theorem uniq_t (p m : MA.Carrier → Cpx) (NB Np Nm : ℝ)
    (hD : IsJordanDecompOn MA (fun _ => True) phf p m NB Np Nm) (X : M2) :
    p X = pf X ∧ m X = mf X := by
  obtain ⟨v1, v2, v3, v4⟩ :=
    diag_vals (fun _ => True) trivial trivial trivial trivial p m NB Np Nm hD
  obtain ⟨hpl, hml, hpp, hmp, -⟩ := hD
  obtain ⟨w1, w2⟩ := p_off p hpl hpp v1 v2
  obtain ⟨w3, w4⟩ := m_off m hml hmp v3 v4
  rw [expand p hpl X, expand m hml X, v1, v2, v3, v4, w1, w2, w3, w4]
  constructor <;> apply cpx_ext <;> simp [Cpx.add, Cpx.mul, ofC, pf, mf]

theorem uniq_any (B : MA.Carrier → Prop) (hB : B = Bd ∨ B = fun _ => True)
    (p m : MA.Carrier → Cpx) (NB Np Nm : ℝ)
    (hD : IsJordanDecompOn MA B phf p m NB Np Nm) (X : MA.Carrier) (hX : B X) :
    p X = pf X ∧ m X = mf X := by
  rcases hB with rfl | rfl
  · exact uniq_d p m NB Np Nm hD X hX
  · exact uniq_t p m NB Np Nm hD X

theorem noncomm : MA.mul E01 E10 ≠ MA.mul E10 E01 := by
  intro h
  have h' : (E01 * E10 : M2) 0 0 = (E10 * E01 : M2) 0 0 := by
    have h2 : (E01 * E10 : M2) = E10 * E01 := h
    rw [h2]
  simp [E01, E10, Matrix.mul_apply, Fin.sum_univ_two] at h'

theorem pf_one_ne : pf (1 : M2) ≠ Cpx.zero := by
  rw [pf_one]
  intro h
  have := congrArg Cpx.re h
  simp [Cpx.zero] at this

theorem mf_one_ne : mf (1 : M2) ≠ Cpx.zero := by
  rw [mf_one]
  intro h
  have := congrArg Cpx.re h
  simp [Cpx.zero] at this

noncomputable def S3 : SeparableJordanSystem where
  A := MA
  φ := phf
  N := 2
  φ_linear := ⟨fun x y => phf_add x y, fun c x => phf_smul c x⟩
  φ_selfAdj := fun x => phf_star x
  φ_norm := ofTrueNorm MA phf 2 (phf_sub _ trivial)
  InFamily := fun B => B = Bd ∨ B = fun _ => True
  family_subalg := fun B hB => by
    rcases hB with rfl | rfl
    · exact bd_sub
    · exact true_sub
  family_directed := fun _ _ _ _ =>
    ⟨fun _ => True, Or.inr rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  family_cover_norm := fun _ => ⟨fun _ => True, Or.inr rfl, trivial, phf_sub _ trivial⟩
  sep_exists := fun B hB => by
    rcases hB with rfl | rfl
    · exact ⟨pf, mf, 2, 1, 1, canon Bd bd_one bd_Dg⟩
    · exact ⟨pf, mf, 2, 1, 1, canon _ trivial trivial⟩
  sep_unique := fun B hB p1 m1 p2 m2 NB Np1 Nm1 Np2 Nm2 h1 h2 x hx => by
    obtain ⟨a1, b1⟩ := uniq_any B hB p1 m1 NB Np1 Nm1 h1 x hx
    obtain ⟨a2, b2⟩ := uniq_any B hB p2 m2 NB Np2 Nm2 h2 x hx
    exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩

theorem part3 : ∃ S : SeparableJordanSystem,
      (∃ x y : S.A.Carrier, S.A.mul x y ≠ S.A.mul y x) ∧
      0 < S.N ∧
      (∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∃ x, φp x ≠ Cpx.zero) ∧ (∃ y, φm y ≠ Cpx.zero)) ∧
      (∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ ∃ z, ¬ B z) :=
  ⟨S3, ⟨E01, E10, noncomm⟩, (by norm_num : (0 : ℝ) < 2),
    ⟨pf, mf, 1, 1, ofTrue MA phf pf mf 2 1 1 (canon _ trivial trivial),
      ⟨(1 : M2), pf_one_ne⟩, ⟨(1 : M2), mf_one_ne⟩⟩,
    ⟨Bd, Or.inl rfl, phf_sub Bd bd_Dg, E01, not_bd_E01⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_208976.main :=
  ⟨fun S => Sol.part1 S, fun A φ N h => Sol.part2 A φ N h, Sol.part3⟩
