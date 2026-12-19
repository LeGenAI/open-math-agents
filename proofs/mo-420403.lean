import OMAStatements.S_mo_420403

namespace Sol

open OMA.S_mo_420403

section Z

variable {Z : Type} [AddCommGroup Z]

theorem zrc (a b c : Z) : a + b + c = a + c + b := by
  rw [add_assoc a b c, add_comm b c, ← add_assoc a c b]

theorem zlc (a b c : Z) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc a b c, add_comm a b, add_assoc b a c]

theorem z_cocycle (A B C D : Z) (h : A + B = C + D) : C - B + D - A = 0 := by
  have hA : A = C + D + -B := by rw [← h, add_neg_cancel_right]
  subst hA
  simp only [sub_eq_add_neg]
  rw [zrc C (-B) D]
  exact add_neg_cancel _

theorem z_dd (p q r s t u : Z) : r - t + u + (p - s + t) = p - q + r + (q - s + u) := by
  simp only [sub_eq_add_neg]
  rw [zrc r (-t) u, add_assoc (r + u) (-t) (p + -s + t), add_comm (p + -s) t,
    neg_add_cancel_left t (p + -s), zrc p (-q) r, add_assoc (p + r) (-q) (q + -s + u),
    add_assoc q (-s) u, neg_add_cancel_left q (-s + u)]
  rw [add_comm (-s) u, add_assoc r u (p + -s), zlc u p (-s), ← add_assoc r p (u + -s),
    add_comm r p]

theorem z_p2 (a r t u : Z) : u + r + a = a + (r - t + u) + t := by
  rw [sub_eq_add_neg r t, add_assoc a (r + -t + u) t, zrc r (-t) u,
    neg_add_cancel_right (r + u) t, add_comm (u + r) a, add_comm u r]

theorem z_add_sub_cancel_left (a x : Z) : a + x - a = x := by
  rw [sub_eq_add_neg, add_comm a x, add_neg_cancel_right]

theorem z_symm (a b x y z : Z) (h : a - b = x - y + z) : b - a = -x - -y + -z := by
  have h2 : b - a = -(a - b) := by
    rw [sub_eq_add_neg a b, neg_add_rev, neg_neg, sub_eq_add_neg]
  rw [h2, h]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  rw [add_comm (-z) (y + -x), add_comm y (-x)]

theorem z_add4 (a b c d : Z) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc a b (c + d), zlc b c d, ← add_assoc a c (b + d)]

theorem z_trans (a b g x y z x' y' z' : Z) (h1 : a - b = x - y + z)
    (h2 : b - g = x' - y' + z') : a - g = x + x' - (y + y') + (z + z') := by
  have e : a - g = (a - b) + (b - g) := by
    rw [sub_eq_add_neg a b, sub_eq_add_neg b g, add_assoc a (-b) (b + -g),
      neg_add_cancel_left, sub_eq_add_neg]
  rw [e, h1, h2]
  simp only [sub_eq_add_neg, neg_add_rev]
  rw [z_add4 (x + -y) z (x' + -y') z', z_add4 x (-y) x' (-y'), add_comm (-y') (-y)]

theorem z_fwd (a b e1 e2 e3 : Z) (h : e1 + e2 + a = b + e3) : a - b = -e2 - -e3 + -e1 := by
  have hb : b = e1 + e2 + a + -e3 := by rw [h, add_neg_cancel_right]
  subst hb
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  rw [zlc a e3 (-a + (-e2 + -e1)), add_neg_cancel_left a (-e2 + -e1), add_comm (-e2) e3,
    add_assoc e3 (-e2) (-e1)]

theorem z_bwd (a b x y z : Z) (h : a - b = x - y + z) : -z + -x + a = b + -y := by
  have ha : a = x - y + z + b := by rw [← h, sub_eq_add_neg, neg_add_cancel_right]
  subst ha
  simp only [sub_eq_add_neg]
  rw [add_assoc (-z) (-x) (x + -y + z + b), add_assoc (x + -y) z b, add_assoc x (-y) (z + b),
    neg_add_cancel_left x (-y + (z + b)), zlc (-y) z b, neg_add_cancel_left z (-y + b),
    add_comm (-y) b]

end Z

section G

variable {Z G : Type} [AddCommGroup Z] [Group G]

theorem g_mul_left {ι : Z → G} (hι : IsCentralKernel ι) (a b : Z) (g : G) :
    ι a * (ι b * g) = ι (a + b) * g := by
  rw [← mul_assoc, ← hι.1 a b]

theorem g_comm_in {ι : Z → G} (hι : IsCentralKernel ι) (a : Z) (g h : G) :
    g * (ι a * h) = ι a * (g * h) := by
  rw [← mul_assoc g (ι a) h, ← hι.2.2 a g, mul_assoc (ι a) g h]

theorem g_mul_mul {ι : Z → G} (hι : IsCentralKernel ι) (a b : Z) (g h : G) :
    ι a * g * (ι b * h) = ι (a + b) * (g * h) := by
  rw [mul_assoc (ι a) g (ι b * h), g_comm_in hι b g h, g_mul_left hι a b (g * h)]

theorem g_cancel {ι : Z → G} (hι : IsCentralKernel ι) {a b : Z} {g : G}
    (h : ι a * g = ι b * g) : a = b :=
  hι.2.1 a b (mul_right_cancel h)

end G

theorem obstruction_cocycle {I Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    (hι : IsCentralKernel ι) {g : I → I → G} {α : I → I → I → Z}
    (hg : HasLiftingObstruction ι g α) (i j k l : I) : cechDiff2 α i j k l = 0 := by
  have e : ι (α i j k + α i k l) * g i l = ι (α j k l + α i j l) * g i l := by
    rw [← g_mul_left hι (α i j k) (α i k l) (g i l), ← hg i k l,
      ← mul_assoc (ι (α i j k)) (g i k) (g k l), ← hg i j k,
      mul_assoc (g i j) (g j k) (g k l), hg j k l, g_comm_in hι (α j k l) (g i j) (g j l),
      hg i j l, g_mul_left hι (α j k l) (α i j l) (g i l)]
  exact z_cocycle (α i j k) (α i k l) (α j k l) (α i j l) (g_cancel hι e)

theorem cechDiff2_cechDiff1 {I Z : Type} [AddCommGroup Z] (c : I → I → Z) (i j k l : I) :
    cechDiff2 (cechDiff1 c) i j k l = 0 :=
  z_cocycle (cechDiff1 c i j k) (cechDiff1 c i k l) (cechDiff1 c j k l) (cechDiff1 c i j l)
    (z_dd (c k l) (c j l) (c j k) (c i l) (c i k) (c i j))

theorem obstruction_shift {I Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    (hι : IsCentralKernel ι) {g : I → I → G} {α : I → I → I → Z}
    (hg : HasLiftingObstruction ι g α) (c : I → I → Z) :
    HasLiftingObstruction ι (fun i j => ι (c i j) * g i j)
      (fun i j k => α i j k + cechDiff1 c i j k) := by
  intro i j k
  show ι (c i j) * g i j * (ι (c j k) * g j k) =
    ι (α i j k + (c j k - c i k + c i j)) * (ι (c i k) * g i k)
  rw [g_mul_mul hι (c i j) (c j k) (g i j) (g j k), hg i j k,
    g_mul_left hι (c i j + c j k) (α i j k) (g i k),
    g_mul_left hι (α i j k + (c j k - c i k + c i j)) (c i k) (g i k),
    z_p2 (α i j k) (c j k) (c i k) (c i j)]

theorem shift_cohomologous {I Z : Type} [AddCommGroup Z] (α : I → I → I → Z)
    (c : I → I → Z) :
    IsCechCohomologous (fun i j k => α i j k + cechDiff1 c i j k) α :=
  ⟨c, fun i j k => z_add_sub_cancel_left (α i j k) (cechDiff1 c i j k)⟩

theorem coh_refl {I Z : Type} [AddCommGroup Z] (α : I → I → I → Z) :
    IsCechCohomologous α α :=
  ⟨fun _ _ => 0, fun i j k => by simp only [cechDiff1, sub_self, add_zero]⟩

theorem coh_symm {I Z : Type} [AddCommGroup Z] {α β : I → I → I → Z}
    (hab : IsCechCohomologous α β) : IsCechCohomologous β α := by
  obtain ⟨c, hc⟩ := hab
  exact ⟨fun i j => -c i j, fun i j k =>
    z_symm (α i j k) (β i j k) (c j k) (c i k) (c i j) (hc i j k)⟩

theorem coh_trans {I Z : Type} [AddCommGroup Z] {α β γ : I → I → I → Z}
    (hab : IsCechCohomologous α β) (hbg : IsCechCohomologous β γ) :
    IsCechCohomologous α γ := by
  obtain ⟨c, hc⟩ := hab
  obtain ⟨c', hc'⟩ := hbg
  exact ⟨fun i j => c i j + c' i j, fun i j k =>
    z_trans (α i j k) (β i j k) (γ i j k) (c j k) (c i k) (c i j) (c' j k) (c' i k) (c' i j)
      (hc i j k) (hc' i j k)⟩

theorem glue_iff {I Z G₁ G₂ : Type} [AddCommGroup Z] [Group G₁] [Group G₂]
    {ι₁ : Z → G₁} {ι₂ : Z → G₂} (h1 : IsCentralKernel ι₁) (h2 : IsCentralKernel ι₂)
    {g : I → I → G₁} {h : I → I → G₂} {α β : I → I → I → Z}
    (hg : HasLiftingObstruction ι₁ g α) (hh : HasLiftingObstruction ι₂ h β) :
    (∃ ε : I → I → Z, GluesModDiag ι₁ ι₂ g h ε) ↔ IsCechCohomologous α β := by
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨fun i j => -ε i j, fun i j k => ?_⟩
    obtain ⟨d, hd1, hd2⟩ := hε i j k
    have hdβ : d = β i j k := by
      rw [hh i j k] at hd2
      exact (g_cancel h2 hd2).symm
    rw [g_mul_mul h1 (ε i j) (ε j k) (g i j) (g j k), hg i j k,
      g_mul_left h1 (ε i j + ε j k) (α i j k) (g i k), g_mul_left h1 d (ε i k) (g i k),
      hdβ] at hd1
    exact z_fwd (α i j k) (β i j k) (ε i j) (ε j k) (ε i k) (g_cancel h1 hd1)
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => -c i j, fun i j k => ⟨β i j k, ?_, hh i j k⟩⟩
    show ι₁ (-c i j) * g i j * (ι₁ (-c j k) * g j k) = ι₁ (β i j k) * (ι₁ (-c i k) * g i k)
    rw [g_mul_mul h1 (-c i j) (-c j k) (g i j) (g j k), hg i j k,
      g_mul_left h1 (-c i j + -c j k) (α i j k) (g i k),
      g_mul_left h1 (β i j k) (-c i k) (g i k),
      z_bwd (α i j k) (β i j k) (c j k) (c i k) (c i j) (hc i j k)]

theorem spin_iff {I Z G₁ : Type} [AddCommGroup Z] [Group G₁]
    {ι₁ : Z → G₁} (h1 : IsCentralKernel ι₁)
    {g : I → I → G₁} {α : I → I → I → Z}
    (hg : HasLiftingObstruction ι₁ g α) :
    (∃ ε : I → I → Z, ∀ i j k : I,
        (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) = ι₁ (ε i k) * g i k) ↔
      IsCechCohomologous α (fun _ _ _ => 0) := by
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨fun i j => -ε i j, fun i j k => ?_⟩
    have e := hε i j k
    rw [g_mul_mul h1 (ε i j) (ε j k) (g i j) (g j k), hg i j k,
      g_mul_left h1 (ε i j + ε j k) (α i j k) (g i k)] at e
    have e2 := g_cancel h1 e
    have e3 : ε i j + ε j k + α i j k = 0 + ε i k := by rw [zero_add]; exact e2
    exact z_fwd (α i j k) 0 (ε i j) (ε j k) (ε i k) e3
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => -c i j, fun i j k => ?_⟩
    show ι₁ (-c i j) * g i j * (ι₁ (-c j k) * g j k) = ι₁ (-c i k) * g i k
    have e := z_bwd (α i j k) 0 (c j k) (c i k) (c i j) (hc i j k)
    rw [zero_add] at e
    rw [g_mul_mul h1 (-c i j) (-c j k) (g i j) (g j k), hg i j k,
      g_mul_left h1 (-c i j + -c j k) (α i j k) (g i k), e]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β h1 h2 hg hh
  exact ⟨⟨Sol.obstruction_cocycle h1 hg, Sol.obstruction_cocycle h2 hh,
      fun c => Sol.cechDiff2_cechDiff1 c⟩,
    fun c => ⟨Sol.obstruction_shift h1 hg c, Sol.shift_cohomologous α c⟩,
    ⟨Sol.coh_refl α, Sol.coh_symm, fun _ => Sol.coh_trans⟩,
    fun _ => Sol.glue_iff h1 h2 hg hh, fun _ => Sol.spin_iff h1 hg⟩
