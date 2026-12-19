import OMAStatements.S_mo_234616
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Sol

open OMA.S_mo_234616

universe u v w

theorem grpPow_zero_eq {M : Type u} [Mul M] [One M] (a : M) : grpPow a 0 = 1 := rfl

theorem grpPow_succ_eq {M : Type u} [Mul M] [One M] (a : M) (n : Nat) :
    grpPow a (n + 1) = grpPow a n * a := rfl

section Part1

variable {G : Type u} [Group G] {X : Type v} {Y : Type w} {U : Type w} [CommGroup U]

theorem cocycle_one (A : GroupAction G X) (c : LineBundleCocycle A U) (x : X) :
    c.val 1 x = 1 := by
  have h := c.val_mul 1 1 x
  rw [mul_one (1 : G), A.act_one x] at h
  exact left_eq_mul.mp h

theorem proj_invariant (A : GroupAction G X) (q : OrbitQuotient A Y) (g : G) (x : X) :
    q.proj (A.act g x) = q.proj x :=
  (q.proj_eq_iff (A.act g x) x).mpr ⟨g⁻¹, by rw [← A.act_mul, inv_mul_cancel, A.act_one]⟩

theorem part1_fwd (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) :
    DescendsAlong q c → StabilizersActTrivially c := by
  unfold DescendsAlong StabilizersActTrivially
  intro h x g hg
  obtain ⟨u, -, hu⟩ := h
  rw [← hu g x, hg, mul_inv_cancel]

theorem coboundary_step (A : GroupAction G X) (c : LineBundleCocycle A U)
    (hc : StabilizersActTrivially c) (g a b : G) (r x : X)
    (hb : A.act b r = x) (ha : A.act a r = A.act g x) :
    c.val a r * (c.val b r)⁻¹ = c.val g x := by
  have hk : A.act (a⁻¹ * (g * b)) r = r := by
    rw [A.act_mul, A.act_mul, hb, ← ha, ← A.act_mul, inv_mul_cancel, A.act_one]
  have h1 : c.val (a * (a⁻¹ * (g * b))) r = c.val a r := by
    rw [c.val_mul, hk, hc r _ hk, mul_one]
  have h2 : c.val (g * b) r = c.val g x * c.val b r := by
    rw [c.val_mul, hb]
  rw [mul_inv_cancel_left] at h1
  rw [← h1, h2, mul_inv_cancel_right]

theorem part1_bwd (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) :
    StabilizersActTrivially c → DescendsAlong q c := by
  intro hc
  obtain ⟨s, hs⟩ : ∃ s : Y → X, ∀ y, q.proj (s y) = y :=
    ⟨fun y => Classical.choose (q.proj_surj y), fun y => Classical.choose_spec (q.proj_surj y)⟩
  obtain ⟨t, ht⟩ : ∃ t : X → G, ∀ x, A.act (t x) (s (q.proj x)) = x :=
    ⟨fun x => Classical.choose ((q.proj_eq_iff (s (q.proj x)) x).mp (hs (q.proj x))),
      fun x => Classical.choose_spec ((q.proj_eq_iff (s (q.proj x)) x).mp (hs (q.proj x)))⟩
  unfold DescendsAlong
  refine ⟨fun x => c.val (t x) (s (q.proj x)), proj_invariant A q, ?_⟩
  intro g x
  have hgx : q.proj (A.act g x) = q.proj x := proj_invariant A q g x
  have ha : A.act (t (A.act g x)) (s (q.proj x)) = A.act g x := by
    have h0 := ht (A.act g x)
    rw [hgx] at h0
    exact h0
  have key := coboundary_step A c hc g (t (A.act g x)) (t x) (s (q.proj x)) x (ht x) ha
  show c.val (t (A.act g x)) (s (q.proj (A.act g x))) * (c.val (t x) (s (q.proj x)))⁻¹ =
    c.val g x
  rw [hgx]
  exact key

theorem part1 (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) :
    DescendsAlong q c ↔ StabilizersActTrivially c :=
  ⟨part1_fwd A q c, part1_bwd A q c⟩

theorem cocycle_pow_stab (A : GroupAction G X) (c : LineBundleCocycle A U) (g : G) (x : X)
    (hg : A.act g x = x) (n : Nat) : c.val (grpPow g n) x = grpPow (c.val g x) n := by
  induction n with
  | zero =>
    rw [grpPow_zero_eq, grpPow_zero_eq]
    exact cocycle_one A c x
  | succ k ih =>
    rw [grpPow_succ_eq, grpPow_succ_eq, c.val_mul, hg, ih]

theorem part2 (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U)
    (e : Nat) (he : ∀ g : G, grpPow g e = 1) :
    StabilizersActTrivially (cocyclePow c e) ∧ DescendsAlong q (cocyclePow c e) := by
  have hs : StabilizersActTrivially (cocyclePow c e) := by
    unfold StabilizersActTrivially
    intro x g hg
    show grpPow (c.val g x) e = 1
    rw [← cocycle_pow_stab A c g x hg e, he g]
    exact cocycle_one A c x
  exact ⟨hs, part1_bwd A q (cocyclePow c e) hs⟩

end Part1

section Part3

variable {G : Type u} [Group G] {R : Type v} [CommRing R]

theorem ring_act_zero (α : RingGroupAction G R) (g : G) : α.act g 0 = 0 := by
  have h := α.act_add g 0 0
  rw [add_zero (0 : R)] at h
  linear_combination -h

theorem chi_one (α : RingGroupAction G R) (χ : RingCocycle α) : χ.val 1 = 1 := by
  have h := χ.val_mul 1 1
  rw [mul_one (1 : G), α.act_one] at h
  have hi := χ.val_inv 1
  linear_combination (-χ.inv 1) * h + (1 - χ.val 1) * hi

def twistAct (α : RingGroupAction G R) (χ : RingCocycle α) : GroupAction G R where
  act g b := α.act g b * χ.val g
  act_one b := by
    show α.act 1 b * χ.val 1 = b
    rw [α.act_one, chi_one α χ, mul_one]
  act_mul g h b := by
    show α.act (g * h) b * χ.val (g * h) = α.act g (α.act h b * χ.val h) * χ.val g
    rw [α.act_mul, χ.val_mul, α.act_ring_mul]
    ring

theorem inv_section_mem (α : RingGroupAction G R) (χ : RingCocycle α) (I : RingIdeal R) (g : G)
    (hg : InInertiaGroup α I g) (b : R) (hb : IsInvariantSection χ b) :
    I.mem (χ.val g * b - b) := by
  have hbg : α.act g b * χ.val g = b := hb g
  have e : χ.val g * b - b = -χ.val g * (α.act g b - b) := by linear_combination hbg
  rw [e]
  exact I.mul_mem_left (-χ.val g) (hg b)

theorem foldr_mem (α : RingGroupAction G R) (χ : RingCocycle α) (I : RingIdeal R) (g : G)
    (hg : InInertiaGroup α I g) (terms : List (R × R))
    (hterms : ∀ p ∈ terms, IsInvariantSection χ p.2) :
    I.mem (χ.val g * terms.foldr (fun p acc => p.1 * p.2 + acc) 0 -
      terms.foldr (fun p acc => p.1 * p.2 + acc) 0) := by
  induction terms with
  | nil =>
    show I.mem (χ.val g * 0 - 0)
    rw [mul_zero, sub_zero]
    exact I.zero_mem
  | cons p rest ih =>
    have hp : IsInvariantSection χ p.2 := hterms p (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ p' ∈ rest, IsInvariantSection χ p'.2 :=
      fun p' hp' => hterms p' (List.mem_cons.mpr (Or.inr hp'))
    have h1 := ih hrest
    have h2 := I.mul_mem_left p.1 (inv_section_mem α χ I g hg p.2 hp)
    have e : χ.val g * (p.1 * p.2 + rest.foldr (fun q acc => q.1 * q.2 + acc) 0) -
        (p.1 * p.2 + rest.foldr (fun q acc => q.1 * q.2 + acc) 0) =
        p.1 * (χ.val g * p.2 - p.2) + (χ.val g * rest.foldr (fun q acc => q.1 * q.2 + acc) 0 -
          rest.foldr (fun q acc => q.1 * q.2 + acc) 0) := by ring
    show I.mem (χ.val g * (p.1 * p.2 + rest.foldr (fun q acc => q.1 * q.2 + acc) 0) -
        (p.1 * p.2 + rest.foldr (fun q acc => q.1 * q.2 + acc) 0))
    rw [e]
    exact I.add_mem h2 h1

theorem part3c (α : RingGroupAction G R) (χ : RingCocycle α) (I : RingIdeal R)
    (hgen : GeneratedByInvariants χ) (g : G) (hg : InInertiaGroup α I g) :
    I.mem (χ.val g - 1) := by
  unfold GeneratedByInvariants at hgen
  obtain ⟨terms, hterms, hsum⟩ := hgen
  have hs : terms.foldr (fun p acc => p.1 * p.2 + acc) 0 = 1 := hsum
  have h := foldr_mem α χ I g hg terms hterms
  rw [hs, mul_one] at h
  exact h

theorem part3 (α : RingGroupAction G R) (χ : RingCocycle α) :
    (∃ actM : GroupAction G R, ∀ g b, actM.act g b = α.act g b * χ.val g) ∧
    (IsInvariantSection χ 0 ∧
      (∀ b₁ b₂, IsInvariantSection χ b₁ → IsInvariantSection χ b₂ →
        IsInvariantSection χ (b₁ + b₂)) ∧
      (∀ r b, (∀ g, α.act g r = r) → IsInvariantSection χ b → IsInvariantSection χ (r * b))) ∧
    (∀ I : RingIdeal R, GeneratedByInvariants χ →
      ∀ g : G, InInertiaGroup α I g → I.mem (χ.val g - 1)) := by
  refine ⟨⟨twistAct α χ, fun g b => rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold IsInvariantSection
    intro g
    rw [ring_act_zero, zero_mul]
  · intro b₁ b₂ h₁ h₂
    unfold IsInvariantSection at h₁ h₂ ⊢
    intro g
    rw [α.act_add, add_mul, h₁ g, h₂ g]
  · intro r b hr hb
    unfold IsInvariantSection at hb ⊢
    intro g
    rw [α.act_ring_mul, hr g, mul_assoc, hb g]
  · intro I hgen g hg
    exact part3c α χ I hgen g hg

end Part3

section Part4

theorem z_re_add (x y : ZSqrt3) : (x + y).re = x.re + y.re := rfl

theorem z_re_mul (x y : ZSqrt3) : (x * y).re = x.re * y.re + 3 * (x.im * y.im) := rfl

theorem part4a : InInertiaGroup conjAction ramifiedIdeal C2.flip := by
  unfold InInertiaGroup
  intro r
  show ∃ k : Int, (conjAction.act C2.flip r - r).re = 3 * k
  refine ⟨0, ?_⟩
  show r.re - r.re = 3 * 0
  omega

theorem sign_inv_re (b : ZSqrt3) (hb : IsInvariantSection signCocycle b) : b.re = 0 := by
  have h := congrArg ZSqrt3.re (hb C2.flip)
  have h2 : b.re * (-1) + 3 * ((-b.im) * (-0)) = b.re := h
  omega

theorem sign_foldr_re (terms : List (ZSqrt3 × ZSqrt3))
    (hterms : ∀ p ∈ terms, IsInvariantSection signCocycle p.2) :
    ∃ k : Int,
      (terms.foldr (fun (p : ZSqrt3 × ZSqrt3) (acc : ZSqrt3) => p.1 * p.2 + acc) 0).re = 3 * k := by
  induction terms with
  | nil => exact ⟨0, rfl⟩
  | cons p rest ih =>
    obtain ⟨k, hk⟩ := ih (fun p' hp' => hterms p' (List.mem_cons.mpr (Or.inr hp')))
    have hp := sign_inv_re p.2 (hterms p (List.mem_cons.mpr (Or.inl rfl)))
    refine ⟨p.1.im * p.2.im + k, ?_⟩
    show (p.1 * p.2 + rest.foldr (fun (q : ZSqrt3 × ZSqrt3) (acc : ZSqrt3) => q.1 * q.2 + acc) 0).re =
      3 * (p.1.im * p.2.im + k)
    rw [z_re_add, z_re_mul, hp, hk]
    ring

theorem part4b : ¬ GeneratedByInvariants signCocycle := by
  intro hgen
  unfold GeneratedByInvariants at hgen
  obtain ⟨terms, hterms, hsum⟩ := hgen
  obtain ⟨k, hk⟩ := sign_foldr_re terms hterms
  have h2 : (terms.foldr (fun (p : ZSqrt3 × ZSqrt3) (acc : ZSqrt3) => p.1 * p.2 + acc) 0).re = 1 :=
    congrArg ZSqrt3.re hsum
  rw [h2] at hk
  omega

theorem part4c : GeneratedByInvariants (ringCocycleSq signCocycle) := by
  unfold GeneratedByInvariants
  refine ⟨[((1 : ZSqrt3), (1 : ZSqrt3))], ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    unfold IsInvariantSection
    intro g
    cases g <;> rfl
  · show (1 : ZSqrt3) * 1 + 0 = 1
    rw [one_mul, add_zero]

theorem part4 : InInertiaGroup conjAction ramifiedIdeal C2.flip ∧
    ¬ GeneratedByInvariants signCocycle ∧
    GeneratedByInvariants (ringCocycleSq signCocycle) :=
  ⟨part4a, part4b, part4c⟩

end Part4

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ X Y U _ A q c
    exact Sol.part1 A q c
  · intro G _ X Y U _ A q c e he
    exact Sol.part2 A q c e he
  · intro G _ R _ α χ
    exact Sol.part3 α χ
  · exact Sol.part4
