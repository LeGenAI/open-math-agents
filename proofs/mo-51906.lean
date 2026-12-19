import OMAStatements.S_mo_51906
import Mathlib.Tactic.Ring

namespace Sol

open OMA.S_mo_51906

section Generic

variable {R : Type} [CommRing R]

theorem rm_add4 (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc a b (M.add c d), M.add_assoc a c (M.add b d), ← M.add_assoc b c d,
    M.add_comm b c, M.add_assoc c b d]

theorem rm_cancel (M : RMod R) (z : M.carrier) (h : M.add z z = z) : z = M.zero := by
  calc z = M.add z M.zero := (M.add_zero z).symm
    _ = M.add z (M.add z (M.neg z)) := by rw [M.add_neg_cancel z]
    _ = M.add (M.add z z) (M.neg z) := (M.add_assoc z z (M.neg z)).symm
    _ = M.add z (M.neg z) := by rw [h]
    _ = M.zero := M.add_neg_cancel z

theorem rm_smul_zero (M : RMod R) (r : R) : M.smul r M.zero = M.zero :=
  rm_cancel M _ (by rw [← M.smul_add, M.zero_add])

theorem rm_lin_zero (M N : RMod R) (f : M.carrier → N.carrier) (hf : IsRLinear M N f) :
    f M.zero = N.zero :=
  rm_cancel N _ (by rw [← hf.1, M.zero_add])

theorem rm_bilin_zero_right (M N P : RMod R) (Φ : M.carrier → N.carrier → P.carrier)
    (h : IsRBilinear M N P Φ) (a : M.carrier) : Φ a N.zero = P.zero :=
  rm_cancel P _ (by rw [← h.2.2.1, N.zero_add])

theorem rm_bilin_zero_left (M N P : RMod R) (Φ : M.carrier → N.carrier → P.carrier)
    (h : IsRBilinear M N P Φ) (b : N.carrier) : Φ M.zero b = P.zero :=
  rm_cancel P _ (by rw [← h.1, M.zero_add])

theorem modSum_append (M : RMod R) :
    ∀ l1 l2 : List M.carrier, modSum M (l1 ++ l2) = M.add (modSum M l1) (modSum M l2)
  | [], l2 => (M.zero_add (modSum M l2)).symm
  | x :: l1, l2 => by
      show M.add x (modSum M (l1 ++ l2)) = M.add (M.add x (modSum M l1)) (modSum M l2)
      rw [modSum_append M l1 l2, M.add_assoc]

theorem decomp_add (B : BigradedAlg R) (x y : B.alg.toMod.carrier)
    (hx : Decomp11 B x) (hy : Decomp11 B y) : Decomp11 B (B.alg.toMod.add x y) := by
  obtain ⟨l1, h1, rfl⟩ := hx
  obtain ⟨l2, h2, rfl⟩ := hy
  refine ⟨l1 ++ l2, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h1 p hp
    · exact h2 p hp
  · rw [List.map_append, modSum_append]

theorem modSum_smul_pairs (B : BigradedAlg R) (r : R) :
    ∀ l : List (B.alg.toMod.carrier × B.alg.toMod.carrier),
      B.alg.toMod.smul r (modSum B.alg.toMod (l.map (fun p => B.alg.mul p.1 p.2))) =
        modSum B.alg.toMod ((l.map (fun p => (B.alg.toMod.smul r p.1, p.2))).map
          (fun p => B.alg.mul p.1 p.2))
  | [] => rm_smul_zero B.alg.toMod r
  | p :: l => by
      show B.alg.toMod.smul r (B.alg.toMod.add (B.alg.mul p.1 p.2)
          (modSum B.alg.toMod (l.map (fun p => B.alg.mul p.1 p.2)))) =
        B.alg.toMod.add (B.alg.mul (B.alg.toMod.smul r p.1) p.2)
          (modSum B.alg.toMod ((l.map (fun p => (B.alg.toMod.smul r p.1, p.2))).map
            (fun p => B.alg.mul p.1 p.2)))
      rw [B.alg.toMod.smul_add, modSum_smul_pairs B r l, B.alg.smul_mul_assoc]

theorem decomp_smul (B : BigradedAlg R) (r : R) (x : B.alg.toMod.carrier)
    (hx : Decomp11 B x) : Decomp11 B (B.alg.toMod.smul r x) := by
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨l.map (fun p => (B.alg.toMod.smul r p.1, p.2)), ?_, modSum_smul_pairs B r l⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨B.H_smul 1 0 r q.1 (hl q hq).1, (hl q hq).2⟩

theorem part1 (B : BigradedAlg R) (C : RMod R) (π : B.alg.toMod.carrier → C.carrier)
    (hπ : IsCoreProj B C π) :
    (∀ x y, Decomp11 B x → Decomp11 B y → Decomp11 B (B.alg.toMod.add x y)) ∧
    (∀ r x, Decomp11 B x → Decomp11 B (B.alg.toMod.smul r x)) ∧
    (∀ t1 t2, IsCoreSection B C π t1 → IsCoreSection B C π t2 →
      ∀ c, B.H 1 1 (B.alg.toMod.add (t2 c) (B.alg.toMod.neg (t1 c))) ∧
           Decomp11 B (B.alg.toMod.add (t2 c) (B.alg.toMod.neg (t1 c)))) ∧
    (∀ s d, IsCoreSection B C π s → IsRLinear C B.alg.toMod d →
      (∀ c, B.H 1 1 (d c) ∧ Decomp11 B (d c)) →
      IsCoreSection B C π (fun c => B.alg.toMod.add (s c) (d c))) := by
  refine ⟨decomp_add B, fun r x hx => decomp_smul B r x hx, ?_, ?_⟩
  · intro t1 t2 h1 h2 c
    have hH : B.H 1 1 (B.alg.toMod.add (t2 c) (B.alg.toMod.neg (t1 c))) :=
      B.H_add 1 1 _ _ (h2.2.1 c) (B.H_neg 1 1 _ (h1.2.1 c))
    refine ⟨hH, (hπ.2 _ hH).mp ?_⟩
    have e : π (B.alg.toMod.add (t1 c) (B.alg.toMod.neg (t1 c))) = C.zero := by
      rw [B.alg.toMod.add_neg_cancel]
      exact rm_lin_zero _ _ π hπ.1
    rw [hπ.1.1] at e
    rw [h1.2.2 c] at e
    rw [hπ.1.1, h2.2.2 c]
    exact e
  · intro s d hs hd hdd
    refine ⟨⟨?_, ?_⟩, fun c => B.H_add 1 1 _ _ (hs.2.1 c) (hdd c).1, ?_⟩
    · intro a b
      show B.alg.toMod.add (s (C.add a b)) (d (C.add a b)) =
        B.alg.toMod.add (B.alg.toMod.add (s a) (d a)) (B.alg.toMod.add (s b) (d b))
      rw [hs.1.1, hd.1]
      exact rm_add4 _ _ _ _ _
    · intro r a
      show B.alg.toMod.add (s (C.smul r a)) (d (C.smul r a)) =
        B.alg.toMod.smul r (B.alg.toMod.add (s a) (d a))
      rw [hs.1.2, hd.2, B.alg.toMod.smul_add]
    · intro c
      show π (B.alg.toMod.add (s c) (d c)) = c
      rw [hπ.1.1, hs.2.2 c, (hπ.2 _ (hdd c).1).mpr (hdd c).2, C.add_zero]

theorem part2 (A B C : RMod R) :
    (∀ x y z w, x.1 = y.1 → z.1 = w.1 → x.2.1 = z.2.1 → y.2.1 = w.2.1 →
      hAdd A B C (vAdd A B C x y) (vAdd A B C z w) =
        vAdd A B C (hAdd A B C x z) (hAdd A B C y w)) ∧
    (∀ t s x, biScale A B C t s x = hSmul A B C t (vSmul A B C s x) ∧
              biScale A B C t s x = vSmul A B C s (hSmul A B C t x)) := by
  refine ⟨fun x y z w _ _ _ _ => ?_, fun t s x => ⟨?_, ?_⟩⟩
  · show (A.add x.1 z.1, B.add x.2.1 y.2.1, C.add (C.add x.2.2 y.2.2) (C.add z.2.2 w.2.2)) =
      (A.add x.1 z.1, B.add x.2.1 y.2.1, C.add (C.add x.2.2 z.2.2) (C.add y.2.2 w.2.2))
    rw [rm_add4 C x.2.2 y.2.2 z.2.2 w.2.2]
  · show (A.smul t x.1, B.smul s x.2.1, C.smul (t * s) x.2.2) =
      (A.smul t x.1, B.smul s x.2.1, C.smul t (C.smul s x.2.2))
    rw [C.mul_smul]
  · show (A.smul t x.1, B.smul s x.2.1, C.smul (t * s) x.2.2) =
      (A.smul t x.1, B.smul s x.2.1, C.smul s (C.smul t x.2.2))
    rw [mul_comm t s, C.mul_smul]

theorem data_to_morph (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier)
    (d : DVBMorphData A1 B1 C1 A2 B2 C2) (hA : d.fA = fA) (hB : d.fB = fB)
    (hF : ∀ x, F x = evalDVBMorph d x) : IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F := by
  subst hA hB
  have hF' : F = evalDVBMorph d := funext hF
  subst hF'
  refine ⟨fun x => rfl, fun x => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    show (d.fA a, d.fB B1.zero, C2.add (d.fC C1.zero) (d.twist a B1.zero)) =
      (d.fA a, B2.zero, C2.zero)
    rw [rm_lin_zero _ _ _ d.fB_lin, rm_lin_zero _ _ _ d.fC_lin,
      rm_bilin_zero_right _ _ _ _ d.twist_bilin, C2.add_zero]
  · intro x y hxy
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    change a = a' at hxy
    subst a'
    show (d.fA a, d.fB (B1.add b b'), C2.add (d.fC (C1.add c c')) (d.twist a (B1.add b b'))) =
      (d.fA a, B2.add (d.fB b) (d.fB b'),
        C2.add (C2.add (d.fC c) (d.twist a b)) (C2.add (d.fC c') (d.twist a b')))
    rw [d.fB_lin.1, d.fC_lin.1, d.twist_bilin.2.2.1, rm_add4 C2]
  · intro r x
    obtain ⟨a, b, c⟩ := x
    show (d.fA a, d.fB (B1.smul r b), C2.add (d.fC (C1.smul r c)) (d.twist a (B1.smul r b))) =
      (d.fA a, B2.smul r (d.fB b), C2.smul r (C2.add (d.fC c) (d.twist a b)))
    rw [d.fB_lin.2, d.fC_lin.2, d.twist_bilin.2.2.2, C2.smul_add]
  · intro b
    show (d.fA A1.zero, d.fB b, C2.add (d.fC C1.zero) (d.twist A1.zero b)) =
      (A2.zero, d.fB b, C2.zero)
    rw [rm_lin_zero _ _ _ d.fA_lin, rm_lin_zero _ _ _ d.fC_lin,
      rm_bilin_zero_left _ _ _ _ d.twist_bilin, C2.add_zero]
  · intro x y hxy
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    change b = b' at hxy
    subst b'
    show (d.fA (A1.add a a'), d.fB b, C2.add (d.fC (C1.add c c')) (d.twist (A1.add a a') b)) =
      (A2.add (d.fA a) (d.fA a'), d.fB b,
        C2.add (C2.add (d.fC c) (d.twist a b)) (C2.add (d.fC c') (d.twist a' b)))
    rw [d.fA_lin.1, d.fC_lin.1, d.twist_bilin.1, rm_add4 C2]
  · intro r x
    obtain ⟨a, b, c⟩ := x
    show (d.fA (A1.smul r a), d.fB b, C2.add (d.fC (C1.smul r c)) (d.twist (A1.smul r a) b)) =
      (A2.smul r (d.fA a), d.fB b, C2.smul r (C2.add (d.fC c) (d.twist a b)))
    rw [d.fA_lin.2, d.fC_lin.2, d.twist_bilin.2.1, C2.smul_add]

theorem morph_to_data (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier)
    (h : IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F) :
    ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
      d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have k4b : ∀ a b b' c c', (F (a, B1.add b b', C1.add c c')).2.1 =
      B2.add (F (a, b, c)).2.1 (F (a, b', c')).2.1 := by
    intro a b b' c c'
    show (F (vAdd A1 B1 C1 (a, b, c) (a, b', c'))).2.1 =
      (vAdd A2 B2 C2 (F (a, b, c)) (F (a, b', c'))).2.1
    rw [h4 (a, b, c) (a, b', c') rfl]
  have k4c : ∀ a b b' c c', (F (a, B1.add b b', C1.add c c')).2.2 =
      C2.add (F (a, b, c)).2.2 (F (a, b', c')).2.2 := by
    intro a b b' c c'
    show (F (vAdd A1 B1 C1 (a, b, c) (a, b', c'))).2.2 =
      (vAdd A2 B2 C2 (F (a, b, c)) (F (a, b', c'))).2.2
    rw [h4 (a, b, c) (a, b', c') rfl]
  have k5b : ∀ r a b c, (F (a, B1.smul r b, C1.smul r c)).2.1 = B2.smul r (F (a, b, c)).2.1 := by
    intro r a b c
    show (F (vSmul A1 B1 C1 r (a, b, c))).2.1 = (vSmul A2 B2 C2 r (F (a, b, c))).2.1
    rw [h5 r (a, b, c)]
  have k5c : ∀ r a b c, (F (a, B1.smul r b, C1.smul r c)).2.2 = C2.smul r (F (a, b, c)).2.2 := by
    intro r a b c
    show (F (vSmul A1 B1 C1 r (a, b, c))).2.2 = (vSmul A2 B2 C2 r (F (a, b, c))).2.2
    rw [h5 r (a, b, c)]
  have k7a : ∀ a a' b c c', (F (A1.add a a', b, C1.add c c')).1 =
      A2.add (F (a, b, c)).1 (F (a', b, c')).1 := by
    intro a a' b c c'
    show (F (hAdd A1 B1 C1 (a, b, c) (a', b, c'))).1 =
      (hAdd A2 B2 C2 (F (a, b, c)) (F (a', b, c'))).1
    rw [h7 (a, b, c) (a', b, c') rfl]
  have k7c : ∀ a a' b c c', (F (A1.add a a', b, C1.add c c')).2.2 =
      C2.add (F (a, b, c)).2.2 (F (a', b, c')).2.2 := by
    intro a a' b c c'
    show (F (hAdd A1 B1 C1 (a, b, c) (a', b, c'))).2.2 =
      (hAdd A2 B2 C2 (F (a, b, c)) (F (a', b, c'))).2.2
    rw [h7 (a, b, c) (a', b, c') rfl]
  have k8a : ∀ r a b c, (F (A1.smul r a, b, C1.smul r c)).1 = A2.smul r (F (a, b, c)).1 := by
    intro r a b c
    show (F (hSmul A1 B1 C1 r (a, b, c))).1 = (hSmul A2 B2 C2 r (F (a, b, c))).1
    rw [h8 r (a, b, c)]
  have k8c : ∀ r a b c, (F (A1.smul r a, b, C1.smul r c)).2.2 = C2.smul r (F (a, b, c)).2.2 := by
    intro r a b c
    show (F (hSmul A1 B1 C1 r (a, b, c))).2.2 = (hSmul A2 B2 C2 r (F (a, b, c))).2.2
    rw [h8 r (a, b, c)]
  have hz : ∀ a, (F (a, B1.zero, C1.zero)).2.2 = C2.zero := by
    intro a
    show (F (vZero A1 B1 C1 a)).2.2 = (vZero A2 B2 C2 (fA a)).2.2
    rw [h3 a]
  have key : ∀ a b c, (F (a, b, c)).2.2 =
      C2.add (F (A1.zero, B1.zero, c)).2.2 (F (a, b, C1.zero)).2.2 := by
    intro a b c
    have e1 := k4c a b B1.zero C1.zero c
    rw [B1.add_zero, C1.zero_add] at e1
    have e2 := k7c a A1.zero B1.zero C1.zero c
    rw [A1.add_zero, C1.zero_add, hz a, C2.zero_add] at e2
    rw [e1, e2]
    exact C2.add_comm _ _
  have lA1 : ∀ a a', fA (A1.add a a') = A2.add (fA a) (fA a') := by
    intro a a'
    have e := k7a a a' B1.zero C1.zero C1.zero
    simp only [h1] at e
    exact e
  have lA2 : ∀ (r : R) a, fA (A1.smul r a) = A2.smul r (fA a) := by
    intro r a
    have e := k8a r a B1.zero C1.zero
    simp only [h1] at e
    exact e
  have lB1 : ∀ b b', fB (B1.add b b') = B2.add (fB b) (fB b') := by
    intro b b'
    have e := k4b A1.zero b b' C1.zero C1.zero
    simp only [h2] at e
    exact e
  have lB2 : ∀ (r : R) b, fB (B1.smul r b) = B2.smul r (fB b) := by
    intro r b
    have e := k5b r A1.zero b C1.zero
    simp only [h2] at e
    exact e
  have lC1 : ∀ c c', (F (A1.zero, B1.zero, C1.add c c')).2.2 =
      C2.add (F (A1.zero, B1.zero, c)).2.2 (F (A1.zero, B1.zero, c')).2.2 := by
    intro c c'
    have e := k4c A1.zero B1.zero B1.zero c c'
    rw [B1.add_zero] at e
    exact e
  have lC2 : ∀ (r : R) c, (F (A1.zero, B1.zero, C1.smul r c)).2.2 =
      C2.smul r (F (A1.zero, B1.zero, c)).2.2 := by
    intro r c
    have e := k5c r A1.zero B1.zero c
    rw [rm_smul_zero B1 r] at e
    exact e
  have lT1 : ∀ a a' b, (F (A1.add a a', b, C1.zero)).2.2 =
      C2.add (F (a, b, C1.zero)).2.2 (F (a', b, C1.zero)).2.2 := by
    intro a a' b
    have e := k7c a a' b C1.zero C1.zero
    rw [C1.zero_add] at e
    exact e
  have lT2 : ∀ (r : R) a b, (F (A1.smul r a, b, C1.zero)).2.2 =
      C2.smul r (F (a, b, C1.zero)).2.2 := by
    intro r a b
    have e := k8c r a b C1.zero
    rw [rm_smul_zero C1 r] at e
    exact e
  have lT3 : ∀ a b b', (F (a, B1.add b b', C1.zero)).2.2 =
      C2.add (F (a, b, C1.zero)).2.2 (F (a, b', C1.zero)).2.2 := by
    intro a b b'
    have e := k4c a b b' C1.zero C1.zero
    rw [C1.zero_add] at e
    exact e
  have lT4 : ∀ (r : R) a b, (F (a, B1.smul r b, C1.zero)).2.2 =
      C2.smul r (F (a, b, C1.zero)).2.2 := by
    intro r a b
    have e := k5c r a b C1.zero
    rw [rm_smul_zero C1 r] at e
    exact e
  refine ⟨{ fA := fA, fB := fB,
             fC := fun c => (F (A1.zero, B1.zero, c)).2.2,
             twist := fun a b => (F (a, b, C1.zero)).2.2,
             fA_lin := ⟨lA1, lA2⟩, fB_lin := ⟨lB1, lB2⟩, fC_lin := ⟨lC1, lC2⟩,
             twist_bilin := ⟨lT1, lT2, lT3, lT4⟩ }, rfl, rfl, ?_⟩
  intro x
  obtain ⟨a, b, c⟩ := x
  refine Prod.ext (h1 (a, b, c)) (Prod.ext (h2 (a, b, c)) ?_)
  show (F (a, b, c)).2.2 = C2.add (F (A1.zero, B1.zero, c)).2.2 (F (a, b, C1.zero)).2.2
  exact key a b c

theorem part3 (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier) :
    IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F ↔
      ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
        d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x) := by
  constructor
  · exact morph_to_data A1 B1 C1 A2 B2 C2 fA fB F
  · rintro ⟨d, hA, hB, hF⟩
    exact data_to_morph A1 B1 C1 A2 B2 C2 fA fB F d hA hB hF

theorem part4 (A1 B1 C1 A2 B2 C2 A3 B3 C3 : RMod R)
    (f : DVBMorphData A1 B1 C1 A2 B2 C2) (g : DVBMorphData A2 B2 C2 A3 B3 C3)
    (x : A1.carrier × B1.carrier × C1.carrier) :
    evalDVBMorph (compDVBMorph g f) x = evalDVBMorph g (evalDVBMorph f x) := by
  show (g.fA (f.fA x.1), g.fB (f.fB x.2.1),
      C3.add (g.fC (f.fC x.2.2))
        (C3.add (g.fC (f.twist x.1 x.2.1)) (g.twist (f.fA x.1) (f.fB x.2.1)))) =
    (g.fA (f.fA x.1), g.fB (f.fB x.2.1),
      C3.add (g.fC (C2.add (f.fC x.2.2) (f.twist x.1 x.2.1))) (g.twist (f.fA x.1) (f.fB x.2.1)))
  rw [g.fC_lin.1, C3.add_assoc]

theorem part6 (MA MB MC : RMod R)
    (PA : MA.carrier → MA.carrier) (PB : MB.carrier → MB.carrier) (PC : MC.carrier → MC.carrier)
    (hC : IsRLinear MC MC PC) (d : DVBMorphData MA MB MC MA MB MC)
    (hA' : ∀ a, PA (d.fA a) = d.fA (PA a)) (hB' : ∀ b, PB (d.fB b) = d.fB (PB b))
    (hC' : ∀ c, PC (d.fC c) = d.fC (PC c)) (hT : ∀ a b, PC (d.twist a b) = d.twist (PA a) (PB b))
    (x : MA.carrier × MB.carrier × MC.carrier) (h1 : PA x.1 = x.1) (h2 : PB x.2.1 = x.2.1)
    (h3 : PC x.2.2 = x.2.2) :
    PA (evalDVBMorph d x).1 = (evalDVBMorph d x).1 ∧
    PB (evalDVBMorph d x).2.1 = (evalDVBMorph d x).2.1 ∧
    PC (evalDVBMorph d x).2.2 = (evalDVBMorph d x).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · show PA (d.fA x.1) = d.fA x.1
    rw [hA', h1]
  · show PB (d.fB x.2.1) = d.fB x.2.1
    rw [hB', h2]
  · show PC (MC.add (d.fC x.2.2) (d.twist x.1 x.2.1)) = MC.add (d.fC x.2.2) (d.twist x.1 x.2.1)
    rw [hC.1, hC', hT, h1, h2, h3]

end Generic

/-! The concrete model: the truncated algebra with basis `1, x, y, xy, z`. -/

structure V5 where
  e0 : Int
  ex : Int
  ey : Int
  exy : Int
  ez : Int

theorem V5.ext' (u v : V5) (h0 : u.e0 = v.e0) (hx : u.ex = v.ex) (hy : u.ey = v.ey)
    (hxy : u.exy = v.exy) (hz : u.ez = v.ez) : u = v := by
  obtain ⟨u0, ux, uy, uxy, uz⟩ := u
  obtain ⟨v0, vx, vy, vxy, vz⟩ := v
  change u0 = v0 at h0
  change ux = vx at hx
  change uy = vy at hy
  change uxy = vxy at hxy
  change uz = vz at hz
  subst h0 hx hy hxy hz
  rfl

def qzero : V5 := ⟨0, 0, 0, 0, 0⟩
def qone : V5 := ⟨1, 0, 0, 0, 0⟩
def qadd (u v : V5) : V5 := ⟨u.e0 + v.e0, u.ex + v.ex, u.ey + v.ey, u.exy + v.exy, u.ez + v.ez⟩
def qneg (u : V5) : V5 := ⟨-u.e0, -u.ex, -u.ey, -u.exy, -u.ez⟩
def qsmul (r : Int) (u : V5) : V5 := ⟨r * u.e0, r * u.ex, r * u.ey, r * u.exy, r * u.ez⟩
def qmul (u v : V5) : V5 :=
  ⟨u.e0 * v.e0, u.e0 * v.ex + u.ex * v.e0, u.e0 * v.ey + u.ey * v.e0,
   u.e0 * v.exy + u.exy * v.e0 + u.ex * v.ey + u.ey * v.ex, u.e0 * v.ez + u.ez * v.e0⟩
def qE1 (u : V5) : V5 := ⟨0 * u.e0, 1 * u.ex, 0 * u.ey, 1 * u.exy, 1 * u.ez⟩
def qE2 (u : V5) : V5 := ⟨0 * u.e0, 0 * u.ex, 1 * u.ey, 1 * u.exy, 1 * u.ez⟩

theorem qadd_assoc (a b c : V5) : qadd (qadd a b) c = qadd a (qadd b c) := by
  apply V5.ext' <;> simp only [qadd] <;> ring
theorem qadd_comm (a b : V5) : qadd a b = qadd b a := by
  apply V5.ext' <;> simp only [qadd] <;> ring
theorem qzero_add (a : V5) : qadd qzero a = a := by
  apply V5.ext' <;> simp only [qadd, qzero] <;> ring
theorem qadd_zero (a : V5) : qadd a qzero = a := by
  apply V5.ext' <;> simp only [qadd, qzero] <;> ring
theorem qadd_neg (a : V5) : qadd a (qneg a) = qzero := by
  apply V5.ext' <;> simp only [qadd, qneg, qzero] <;> ring
theorem qsmul_add (r : Int) (a b : V5) : qsmul r (qadd a b) = qadd (qsmul r a) (qsmul r b) := by
  apply V5.ext' <;> simp only [qadd, qsmul] <;> ring
theorem qadd_smul (r s : Int) (a : V5) : qsmul (r + s) a = qadd (qsmul r a) (qsmul s a) := by
  apply V5.ext' <;> simp only [qadd, qsmul] <;> ring
theorem qmul_smul (r s : Int) (a : V5) : qsmul (r * s) a = qsmul r (qsmul s a) := by
  apply V5.ext' <;> simp only [qsmul] <;> ring
theorem qone_smul (a : V5) : qsmul 1 a = a := by
  apply V5.ext' <;> simp only [qsmul] <;> ring

def V5mod : RMod Int where
  carrier := V5
  zero := qzero
  add := qadd
  neg := qneg
  smul := qsmul
  add_assoc := qadd_assoc
  add_comm := qadd_comm
  zero_add := qzero_add
  add_zero := qadd_zero
  add_neg_cancel := qadd_neg
  smul_add := qsmul_add
  add_smul := qadd_smul
  mul_smul := qmul_smul
  one_smul := qone_smul

theorem qmul_assoc (a b c : V5) : qmul (qmul a b) c = qmul a (qmul b c) := by
  apply V5.ext' <;> simp only [qmul] <;> ring
theorem qmul_comm (a b : V5) : qmul a b = qmul b a := by
  apply V5.ext' <;> simp only [qmul] <;> ring
theorem qone_mul (a : V5) : qmul qone a = a := by
  apply V5.ext' <;> simp only [qmul, qone] <;> ring
theorem qmul_add (a b c : V5) : qmul a (qadd b c) = qadd (qmul a b) (qmul a c) := by
  apply V5.ext' <;> simp only [qmul, qadd] <;> ring
theorem qsmul_mul (r : Int) (a b : V5) : qmul (qsmul r a) b = qsmul r (qmul a b) := by
  apply V5.ext' <;> simp only [qmul, qsmul] <;> ring

def V5alg : CAlg Int where
  toMod := V5mod
  one := qone
  mul := qmul
  mul_assoc := qmul_assoc
  mul_comm := qmul_comm
  one_mul := qone_mul
  left_distrib := qmul_add
  smul_mul_assoc := qsmul_mul

theorem qE1_add (a b : V5) : qE1 (qadd a b) = qadd (qE1 a) (qE1 b) := by
  apply V5.ext' <;> simp only [qE1, qadd] <;> ring
theorem qE1_smul (r : Int) (a : V5) : qE1 (qsmul r a) = qsmul r (qE1 a) := by
  apply V5.ext' <;> simp only [qE1, qsmul] <;> ring
theorem qE1_mul (a b : V5) : qE1 (qmul a b) = qadd (qmul (qE1 a) b) (qmul a (qE1 b)) := by
  apply V5.ext' <;> simp only [qE1, qmul, qadd] <;> ring
theorem qE2_add (a b : V5) : qE2 (qadd a b) = qadd (qE2 a) (qE2 b) := by
  apply V5.ext' <;> simp only [qE2, qadd] <;> ring
theorem qE2_smul (r : Int) (a : V5) : qE2 (qsmul r a) = qsmul r (qE2 a) := by
  apply V5.ext' <;> simp only [qE2, qsmul] <;> ring
theorem qE2_mul (a b : V5) : qE2 (qmul a b) = qadd (qmul (qE2 a) b) (qmul a (qE2 b)) := by
  apply V5.ext' <;> simp only [qE2, qmul, qadd] <;> ring
theorem qE12 (a : V5) : qE1 (qE2 a) = qE2 (qE1 a) := by
  apply V5.ext' <;> simp only [qE1, qE2] <;> ring

def qH (p q : Nat) (u : V5) : Prop :=
  (u.e0 ≠ 0 → p = 0 ∧ q = 0) ∧ (u.ex ≠ 0 → p = 1 ∧ q = 0) ∧ (u.ey ≠ 0 → p = 0 ∧ q = 1) ∧
  (u.exy ≠ 0 → p = 1 ∧ q = 1) ∧ (u.ez ≠ 0 → p = 1 ∧ q = 1)

theorem imp_add {a b : Int} {P : Prop} (ha : a ≠ 0 → P) (hb : b ≠ 0 → P) : a + b ≠ 0 → P :=
  fun h => if h' : a = 0 then hb (fun hb0 => h (by omega)) else ha h'

theorem imp_neg {a : Int} {P : Prop} (ha : a ≠ 0 → P) : -a ≠ 0 → P :=
  fun h => ha (fun h0 => h (by omega))

theorem imp_smul {a : Int} (r : Int) {P : Prop} (ha : a ≠ 0 → P) : r * a ≠ 0 → P :=
  fun h => ha (fun h0 => h (by rw [h0, Int.mul_zero]))

theorem imp_mul {a b : Int} {P Q S : Prop} (ha : a ≠ 0 → P) (hb : b ≠ 0 → Q)
    (h : P → Q → S) : a * b ≠ 0 → S :=
  fun hab => h (ha (fun h0 => hab (by rw [h0, Int.zero_mul])))
    (hb (fun h0 => hab (by rw [h0, Int.mul_zero])))

theorem deg_mk {p1 q1 p2 q2 a b c d p q : Nat} (h : p1 = a ∧ q1 = b) (h' : p2 = c ∧ q2 = d)
    (hp : a + c = p) (hq : b + d = q) : p1 + p2 = p ∧ q1 + q2 = q := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨hp, hq⟩

theorem qH_zero (p q : Nat) : qH p q qzero :=
  ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim,
   fun h => (h rfl).elim, fun h => (h rfl).elim⟩

theorem qH_add (p q : Nat) (x y : V5) (hx : qH p q x) (hy : qH p q y) : qH p q (qadd x y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  obtain ⟨b0, b1, b2, b3, b4⟩ := hy
  exact ⟨imp_add a0 b0, imp_add a1 b1, imp_add a2 b2, imp_add a3 b3, imp_add a4 b4⟩

theorem qH_neg (p q : Nat) (x : V5) (hx : qH p q x) : qH p q (qneg x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  exact ⟨imp_neg a0, imp_neg a1, imp_neg a2, imp_neg a3, imp_neg a4⟩

theorem qH_smul (p q : Nat) (r : Int) (x : V5) (hx : qH p q x) : qH p q (qsmul r x) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  exact ⟨imp_smul r a0, imp_smul r a1, imp_smul r a2, imp_smul r a3, imp_smul r a4⟩

theorem qH_one : qH 0 0 qone :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => (h rfl).elim, fun h => (h rfl).elim,
   fun h => (h rfl).elim, fun h => (h rfl).elim⟩

theorem qH_mul (p1 q1 p2 q2 : Nat) (x y : V5) (hx : qH p1 q1 x) (hy : qH p2 q2 y) :
    qH (p1 + p2) (q1 + q2) (qmul x y) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  obtain ⟨b0, b1, b2, b3, b4⟩ := hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact imp_mul a0 b0 (fun h h' => deg_mk h h' rfl rfl)
  · exact imp_add (imp_mul a0 b1 (fun h h' => deg_mk h h' rfl rfl))
      (imp_mul a1 b0 (fun h h' => deg_mk h h' rfl rfl))
  · exact imp_add (imp_mul a0 b2 (fun h h' => deg_mk h h' rfl rfl))
      (imp_mul a2 b0 (fun h h' => deg_mk h h' rfl rfl))
  · exact imp_add (imp_add (imp_add (imp_mul a0 b3 (fun h h' => deg_mk h h' rfl rfl))
      (imp_mul a3 b0 (fun h h' => deg_mk h h' rfl rfl)))
      (imp_mul a1 b2 (fun h h' => deg_mk h h' rfl rfl)))
      (imp_mul a2 b1 (fun h h' => deg_mk h h' rfl rfl))
  · exact imp_add (imp_mul a0 b4 (fun h h' => deg_mk h h' rfl rfl))
      (imp_mul a4 b0 (fun h h' => deg_mk h h' rfl rfl))

theorem comp_eq {p : Nat} {v : Int} (n : Nat) (h : v ≠ 0 → p = n) :
    (n : Int) * v = (p : Int) * v := by
  by_cases hv : v = 0
  · rw [hv, Int.mul_zero, Int.mul_zero]
  · rw [h hv]

theorem qH_E1 (p q : Nat) (x : V5) (hx : qH p q x) : qE1 x = qsmul (p : Int) x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  apply V5.ext'
  · exact comp_eq 0 (fun hv => (a0 hv).1)
  · exact comp_eq 1 (fun hv => (a1 hv).1)
  · exact comp_eq 0 (fun hv => (a2 hv).1)
  · exact comp_eq 1 (fun hv => (a3 hv).1)
  · exact comp_eq 1 (fun hv => (a4 hv).1)

theorem qH_E2 (p q : Nat) (x : V5) (hx : qH p q x) : qE2 x = qsmul (q : Int) x := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := hx
  apply V5.ext'
  · exact comp_eq 0 (fun hv => (a0 hv).2)
  · exact comp_eq 0 (fun hv => (a1 hv).2)
  · exact comp_eq 1 (fun hv => (a2 hv).2)
  · exact comp_eq 1 (fun hv => (a3 hv).2)
  · exact comp_eq 1 (fun hv => (a4 hv).2)

def V5B : BigradedAlg Int where
  alg := V5alg
  E1 := qE1
  E2 := qE2
  H := qH
  E1_der := ⟨⟨qE1_add, qE1_smul⟩, qE1_mul⟩
  E2_der := ⟨⟨qE2_add, qE2_smul⟩, qE2_mul⟩
  E1_E2_comm := qE12
  H_zero := qH_zero
  H_add := qH_add
  H_neg := qH_neg
  H_smul := qH_smul
  H_one := qH_one
  H_mul := qH_mul
  H_E1 := qH_E1
  H_E2 := qH_E2

theorem qX : qH 1 0 ⟨0, 1, 0, 0, 0⟩ :=
  ⟨fun h => (h rfl).elim, fun _ => ⟨rfl, rfl⟩, fun h => (h rfl).elim,
   fun h => (h rfl).elim, fun h => (h rfl).elim⟩

theorem qY (k : Int) : qH 0 1 ⟨0, 0, k, 0, 0⟩ :=
  ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => ⟨rfl, rfl⟩,
   fun h => (h rfl).elim, fun h => (h rfl).elim⟩

theorem decomp_ez : ∀ (l : List (V5 × V5)), (∀ p, p ∈ l → qH 1 0 p.1 ∧ qH 0 1 p.2) →
    (modSum V5mod (l.map (fun p => qmul p.1 p.2))).ez = 0
  | [], _ => rfl
  | p :: l, hl => by
      have hp := hl p (List.mem_cons.mpr (Or.inl rfl))
      have ih := decomp_ez l (fun q hq => hl q (List.mem_cons.mpr (Or.inr hq)))
      obtain ⟨⟨a0, -, -, -, a4⟩, -⟩ := hp
      have e0 : p.1.e0 = 0 := Classical.byContradiction fun h => absurd (a0 h).1 (by decide)
      have e4 : p.1.ez = 0 := Classical.byContradiction fun h => absurd (a4 h).2 (by decide)
      show p.1.e0 * p.2.ez + p.1.ez * p.2.e0 +
        (modSum V5mod (l.map (fun p => qmul p.1 p.2))).ez = 0
      rw [e0, e4, ih]
      simp

theorem model_core (x : V5) (hx : qH 1 1 x) : x.ez = 0 ↔ Decomp11 V5B x := by
  obtain ⟨a0, a1, a2, -, -⟩ := hx
  have h0 : x.e0 = 0 := Classical.byContradiction fun h => absurd (a0 h).1 (by decide)
  have h1 : x.ex = 0 := Classical.byContradiction fun h => absurd (a1 h).2 (by decide)
  have h2 : x.ey = 0 := Classical.byContradiction fun h => absurd (a2 h).1 (by decide)
  constructor
  · intro hz
    refine ⟨[((⟨0, 1, 0, 0, 0⟩ : V5), (⟨0, 0, x.exy, 0, 0⟩ : V5))], ?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨qX, qY x.exy⟩
    · show x = qadd (qmul ⟨0, 1, 0, 0, 0⟩ ⟨0, 0, x.exy, 0, 0⟩) qzero
      apply V5.ext' <;> simp only [qadd, qmul, qzero] <;> omega
  · rintro ⟨l, hl, rfl⟩
    exact decomp_ez l hl

def sec0 (c : Int) : V5 := ⟨0, 0, 0, 0, c⟩
def sec1 (c : Int) : V5 := ⟨0, 0, 0, c, c⟩

theorem sec0_add (a b : Int) : sec0 (a + b) = qadd (sec0 a) (sec0 b) := by
  apply V5.ext' <;> simp only [sec0, qadd] <;> ring
theorem sec0_smul (r a : Int) : sec0 (r * a) = qsmul r (sec0 a) := by
  apply V5.ext' <;> simp only [sec0, qsmul] <;> ring
theorem sec1_add (a b : Int) : sec1 (a + b) = qadd (sec1 a) (sec1 b) := by
  apply V5.ext' <;> simp only [sec1, qadd] <;> ring
theorem sec1_smul (r a : Int) : sec1 (r * a) = qsmul r (sec1 a) := by
  apply V5.ext' <;> simp only [sec1, qsmul] <;> ring

theorem sec0_H (c : Int) : qH 1 1 (sec0 c) :=
  ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim,
   fun h => (h rfl).elim, fun _ => ⟨rfl, rfl⟩⟩

theorem sec1_H (c : Int) : qH 1 1 (sec1 c) :=
  ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim,
   fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

theorem part5 : ∃ (B : BigradedAlg Int) (π : B.alg.toMod.carrier → Int)
    (s0 s1 : Int → B.alg.toMod.carrier),
      IsCoreProj B intMod π ∧
      IsCoreSection B intMod π s0 ∧
      IsCoreSection B intMod π s1 ∧
      s1 1 ≠ s0 1 ∧
      Decomp11 B (B.alg.toMod.add (s1 1) (B.alg.toMod.neg (s0 1))) := by
  have hP : IsCoreProj V5B intMod (fun v : V5 => v.ez) :=
    ⟨⟨fun a b => rfl, fun r a => rfl⟩, fun x hx => model_core x hx⟩
  have hs0 : IsCoreSection V5B intMod (fun v : V5 => v.ez) sec0 :=
    ⟨⟨sec0_add, sec0_smul⟩, sec0_H, fun c => rfl⟩
  have hs1 : IsCoreSection V5B intMod (fun v : V5 => v.ez) sec1 :=
    ⟨⟨sec1_add, sec1_smul⟩, sec1_H, fun c => rfl⟩
  have hne : sec1 1 ≠ sec0 1 := by
    intro h
    have h' : (1 : Int) = 0 := congrArg V5.exy h
    exact absurd h' (by decide)
  exact ⟨V5B, fun v : V5 => v.ez, sec0, sec1, hP, hs0, hs1, hne,
    ((part1 V5B intMod _ hP).2.2.1 sec0 sec1 hs0 hs1 (1 : Int)).2⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  refine ⟨?_, ?_, ?_, ?_, Sol.part5, ?_⟩
  · intro R _ B C π hπ
    exact Sol.part1 B C π hπ
  · intro R _ A B C
    exact Sol.part2 A B C
  · intro R _ A1 B1 C1 A2 B2 C2 fA fB F
    exact Sol.part3 A1 B1 C1 A2 B2 C2 fA fB F
  · intro R _ A1 B1 C1 A2 B2 C2 A3 B3 C3 f g x
    exact Sol.part4 A1 B1 C1 A2 B2 C2 A3 B3 C3 f g x
  · intro R _ MA MB MC PA PB PC _ _ hC _ _ _ d hA hB hC' hT x h1 h2 h3
    exact Sol.part6 MA MB MC PA PB PC hC d hA hB hC' hT x h1 h2 h3
