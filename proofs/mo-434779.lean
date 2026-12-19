import OMAStatements.S_mo_434779

namespace Sol

open OMA.S_mo_434779

section Grp

variable {A : Type} {G : AbGroupData A}

theorem g_assoc (hG : IsAbGroup G) (x y z : A) :
    G.add (G.add x y) z = G.add x (G.add y z) := hG.1 x y z

theorem g_zero_add (hG : IsAbGroup G) (x : A) : G.add G.zero x = x := hG.2.1 x

theorem g_add_zero (hG : IsAbGroup G) (x : A) : G.add x G.zero = x := hG.2.2.1 x

theorem g_comm (hG : IsAbGroup G) (x y : A) : G.add x y = G.add y x := hG.2.2.2.1 x y

theorem g_add_neg (hG : IsAbGroup G) (x : A) : G.add x (G.neg x) = G.zero := hG.2.2.2.2 x

theorem g_neg_add (hG : IsAbGroup G) (x : A) : G.add (G.neg x) x = G.zero := by
  rw [g_comm hG (G.neg x) x, g_add_neg hG x]

theorem g_cancel_left (hG : IsAbGroup G) {a b c : A} (h : G.add a b = G.add a c) : b = c := by
  have e : ∀ d : A, G.add (G.neg a) (G.add a d) = d := by
    intro d
    rw [← g_assoc hG (G.neg a) a d, g_neg_add hG a, g_zero_add hG d]
  calc b = G.add (G.neg a) (G.add a b) := (e b).symm
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = c := e c

theorem g_eq_of_sub (hG : IsAbGroup G) {a b : A} (h : G.add a (G.neg b) = G.zero) : a = b := by
  calc a = G.add a G.zero := (g_add_zero hG a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [g_neg_add hG b]
    _ = G.add (G.add a (G.neg b)) b := (g_assoc hG a (G.neg b) b).symm
    _ = G.add G.zero b := by rw [h]
    _ = b := g_zero_add hG b

theorem g_add_add_neg_left (hG : IsAbGroup G) (x y : A) :
    G.add x (G.add y (G.neg x)) = y := by
  rw [g_comm hG y (G.neg x), ← g_assoc hG x (G.neg x) y, g_add_neg hG x, g_zero_add hG y]

theorem g_sub_add_cancel (hG : IsAbGroup G) (x y : A) :
    G.add (G.add x (G.neg y)) y = x := by
  rw [g_assoc hG x (G.neg y) y, g_neg_add hG y, g_add_zero hG x]

theorem g_add_sub_cancel (hG : IsAbGroup G) (x y : A) :
    G.add (G.add x y) (G.neg y) = x := by
  rw [g_assoc hG x y (G.neg y), g_add_neg hG y, g_add_zero hG x]

theorem g_sub_add_add (hG : IsAbGroup G) (x y z : A) :
    G.add (G.add x (G.neg y)) (G.add y z) = G.add x z := by
  rw [g_assoc hG x (G.neg y) (G.add y z), ← g_assoc hG (G.neg y) y z, g_neg_add hG y,
    g_zero_add hG z]

theorem g_neg_zero (hG : IsAbGroup G) : G.neg G.zero = G.zero := by
  have h := g_add_neg hG G.zero
  rw [g_zero_add hG (G.neg G.zero)] at h
  exact h

theorem g_add4 (hG : IsAbGroup G) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [g_assoc hG a b (G.add c d), ← g_assoc hG b c d, g_comm hG b c, g_assoc hG c b d,
    ← g_assoc hG a c (G.add b d)]

theorem g_neg_add_distrib (hG : IsAbGroup G) (a b : A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply g_cancel_left hG (a := G.add a b)
  rw [g_add_neg hG (G.add a b), g_add4 hG a b (G.neg a) (G.neg b), g_add_neg hG a,
    g_add_neg hG b, g_add_zero hG G.zero]

end Grp

theorem part1 :
    ∀ {A B C AU BU CU : Type}
      (GA : AbGroupData A) (GB : AbGroupData B) (GC : AbGroupData C)
      (GAU : AbGroupData AU) (GBU : AbGroupData BU) (GCU : AbGroupData CU)
      (i : A → B) (p : B → C) (iU : AU → BU) (pU : BU → CU)
      (rA : A → AU) (rB : B → BU) (rC : C → CU),
      IsAbGroup GA → IsAbGroup GB → IsAbGroup GC →
      IsAbGroup GAU → IsAbGroup GBU → IsAbGroup GCU →
      IsGroupHom GA GB i → IsGroupHom GB GC p →
      IsGroupHom GAU GBU iU → IsGroupHom GBU GCU pU →
      IsGroupHom GA GAU rA → IsGroupHom GB GBU rB → IsGroupHom GC GCU rC →
      (∀ c : C, ∃ b : B, p b = c) →
      (∀ b : B, p b = GC.zero ↔ ∃ a : A, i a = b) →
      (∀ a1 a2 : AU, iU a1 = iU a2 → a1 = a2) →
      (∀ bU : BU, pU bU = GCU.zero ↔ ∃ aU : AU, iU aU = bU) →
      (∀ a : A, rB (i a) = iU (rA a)) →
      (∀ b : B, rC (p b) = pU (rB b)) →
      (∀ a1 a2 : A, rA a1 = rA a2 → a1 = a2) →
      (∀ aU : AU, ∃ a : A, rA a = aU) →
      (∀ c1 c2 : C, rC c1 = rC c2 → c1 = c2) →
      (∀ cU : CU, ∃ c : C, rC c = cU) →
      (∀ b1 b2 : B, rB b1 = rB b2 → b1 = b2) ∧ (∀ bU : BU, ∃ b : B, rB b = bU) := by
  intro A B C AU BU CU GA GB GC GAU GBU GCU i p iU pU rA rB rC
    hGA hGB hGC hGAU hGBU hGCU hi hp hiU hpU hrA hrB hrC
    hpsurj hexB hiUinj hexBU hcomm1 hcomm2 hrAinj hrAsurj hrCinj hrCsurj
  constructor
  · intro b1 b2 h
    apply g_eq_of_sub hGB
    have hb : rB (GB.add b1 (GB.neg b2)) = GBU.zero := by
      rw [hrB.2.1 b1 (GB.neg b2), hrB.2.2 b2, h, g_add_neg hGBU (rB b2)]
    have hpb : p (GB.add b1 (GB.neg b2)) = GC.zero := by
      apply hrCinj
      rw [hcomm2, hb, hpU.1, hrC.1]
    obtain ⟨a, ha⟩ := (hexB _).1 hpb
    have ha0 : a = GA.zero := by
      apply hrAinj
      apply hiUinj
      rw [← hcomm1, ha, hb, hrA.1, hiU.1]
    rw [← ha, ha0, hi.1]
  · intro bU
    obtain ⟨c, hc⟩ := hrCsurj (pU bU)
    obtain ⟨b, hb⟩ := hpsurj c
    have hd : pU (GBU.add bU (GBU.neg (rB b))) = GCU.zero := by
      rw [hpU.2.1, hpU.2.2, ← hcomm2, hb, hc, g_add_neg hGCU]
    obtain ⟨aU, haU⟩ := (hexBU _).1 hd
    obtain ⟨a, ha⟩ := hrAsurj aU
    refine ⟨GB.add b (i a), ?_⟩
    rw [hrB.2.1, hcomm1, ha, haU, g_add_add_neg_left hGBU]

theorem part2 :
    ∀ {R M : Type} (Rg : RingData R) (GM : AbGroupData M)
      (smul : R → M → M) (D : R → R),
      IsCommRing Rg → IsModule Rg GM smul → IsDerivation Rg D →
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.mul r s) p = p1Smul GM smul D r (p1Smul GM smul D s p)) ∧
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.add r s) p =
          (GM.add (p1Smul GM smul D r p).1 (p1Smul GM smul D s p).1,
           GM.add (p1Smul GM smul D r p).2 (p1Smul GM smul D s p).2)) ∧
      (∀ r : R, ∀ m : M, p1Smul GM smul D r (GM.zero, m) = (GM.zero, smul r m)) ∧
      (∀ r : R, ∀ p : M × M, (p1Smul GM smul D r p).1 = smul r p.1) ∧
      (∀ p : M × M, p.1 = GM.zero ↔ ∃ m : M, (GM.zero, m) = p) ∧
      (∀ r : R, ∀ p : R × R,
        p1Triv Rg D (p1Smul ⟨Rg.zero, Rg.add, Rg.neg⟩ Rg.mul D r p) =
          (Rg.mul r (p1Triv Rg D p).1, Rg.mul r (p1Triv Rg D p).2)) ∧
      (∀ q : R × R, ∃ p : R × R, p1Triv Rg D p = q ∧
        ∀ p' : R × R, p1Triv Rg D p' = q → p' = p) := by
  intro R M Rg GM smul D hR hM hD
  obtain ⟨hGM, _hone, hmul, hadd, hsadd⟩ := hM
  obtain ⟨hDadd, hDmul⟩ := hD
  obtain ⟨r1, r2, r3, r4, r5, _r6, _r7, r8, r9⟩ := hR
  have hRG : IsAbGroup (⟨Rg.zero, Rg.add, Rg.neg⟩ : AbGroupData R) := ⟨r1, r2, r3, r4, r5⟩
  have rsub : ∀ x y z : R, Rg.add (Rg.add x (Rg.neg y)) (Rg.add y z) = Rg.add x z :=
    fun x y z => g_sub_add_add hRG x y z
  have rsubadd : ∀ x y : R, Rg.add (Rg.add x (Rg.neg y)) y = x :=
    fun x y => g_sub_add_cancel hRG x y
  have raddsub : ∀ x y : R, Rg.add (Rg.add x y) (Rg.neg y) = x :=
    fun x y => g_add_sub_cancel hRG x y
  have ldist : ∀ x y z : R, Rg.mul x (Rg.add y z) = Rg.add (Rg.mul x y) (Rg.mul x z) := by
    intro x y z
    rw [r8 x (Rg.add y z), r9 y z x, r8 y x, r8 z x]
  have hsz : ∀ r : R, smul r GM.zero = GM.zero := by
    intro r
    have h : GM.add (smul r GM.zero) GM.zero = GM.add (smul r GM.zero) (smul r GM.zero) := by
      rw [g_add_zero hGM (smul r GM.zero), ← hsadd r GM.zero GM.zero, g_add_zero hGM GM.zero]
    exact (g_cancel_left hGM h).symm
  have hsn : ∀ (r : R) (m : M), smul r (GM.neg m) = GM.neg (smul r m) := by
    intro r m
    apply g_cancel_left hGM (a := smul r m)
    rw [← hsadd r m (GM.neg m), g_add_neg hGM m, hsz r, g_add_neg hGM (smul r m)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s p
    show (smul (Rg.mul r s) p.1,
        GM.add (smul (Rg.mul r s) p.2) (GM.neg (smul (D (Rg.mul r s)) p.1))) =
      (smul r (smul s p.1),
        GM.add (smul r (GM.add (smul s p.2) (GM.neg (smul (D s) p.1))))
          (GM.neg (smul (D r) (smul s p.1))))
    rw [hDmul r s, hadd (Rg.mul (D r) s) (Rg.mul r (D s)) p.1, hmul (D r) s p.1,
      hmul r (D s) p.1, hmul r s p.1, hmul r s p.2,
      hsadd r (smul s p.2) (GM.neg (smul (D s) p.1)), hsn r (smul (D s) p.1),
      g_neg_add_distrib hGM (smul (D r) (smul s p.1)) (smul r (smul (D s) p.1)),
      g_comm hGM (GM.neg (smul (D r) (smul s p.1))) (GM.neg (smul r (smul (D s) p.1))),
      g_assoc hGM (smul r (smul s p.2)) (GM.neg (smul r (smul (D s) p.1)))
        (GM.neg (smul (D r) (smul s p.1)))]
  · intro r s p
    show (smul (Rg.add r s) p.1,
        GM.add (smul (Rg.add r s) p.2) (GM.neg (smul (D (Rg.add r s)) p.1))) =
      (GM.add (smul r p.1) (smul s p.1),
        GM.add (GM.add (smul r p.2) (GM.neg (smul (D r) p.1)))
          (GM.add (smul s p.2) (GM.neg (smul (D s) p.1))))
    rw [hDadd r s, hadd (D r) (D s) p.1, hadd r s p.1, hadd r s p.2,
      g_neg_add_distrib hGM (smul (D r) p.1) (smul (D s) p.1),
      g_add4 hGM (smul r p.2) (smul s p.2) (GM.neg (smul (D r) p.1))
        (GM.neg (smul (D s) p.1))]
  · intro r m
    show (smul r GM.zero, GM.add (smul r m) (GM.neg (smul (D r) GM.zero))) =
      (GM.zero, smul r m)
    rw [hsz r, hsz (D r), g_neg_zero hGM, g_add_zero hGM (smul r m)]
  · intro r p
    rfl
  · intro p
    obtain ⟨a, b⟩ := p
    constructor
    · intro h
      refine ⟨b, ?_⟩
      have h' : a = GM.zero := h
      rw [h']
    · rintro ⟨m, hm⟩
      exact (congrArg Prod.fst hm).symm
  · intro r p
    show (Rg.mul r p.1,
        Rg.add (Rg.add (Rg.mul r p.2) (Rg.neg (Rg.mul (D r) p.1))) (D (Rg.mul r p.1))) =
      (Rg.mul r p.1, Rg.mul r (Rg.add p.2 (D p.1)))
    rw [hDmul r p.1, rsub (Rg.mul r p.2) (Rg.mul (D r) p.1) (Rg.mul r (D p.1)),
      ldist r p.2 (D p.1)]
  · intro q
    obtain ⟨a, b⟩ := q
    refine ⟨(a, Rg.add b (Rg.neg (D a))), ?_, ?_⟩
    · show (a, Rg.add (Rg.add b (Rg.neg (D a))) (D a)) = (a, b)
      rw [rsubadd b (D a)]
    · rintro ⟨a', b'⟩ h
      have h1 : a' = a := congrArg Prod.fst h
      have h2 : Rg.add b' (D a') = b := congrArg Prod.snd h
      rw [← h2, ← h1, raddsub b' (D a')]

theorem mulY_mulX (f : PS2) : mulY (mulX f) = mulX (mulY f) := by
  funext i j
  cases i <;> cases j <;> rfl

theorem mulX_zero : mulX psZero = psZero := by
  funext i j
  cases i <;> rfl

theorem mulY_zero : mulY psZero = psZero := by
  funext i j
  cases j <;> rfl

theorem inMax_mulX (f : PS2) : InMax (mulX f) := by
  show mulX f 0 0 = 0
  rfl

theorem inMax_mulY (f : PS2) : InMax (mulY f) := by
  show mulY f 0 0 = 0
  rfl

theorem psOne_00 : psOne 0 0 = 1 := by
  show (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 then (1 : Int) else 0) = 1
  exact if_pos ⟨rfl, rfl⟩

theorem psOne_ne_of_zero {m : PS2} (hm : m 0 0 = 0) : m ≠ psOne := by
  intro h
  rw [h, psOne_00] at hm
  exact absurd hm (by decide)

theorem coeff_zero_of_mulY_eq_mulX {g h : PS2} (e : mulY g = mulX h) (j : Nat) :
    g 0 j = 0 := by
  have h1 := congrFun (congrFun e 0) (j + 1)
  exact h1

theorem mulX_shiftX_of {g : PS2} (h0 : ∀ j, g 0 j = 0) : mulX (shiftX g) = g := by
  funext i j
  cases i with
  | zero => exact (h0 j).symm
  | succ i => rfl

theorem mulX2_shiftX2_of {g : PS2} (h0 : ∀ j, g 0 j = 0) (h1 : ∀ j, g 1 j = 0) :
    mulX (mulX (shiftX2 g)) = g := by
  funext i j
  match i with
  | 0 => exact (h0 j).symm
  | 1 => exact (h1 j).symm
  | i + 2 => rfl

theorem part3 :
    ((∀ phi : PS2 → PS2,
        (∀ f : PS2, InMax f → phi (mulX f) = mulX (phi f)) →
        (∀ f : PS2, InMax f → phi (mulY f) = mulY (phi f)) →
        mulX (shiftX (phi (mulX psOne))) = phi (mulX psOne)) ∧
      shiftX (mulX psOne) = psOne ∧
      (∀ m : PS2, InMax m → m ≠ psOne)) ∧
      ((∀ psi : PS2 × PS2 × PS2 → PS2,
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulX t.1, mulX t.2.1, mulX t.2.2) = mulX (psi t)) →
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulY t.1, mulY t.2.1, mulY t.2.2) = mulY (psi t)) →
        mulX (mulX (shiftX2 (psi (mulX (mulX psOne), psZero, psZero)))) =
          psi (mulX (mulX psOne), psZero, psZero)) ∧
      shiftX2 (Prod.fst (mulX (mulX psOne), psZero, psZero)) = psOne ∧
      (∀ t : PS2 × PS2 × PS2, InP1Max t → Prod.fst t ≠ psOne)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro phi hX hY
    have e : mulY (phi (mulX psOne)) = mulX (phi (mulY psOne)) := by
      rw [← hY (mulX psOne) (inMax_mulX psOne), ← hX (mulY psOne) (inMax_mulY psOne),
        mulY_mulX]
    exact mulX_shiftX_of (coeff_zero_of_mulY_eq_mulX e)
  · funext i j
    rfl
  · intro m hm
    exact psOne_ne_of_zero hm
  · intro psi hX hY
    have hu : psi (mulX (mulX psOne), mulX psZero, mulX psZero) =
        mulX (psi (mulX psOne, psZero, psZero)) :=
      hX (mulX psOne, psZero, psZero) (inMax_mulX psOne)
    have hv : psi (mulY (mulX psOne), mulY psZero, mulY psZero) =
        mulY (psi (mulX psOne, psZero, psZero)) :=
      hY (mulX psOne, psZero, psZero) (inMax_mulX psOne)
    have hw : psi (mulX (mulY psOne), mulX psZero, mulX psZero) =
        mulX (psi (mulY psOne, psZero, psZero)) :=
      hX (mulY psOne, psZero, psZero) (inMax_mulY psOne)
    rw [mulX_zero] at hu hw
    rw [mulY_zero, mulY_mulX] at hv
    have e : mulY (psi (mulX psOne, psZero, psZero)) =
        mulX (psi (mulY psOne, psZero, psZero)) := by
      rw [← hv, hw]
    have h0 := coeff_zero_of_mulY_eq_mulX e
    apply mulX2_shiftX2_of
    · intro j
      exact (congrFun (congrFun hu 0) j).trans rfl
    · intro j
      exact (congrFun (congrFun hu 1) j).trans (h0 j)
  · funext i j
    rfl
  · intro t ht
    exact psOne_ne_of_zero ht

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_434779.main := by
  exact ⟨@Sol.part1, @Sol.part2, Sol.part3⟩
