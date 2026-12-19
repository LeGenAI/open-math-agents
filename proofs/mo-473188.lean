import OMAStatements.S_mo_473188

namespace Sol
open OMA.S_mo_473188

/-! Part 1: degree-support vanishing -/

theorem cohomMap_zero {A B : CochainComplex} (φ : CochainMap A B) (n : Int) :
    cohomMap φ n (cohomZero A n) = cohomZero B n := by
  apply congrArg (Quot.mk (CoboundaryRel B n))
  apply Subtype.ext
  exact (φ.f n).map_zero

theorem part1 (A B : CochainComplex) (φ : CochainMap A B)
    (hA : SupportedNonNeg A) (hB : SupportedNonPos B) (n : Int) (hn : n ≠ 0)
    (c : Cohom A n) : cohomMap φ n c = cohomZero B n := by
  rcases (show n < 0 ∨ 0 < n by omega) with h | h
  · exact (congrArg (cohomMap φ n) (hA n h c)).trans (cohomMap_zero φ n)
  · exact hB n h _

/-! Part 2: finite sums and the Hattori-Stallings trace -/

theorem r_idem (R : RingStruct) (t : R.Carrier) (h : R.add t t = t) : t = R.zero :=
  calc t = R.add R.zero t := (R.zero_add t).symm
    _ = R.add (R.add (R.neg t) t) t := by rw [R.add_left_neg]
    _ = R.add (R.neg t) (R.add t t) := R.add_assoc _ _ _
    _ = R.add (R.neg t) t := by rw [h]
    _ = R.zero := R.add_left_neg t

theorem r_add4 (R : RingStruct) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), R.add_assoc a c (R.add b d), ← R.add_assoc b c d,
    R.add_comm b c, R.add_assoc c b d]

theorem coord_add (R : RingStruct) (M : LeftMod R) (F : ModHom R M (regLeftMod R))
    (x y : M.Carrier) : F.toFun (M.add x y) = R.add (F.toFun x) (F.toFun y) :=
  F.map_add x y

theorem coord_smul (R : RingStruct) (M : LeftMod R) (F : ModHom R M (regLeftMod R))
    (r : R.Carrier) (x : M.Carrier) : F.toFun (M.smul r x) = R.mul r (F.toFun x) :=
  F.map_smul r x

theorem coord_zero (R : RingStruct) (M : LeftMod R) (F : ModHom R M (regLeftMod R)) :
    F.toFun M.zero = R.zero := by
  apply r_idem R
  have h := coord_add R M F M.zero M.zero
  rw [M.add_zero] at h
  exact h.symm

theorem coord_finSum (R : RingStruct) (M : LeftMod R) (F : ModHom R M (regLeftMod R)) :
    ∀ (n : Nat) (v : Fin n → M.Carrier),
      F.toFun (modFinSum R M n v) = ringFinSum R n (fun i => F.toFun (v i))
  | 0, _ => coord_zero R M F
  | n + 1, v => by
      show F.toFun (M.add (modFinSum R M n (fun i => v i.castSucc)) (v (Fin.last n))) =
        R.add (ringFinSum R n (fun i => F.toFun (v i.castSucc))) (F.toFun (v (Fin.last n)))
      rw [coord_add, coord_finSum R M F n]

theorem rsum_zero (R : RingStruct) : ∀ (n : Nat), ringFinSum R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
      show R.add (ringFinSum R n (fun _ => R.zero)) R.zero = R.zero
      rw [rsum_zero R n, R.add_zero]

theorem rsum_add (R : RingStruct) : ∀ (n : Nat) (a b : Fin n → R.Carrier),
    ringFinSum R n (fun i => R.add (a i) (b i)) = R.add (ringFinSum R n a) (ringFinSum R n b)
  | 0, _, _ => (R.add_zero R.zero).symm
  | n + 1, a, b => by
      show R.add (ringFinSum R n (fun i => R.add (a i.castSucc) (b i.castSucc)))
          (R.add (a (Fin.last n)) (b (Fin.last n))) =
        R.add (R.add (ringFinSum R n (fun i => a i.castSucc)) (a (Fin.last n)))
          (R.add (ringFinSum R n (fun i => b i.castSucc)) (b (Fin.last n)))
      rw [rsum_add R n (fun i => a i.castSucc) (fun i => b i.castSucc), r_add4]

theorem rsum_swap (R : RingStruct) (m : Nat) : ∀ (n : Nat) (a : Fin n → Fin m → R.Carrier),
    ringFinSum R n (fun i => ringFinSum R m (fun j => a i j)) =
      ringFinSum R m (fun j => ringFinSum R n (fun i => a i j))
  | 0, _ => (rsum_zero R m).symm
  | n + 1, a => by
      show R.add (ringFinSum R n (fun i => ringFinSum R m (fun j => a i.castSucc j)))
          (ringFinSum R m (fun j => a (Fin.last n) j)) =
        ringFinSum R m (fun j => R.add (ringFinSum R n (fun i => a i.castSucc j)) (a (Fin.last n) j))
      rw [rsum_swap R m n (fun i j => a i.castSucc j), rsum_add]

theorem hh_sum (R : RingStruct) : ∀ (n : Nat) (a b : Fin n → R.Carrier),
    (∀ i, HH0Rel R (a i) (b i)) → HH0Rel R (ringFinSum R n a) (ringFinSum R n b)
  | 0, _, _, _ => HH0Rel.refl R.zero
  | n + 1, a, b, h =>
      HH0Rel.add_congr
        (hh_sum R n (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => h i.castSucc))
        (h (Fin.last n))

theorem expand (R : RingStruct) (M : LeftMod R) (BM : DualBasis R M)
    (F : ModHom R M (regLeftMod R)) (u : M.Carrier) :
    F.toFun u = ringFinSum R BM.rank
      (fun i => R.mul ((BM.coord i).toFun u) (F.toFun (BM.basis i))) :=
  (congrArg F.toFun (BM.recon u)).symm.trans
    ((coord_finSum R M F BM.rank (fun i => M.smul ((BM.coord i).toFun u) (BM.basis i))).trans
      (congrArg (ringFinSum R BM.rank)
        (funext fun i => coord_smul R M F ((BM.coord i).toFun u) (BM.basis i))))

theorem cyc (R : RingStruct) (M N : LeftMod R) (BM : DualBasis R M) (BN : DualBasis R N)
    (f : ModHom R M N) (g : ModHom R N M) :
    HH0Rel R
      (ringFinSum R BN.rank (fun j => (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j)))))
      (ringFinSum R BM.rank (fun i => (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i))))) := by
  have e1 : ringFinSum R BN.rank (fun j => (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j)))) =
      ringFinSum R BN.rank (fun j => ringFinSum R BM.rank (fun i =>
        R.mul ((BM.coord i).toFun (g.toFun (BN.basis j)))
          ((BN.coord j).toFun (f.toFun (BM.basis i))))) :=
    congrArg (ringFinSum R BN.rank) (funext fun j =>
      expand R M BM (modHomComp R (BN.coord j) f) (g.toFun (BN.basis j)))
  have e2 : ringFinSum R BM.rank (fun i => (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i)))) =
      ringFinSum R BM.rank (fun i => ringFinSum R BN.rank (fun j =>
        R.mul ((BN.coord j).toFun (f.toFun (BM.basis i)))
          ((BM.coord i).toFun (g.toFun (BN.basis j))))) :=
    congrArg (ringFinSum R BM.rank) (funext fun i =>
      expand R N BN (modHomComp R (BM.coord i) g) (f.toFun (BM.basis i)))
  rw [e1, e2, rsum_swap R BN.rank BM.rank]
  apply hh_sum
  intro j
  apply hh_sum
  intro i
  exact HH0Rel.comm _ _

theorem trace_cyc (R : RingStruct) (M N : LeftMod R) (BM : DualBasis R M) (BN : DualBasis R N)
    (f : ModHom R M N) (g : ModHom R N M) :
    hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f) :=
  Quot.sound (cyc R M N BM BN f g)

theorem trace_basis (R : RingStruct) (M : LeftMod R) (B B' : DualBasis R M)
    (f : ModHom R M M) : hsTrace R M B f = hsTrace R M B' f :=
  trace_cyc R M M B' B f (modHomId R M)

theorem trace_zero (R : RingStruct) (M : LeftMod R) (B : DualBasis R M) :
    hsTrace R M B (modHomZero R M M) = hh0Zero R := by
  have h : ringFinSum R B.rank (fun i => (B.coord i).toFun M.zero) = R.zero :=
    (congrArg (ringFinSum R B.rank) (funext fun i => coord_zero R M (B.coord i))).trans
      (rsum_zero R B.rank)
  exact congrArg (hh0Mk R) h

theorem trace_add (R : RingStruct) (M : LeftMod R) (B : DualBasis R M) (f g : ModHom R M M) :
    hsTrace R M B (modHomAdd R f g) = hh0Add R (hsTrace R M B f) (hsTrace R M B g) := by
  have h : ringFinSum R B.rank
        (fun i => (B.coord i).toFun (M.add (f.toFun (B.basis i)) (g.toFun (B.basis i)))) =
      R.add (ringFinSum R B.rank (fun i => (B.coord i).toFun (f.toFun (B.basis i))))
        (ringFinSum R B.rank (fun i => (B.coord i).toFun (g.toFun (B.basis i)))) :=
    (congrArg (ringFinSum R B.rank) (funext fun i =>
        coord_add R M (B.coord i) (f.toFun (B.basis i)) (g.toFun (B.basis i)))).trans
      (rsum_add R B.rank (fun i => (B.coord i).toFun (f.toFun (B.basis i)))
        (fun i => (B.coord i).toFun (g.toFun (B.basis i))))
  exact congrArg (hh0Mk R) h

/-! Part 3: the matrix ring -/

def mtr (x : Mat2) : Int := x.a + x.d

theorem mtr_rel (x y : mat2Ring.Carrier) (h : HH0Rel mat2Ring x y) : mtr x = mtr y := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @add_congr a₁ a₂ b₁ b₂ _ _ ih1 ih2 =>
      show (Mat2.a a₁ + Mat2.a b₁) + (Mat2.d a₁ + Mat2.d b₁) =
        (Mat2.a a₂ + Mat2.a b₂) + (Mat2.d a₂ + Mat2.d b₂)
      have h1 : Mat2.a a₁ + Mat2.d a₁ = Mat2.a a₂ + Mat2.d a₂ := ih1
      have h2 : Mat2.a b₁ + Mat2.d b₁ = Mat2.a b₂ + Mat2.d b₂ := ih2
      omega
  | comm a b =>
      show (Mat2.a a * Mat2.a b + Mat2.b a * Mat2.c b) + (Mat2.c a * Mat2.b b + Mat2.d a * Mat2.d b) =
        (Mat2.a b * Mat2.a a + Mat2.b b * Mat2.c a) + (Mat2.c b * Mat2.b a + Mat2.d b * Mat2.d a)
      rw [Int.mul_comm (Mat2.a b) (Mat2.a a), Int.mul_comm (Mat2.b b) (Mat2.c a),
        Int.mul_comm (Mat2.c b) (Mat2.b a), Int.mul_comm (Mat2.d b) (Mat2.d a)]
      generalize Mat2.a a * Mat2.a b = p1
      generalize Mat2.b a * Mat2.c b = p2
      generalize Mat2.c a * Mat2.b b = p3
      generalize Mat2.d a * Mat2.d b = p4
      omega

def mtrQ : HH0 mat2Ring → Int := Quot.lift mtr mtr_rel

theorem part3 : (∃ x y : mat2Ring.Carrier, mat2Ring.mul x y ≠ mat2Ring.mul y x) ∧
    hsTrace mat2Ring (regLeftMod mat2Ring) mat2RegDualBasis
      (modHomId mat2Ring (regLeftMod mat2Ring)) ≠ hh0Zero mat2Ring := by
  refine ⟨⟨Mat2.mk 0 1 0 0, Mat2.mk 0 0 1 0, ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg Mat2.a h
    exact absurd h1 (by decide)
  · intro h
    have h1 := congrArg mtrQ h
    exact absurd h1 (by decide)

/-! Part 4: single-degree complexes -/

theorem ab_sub_eq (G : AbGroup) (a b : G.Carrier) (h : G.zero = G.add a (G.neg b)) : a = b :=
  calc a = G.add a G.zero := (G.add_zero a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [G.add_left_neg]
    _ = G.add (G.add a (G.neg b)) b := (G.add_assoc _ _ _).symm
    _ = G.add G.zero b := by rw [← h]
    _ = b := G.zero_add b

theorem cast_d_zero (C : CochainComplex) (n : Int)
    (hd : ∀ (m : Int) (u : (C.obj m).Carrier), (C.d m).toFun u = (C.obj (m + 1)).zero) :
    ∀ (m : Int) (hm : m + 1 = n) (u : (C.obj m).Carrier),
      hm ▸ (C.d m).toFun u = (C.obj n).zero := by
  intro m hm u
  subst hm
  exact hd m u

theorem rel_dzero (C : CochainComplex) (n : Int)
    (hd : ∀ (m : Int) (u : (C.obj m).Carrier), (C.d m).toFun u = (C.obj (m + 1)).zero)
    (x y : Cocycle C n) (h : CoboundaryRel C n x y) : x.1 = y.1 := by
  obtain ⟨w, hw⟩ := h
  exact ab_sub_eq (C.obj n) x.1 y.1
    ((cast_d_zero C n hd (n - 1) (Int.sub_add_cancel n 1) w).symm.trans hw)

theorem cohom_ne (C : CochainComplex) (n : Int)
    (hd : ∀ (m : Int) (u : (C.obj m).Carrier), (C.d m).toFun u = (C.obj (m + 1)).zero)
    (x : Cocycle C n) (hx : x.1 ≠ (C.obj n).zero) :
    cohomMap (idCochainMap C) n (Quot.mk (CoboundaryRel C n) x) ≠ cohomZero C n := by
  intro h
  apply hx
  have key := congrArg (Quot.lift (fun z : Cocycle C n => z.1) (rel_dzero C n hd)) h
  exact key

theorem zero_group_subsingleton (G : AbGroup) (hG : G = zeroAbGroup) (a b : G.Carrier) :
    a = b := by
  subst hG
  cases a
  cases b
  rfl

theorem vanish_of_ne (k n : Int) (hnk : n ≠ k) : CohomVanishesAt (singleDegComplex k) n := by
  intro c
  refine Quot.ind (β := fun c => c = cohomZero (singleDegComplex k) n) (fun x => ?_) c
  apply congrArg (Quot.mk (CoboundaryRel (singleDegComplex k) n))
  apply Subtype.ext
  exact zero_group_subsingleton _ (if_neg hnk) _ _

theorem part4a : SupportedNonPos (singleDegComplex (-1)) ∧
    ∃ c : Cohom (singleDegComplex (-1)) (-1),
      cohomMap (idCochainMap (singleDegComplex (-1))) (-1) c ≠
        cohomZero (singleDegComplex (-1)) (-1) := by
  refine ⟨fun n hn => vanish_of_ne (-1) n (by omega), ?_⟩
  refine ⟨Quot.mk _ ⟨((1 : Int) : ((singleDegComplex (-1)).obj (-1)).Carrier), rfl⟩, ?_⟩
  apply cohom_ne (singleDegComplex (-1)) (-1) (fun _ _ => rfl)
  show (1 : Int) ≠ 0
  decide

theorem part4b : SupportedNonNeg (singleDegComplex 1) ∧
    ∃ c : Cohom (singleDegComplex 1) 1,
      cohomMap (idCochainMap (singleDegComplex 1)) 1 c ≠ cohomZero (singleDegComplex 1) 1 := by
  refine ⟨fun n hn => vanish_of_ne 1 n (by omega), ?_⟩
  refine ⟨Quot.mk _ ⟨((1 : Int) : ((singleDegComplex 1).obj 1).Carrier), rfl⟩, ?_⟩
  apply cohom_ne (singleDegComplex 1) 1 (fun _ _ => rfl)
  show (1 : Int) ≠ 0
  decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_473188.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B φ hA hB n hn c
    exact Sol.part1 A B φ hA hB n hn c
  · intro R M B B' f g
    exact ⟨Sol.trace_zero R M B, Sol.trace_add R M B f g, Sol.trace_basis R M B B' f⟩
  · intro R M N BM BN f g
    exact Sol.trace_cyc R M N BM BN f g
  · exact Sol.part3
  · exact ⟨Sol.part4a, Sol.part4b⟩
