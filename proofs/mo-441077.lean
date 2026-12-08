import OMAStatements.S_mo_441077

namespace CohnLocalizationProof

open OMA.S_mo_441077

universe u

private theorem mul_finset_sum {A J : Type*} [NonUnitalNonAssocSemiring A]
    (s : Finset J) (g : J → A) (x : A) :
    x * (∑ j ∈ s, g j) = ∑ j ∈ s, x * g j :=
  map_sum (AddMonoidHom.mulLeft x) g s

private theorem sum_finset_mul {A J : Type*} [NonUnitalNonAssocSemiring A]
    (s : Finset J) (g : J → A) (x : A) :
    (∑ j ∈ s, g j) * x = ∑ j ∈ s, g j * x :=
  map_sum (AddMonoidHom.mulRight x) g s

private theorem exchange_sums {A J K : Type*} [AddCommMonoid A]
    (s : Finset J) (t : Finset K) (g : J → K → A) :
    (∑ j ∈ s, ∑ k ∈ t, g j k) = ∑ k ∈ t, ∑ j ∈ s, g j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.sum_const_zero]
  | @insert j s hj ih => simp only [Finset.sum_insert hj, Finset.sum_add_distrib, ih]

section Inverses

variable {R S : Type u} [NonUnitalRing R] [NonUnitalRing S]
  {I : Type u} {E : EnoughIdempotents R I}

private structure InverseOf (f : R →ₙ+* S) (M : FGProjMorphism E)
    (N : Fin M.m → Fin M.n → S) : Prop where
  left : ∀ a b, (∑ c : Fin M.m, f (M.srcIdem a c) * N c b) = N a b
  right : ∀ a b, (∑ d : Fin M.n, N a d * f (M.tgtIdem d b)) = N a b
  toTarget : ∀ b b', (∑ a : Fin M.m, f (M.mat b a) * N a b') = f (M.tgtIdem b b')
  toSource : ∀ a a', (∑ b : Fin M.n, N a b * f (M.mat b a')) = f (M.srcIdem a a')

private theorem inverse_unique {f : R →ₙ+* S} {M : FGProjMorphism E}
    {X Y : Fin M.m → Fin M.n → S} (hX : InverseOf f M X) (hY : InverseOf f M Y)
    (a : Fin M.m) (b : Fin M.n) : X a b = Y a b := by
  calc
    X a b = ∑ d : Fin M.n, X a d * f (M.tgtIdem d b) := (hX.right a b).symm
    _ = ∑ d : Fin M.n, X a d * (∑ c : Fin M.m, f (M.mat d c) * Y c b) := by
      simp only [hY.toTarget]
    _ = ∑ d : Fin M.n, ∑ c : Fin M.m, (X a d * f (M.mat d c)) * Y c b := by
      simp only [mul_finset_sum, mul_assoc]
    _ = ∑ c : Fin M.m, ∑ d : Fin M.n, (X a d * f (M.mat d c)) * Y c b :=
      exchange_sums _ _ _
    _ = ∑ c : Fin M.m, (∑ d : Fin M.n, X a d * f (M.mat d c)) * Y c b := by
      simp only [sum_finset_mul]
    _ = Y a b := by simp only [hX.toSource, hY.left]

private theorem inverse_corner {f : R →ₙ+* S} {M : FGProjMorphism E}
    {N : Fin M.m → Fin M.n → S} (hN : InverseOf f M N)
    (a : Fin M.m) (b : Fin M.n) :
    f (E.e (M.srcIdx a)) * N a b = N a b ∧ N a b * f (E.e (M.tgtIdx b)) = N a b := by
  constructor
  · calc
      f (E.e (M.srcIdx a)) * N a b =
          f (E.e (M.srcIdx a)) * (∑ c : Fin M.m, f (M.srcIdem a c) * N c b) :=
        congrArg (fun x => f (E.e (M.srcIdx a)) * x) (hN.left a b).symm
      _ = ∑ c : Fin M.m, f (M.srcIdem a c) * N c b := by
        rw [mul_finset_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mul_assoc, ← map_mul f, (M.srcIdem_corner a c).1]
      _ = N a b := hN.left a b
  · calc
      N a b * f (E.e (M.tgtIdx b)) =
          (∑ d : Fin M.n, N a d * f (M.tgtIdem d b)) * f (E.e (M.tgtIdx b)) :=
        congrArg (fun x => x * f (E.e (M.tgtIdx b))) (hN.right a b).symm
      _ = ∑ d : Fin M.n, N a d * f (M.tgtIdem d b) := by
        rw [sum_finset_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [mul_assoc, ← map_mul f, (M.tgtIdem_corner d b).2]
      _ = N a b := hN.right a b

end Inverses

section Construction

variable {R : Type u} [NonUnitalRing R] {I : Type u} {E : EnoughIdempotents R I}
  {ι : Type u}

private inductive Expr (family : ι → FGProjMorphism E) : Type u where
  | coeff : R → Expr family
  | inv (α : ι) : Fin (family α).m → Fin (family α).n → Expr family
  | zero : Expr family
  | add : Expr family → Expr family → Expr family
  | neg : Expr family → Expr family
  | mul : Expr family → Expr family → Expr family

private abbrev InverseFamily (family : ι → FGProjMorphism E) (S : Type u) :=
  ∀ α : ι, Fin (family α).m → Fin (family α).n → S

variable {family : ι → FGProjMorphism E}

private def evaluate {S : Type u} [NonUnitalRing S]
    (f : R →ₙ+* S) (N : InverseFamily family S) : Expr family → S
  | .coeff r => f r
  | .inv α a b => N α a b
  | .zero => 0
  | .add a b => evaluate f N a + evaluate f N b
  | .neg a => -evaluate f N a
  | .mul a b => evaluate f N a * evaluate f N b

private def SameValue (a b : Expr family) : Prop :=
  ∀ (S : Type u) [NonUnitalRing S] (f : R →ₙ+* S) (N : InverseFamily family S),
    (∀ α, InverseOf f (family α) (N α)) → evaluate f N a = evaluate f N b

private abbrev Loc (family : ι → FGProjMorphism E) : Type u :=
  Quot (SameValue (family := family))

private abbrev classOf (a : Expr family) : Loc family := Quot.mk _ a

private theorem classOf_eq {a b : Expr family} (h : SameValue a b) : classOf a = classOf b :=
  Quot.sound h

private def locAdd : Loc family → Loc family → Loc family :=
  Quot.map₂ (r := SameValue (family := family)) (s := SameValue (family := family))
    (t := SameValue (family := family)) Expr.add
    (fun a _ _ h S _ f N hN => congrArg (fun x => evaluate f N a + x) (h S f N hN))
    (fun _ _ b h S _ f N hN => congrArg (fun x => x + evaluate f N b) (h S f N hN))

private def locNeg : Loc family → Loc family :=
  Quot.map (ra := SameValue (family := family)) (rb := SameValue (family := family))
    Expr.neg (by
      intro a b h S _ f N hN
      exact congrArg (fun x : S => -x) (h S f N hN))

private def locMul : Loc family → Loc family → Loc family :=
  Quot.map₂ (r := SameValue (family := family)) (s := SameValue (family := family))
    (t := SameValue (family := family)) Expr.mul
    (fun a _ _ h S _ f N hN => congrArg (fun x => evaluate f N a * x) (h S f N hN))
    (fun _ _ b h S _ f N hN => congrArg (fun x => x * evaluate f N b) (h S f N hN))

private instance locRing : NonUnitalRing (Loc family) where
  zero := classOf .zero
  add := locAdd
  neg := locNeg
  mul := locMul
  nsmul := @nsmulRec (Loc family) ⟨classOf .zero⟩ ⟨locAdd⟩
  zsmul := @zsmulRec (Loc family) ⟨classOf .zero⟩ ⟨locAdd⟩ ⟨locNeg⟩
    (@nsmulRec (Loc family) ⟨classOf .zero⟩ ⟨locAdd⟩)
  zero_add x := by
    refine Quot.induction_on x ?_
    intro a
    change classOf (.add .zero a) = classOf a
    exact classOf_eq (fun S _ f N _ => zero_add (evaluate f N a))
  add_zero x := by
    refine Quot.induction_on x ?_
    intro a
    change classOf (.add a .zero) = classOf a
    exact classOf_eq (fun S _ f N _ => add_zero (evaluate f N a))
  neg_add_cancel x := by
    refine Quot.induction_on x ?_
    intro a
    change classOf (.add (.neg a) a) = classOf .zero
    exact classOf_eq (fun S _ f N _ => neg_add_cancel (evaluate f N a))
  add_assoc x y z := by
    refine Quot.induction_on₃ x y z ?_
    intro a b c
    change classOf (.add (.add a b) c) = classOf (.add a (.add b c))
    exact classOf_eq (fun S _ f N _ => add_assoc (evaluate f N a) (evaluate f N b) (evaluate f N c))
  add_comm x y := by
    refine Quot.induction_on₂ x y ?_
    intro a b
    change classOf (.add a b) = classOf (.add b a)
    exact classOf_eq (fun S _ f N _ => add_comm (evaluate f N a) (evaluate f N b))
  zero_mul x := by
    refine Quot.induction_on x ?_
    intro a
    change classOf (.mul .zero a) = classOf .zero
    exact classOf_eq (fun S _ f N _ => zero_mul (evaluate f N a))
  mul_zero x := by
    refine Quot.induction_on x ?_
    intro a
    change classOf (.mul a .zero) = classOf .zero
    exact classOf_eq (fun S _ f N _ => mul_zero (evaluate f N a))
  mul_assoc x y z := by
    refine Quot.induction_on₃ x y z ?_
    intro a b c
    change classOf (.mul (.mul a b) c) = classOf (.mul a (.mul b c))
    exact classOf_eq (fun S _ f N _ => mul_assoc (evaluate f N a) (evaluate f N b) (evaluate f N c))
  left_distrib x y z := by
    refine Quot.induction_on₃ x y z ?_
    intro a b c
    change classOf (.mul a (.add b c)) = classOf (.add (.mul a b) (.mul a c))
    exact classOf_eq (fun S _ f N _ => mul_add (evaluate f N a) (evaluate f N b) (evaluate f N c))
  right_distrib x y z := by
    refine Quot.induction_on₃ x y z ?_
    intro a b c
    change classOf (.mul (.add a b) c) = classOf (.add (.mul a c) (.mul b c))
    exact classOf_eq (fun S _ f N _ => add_mul (evaluate f N a) (evaluate f N b) (evaluate f N c))

private def localizationMap (family : ι → FGProjMorphism E) : R →ₙ+* Loc family where
  toFun r := classOf (.coeff r)
  map_zero' := by
    change classOf (.coeff (0 : R) : Expr family) = classOf .zero
    exact classOf_eq (fun S _ f _ _ => map_zero f)
  map_add' r s := by
    change classOf (.coeff (r + s) : Expr family) = classOf (.add (.coeff r) (.coeff s))
    exact classOf_eq (fun S _ f _ _ => map_add f r s)
  map_mul' r s := by
    change classOf (.coeff (r * s) : Expr family) = classOf (.mul (.coeff r) (.coeff s))
    exact classOf_eq (fun S _ f _ _ => map_mul f r s)

private def inverseEntry (family : ι → FGProjMorphism E) (α : ι) :
    Fin (family α).m → Fin (family α).n → Loc family :=
  fun a b => classOf (.inv α a b)

variable {S : Type u} [NonUnitalRing S]

private def evaluationHom (f : R →ₙ+* S) (N : InverseFamily family S)
    (hN : ∀ α, InverseOf f (family α) (N α)) : Loc family →ₙ+* S where
  toFun := Quot.lift (evaluate f N) (fun a b (h : SameValue a b) => h S f N hN)
  map_zero' := rfl
  map_add' x y := by
    refine Quot.induction_on₂ x y ?_
    intro a b
    rfl
  map_mul' x y := by
    refine Quot.induction_on₂ x y ?_
    intro a b
    rfl

private theorem evaluation_coeff (f : R →ₙ+* S) (N : InverseFamily family S)
    (hN : ∀ α, InverseOf f (family α) (N α)) (r : R) :
    evaluationHom f N hN (localizationMap family r) = f r :=
  rfl

private theorem evaluation_inverse (f : R →ₙ+* S) (N : InverseFamily family S)
    (hN : ∀ α, InverseOf f (family α) (N α)) (α : ι)
    (a : Fin (family α).m) (b : Fin (family α).n) :
    evaluationHom f N hN (inverseEntry family α a b) = N α a b :=
  rfl

private theorem eq_of_evaluations {x y : Loc family}
    (h : ∀ (T : Type u) [NonUnitalRing T] (f : R →ₙ+* T) (N : InverseFamily family T)
      (hN : ∀ α, InverseOf f (family α) (N α)), evaluationHom f N hN x = evaluationHom f N hN y) :
    x = y := by
  revert h
  refine Quot.induction_on₂ x y ?_
  intro a b h
  exact classOf_eq (fun T _ f N hN => h T f N hN)

private theorem localization_inverse (family : ι → FGProjMorphism E) (α : ι) :
    InverseOf (localizationMap family) (family α) (inverseEntry family α) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    apply eq_of_evaluations (family := family)
    intro T _ f N hN
    simpa only [map_sum, map_mul, evaluation_coeff, evaluation_inverse] using (hN α).left a b
  · intro a b
    apply eq_of_evaluations (family := family)
    intro T _ f N hN
    simpa only [map_sum, map_mul, evaluation_coeff, evaluation_inverse] using (hN α).right a b
  · intro b b'
    apply eq_of_evaluations (family := family)
    intro T _ f N hN
    simpa only [map_sum, map_mul, evaluation_coeff, evaluation_inverse] using (hN α).toTarget b b'
  · intro a a'
    apply eq_of_evaluations (family := family)
    intro T _ f N hN
    simpa only [map_sum, map_mul, evaluation_coeff, evaluation_inverse] using (hN α).toSource a a'

private theorem mapped_inverse (f : R →ₙ+* S) (g : Loc family →ₙ+* S)
    (hg : ∀ r, g (localizationMap family r) = f r) (α : ι) :
    InverseOf f (family α) (fun a b => g (inverseEntry family α a b)) := by
  have h := localization_inverse family α
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    simpa only [map_sum, map_mul, hg] using congrArg (fun x => g x) (h.left a b)
  · intro a b
    simpa only [map_sum, map_mul, hg] using congrArg (fun x => g x) (h.right a b)
  · intro b b'
    simpa only [map_sum, map_mul, hg] using congrArg (fun x => g x) (h.toTarget b b')
  · intro a a'
    simpa only [map_sum, map_mul, hg] using congrArg (fun x => g x) (h.toSource a a')

private theorem hom_eq_of_generators (g h : Loc family →ₙ+* S)
    (hR : ∀ r, g (localizationMap family r) = h (localizationMap family r))
    (hN : ∀ α a b, g (inverseEntry family α a b) = h (inverseEntry family α a b)) : g = h := by
  apply NonUnitalRingHom.ext
  intro x
  refine Quot.induction_on x ?_
  intro t
  change g (classOf t) = h (classOf t)
  induction t with
  | coeff r => exact hR r
  | inv α a b => exact hN α a b
  | zero =>
    change g 0 = h 0
    simp only [map_zero]
  | add a b ha hb =>
    change g (classOf a + classOf b) = h (classOf a + classOf b)
    simp only [map_add, ha, hb]
  | neg a ha =>
    change g (-classOf a) = h (-classOf a)
    simp only [map_neg, ha]
  | mul a b ha hb =>
    change g (classOf a * classOf b) = h (classOf a * classOf b)
    simp only [map_mul, ha, hb]

end Construction

section Supports

variable {A J : Type*} [NonUnitalRing A]

private def partialUnit (e : J → A) (F : Finset J) : A :=
  ∑ i ∈ F, e i

private abbrev Supported (e : J → A) (F : Finset J) (x : A) : Prop :=
  partialUnit e F * x = x ∧ x * partialUnit e F = x

private theorem partialUnit_corner {e : J → A}
    (idem : ∀ i, e i * e i = e i) (orth : ∀ i j, i ≠ j → e i * e j = 0)
    {F : Finset J} {i : J} (hi : i ∈ F) : Supported e F (e i) := by
  constructor
  · rw [partialUnit, sum_finset_mul]
    calc
      (∑ j ∈ F, e j * e i) = e i * e i :=
        Finset.sum_eq_single_of_mem i hi (fun j _ hj => orth j i hj)
      _ = e i := idem i
  · rw [partialUnit, mul_finset_sum]
    calc
      (∑ j ∈ F, e i * e j) = e i * e i :=
        Finset.sum_eq_single_of_mem i hi (fun j _ hj => orth i j (Ne.symm hj))
      _ = e i := idem i

private theorem support_mono {e : J → A}
    (idem : ∀ i, e i * e i = e i) (orth : ∀ i j, i ≠ j → e i * e j = 0)
    {F G : Finset J} (hFG : F ⊆ G) {x : A} (hx : Supported e F x) : Supported e G x := by
  have hl : partialUnit e G * partialUnit e F = partialUnit e F := by
    change partialUnit e G * (∑ i ∈ F, e i) = ∑ i ∈ F, e i
    rw [mul_finset_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (partialUnit_corner idem orth (hFG hi)).1
  have hr : partialUnit e F * partialUnit e G = partialUnit e F := by
    change (∑ i ∈ F, e i) * partialUnit e G = ∑ i ∈ F, e i
    rw [sum_finset_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (partialUnit_corner idem orth (hFG hi)).2
  constructor
  · calc
      partialUnit e G * x = partialUnit e G * (partialUnit e F * x) :=
        congrArg (fun y => partialUnit e G * y) hx.1.symm
      _ = (partialUnit e G * partialUnit e F) * x := (mul_assoc _ _ _).symm
      _ = x := by rw [hl, hx.1]
  · calc
      x * partialUnit e G = (x * partialUnit e F) * partialUnit e G :=
        congrArg (fun y => y * partialUnit e G) hx.2.symm
      _ = x * (partialUnit e F * partialUnit e G) := mul_assoc _ _ _
      _ = x := by rw [hr, hx.2]

end Supports

section Enough

variable {R : Type u} [NonUnitalRing R] {I : Type u} {E : EnoughIdempotents R I}
  {ι : Type u} (family : ι → FGProjMorphism E)

private def locIdem (i : I) : Loc family := localizationMap family (E.e i)

private theorem locIdem_idempotent (i : I) : locIdem family i * locIdem family i = locIdem family i := by
  simpa only [locIdem, map_mul] using congrArg (fun r => localizationMap family r) (E.idem i)

private theorem locIdem_orthogonal (i j : I) (h : i ≠ j) : locIdem family i * locIdem family j = 0 := by
  simpa only [locIdem, map_mul, map_zero] using congrArg (fun r => localizationMap family r) (E.orth i j h)

private theorem inverse_entry_supported (α : ι) (a : Fin (family α).m) (b : Fin (family α).n) :
    ∃ F : Finset I, Supported (locIdem family) F (inverseEntry family α a b) := by
  classical
  let i := (family α).srcIdx a
  let j := (family α).tgtIdx b
  let F : Finset I := {i, j}
  have hi : i ∈ F := Finset.mem_insert_self i {j}
  have hj : j ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hiF := partialUnit_corner (locIdem_idempotent family) (locIdem_orthogonal family) hi
  have hjF := partialUnit_corner (locIdem_idempotent family) (locIdem_orthogonal family) hj
  have hc : locIdem family i * inverseEntry family α a b = inverseEntry family α a b ∧
      inverseEntry family α a b * locIdem family j = inverseEntry family α a b :=
    inverse_corner (localization_inverse family α) a b
  refine ⟨F, ?_, ?_⟩
  · calc
      partialUnit (locIdem family) F * inverseEntry family α a b =
          partialUnit (locIdem family) F * (locIdem family i * inverseEntry family α a b) :=
        congrArg (fun x => partialUnit (locIdem family) F * x) hc.1.symm
      _ = inverseEntry family α a b := by rw [← mul_assoc, hiF.1, hc.1]
  · calc
      inverseEntry family α a b * partialUnit (locIdem family) F =
          (inverseEntry family α a b * locIdem family j) * partialUnit (locIdem family) F :=
        congrArg (fun x => x * partialUnit (locIdem family) F) hc.2.symm
      _ = inverseEntry family α a b := by rw [mul_assoc, hjF.2, hc.2]

private theorem localization_supported (x : Loc family) :
    ∃ F : Finset I, Supported (locIdem family) F x := by
  classical
  refine Quot.induction_on x ?_
  intro t
  change ∃ F : Finset I, Supported (locIdem family) F (classOf t)
  induction t with
  | coeff r =>
    change ∃ F : Finset I, Supported (locIdem family) F (localizationMap family r)
    obtain ⟨F, hl, hr⟩ := E.enough r
    refine ⟨F, ?_, ?_⟩
    · simpa only [partialUnit, locIdem, map_mul, map_sum] using
        congrArg (fun x => localizationMap family x) hl
    · simpa only [partialUnit, locIdem, map_mul, map_sum] using
        congrArg (fun x => localizationMap family x) hr
  | inv α a b => exact inverse_entry_supported family α a b
  | zero =>
    change ∃ F : Finset I, Supported (locIdem family) F 0
    exact ⟨∅, mul_zero _, zero_mul _⟩
  | add a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    have ha' := support_mono (locIdem_idempotent family) (locIdem_orthogonal family)
      (G := F ∪ G) Finset.subset_union_left hF
    have hb' := support_mono (locIdem_idempotent family) (locIdem_orthogonal family)
      (G := F ∪ G) Finset.subset_union_right hG
    change ∃ H : Finset I, Supported (locIdem family) H (classOf a + classOf b)
    exact ⟨F ∪ G, by rw [mul_add, ha'.1, hb'.1], by rw [add_mul, ha'.2, hb'.2]⟩
  | neg a ha =>
    obtain ⟨F, hF⟩ := ha
    change ∃ H : Finset I, Supported (locIdem family) H (-classOf a)
    exact ⟨F, by rw [mul_neg, hF.1], by rw [neg_mul, hF.2]⟩
  | mul a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    have ha' := support_mono (locIdem_idempotent family) (locIdem_orthogonal family)
      (G := F ∪ G) Finset.subset_union_left hF
    have hb' := support_mono (locIdem_idempotent family) (locIdem_orthogonal family)
      (G := F ∪ G) Finset.subset_union_right hG
    change ∃ H : Finset I, Supported (locIdem family) H (classOf a * classOf b)
    exact ⟨F ∪ G, by rw [← mul_assoc, ha'.1], by rw [mul_assoc, hb'.2]⟩

private def localizationEnough : EnoughIdempotents (Loc family) I where
  e := locIdem family
  idem := locIdem_idempotent family
  orth := locIdem_orthogonal family
  enough := localization_supported family

end Enough

theorem main_proof :
    ∀ {R : Type u} [NonUnitalRing R] {I : Type u}
      (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E),
      ∃ (Rloc : Type u) (_ : NonUnitalRing Rloc) (Eloc : EnoughIdempotents Rloc I)
        (lam : R →ₙ+* Rloc),
        (∀ i : I, lam (E.e i) = Eloc.e i) ∧
        (∀ α : ι, IsInvertedBy lam (Sigma_fam α)) ∧
        (∀ (S : Type u) [NonUnitalRing S] (ES : EnoughIdempotents S I)
          (φ : R →ₙ+* S),
          (∀ i : I, φ (E.e i) = ES.e i) →
          (∀ α : ι, IsInvertedBy φ (Sigma_fam α)) →
          ∃! φbar : Rloc →ₙ+* S, ∀ r : R, φbar (lam r) = φ r) := by
  intro R _ I E ι family
  refine ⟨Loc family, locRing, localizationEnough family, localizationMap family, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro α
    have h := localization_inverse family α
    exact ⟨inverseEntry family α, h.left, h.right, h.toTarget, h.toSource⟩
  · intro S _ ES φ _ hφ
    let N : InverseFamily family S := fun α => Classical.choose (hφ α)
    have hN (α : ι) : InverseOf φ (family α) (N α) := by
      obtain ⟨hl, hr, ht, hs⟩ := Classical.choose_spec (hφ α)
      exact ⟨hl, hr, ht, hs⟩
    refine ⟨evaluationHom (family := family) φ N hN, evaluation_coeff φ N hN, ?_⟩
    intro g hg
    apply hom_eq_of_generators g (evaluationHom φ N hN)
    · intro r
      exact (hg r).trans (evaluation_coeff φ N hN r).symm
    · intro α a b
      change g (inverseEntry family α a b) = N α a b
      exact inverse_unique (mapped_inverse φ g hg α) (hN α) a b

end CohnLocalizationProof

theorem OMA.solution : type_of% @OMA.S_mo_441077.main := CohnLocalizationProof.main_proof
