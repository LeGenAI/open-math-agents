import OMAStatements.S_mo_260531
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Pairing

namespace Sol

open OMA.S_mo_260531

/-! Homotopy congruence helpers -/

theorem htpy_of_eq (C : CStarHomotopyCat) {A B : C.Obj} {f g : C.Hom A B} (h : f = g) :
    C.Homotopy f g := by
  subst h
  exact C.homotopy_refl f

theorem htpy_compL (C : CStarHomotopyCat) {A B D : C.Obj} {f₁ f₂ : C.Hom A B} (g : C.Hom B D)
    (h : C.Homotopy f₁ f₂) : C.Homotopy (C.comp f₁ g) (C.comp f₂ g) :=
  C.homotopy_comp h (C.homotopy_refl g)

theorem htpy_compR (C : CStarHomotopyCat) {A B D : C.Obj} (f : C.Hom A B) {g₁ g₂ : C.Hom B D}
    (h : C.Homotopy g₁ g₂) : C.Homotopy (C.comp f g₁) (C.comp f g₂) :=
  C.homotopy_comp (C.homotopy_refl f) h

/-! Tensor bookkeeping -/

theorem tm_compL (C : CStarHomotopyCat) {A₁ A₂ A₃ : C.Obj} (Y : C.Obj) (f₁ : C.Hom A₁ A₂)
    (f₂ : C.Hom A₂ A₃) :
    C.tensorMap (C.comp f₁ f₂) (C.id Y) =
      C.comp (C.tensorMap f₁ (C.id Y)) (C.tensorMap f₂ (C.id Y)) := by
  rw [← C.tensorMap_comp, C.id_comp]

theorem tm_compR (C : CStarHomotopyCat) {B₁ B₂ B₃ : C.Obj} (Y : C.Obj) (g₁ : C.Hom B₁ B₂)
    (g₂ : C.Hom B₂ B₃) :
    C.tensorMap (C.id Y) (C.comp g₁ g₂) =
      C.comp (C.tensorMap (C.id Y) g₁) (C.tensorMap (C.id Y) g₂) := by
  rw [← C.tensorMap_comp, C.id_comp]

theorem tm_swap (C : CStarHomotopyCat) {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) :
    C.comp (C.tensorMap f (C.id X)) (C.tensorMap (C.id B) g) =
      C.comp (C.tensorMap (C.id A) g) (C.tensorMap f (C.id Y)) := by
  rw [← C.tensorMap_comp, ← C.tensorMap_comp]
  simp only [C.comp_id, C.id_comp]

/-! Part 1: every isometry acts trivially up to homotopy -/

theorem ad_htpy (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier) :
    C.Homotopy (S.ad v) (C.id S.K) := by
  have h1 : C.Homotopy (S.ad S.isom.w2) (C.id S.K) :=
    C.homotopy_trans (C.homotopy_symm (S.ad_homotopy_of_orth _ _ S.isom.w1_orth_w2))
      S.ad_w1_homotopy_id
  have h2 : C.Homotopy (S.ad (S.isom.mul S.isom.w2 v)) (C.id S.K) :=
    C.homotopy_trans
      (C.homotopy_symm (S.ad_homotopy_of_orth _ _
        (S.isom.orth_mul_right S.isom.w1 S.isom.w2 v S.isom.w1_orth_w2)))
      S.ad_w1_homotopy_id
  rw [S.ad_mul] at h2
  have h3 : C.Homotopy (C.comp (S.ad v) (S.ad S.isom.w2)) (S.ad v) := by
    have h4 := C.homotopy_comp (C.homotopy_refl (S.ad v)) h1
    rwa [C.comp_id] at h4
  exact C.homotopy_trans (C.homotopy_symm h3) h2

/-! The corner computation -/

theorem phi_theta (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) :
    C.comp (C.tensorMap E.phi (C.id S.K)) E.theta = C.comp (C.lunit S.K) (S.ad E.cornerIsom) := by
  rw [← E.corner_eq_ad, ← C.comp_assoc, C.lunit_inv, C.id_comp]

theorem corner_eq (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) (X : C.Obj) :
    C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)) (C.id S.K))
        (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)) =
      C.tensorMap (C.id X) (S.ad E.cornerIsom) := by
  rw [tm_compL, C.comp_assoc,
    ← C.comp_assoc (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K)),
    C.assoc_nat, C.comp_assoc (C.assoc X C.unit S.K), ← tm_compR, phi_theta C S KH E, tm_compR,
    ← C.comp_assoc (C.assoc X C.unit S.K), C.triangle, ← C.comp_assoc, ← tm_compL, C.inv_runit,
    C.tensorMap_id, C.id_comp]

theorem corner_htpy (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) (X : C.Obj) :
    C.Homotopy
      (C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)) (C.id S.K))
        (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)))
      (C.id (C.tensor X S.K)) := by
  rw [corner_eq C S KH E X]
  have h := C.tensorMap_homotopy (C.homotopy_refl (C.id X)) (ad_htpy C S E.cornerIsom)
  rwa [C.tensorMap_id] at h

/-! Part 2: sufficiency in right tensor form -/

theorem right_suff (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (beta : C.Hom B (C.tensor A KH))
    (h1 : C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) :
    IsStableHomotopyEquiv C S.K alpha := by
  refine ⟨C.comp (C.tensorMap beta (C.id S.K))
    (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)), ?_, ?_⟩
  · have e : C.comp (C.tensorMap alpha (C.id S.K)) (C.comp (C.tensorMap beta (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta))) =
        C.comp (C.tensorMap (C.comp alpha beta) (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)) := by
      rw [← C.comp_assoc, ← tm_compL]
    rw [e]
    exact C.homotopy_trans
      (htpy_compL C _ (C.tensorMap_homotopy h1 (C.homotopy_refl (C.id S.K))))
      (corner_htpy C S KH E A)
  · have e : C.comp (C.comp (C.tensorMap beta (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)))
          (C.tensorMap alpha (C.id S.K)) =
        C.comp (C.tensorMap (C.comp beta (C.tensorMap alpha (C.id KH))) (C.id S.K))
          (C.comp (C.assoc B KH S.K) (C.tensorMap (C.id B) E.theta)) := by
      rw [C.comp_assoc, C.comp_assoc, ← tm_swap C alpha E.theta, ← C.tensorMap_id KH S.K,
        ← C.comp_assoc (C.assoc A KH S.K), ← C.assoc_nat, C.comp_assoc,
        ← C.comp_assoc (C.tensorMap beta (C.id S.K)), ← tm_compL]
    rw [e]
    exact C.homotopy_trans
      (htpy_compL C _ (C.tensorMap_homotopy h2 (C.homotopy_refl (C.id S.K))))
      (corner_htpy C S KH E B)

/-! Unitors and the braiding -/

theorem lunitInv_braid (C : CStarHomotopyCat) (A : C.Obj) :
    C.comp (C.lunitInv A) (C.braid C.unit A) = C.runitInv A := by
  have h1 : C.comp (C.runit A) (C.comp (C.lunitInv A) (C.braid C.unit A)) =
      C.id (C.tensor A C.unit) := by
    rw [← C.lunit_braid A, C.comp_assoc, ← C.comp_assoc (C.lunit A), C.lunit_inv, C.id_comp,
      C.braid_inv]
  calc C.comp (C.lunitInv A) (C.braid C.unit A)
      = C.comp (C.comp (C.runitInv A) (C.runit A))
          (C.comp (C.lunitInv A) (C.braid C.unit A)) := by
        rw [C.inv_runit, C.id_comp]
    _ = C.runitInv A := by rw [C.comp_assoc, h1, C.comp_id]

theorem runitInv_braid (C : CStarHomotopyCat) (A : C.Obj) :
    C.comp (C.runitInv A) (C.braid A C.unit) = C.lunitInv A := by
  have h1 : C.comp (C.comp (C.runitInv A) (C.braid A C.unit)) (C.lunit A) = C.id A := by
    rw [C.comp_assoc, C.lunit_braid, C.inv_runit]
  calc C.comp (C.runitInv A) (C.braid A C.unit)
      = C.comp (C.comp (C.runitInv A) (C.braid A C.unit))
          (C.comp (C.lunit A) (C.lunitInv A)) := by
        rw [C.lunit_inv, C.comp_id]
    _ = C.lunitInv A := by rw [← C.comp_assoc, h1, C.id_comp]

theorem runitInv_nat (C : CStarHomotopyCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp f (C.runitInv B) = C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) := by
  calc C.comp f (C.runitInv B)
      = C.comp (C.comp (C.runitInv A) (C.runit A)) (C.comp f (C.runitInv B)) := by
        rw [C.inv_runit, C.id_comp]
    _ = C.comp (C.runitInv A)
          (C.comp (C.comp (C.tensorMap f (C.id C.unit)) (C.runit B)) (C.runitInv B)) := by
        rw [C.runit_nat, C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) := by
        rw [C.comp_assoc, C.runit_inv, C.comp_id]

/-! Converting between the left and right tensor forms -/

theorem left_to_right (C : CStarHomotopyCat) {KH : C.Obj} (phi : C.Hom C.unit KH)
    {A B : C.Obj} (alpha : C.Hom A B) (beta : C.Hom B (C.tensor KH A))
    (h1 : C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap phi (C.id A))))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap (C.id KH) alpha))
      (C.comp (C.lunitInv B) (C.tensorMap phi (C.id B)))) :
    C.Homotopy (C.comp alpha (C.comp beta (C.braid KH A)))
        (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi)) ∧
      C.Homotopy (C.comp (C.comp beta (C.braid KH A)) (C.tensorMap alpha (C.id KH)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi)) := by
  have e1 : ∀ X : C.Obj,
      C.comp (C.comp (C.lunitInv X) (C.tensorMap phi (C.id X))) (C.braid KH X) =
        C.comp (C.runitInv X) (C.tensorMap (C.id X) phi) := by
    intro X
    rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, lunitInv_braid]
  constructor
  · rw [← C.comp_assoc]
    exact C.homotopy_trans (htpy_compL C _ h1) (htpy_of_eq C (e1 A))
  · have e2 : C.comp (C.comp beta (C.braid KH A)) (C.tensorMap alpha (C.id KH)) =
        C.comp (C.comp beta (C.tensorMap (C.id KH) alpha)) (C.braid KH B) := by
      rw [C.comp_assoc, C.comp_assoc, C.braid_nat]
    rw [e2]
    exact C.homotopy_trans (htpy_compL C _ h2) (htpy_of_eq C (e1 B))

theorem right_to_left (C : CStarHomotopyCat) {KH : C.Obj} (phi : C.Hom C.unit KH)
    {A B : C.Obj} (alpha : C.Hom A B) (beta : C.Hom B (C.tensor A KH))
    (h1 : C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi)))
    (h2 : C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi))) :
    C.Homotopy (C.comp alpha (C.comp beta (C.braid A KH)))
        (C.comp (C.lunitInv A) (C.tensorMap phi (C.id A))) ∧
      C.Homotopy (C.comp (C.comp beta (C.braid A KH)) (C.tensorMap (C.id KH) alpha))
        (C.comp (C.lunitInv B) (C.tensorMap phi (C.id B))) := by
  have e1 : ∀ X : C.Obj,
      C.comp (C.comp (C.runitInv X) (C.tensorMap (C.id X) phi)) (C.braid X KH) =
        C.comp (C.lunitInv X) (C.tensorMap phi (C.id X)) := by
    intro X
    rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, runitInv_braid]
  constructor
  · rw [← C.comp_assoc]
    exact C.homotopy_trans (htpy_compL C _ h1) (htpy_of_eq C (e1 A))
  · have e2 : C.comp (C.comp beta (C.braid A KH)) (C.tensorMap (C.id KH) alpha) =
        C.comp (C.comp beta (C.tensorMap alpha (C.id KH))) (C.braid B KH) := by
      rw [C.comp_assoc, C.comp_assoc, C.braid_nat]
    rw [e2]
    exact C.homotopy_trans (htpy_compL C _ h2) (htpy_of_eq C (e1 B))

/-! Part 4: necessity when `K(H) = K` -/

theorem right_nec (C : CStarHomotopyCat) (S : CompactStabilization C) (phi : C.Hom C.unit S.K)
    {A B : C.Obj} (alpha : C.Hom A B) (h : IsStableHomotopyEquiv C S.K alpha) :
    ∃ beta : C.Hom B (C.tensor A S.K),
      C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) phi)) ∧
      C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) phi)) := by
  obtain ⟨gamma, hg1, hg2⟩ := h
  refine ⟨C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) phi) gamma), ?_, ?_⟩
  · have e : C.comp alpha (C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) phi) gamma)) =
        C.comp (C.runitInv A) (C.comp (C.tensorMap (C.id A) phi)
          (C.comp (C.tensorMap alpha (C.id S.K)) gamma)) := by
      rw [← C.comp_assoc alpha, runitInv_nat, C.comp_assoc,
        ← C.comp_assoc (C.tensorMap alpha (C.id C.unit)), tm_swap, C.comp_assoc]
    rw [e]
    refine C.homotopy_trans (htpy_compR C _ (htpy_compR C _ hg1)) (htpy_of_eq C ?_)
    rw [C.comp_id]
  · have e : C.comp (C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) phi) gamma))
          (C.tensorMap alpha (C.id S.K)) =
        C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) phi)
          (C.comp gamma (C.tensorMap alpha (C.id S.K)))) := by
      rw [C.comp_assoc, C.comp_assoc]
    rw [e]
    refine C.homotopy_trans (htpy_compR C _ (htpy_compR C _ hg2)) (htpy_of_eq C ?_)
    rw [C.comp_id]

/-! Part 5: a non-trivial model and explicit bijections -/

/-- One object, morphisms `Nat` under addition, homotopy is equality. -/
def trivCat : CStarHomotopyCat where
  Obj := Unit
  Hom := fun _ _ => Nat
  id := fun _ => (0 : Nat)
  comp := fun f g => Nat.add f g
  id_comp := fun f => Nat.zero_add f
  comp_id := fun f => Nat.add_zero f
  comp_assoc := fun f g h => Nat.add_assoc f g h
  Homotopy := fun f g => f = g
  homotopy_refl := fun _ => rfl
  homotopy_symm := fun h => Eq.symm h
  homotopy_trans := fun h₁ h₂ => Eq.trans h₁ h₂
  homotopy_comp := fun h₁ h₂ => congr (congrArg Nat.add h₁) h₂
  tensor := fun _ _ => ()
  unit := ()
  tensorMap := fun f g => Nat.add f g
  tensorMap_id := fun _ _ => rfl
  tensorMap_comp := fun f₁ f₂ g₁ g₂ => Nat.add_add_add_comm f₁ f₂ g₁ g₂
  tensorMap_homotopy := fun h₁ h₂ => congr (congrArg Nat.add h₁) h₂
  assoc := fun _ _ _ => (0 : Nat)
  assoc_nat := fun f g h => (Nat.add_assoc f g h).trans (Nat.zero_add _).symm
  lunit := fun _ => (0 : Nat)
  lunitInv := fun _ => (0 : Nat)
  lunit_inv := fun _ => rfl
  inv_lunit := fun _ => rfl
  lunit_nat := fun _ => Nat.add_zero _
  runit := fun _ => (0 : Nat)
  runitInv := fun _ => (0 : Nat)
  runit_inv := fun _ => rfl
  inv_runit := fun _ => rfl
  runit_nat := fun f => (Nat.zero_add f).symm
  triangle := fun _ _ => rfl
  braid := fun _ _ => (0 : Nat)
  braid_inv := fun _ _ => rfl
  braid_nat := fun f g => (Nat.add_comm f g).trans (Nat.zero_add _).symm
  lunit_braid := fun _ => rfl

def trivIsom : IsometryMonoid where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  Orthogonal := fun _ _ => True
  orth_mul_right := fun _ _ _ _ => trivial
  w1 := ()
  w2 := ()
  w1_orth_w2 := trivial

def trivStab : CompactStabilization trivCat where
  K := ()
  isom := trivIsom
  ad := fun _ => (0 : Nat)
  ad_one := rfl
  ad_mul := fun _ _ => rfl
  ad_homotopy_of_orth := fun _ _ _ => rfl
  ad_w1_homotopy_id := rfl

def trivCorner : CornerEmbeddingData trivCat trivStab trivStab.K where
  phi := (0 : Nat)
  theta := (0 : Nat)
  thetaInv := (0 : Nat)
  theta_inv := rfl
  inv_theta := rfl
  cornerIsom := ()
  corner_eq_ad := rfl

def evenInj : NatInj :=
  ⟨fun n => 2 * n, fun m n h => by
    have h' : 2 * m = 2 * n := h
    omega⟩

def oddInj : NatInj :=
  ⟨fun n => 2 * n + 1, fun m n h => by
    have h' : 2 * m + 1 = 2 * n + 1 := h
    omega⟩

def bijOfEquiv {α β : Type} (e : α ≃ β) : TypeBij α β :=
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

theorem part5 :
    (∃ (C : CStarHomotopyCat) (S : CompactStabilization C),
        Nonempty (CornerEmbeddingData C S S.K) ∧
        ∃ (A B : C.Obj) (f g : C.Hom A B), ¬ C.Homotopy f g) ∧
     (∃ w1 w2 : NatInj, ∀ m n : Nat, w1.fn m ≠ w2.fn n) ∧
     (∀ d : Nat, 1 ≤ d → Nonempty (TypeBij (Fin d × Nat) Nat)) ∧
     Nonempty (TypeBij (Nat × Nat) Nat) := by
  refine ⟨⟨trivCat, trivStab, ⟨trivCorner⟩, (), (), (0 : Nat), (1 : Nat), ?_⟩,
    ⟨evenInj, oddInj, ?_⟩, ?_, ⟨bijOfEquiv Nat.pairEquiv⟩⟩
  · intro h
    have h' : (0 : Nat) = 1 := h
    exact Nat.zero_ne_one h'
  · intro m n
    show 2 * m ≠ 2 * n + 1
    omega
  · intro d hd
    haveI : NeZero d := ⟨by omega⟩
    exact ⟨bijOfEquiv ((Equiv.prodComm (Fin d) Nat).trans (Nat.divModEquiv d).symm)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  refine ⟨fun C S v => Sol.ad_htpy C S v, ?_, ?_, ?_, Sol.part5⟩
  · rintro C S KH E A B alpha ⟨beta, h1, h2⟩
    exact Sol.right_suff C S KH E alpha beta h1 h2
  · rintro C S KH E A B alpha ⟨beta, h1, h2⟩
    obtain ⟨r1, r2⟩ := Sol.left_to_right C E.phi alpha beta h1 h2
    exact Sol.right_suff C S KH E alpha _ r1 r2
  · intro C S E A B alpha
    refine ⟨⟨Sol.right_nec C S E.phi alpha, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨beta, h1, h2⟩
      exact Sol.right_suff C S S.K E alpha beta h1 h2
    · intro h
      obtain ⟨beta, h1, h2⟩ := Sol.right_nec C S E.phi alpha h
      exact ⟨_, Sol.right_to_left C E.phi alpha beta h1 h2⟩
    · rintro ⟨beta, h1, h2⟩
      obtain ⟨r1, r2⟩ := Sol.left_to_right C E.phi alpha beta h1 h2
      exact Sol.right_suff C S S.K E alpha _ r1 r2
