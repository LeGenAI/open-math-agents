import OMAStatements.S_mo_315734
import Mathlib

namespace Sol

open OMA.S_mo_315734

def toZ (x : OMA.S_mo_315734.GaussianInt) : Zsqrtd (-1) := ⟨x.re, x.im⟩

theorem toZ_inj {x y : OMA.S_mo_315734.GaussianInt} (h : toZ x = toZ y) : x = y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      have h1 : a = c := congrArg Zsqrtd.re h
      have h2 : b = d := congrArg Zsqrtd.im h
      subst h1
      subst h2
      rfl

theorem toZ_gadd (x y : OMA.S_mo_315734.GaussianInt) : toZ (gadd x y) = toZ x + toZ y := rfl

theorem toZ_gmul (x y : OMA.S_mo_315734.GaussianInt) : toZ (gmul x y) = toZ x * toZ y := by
  apply Zsqrtd.ext
  · show x.re * y.re - x.im * y.im = x.re * y.re + (-1) * x.im * y.im
    ring
  · rfl

theorem toZ_gsum (L : List OMA.S_mo_315734.GaussianInt) : toZ (gsum L) = (L.map toZ).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [gsum, List.map_cons, List.sum_cons, toZ_gadd, ih]

def consE (n : Nat) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
  Fin.consEquiv fun _ => Bool

theorem sum_allF2 : ∀ (n : Nat) (f : (Fin n → Bool) → Zsqrtd (-1)),
    ((allF2 n).map f).sum = ∑ x, f x := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [allF2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (Fintype.sum_subsingleton f _).symm
  | succ n ih =>
    intro f
    simp only [allF2, List.map_append, List.map_map, List.sum_append]
    rw [ih, ih, ← (consE n).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
    exact add_comm _ _

theorem toZ_gaussSum {n : Nat} (Q : PinMinusQuadForm n) :
    toZ (OMA.S_mo_315734.gaussSum Q) = ∑ x, toZ (powI (Q.q x)) := by
  unfold OMA.S_mo_315734.gaussSum
  rw [toZ_gsum, List.map_map]
  exact sum_allF2 n _

theorem powI_add (a b : Fin 4) : powI (z4Add a b) = gmul (powI a) (powI b) := by
  revert a b
  decide

def splitEquiv (n1 n2 : Nat) : (Fin (n1 + n2) → Bool) ≃ (Fin n1 → Bool) × (Fin n2 → Bool) where
  toFun x := (projLeft x, projRight x)
  invFun p := Fin.append p.1 p.2
  left_inv x := Fin.append_castAdd_natAdd (f := x)
  right_inv p := Prod.ext (funext fun i => Fin.append_left p.1 p.2 i)
    (funext fun j => Fin.append_right p.1 p.2 j)

theorem gaussSum_directSum {n1 n2 : Nat} (Q1 : PinMinusQuadForm n1) (Q2 : PinMinusQuadForm n2) :
    OMA.S_mo_315734.gaussSum (quadDirectSum Q1 Q2) =
      gmul (OMA.S_mo_315734.gaussSum Q1) (OMA.S_mo_315734.gaussSum Q2) := by
  apply toZ_inj
  rw [toZ_gmul, toZ_gaussSum, toZ_gaussSum, toZ_gaussSum]
  calc ∑ x, toZ (powI ((quadDirectSum Q1 Q2).q x))
      = ∑ p : (Fin n1 → Bool) × (Fin n2 → Bool),
          toZ (powI (Q1.q p.1)) * toZ (powI (Q2.q p.2)) := by
        refine Fintype.sum_equiv (splitEquiv n1 n2) _ _ (fun x => ?_)
        show toZ (powI (z4Add (Q1.q (projLeft x)) (Q2.q (projRight x)))) =
          toZ (powI (Q1.q (projLeft x))) * toZ (powI (Q2.q (projRight x)))
        rw [powI_add, toZ_gmul]
    _ = ∑ a, ∑ b, toZ (powI (Q1.q a)) * toZ (powI (Q2.q b)) := Fintype.sum_prod_type _
    _ = (∑ a, toZ (powI (Q1.q a))) * ∑ b, toZ (powI (Q2.q b)) :=
        (Fintype.sum_mul_sum _ _).symm

theorem g_rp2Plus : OMA.S_mo_315734.gaussSum rp2Plus = ⟨1, 1⟩ := by decide +kernel

theorem g_rp2Minus : OMA.S_mo_315734.gaussSum rp2Minus = ⟨1, -1⟩ := by decide +kernel

theorem g_klein : OMA.S_mo_315734.gaussSum kleinPlus = ⟨0, 2⟩ := by decide +kernel

theorem g_torus : OMA.S_mo_315734.gaussSum torusArf1 = ⟨-2, 0⟩ := by decide +kernel

theorem g_pow : gpow (OMA.S_mo_315734.gaussSum rp2Plus) 8 = ⟨16, 0⟩ := by decide +kernel

theorem wu_rp2 : IsWuVector rp2Plus (fun _ => true) := by
  intro x
  show (true && x ⟨0, by decide⟩) = (x ⟨0, by decide⟩ && x ⟨0, by decide⟩)
  cases x ⟨0, by decide⟩ <;> rfl

theorem wu_klein : IsWuVector kleinPlus (fun _ => true) := by
  intro x
  show xor (true && x ⟨0, by decide⟩) (true && x ⟨1, by decide⟩) =
    xor (x ⟨0, by decide⟩ && x ⟨0, by decide⟩) (x ⟨1, by decide⟩ && x ⟨1, by decide⟩)
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl

theorem wu_torus : IsWuVector torusArf1 (fun _ => false) := by
  intro x
  show xor (false && x ⟨1, by decide⟩) (false && x ⟨0, by decide⟩) =
    xor (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) (x ⟨1, by decide⟩ && x ⟨0, by decide⟩)
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl

theorem p2a : ¬ ∃ a : Fin 4, z4Group.mul a a = z4Group.one ∧ z4ToZ2.toFun a = ⟨1, by decide⟩ := by
  decide

theorem p2b : ∃ a b : Fin 4,
    z4Group.mul (z4Group.mul a b) (z4Group.inv a) = z4Group.inv b ∧
      z4ToZ2.toFun a = ⟨1, by decide⟩ ∧ z4ToZ2.toFun b = ⟨0, by decide⟩ :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide⟩

theorem p2c : ∀ k : Fin 8, (∀ m : Fin 8, 2 ∣ m.val → abkCharTrivialOn k m) ↔ 4 ∣ k.val := by
  unfold OMA.S_mo_315734.abkCharTrivialOn
  decide

theorem p3a : ∀ (G : Type) (gG : GroupData G) (pi : SurjGroupHom gG z2Group),
    ∃ a b : G, gG.mul (gG.mul a b) (gG.inv a) = gG.inv b ∧
      pi.toFun a = ⟨1, by decide⟩ ∧ pi.toFun b = ⟨0, by decide⟩ := by
  intro G gG pi
  obtain ⟨a, ha⟩ := pi.surjective ⟨1, by decide⟩
  refine ⟨a, gG.one, ?_, ha, ?_⟩
  · rw [gG.mul_one, gG.mul_right_inv]
    have h := gG.mul_left_inv gG.one
    rw [gG.mul_one] at h
    exact h.symm
  · have h := pi.map_mul gG.one gG.one
    rw [gG.one_mul] at h
    revert h
    generalize pi.toFun gG.one = t
    revert t
    decide

theorem p3b : ∀ (H : Fin 8 → Prop), H ⟨2, by decide⟩ →
    (∀ m : Fin 8, H m → 2 ∣ m.val) →
    ∀ k : Fin 8, (∀ m : Fin 8, H m → abkCharTrivialOn k m) ↔ 4 ∣ k.val := by
  intro H h2 hev k
  have key : ∀ a b : Fin 8, 4 ∣ a.val → 2 ∣ b.val → 8 ∣ a.val * b.val := by decide
  constructor
  · intro h
    have h' : 8 ∣ k.val * 2 := h ⟨2, by decide⟩ h2
    omega
  · intro hk m hm
    exact key k m hk (hev m hm)

theorem p3c : ¬ abkCharTrivialOn ⟨2, by decide⟩ ⟨2, by decide⟩ := by
  unfold OMA.S_mo_315734.abkCharTrivialOn
  decide

theorem p3d : ¬ abkCharTrivialOn ⟨6, by decide⟩ ⟨2, by decide⟩ := by
  unfold OMA.S_mo_315734.abkCharTrivialOn
  decide

theorem p4 : ∀ k : Fin 8, (∀ m : Fin 8, 4 ∣ m.val → abkCharTrivialOn k m) ↔ 2 ∣ k.val := by
  unfold OMA.S_mo_315734.abkCharTrivialOn
  decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_315734.main :=
  ⟨⟨fun Q1 Q2 => Sol.gaussSum_directSum Q1 Q2, Sol.g_rp2Plus, Sol.g_rp2Minus, Sol.g_klein,
      Sol.g_torus, Sol.g_pow, ⟨fun _ => true, Sol.wu_rp2, rfl⟩,
      ⟨fun _ => true, Sol.wu_klein, rfl⟩, ⟨fun _ => false, Sol.wu_torus, fun _ => rfl, rfl⟩⟩,
    ⟨Sol.p2a, Sol.p2b, Sol.p2c⟩, ⟨Sol.p3a, Sol.p3b, Sol.p3c, Sol.p3d⟩, Sol.p4⟩
