import OMAStatements.S_mo_379448
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

open OMA.S_mo_379448

namespace Sol

/-! The additive group of an `R[G]`-module, as a Mathlib structure. -/

instance maddI {R : CommRingR} {G : FinGroup} (M : RGMod R G) : Add M.carrier := ⟨M.add⟩

instance mzeroI {R : CommRingR} {G : FinGroup} (M : RGMod R G) : Zero M.carrier := ⟨M.zero⟩

instance mnegI {R : CommRingR} {G : FinGroup} (M : RGMod R G) : Neg M.carrier := ⟨M.neg⟩

instance acg {R : CommRingR} {G : FinGroup} (M : RGMod R G) : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
  neg_add_cancel := fun x => (M.add_comm (M.neg x) x).trans (M.add_neg x)
  add_comm := M.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

section General

/-! Additive maps between additive groups. -/

theorem ahom_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A → B)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) : φ 0 = 0 := by
  have h0 := hφ 0 0
  rw [add_zero] at h0
  have h1 : φ 0 + φ 0 = φ 0 + 0 := by rw [add_zero]; exact h0.symm
  exact add_left_cancel h1

theorem ahom_neg {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A → B)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) (x : A) : φ (-x) = -φ x := by
  have h1 := hφ x (-x)
  rw [add_neg_cancel, ahom_zero φ hφ] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem lsum_hom {ι A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A → B)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) (l : List ι) (F : ι → A) :
    (l.map (fun i => φ (F i))).sum = φ (l.map F).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (ahom_zero φ hφ).symm
  | cons a l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, hφ]

theorem lsum_zero {ι A : Type*} [AddCommGroup A] (l : List ι) :
    (l.map (fun _ => (0 : A))).sum = 0 := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

end General

section Group

variable {G : FinGroup}

theorem gmul_inj (a : G.carrier) : Function.Injective (G.mul a) := by
  intro x y h
  have h2 := congrArg (G.mul (G.inv a)) h
  simp only [← G.mul_assoc, G.inv_mul, G.one_mul] at h2
  exact h2

theorem gperm (a : G.carrier) : List.Perm (G.elems.map (G.mul a)) G.elems := by
  rw [List.perm_ext_iff_of_nodup (List.Nodup.map (gmul_inj a) G.nodup_elems) G.nodup_elems]
  intro y
  constructor
  · intro _
    exact G.mem_elems y
  · intro _
    rw [List.mem_map]
    exact ⟨G.mul (G.inv a) y, G.mem_elems _, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩

theorem gsum_left {A : Type*} [AddCommGroup A] (F : G.carrier → A) (a : G.carrier) :
    (G.elems.map (fun x => F (G.mul a x))).sum = (G.elems.map F).sum := by
  have h : G.elems.map (fun x => F (G.mul a x)) = (G.elems.map (G.mul a)).map F := by
    rw [List.map_map]
    try rfl
  rw [h]
  exact ((gperm a).map F).sum_eq

/-! Face maps against `snocG`. -/

theorem snoc_zero {s : ℕ} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    snocG g x ⟨0, by omega⟩ = g ⟨0, by omega⟩ := by
  show (if h : (0 : ℕ) < s + 1 then g ⟨0, h⟩ else x) = g ⟨0, by omega⟩
  exact dif_pos (Nat.succ_pos s)

theorem face0_snoc {s : ℕ} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    face0 (snocG g x) = snocG (face0 g) x := by
  funext j
  simp only [face0, snocG]
  (try split_ifs) <;> first | rfl | (exfalso; omega)

theorem faceLast_snoc {s : ℕ} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    faceLast (snocG g x) = g := by
  funext j
  show (if h : j.val < s + 1 then g ⟨j.val, h⟩ else x) = g j
  exact dif_pos j.isLt

theorem faceMid_snoc {s : ℕ} (k : ℕ) (hk : k < s) (g : Fin (s + 1) → G.carrier)
    (x : G.carrier) : faceMid (k + 1) (snocG g x) = snocG (faceMid (k + 1) g) x := by
  funext j
  simp only [faceMid, snocG]
  (try split_ifs) <;> first | rfl | (exfalso; omega)

theorem faceMid_last {s : ℕ} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    faceMid (s + 1) (snocG g x) = snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x) := by
  funext j
  rcases Nat.lt_or_ge j.val s with hj | hj
  · simp only [faceMid, snocG, faceLast]
    (try split_ifs) <;> first | rfl | (exfalso; omega)
  · have hjs : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (show j.val = s by have := j.isLt; omega)
    subst hjs
    simp only [faceMid, snocG, faceLast]
    (try split_ifs) <;> first | rfl | (exfalso; omega)

end Group

section Module

variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

theorem madd_eq (x y : M.carrier) : M.add x y = x + y := rfl

theorem mzero_eq : M.zero = (0 : M.carrier) := rfl

theorem mneg_eq (x : M.carrier) : M.neg x = -x := rfl

theorem msub_eq (x y : M.carrier) : M.sub x y = x - y := (sub_eq_add_neg x y).symm

theorem msmul_add (r : R.carrier) (x y : M.carrier) :
    M.smul r (x + y) = M.smul r x + M.smul r y := M.smul_add r x y

theorem mact_add (g : G.carrier) (x y : M.carrier) :
    M.act g (x + y) = M.act g x + M.act g y := M.act_add g x y

theorem msmul_neg (r : R.carrier) (x : M.carrier) : M.smul r (-x) = -M.smul r x :=
  ahom_neg (M.smul r) (msmul_add M r) x

theorem msmul_zero (x : M.carrier) : M.smul R.zero x = 0 := by
  have h := M.add_smul R.zero R.zero x
  rw [R.zero_add, madd_eq] at h
  have h1 : M.smul R.zero x + M.smul R.zero x = M.smul R.zero x + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h1

theorem modSum_eq (l : List M.carrier) : modSum M l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show M.add a (modSum M l) = (a :: l).sum
    rw [ih, List.sum_cons, madd_eq]

theorem sumOverG_eq (F : G.carrier → M.carrier) : sumOverG M F = (G.elems.map F).sum :=
  modSum_eq M (G.elems.map F)

theorem gsum_const (c : M.carrier) (l : List G.carrier) :
    (l.map (fun _ => c)).sum = M.smul (R.ofNat l.length) c := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil]
    exact (msmul_zero M c).symm
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    show _ = M.smul (R.add (R.ofNat l.length) R.one) c
    rw [M.add_smul, M.one_smul, madd_eq, add_comm]

/-! Signs. -/

theorem alt_eq (i : ℕ) (x : M.carrier) : altSign M i x = if i % 2 = 0 then x else -x := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h' : (i % 2 == 0) = true := by simp [h]
    exact (if_pos h').trans (if_pos h).symm
  · have h' : ¬ ((i % 2 == 0) = true) := by simp [h]
    exact (if_neg h').trans ((mneg_eq M x).trans (if_neg h).symm)

theorem alt_succ (i : ℕ) (x : M.carrier) : altSign M (i + 1) x = -altSign M i x := by
  rw [alt_eq, alt_eq]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h' : ¬ ((i + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h']
  · have h' : (i + 1) % 2 = 0 := by omega
    have h'' : ¬ (i % 2 = 0) := by omega
    rw [if_pos h', if_neg h'', neg_neg]

theorem alt_zi (x : M.carrier) : altSign M 0 x = x := by
  rw [alt_eq, if_pos (Nat.zero_mod 2)]

theorem alt_one (x : M.carrier) : altSign M 1 x = -x := by
  show altSign M (0 + 1) x = -x
  rw [alt_succ, alt_zi]

theorem alt_two (x : M.carrier) : altSign M 2 x = x := by
  show altSign M (0 + 1 + 1) x = x
  rw [alt_succ, alt_succ, alt_zi, neg_neg]

theorem alt_alt (i : ℕ) (x : M.carrier) : altSign M i (altSign M i x) = x := by
  rw [alt_eq, alt_eq]
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, neg_neg]

theorem alt_add (i : ℕ) (x y : M.carrier) :
    altSign M i (x + y) = altSign M i x + altSign M i y := by
  rw [alt_eq, alt_eq, alt_eq]
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]
    abel

theorem alt_neg (i : ℕ) (x : M.carrier) : altSign M i (-x) = -altSign M i x := by
  rw [alt_eq, alt_eq]
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem alt_val0 (i : ℕ) : altSign M i (0 : M.carrier) = 0 := by
  rw [alt_eq]
  by_cases h : i % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h, neg_zero]

theorem alt_hom (φ : M.carrier → M.carrier) (hφ : ∀ x y, φ (x + y) = φ x + φ y) (i : ℕ)
    (x : M.carrier) : φ (altSign M i x) = altSign M i (φ x) := by
  rw [alt_eq, alt_eq]
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, ahom_neg φ hφ]

theorem smul_alt (r : R.carrier) (i : ℕ) (x : M.carrier) :
    M.smul r (altSign M i x) = altSign M i (M.smul r x) :=
  alt_hom M (M.smul r) (msmul_add M r) i x

/-! The middle coboundary terms. -/

theorem mid_hom (φ : M.carrier → M.carrier) (hφ : ∀ x y, φ (x + y) = φ x + φ y)
    (s : ℕ) (c : (Fin s → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) (k : ℕ) :
    coboundaryMid M s (fun t => φ (c t)) g k = φ (coboundaryMid M s c g k) := by
  induction k with
  | zero => exact (ahom_zero φ hφ).symm
  | succ k ih =>
    show coboundaryMid M s (fun t => φ (c t)) g k + altSign M (k + 1) (φ (c (faceMid (k + 1) g))) =
      φ (coboundaryMid M s c g k + altSign M (k + 1) (c (faceMid (k + 1) g)))
    rw [ih, hφ, alt_hom M φ hφ]

/-- Fibre sums `t ↦ ∑_x f (t, x)`. -/
def avgSum {s : ℕ} (f : (Fin (s + 1) → G.carrier) → M.carrier) (t : Fin s → G.carrier) :
    M.carrier :=
  (G.elems.map (fun x => f (snocG t x))).sum

theorem avg_eq {s : ℕ} (f : (Fin (s + 1) → G.carrier) → M.carrier) (t : Fin s → G.carrier) :
    avgHomotopy M s f t = altSign M (s + 1) (avgSum M f t) := by
  show altSign M (s + 1) (modSum M (G.elems.map (fun x => f (snocG t x)))) = _
  rw [modSum_eq]
  rfl

theorem mid_sum (s : ℕ) (f : (Fin (s + 1) → G.carrier) → M.carrier)
    (g : Fin (s + 1) → G.carrier) : ∀ k, k ≤ s →
    (G.elems.map (fun x => coboundaryMid M (s + 1) f (snocG g x) k)).sum =
      coboundaryMid M s (avgSum M f) g k := by
  intro k
  induction k with
  | zero => intro _; exact lsum_zero G.elems
  | succ k ih =>
    intro hk
    show (G.elems.map (fun x => coboundaryMid M (s + 1) f (snocG g x) k +
        altSign M (k + 1) (f (faceMid (k + 1) (snocG g x))))).sum =
      coboundaryMid M s (avgSum M f) g k + altSign M (k + 1) (avgSum M f (faceMid (k + 1) g))
    rw [List.sum_map_add, ih (by omega)]
    congr 1
    simp only [faceMid_snoc k (by omega) g]
    exact lsum_hom (altSign M (k + 1)) (alt_add M (k + 1)) G.elems
      (fun x => f (snocG (faceMid (k + 1) g) x))

/-! The homotopy identity `d h + h d = |G|`. -/

theorem htpy (s : ℕ) (f : (Fin (s + 1) → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) :
    M.add (coboundary M s (avgHomotopy M s f) g)
      (avgHomotopy M (s + 1) (coboundary M (s + 1) f) g) =
      M.smul (R.ofNat G.order) (f g) := by
  have hA : avgHomotopy M s f = fun t => altSign M (s + 1) (avgSum M f t) := funext (avg_eq M f)
  have e1 : coboundary M s (avgHomotopy M s f) g =
      altSign M (s + 1) (M.act (g ⟨0, by omega⟩) (avgSum M f (face0 g))) +
      altSign M (s + 1) (coboundaryMid M s (avgSum M f) g s) + avgSum M f (faceLast g) := by
    rw [hA]
    show M.act (g ⟨0, by omega⟩) (altSign M (s + 1) (avgSum M f (face0 g))) +
        coboundaryMid M s (fun t => altSign M (s + 1) (avgSum M f t)) g s +
        altSign M (s + 1) (altSign M (s + 1) (avgSum M f (faceLast g))) = _
    rw [mid_hom M (altSign M (s + 1)) (alt_add M (s + 1)), alt_alt,
      alt_hom M (M.act _) (mact_add M _)]
  have hx : ∀ x, coboundary M (s + 1) f (snocG g x) =
      M.act (g ⟨0, by omega⟩) (f (snocG (face0 g) x)) +
      (coboundaryMid M (s + 1) f (snocG g x) s +
        altSign M (s + 1) (f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x)))) +
      altSign M (s + 1 + 1) (f g) := by
    intro x
    show M.act (snocG g x ⟨0, by omega⟩) (f (face0 (snocG g x))) +
        (coboundaryMid M (s + 1) f (snocG g x) s +
          altSign M (s + 1) (f (faceMid (s + 1) (snocG g x)))) +
        altSign M (s + 1 + 1) (f (faceLast (snocG g x))) = _
    rw [snoc_zero, face0_snoc, faceMid_last, faceLast_snoc]
  have e2 : avgSum M (coboundary M (s + 1) f) g =
      M.act (g ⟨0, by omega⟩) (avgSum M f (face0 g)) +
      (coboundaryMid M s (avgSum M f) g s + altSign M (s + 1) (avgSum M f (faceLast g))) +
      M.smul (R.ofNat G.order) (altSign M (s + 1 + 1) (f g)) := by
    have h1 : (fun x => coboundary M (s + 1) f (snocG g x)) = fun x =>
        M.act (g ⟨0, by omega⟩) (f (snocG (face0 g) x)) +
        (coboundaryMid M (s + 1) f (snocG g x) s +
          altSign M (s + 1) (f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x)))) +
        altSign M (s + 1 + 1) (f g) := funext hx
    show (G.elems.map (fun x => coboundary M (s + 1) f (snocG g x))).sum = _
    rw [h1, List.sum_map_add, List.sum_map_add, List.sum_map_add,
      lsum_hom (M.act (g ⟨0, by omega⟩)) (mact_add M _) G.elems (fun x => f (snocG (face0 g) x)),
      mid_sum M s f g s le_rfl,
      lsum_hom (altSign M (s + 1)) (alt_add M (s + 1)) G.elems
        (fun x => f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x))),
      gsum_left (fun y => f (snocG (faceLast g) y)) (g ⟨s, by omega⟩),
      gsum_const M]
    all_goals rfl
  rw [madd_eq, e1, avg_eq M (coboundary M (s + 1) f) g, e2]
  simp only [smul_alt, msmul_neg, alt_add, alt_succ, alt_alt, alt_neg]
  abel

theorem cob_smul (r : R.carrier) (s : ℕ) (c : (Fin s → G.carrier) → M.carrier)
    (g : Fin (s + 1) → G.carrier) :
    coboundary M s (fun t => M.smul r (c t)) g = M.smul r (coboundary M s c g) := by
  show M.act (g ⟨0, by omega⟩) (M.smul r (c (face0 g))) +
      coboundaryMid M s (fun t => M.smul r (c t)) g s +
      altSign M (s + 1) (M.smul r (c (faceLast g))) =
    M.smul r (M.act (g ⟨0, by omega⟩) (c (face0 g)) + coboundaryMid M s c g s +
      altSign M (s + 1) (c (faceLast g)))
  rw [mid_hom M (M.smul r) (msmul_add M r), M.act_smul, msmul_add, msmul_add, smul_alt]

theorem vanish1 (hu : IsUnitR R (R.ofNat G.order)) (s : ℕ)
    (f : (Fin (s + 1) → G.carrier) → M.carrier) (hf : IsCocycle M (s + 1) f) :
    IsCoboundary M s f := by
  obtain ⟨v, hv⟩ := hu
  have hf' : ∀ g, coboundary M (s + 1) f g = 0 := hf
  show ∃ c : (Fin s → G.carrier) → M.carrier, ∀ g, coboundary M s c g = f g
  refine ⟨fun t => M.smul v (avgHomotopy M s f t), fun g => ?_⟩
  have h := htpy M s f g
  have h0 : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g = 0 := by
    rw [avg_eq]
    unfold avgSum
    simp only [hf']
    rw [lsum_zero, alt_val0]
  rw [h0, madd_eq, add_zero] at h
  rw [cob_smul, h, ← M.mul_smul, R.mul_comm, hv, M.one_smul]

/-! Reynolds averaging. -/

theorem rey_inv (invOrd : R.carrier) (x : M.carrier) : IsGInv M (reynolds M invOrd x) := by
  intro h
  unfold reynolds
  rw [M.act_smul, sumOverG_eq, ← lsum_hom (M.act h) (mact_add M h)]
  simp only [← M.act_mul]
  rw [gsum_left (fun g => M.act g x) h]

theorem rey_fix (invOrd : R.carrier) (hinv : R.mul (R.ofNat G.order) invOrd = R.one)
    (x : M.carrier) (hx : IsGInv M x) : reynolds M invOrd x = x := by
  have hinv' : R.mul (R.ofNat G.elems.length) invOrd = R.one := hinv
  have h : (fun g => M.act g x) = fun _ => x := funext hx
  unfold reynolds
  rw [h, sumOverG_eq, gsum_const M, ← M.mul_smul, R.mul_comm invOrd, hinv', M.one_smul]

theorem rey_zero (invOrd : R.carrier) : reynolds M invOrd M.zero = M.zero := by
  have h : (fun g => M.act g M.zero) = fun _ => (0 : M.carrier) :=
    funext fun g => ahom_zero (M.act g) (mact_add M g)
  unfold reynolds
  rw [h, sumOverG_eq, lsum_zero]
  exact ahom_zero (M.smul invOrd) (msmul_add M invOrd)

theorem rey_sub (invOrd : R.carrier) (hinv : R.mul (R.ofNat G.order) invOrd = R.one)
    (x : M.carrier) :
    M.smul invOrd (G.elems.map (fun g => M.act g x - x)).sum = reynolds M invOrd x - x := by
  have hinv' : R.mul (R.ofNat G.elems.length) invOrd = R.one := hinv
  unfold reynolds
  rw [sumOverG_eq]
  simp only [sub_eq_add_neg]
  rw [List.sum_map_add, gsum_const M, msmul_add, msmul_neg, msmul_neg, ← M.mul_smul,
    R.mul_comm invOrd, hinv', M.one_smul]

end Module

section Complex

variable {R : CommRingR} {G : FinGroup}

theorem rey_d (C : RGComplex R G) (invOrd : R.carrier) (r : ℕ) (x : (C.obj r).carrier) :
    C.d r (reynolds (C.obj r) invOrd x) = reynolds (C.obj (r + 1)) invOrd (C.d r x) := by
  unfold reynolds
  rw [C.d_smul, sumOverG_eq, sumOverG_eq, ← lsum_hom (C.d r) (C.d_add r)]
  simp only [C.d_act]

theorem part2 (C : RGComplex R G) (invOrd : R.carrier)
    (hinv : R.mul (R.ofNat G.order) invOrd = R.one) (r : ℕ) :
    (∀ x, IsGInv (C.obj r) (reynolds (C.obj r) invOrd x)) ∧
    (∀ x, IsGInv (C.obj r) x → reynolds (C.obj r) invOrd x = x) ∧
    (∀ x, C.d r (reynolds (C.obj r) invOrd x) = reynolds (C.obj (r + 1)) invOrd (C.d r x)) ∧
    (∀ z, IsGInv (C.obj r) z → IsComplexCoboundary C r z → IsInvCoboundary C r z) ∧
    (∀ z, C.d r z = (C.obj (r + 1)).zero →
      (∀ g, IsComplexCoboundary C r ((C.obj r).sub ((C.obj r).act g z) z)) →
      ∃ z', IsGInv (C.obj r) z' ∧ C.d r z' = (C.obj (r + 1)).zero ∧
        IsComplexCoboundary C r ((C.obj r).sub z' z)) := by
  refine ⟨rey_inv (C.obj r) invOrd, rey_fix (C.obj r) invOrd hinv, rey_d C invOrd r, ?_, ?_⟩
  · intro z hz hc
    cases r with
    | zero => exact hc
    | succ r =>
      have hc' : ∃ b, C.d r b = z := hc
      obtain ⟨b, hb⟩ := hc'
      show ∃ b', IsGInv (C.obj r) b' ∧ C.d r b' = z
      refine ⟨reynolds (C.obj r) invOrd b, rey_inv (C.obj r) invOrd b, ?_⟩
      rw [rey_d, hb, rey_fix (C.obj (r + 1)) invOrd hinv z hz]
  · intro z hdz hcl
    refine ⟨reynolds (C.obj r) invOrd z, rey_inv (C.obj r) invOrd z, ?_, ?_⟩
    · rw [rey_d, hdz, rey_zero]
    · cases r with
      | zero =>
        have hz : IsGInv (C.obj 0) z := fun g => by
          have h : (C.obj 0).sub ((C.obj 0).act g z) z = (C.obj 0).zero := hcl g
          rw [msub_eq, mzero_eq] at h
          exact sub_eq_zero.mp h
        show (C.obj 0).sub (reynolds (C.obj 0) invOrd z) z = (C.obj 0).zero
        rw [rey_fix (C.obj 0) invOrd hinv z hz, msub_eq, sub_self, mzero_eq]
      | succ r =>
        have hcl' : ∀ g, ∃ b, C.d r b = (C.obj (r + 1)).sub ((C.obj (r + 1)).act g z) z := hcl
        choose b hb using hcl'
        show ∃ b', C.d r b' = (C.obj (r + 1)).sub (reynolds (C.obj (r + 1)) invOrd z) z
        refine ⟨(C.obj r).smul invOrd (G.elems.map b).sum, ?_⟩
        rw [C.d_smul, ← lsum_hom (C.d r) (C.d_add r) G.elems b]
        simp only [hb, msub_eq]
        exact rey_sub (C.obj (r + 1)) invOrd hinv z

end Complex

/-! The cyclic example. -/

section Cyclic

variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

theorem triv_core (x y : M.carrier) :
    M.add (M.add y (M.add M.zero (altSign M 1 (M.add x y)))) (altSign M 2 x) = M.zero := by
  rw [alt_one, alt_two]
  show y + (0 + -(x + y)) + x = 0
  abel

theorem cob0_triv (c : (Fin 0 → G.carrier) → M.carrier) (g : Fin 1 → G.carrier)
    (htriv : ∀ y, M.act (g ⟨0, by omega⟩) y = y) : coboundary M 0 c g = M.zero := by
  have hfe : face0 g = faceLast g := funext (fun j => j.elim0)
  show M.act (g ⟨0, by omega⟩) (c (face0 g)) + coboundaryMid M 0 c g 0 +
      altSign M (0 + 1) (c (faceLast g)) = M.zero
  rw [htriv, hfe, alt_succ, alt_zi]
  show c (faceLast g) + 0 + -c (faceLast g) = 0
  abel

end Cyclic

theorem part3 (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ f : (Fin 1 → (ZModGroup ell hell).carrier) → (ZModTrivMod ell hell).carrier,
      IsCocycle (ZModTrivMod ell hell) 1 f ∧ ¬ IsCoboundary (ZModTrivMod ell hell) 0 f := by
  refine ⟨fun t => t ⟨0, by omega⟩, ?_, ?_⟩
  · intro g
    exact triv_core (ZModTrivMod ell hell) (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)
  · rintro ⟨c, hc⟩
    have h1 := hc (fun _ => ⟨1, by omega⟩)
    have h2 := cob0_triv (ZModTrivMod ell hell) c (fun _ => ⟨1, by omega⟩) (fun _ => rfl)
    rw [h2] at h1
    have h3 := congrArg Fin.val h1
    have h4 : (0 : ℕ) = 1 := h3
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_379448.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R G M s f g
    exact Sol.htpy M s f g
  · intro R G M hu s f hf
    exact Sol.vanish1 M hu s f hf
  · intro R G C invOrd hinv r
    exact Sol.part2 C invOrd hinv r
  · intro ell hell
    exact Sol.part3 ell hell
