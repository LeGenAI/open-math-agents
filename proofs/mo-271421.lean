import OMAStatements.S_mo_271421
import Mathlib

namespace Sol
open OMA.S_mo_271421

/-! Conjugacy is an equivalence relation -/

theorem conj_symm {G : Grp0} {X : Type} (act : GrpAct G X) {x y : X}
    (h : AreConjugate act x y) : AreConjugate act y x := by
  obtain ⟨g, hg⟩ := h
  refine ⟨G.inv g, ?_⟩
  rw [← hg, ← act.mul_smul, G.inv_mul_cancel, act.one_smul]

theorem conj_trans {G : Grp0} {X : Type} (act : GrpAct G X) {x y z : X}
    (h1 : AreConjugate act x y) (h2 : AreConjugate act y z) : AreConjugate act x z := by
  obtain ⟨g, hg⟩ := h1
  obtain ⟨k, hk⟩ := h2
  refine ⟨G.mul k g, ?_⟩
  rw [act.mul_smul, hg, hk]

/-! Part 1: the four formulations -/

theorem fixed_borel_min (S : ReductiveParabolicSystem) (b : S.P) (hb : S.isBorel b)
    (hf : IsFixed S.galAct b) : IsMinFParabolic S b :=
  ⟨hf, fun q _ hq => S.borel_minimal b q hb hq⟩

theorem qs_iff_every (S : ReductiveParabolicSystem) :
    IsQuasiSplit S ↔ Form1EveryMinSolvable S := by
  constructor
  · rintro ⟨b, hb, hf⟩ p hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hb1, hb2⟩ := fixed_borel_min S b hb hf
    obtain ⟨g, hg⟩ := S.minFParabolic_conj b p hb1 hb2 hp1 hp2
    rw [← hg]
    exact S.isBorel_of_conj g b hb
  · intro h
    obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
    exact ⟨p, h p ⟨hp1, hp2⟩, hp1⟩

theorem qs_iff_some (S : ReductiveParabolicSystem) :
    IsQuasiSplit S ↔ Form1SomeMinSolvable S := by
  constructor
  · rintro ⟨b, hb, hf⟩
    exact ⟨b, fixed_borel_min S b hb hf, hb⟩
  · rintro ⟨p, ⟨hp1, -⟩, hb⟩
    exact ⟨p, hb, hp1⟩

theorem qs_iff_form2 (S : ReductiveParabolicSystem) (T : TitsIndexData S) :
    IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T := by
  constructor
  · rintro ⟨b, hb, hf⟩
    exact (T.minParabolic_isBorel_iff b (fixed_borel_min S b hb hf)).mp hb
  · intro h
    obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
    exact ⟨p, (T.minParabolic_isBorel_iff p ⟨hp1, hp2⟩).mpr h, hp1⟩

theorem qs_iff_form3 (S : ReductiveParabolicSystem) :
    IsQuasiSplit S ↔ Form3GaloisConjClass S := by
  constructor
  · rintro ⟨b, hb, hf⟩ p hp
    obtain ⟨b0, hb0, hle⟩ := S.borel_le_of_parabolic p
    obtain ⟨g, hg⟩ := S.borel_conj b0 b hb0 hb
    have hpq : AreConjugate S.conj p (S.conj.smul g p) := ⟨g, rfl⟩
    have hbq : S.le b (S.conj.smul g p) := by
      rw [← hg]
      exact S.conj_le g b0 p hle
    refine ⟨S.conj.smul g p, ?_, hpq⟩
    intro γ
    have h1 : S.le b (S.galAct.smul γ (S.conj.smul g p)) := by
      have h0 := S.gal_le γ b (S.conj.smul g p) hbq
      rw [hf γ] at h0
      exact h0
    have h3 := S.gal_conj_preserve γ p (S.conj.smul g p) hpq
    have h2 : AreConjugate S.conj (S.galAct.smul γ (S.conj.smul g p)) (S.conj.smul g p) :=
      conj_trans S.conj (conj_symm S.conj h3) (conj_trans S.conj (hp γ) hpq)
    exact S.std_conj_unique b _ _ hb h1 hbq h2
  · intro h
    obtain ⟨b0, hb0⟩ := S.borel_exists
    obtain ⟨q, hq, g, hg⟩ :=
      h b0 (fun γ => S.borel_conj _ _ (S.isBorel_of_gal γ b0 hb0) hb0)
    refine ⟨q, ?_, hq⟩
    rw [← hg]
    exact S.isBorel_of_conj g b0 hb0

/-! Part 2: Lang, towers, good places -/

theorem lang_iff (H : FrobGrp) : LangSurjective H ↔ FrobH1Trivial H := Iff.rfl

theorem lang_fixed (H : FrobGrp) (hL : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b : B.Pt, B.frobPt b = b := by
  obtain ⟨b0, -⟩ := B.nonempty
  obtain ⟨g, hg⟩ := B.transitive b0 (B.frobPt b0)
  obtain ⟨k, hk⟩ := hL (H.grp.inv g)
  have hk' : H.grp.mul (H.grp.inv k) (H.frob k) = H.grp.inv g := hk
  have e1 : H.frob k = H.grp.mul k (H.grp.inv g) := by
    rw [← hk', ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
  have hF : H.grp.mul (H.frob k) g = k := by
    rw [e1, H.grp.mul_assoc, H.grp.inv_mul_cancel, H.grp.mul_one]
  refine ⟨B.act.smul k b0, ?_⟩
  rw [B.frob_compat, ← hg, ← B.act.mul_smul, hF]

def towerVal (T : SmoothLiftingTower) (x₀ : T.pts 0) : (n : Nat) → T.pts n
  | 0 => x₀
  | n + 1 => T.liftStep n (towerVal T x₀ n)

theorem tower_lift (T : SmoothLiftingTower) (x₀ : T.pts 0) :
    ∃ L : TowerLimitPoint T, L.val 0 = x₀ :=
  ⟨⟨towerVal T x₀, fun n => T.proj_liftStep n (towerVal T x₀ n)⟩, rfl⟩

theorem good_qs (D : GoodReductionLocalData) : IsQuasiSplit D.sys := by
  obtain ⟨b, hb⟩ := lang_fixed D.frobG D.langSurj D.frobBorel
  obtain ⟨L, -⟩ := tower_lift D.borelTower (D.specialFiberToTower b hb)
  obtain ⟨c, hc⟩ := D.integralToRationalBorel L
  exact ⟨c, hc⟩

theorem global_good (Place : Type) (M : GlobalReductiveModel Place) (v : Place)
    (hv : v ∉ M.badPlaces) :
    IsQuasiSplit (M.localSys v) ∧ Form1EveryMinSolvable (M.localSys v) ∧
      Form2NoTrivialSimpleRoot (M.localTits v) ∧ Form3GaloisConjClass (M.localSys v) := by
  obtain ⟨D, hD⟩ := M.goodData v hv
  have hq : IsQuasiSplit (M.localSys v) := by
    rw [← hD]
    exact good_qs D
  exact ⟨hq, (qs_iff_every _).mp hq, (qs_iff_form2 _ (M.localTits v)).mp hq,
    (qs_iff_form3 _).mp hq⟩

/-! Part 3a: Hensel-Newton lifting -/

theorem eval_derivAux (cs : List Int) (k : Nat) (x : Int) :
    evalPoly (derivPolyAux k cs) x = (k : Int) * evalPoly cs x + x * evalPoly (derivPoly cs) x := by
  induction cs generalizing k with
  | nil => simp [derivPolyAux, evalPoly, derivPoly]
  | cons c cs ih =>
    simp only [derivPolyAux, evalPoly, derivPoly]
    rw [ih (k + 1), ih 1]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring

theorem eval_deriv_cons (c : Int) (cs : List Int) (x : Int) :
    evalPoly (derivPoly (c :: cs)) x = evalPoly cs x + x * evalPoly (derivPoly cs) x := by
  rw [show derivPoly (c :: cs) = derivPolyAux 1 cs from rfl, eval_derivAux]
  push_cast
  ring

theorem taylor (f : List Int) (x h : Int) :
    h ^ 2 ∣ evalPoly f (x + h) - evalPoly f x - h * evalPoly (derivPoly f) x := by
  induction f with
  | nil => simp [evalPoly, derivPoly]
  | cons c cs ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨(x + h) * k + evalPoly (derivPoly cs) x, ?_⟩
    rw [eval_deriv_cons]
    simp only [evalPoly]
    linear_combination (x + h) * hk

theorem eval_sub_dvd (g : List Int) (x y : Int) : (x - y) ∣ evalPoly g x - evalPoly g y := by
  induction g with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨evalPoly cs x + y * k, ?_⟩
    simp only [evalPoly]
    linear_combination y * hk

def newton (f : List Int) (a₀ u : Int) : Nat → Int
  | 0 => a₀
  | n + 1 => newton f a₀ u n - u * evalPoly f (newton f a₀ u n)

theorem hensel_step (f : List Int) (M u x : Int) (n : Nat)
    (hf : M ^ (n + 1) ∣ evalPoly f x) (hd : M ∣ u * evalPoly (derivPoly f) x - 1) :
    M ^ (n + 1 + 1) ∣ evalPoly f (x - u * evalPoly f x) ∧
      M ∣ u * evalPoly (derivPoly f) (x - u * evalPoly f x) - 1 := by
  obtain ⟨k, hk⟩ := taylor f x (-(u * evalPoly f x))
  have hx : x + -(u * evalPoly f x) = x - u * evalPoly f x := by ring
  rw [hx] at hk
  constructor
  · have e : evalPoly f (x - u * evalPoly f x) =
        evalPoly f x * -(u * evalPoly (derivPoly f) x - 1) +
          evalPoly f x * evalPoly f x * (u ^ 2 * k) := by
      linear_combination hk
    rw [e]
    apply dvd_add
    · rw [pow_succ]
      exact mul_dvd_mul hf (dvd_neg.mpr hd)
    · have h2 : M ^ (n + 1 + 1) ∣ M ^ (n + 1) * M ^ (n + 1) := by
        rw [← pow_add]
        exact pow_dvd_pow M (by omega)
      exact dvd_mul_of_dvd_left (h2.trans (mul_dvd_mul hf hf)) _
  · have hM : M ∣ evalPoly f x := (dvd_pow_self M (by omega : n + 1 ≠ 0)).trans hf
    have hxy : M ∣ (x - u * evalPoly f x) - x := by
      have e : (x - u * evalPoly f x) - x = -u * evalPoly f x := by ring
      rw [e]
      exact dvd_mul_of_dvd_right hM _
    have hd2 := hxy.trans (eval_sub_dvd (derivPoly f) (x - u * evalPoly f x) x)
    have e : u * evalPoly (derivPoly f) (x - u * evalPoly f x) - 1 =
        (u * evalPoly (derivPoly f) x - 1) +
          u * (evalPoly (derivPoly f) (x - u * evalPoly f x) - evalPoly (derivPoly f) x) := by
      ring
    rw [e]
    exact dvd_add hd (dvd_mul_of_dvd_right hd2 _)

theorem hensel (f : List Int) (m : Nat) (a₀ u : Int)
    (h0 : Int.ofNat m ∣ evalPoly f a₀) (h1 : Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) :
    ∃ a : Nat → Int, a 0 = a₀ ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n)) := by
  have key : ∀ n : Nat, (m : Int) ^ (n + 1) ∣ evalPoly f (newton f a₀ u n) ∧
      (m : Int) ∣ u * evalPoly (derivPoly f) (newton f a₀ u n) - 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, h1⟩
      show (m : Int) ^ (0 + 1) ∣ evalPoly f a₀
      rw [zero_add, pow_one]
      exact h0
    | succ n ih => exact hensel_step f m u _ n ih.1 ih.2
  refine ⟨newton f a₀ u, rfl, fun n => ?_, fun n => ?_⟩
  · rw [Int.ofNat_eq_natCast, Nat.cast_pow]
    exact (key n).1
  · rw [Int.ofNat_eq_natCast, Nat.cast_pow]
    have e : newton f a₀ u (n + 1) - newton f a₀ u n = -u * evalPoly f (newton f a₀ u n) := by
      show newton f a₀ u n - u * evalPoly f (newton f a₀ u n) - newton f a₀ u n = _
      ring
    rw [e]
    exact dvd_mul_of_dvd_right (key n).1 _

/-! Part 3b: concrete split and anisotropic systems -/

abbrev unitGrp : Grp0 where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul_cancel := fun _ => rfl
  mul_inv_cancel := fun _ => rfl

abbrev unitAct (X : Type) : GrpAct unitGrp X where
  smul := fun _ x => x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

abbrev S1 : ReductiveParabolicSystem where
  geomG := unitGrp
  gal := unitGrp
  P := Unit
  le := fun _ _ => True
  isBorel := fun _ => True
  top := ()
  conj := unitAct Unit
  galAct := unitAct Unit
  le_refl := fun _ => trivial
  le_antisymm := fun _ _ _ _ => rfl
  le_trans := fun _ _ _ _ _ => trivial
  le_top := fun _ => trivial
  top_fixed := fun _ => rfl
  borel_exists := ⟨(), trivial⟩
  borel_minimal := fun _ _ _ _ => rfl
  borel_le_of_parabolic := fun _ => ⟨(), trivial, trivial⟩
  borel_conj := fun _ _ _ _ => ⟨(), rfl⟩
  isBorel_of_conj := fun _ _ _ => trivial
  isBorel_of_gal := fun _ _ _ => trivial
  gal_le := fun _ _ _ _ => trivial
  conj_le := fun _ _ _ _ => trivial
  gal_conj_preserve := fun _ _ _ _ => ⟨(), rfl⟩
  std_conj_unique := fun _ _ _ _ _ _ _ => rfl
  minFParabolic_exists := ⟨(), fun _ => rfl, fun _ _ _ => rfl⟩
  minFParabolic_conj := fun _ _ _ _ _ _ => ⟨(), rfl⟩

def T1 : TitsIndexData S1 where
  Delta := Empty
  resTrivial := fun _ => False
  minParabolic_isBorel_iff := fun _ _ => ⟨fun _ α => α.elim, fun _ => trivial⟩

theorem S1_qs : IsQuasiSplit S1 := ⟨(), trivial, fun _ => rfl⟩

abbrev boolGrp : Grp0 where
  Carrier := Bool
  one := false
  mul := fun a b => a != b
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

def swapOpt : Bool → Option Bool → Option Bool
  | _, none => none
  | g, some b => some (g != b)

abbrev swapAct : GrpAct boolGrp (Option Bool) where
  smul := swapOpt
  one_smul := by decide
  mul_smul := by decide

def leB : Option Bool → Option Bool → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => a == b

abbrev S2 : ReductiveParabolicSystem where
  geomG := boolGrp
  gal := boolGrp
  P := Option Bool
  le := fun x y => leB x y = true
  isBorel := fun x => x.isSome = true
  top := none
  conj := swapAct
  galAct := swapAct
  le_refl := by decide
  le_antisymm := by decide
  le_trans := by decide
  le_top := by decide
  top_fixed := by unfold IsFixed; decide
  borel_exists := ⟨some false, rfl⟩
  borel_minimal := by decide
  borel_le_of_parabolic := by decide
  borel_conj := by unfold AreConjugate; decide
  isBorel_of_conj := by decide
  isBorel_of_gal := by decide
  gal_le := by decide
  conj_le := by decide
  gal_conj_preserve := by unfold AreConjugate; decide
  std_conj_unique := by unfold AreConjugate; decide
  minFParabolic_exists := by unfold IsFixed; decide
  minFParabolic_conj := by unfold IsFixed AreConjugate; decide

theorem swap_fixed_iff (p : Option Bool) : IsFixed swapAct p ↔ p = none := by
  unfold IsFixed
  revert p
  decide

def T2 : TitsIndexData S2 where
  Delta := Unit
  resTrivial := fun _ => True
  minParabolic_isBorel_iff := by
    intro p hp
    obtain ⟨hp1, -⟩ := hp
    have hn : p = none := (swap_fixed_iff p).mp hp1
    subst hn
    exact ⟨fun h => absurd h (by decide), fun h => absurd trivial (h ())⟩

theorem S2_not_qs : ¬ IsQuasiSplit S2 := by
  rintro ⟨b, hb, hf⟩
  have hn : b = none := (swap_fixed_iff b).mp hf
  subst hn
  exact absurd hb (by decide)

/-! Part 3c: a global model on the natural numbers -/

def sysN : Nat → ReductiveParabolicSystem
  | 0 => S2
  | 1 => S2
  | _ + 2 => S1

def titsN : (v : Nat) → TitsIndexData (sysN v)
  | 0 => T2
  | 1 => T2
  | _ + 2 => T1

abbrev unitFrob : FrobGrp where
  grp := unitGrp
  frob := fun x => x
  frob_one := rfl
  frob_mul := fun _ _ => rfl

def goodD : GoodReductionLocalData where
  sys := S1
  tits := T1
  frobG := unitFrob
  langSurj := fun _ => ⟨(), rfl⟩
  frobBorel :=
    { Pt := Unit
      act := unitAct Unit
      frobPt := fun x => x
      nonempty := ⟨(), trivial⟩
      transitive := fun _ _ => ⟨(), rfl⟩
      frob_compat := fun _ _ => rfl }
  borelTower :=
    { pts := fun _ => Unit
      proj := fun _ x => x
      liftStep := fun _ x => x
      proj_liftStep := fun _ _ => rfl }
  specialFiberToTower := fun _ _ => ()
  integralToRationalBorel := fun _ => ⟨(), trivial, fun _ => rfl⟩

def goodN : (v : Nat) → v ∉ [0, 1] → { D : GoodReductionLocalData // D.sys = sysN v }
  | 0, h => (h (by simp)).elim
  | 1, h => (h (by simp)).elim
  | _ + 2, _ => ⟨goodD, rfl⟩

def modelN : GlobalReductiveModel Nat where
  badPlaces := [0, 1]
  localSys := sysN
  localTits := titsN
  goodData := goodN

theorem model_good : ∀ v : Nat, v ≠ 0 → v ≠ 1 → IsQuasiSplit (modelN.localSys v)
  | 0, h, _ => absurd rfl h
  | 1, _, h => absurd rfl h
  | _ + 2, _, _ => S1_qs

theorem model_bad0 : ¬ IsQuasiSplit (modelN.localSys 0) := S2_not_qs

theorem model_bad1 : ¬ IsQuasiSplit (modelN.localSys 1) := S2_not_qs

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_271421.main :=
  ⟨fun S T => ⟨Sol.qs_iff_every S, Sol.qs_iff_some S, Sol.qs_iff_form2 S T, Sol.qs_iff_form3 S⟩,
    ⟨fun H => ⟨Sol.lang_iff H, fun hL B => Sol.lang_fixed H hL B⟩, Sol.tower_lift,
      fun Place M v hv => Sol.global_good Place M v hv⟩,
    ⟨Sol.hensel,
      ⟨Sol.S1, Sol.T1, Sol.S2, Sol.T2, Sol.S1_qs, Sol.S2_not_qs⟩,
      ⟨Sol.modelN, rfl, Sol.model_bad0, Sol.model_bad1, Sol.model_good⟩⟩⟩
