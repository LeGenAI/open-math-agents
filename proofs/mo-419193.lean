import OMAStatements.S_mo_419193
import Mathlib

namespace Sol

open OMA.S_mo_419193

/-! Part A. Total complexes, filtrations and induced maps on `E^r`. -/

theorem altSign_succ (i : ℕ) : altSign (i + 1) = - altSign i := by
  unfold altSign
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h' : (i + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

theorem altSign_mul_self (i : ℕ) : altSign i * altSign i = 1 := by
  unfold altSign; split_ifs <;> norm_num

section Tot

variable {B B' B'' : BicomplexData}

theorem castB_zero (B : BicomplexData) {a t b : ℕ} (e : t = b) :
    cast (congrArg (B.obj a) e) (0 : B.obj a t) = 0 := by
  subst e; rfl

theorem castB_sub (B : BicomplexData) {a t b : ℕ} (e : t = b) (x y : B.obj a t) :
    cast (congrArg (B.obj a) e) (x - y) =
      cast (congrArg (B.obj a) e) x - cast (congrArg (B.obj a) e) y := by
  subst e; rfl

theorem castB_add (B : BicomplexData) {a t b : ℕ} (e : t = b) (x y : B.obj a t) :
    cast (congrArg (B.obj a) e) (x + y) =
      cast (congrArg (B.obj a) e) x + cast (congrArg (B.obj a) e) y := by
  subst e; rfl

/-- The `(a, b)` component of an element of `Tot_n`, for `a + b = n`. -/
def tc (B : BicomplexData) {n : ℕ} (x : TotObj B n) (a b : ℕ) (h : a + b = n) : B.obj a b :=
  cast (congrArg (B.obj a) (show n - a = b by omega)) (x ⟨a, by omega⟩)

theorem tc_ext {n : ℕ} {x y : TotObj B n}
    (H : ∀ a b (h : a + b = n), tc B x a b h = tc B y a b h) : x = y := by
  funext i
  exact H i.1 (n - i.1) (by omega)

/-- Build an element of `Tot_n` from its components. -/
def mkTot (B : BicomplexData) (n : ℕ) (c : ∀ a b, a + b = n → B.obj a b) : TotObj B n :=
  fun i => c i.1 (n - i.1) (by omega)

theorem tc_mkTot (n : ℕ) (c : ∀ a b, a + b = n → B.obj a b) (a b : ℕ) (h : a + b = n) :
    tc B (mkTot B n c) a b h = c a b h := by
  subst h
  have key : ∀ t (e : t = b) (h' : a + t = a + b),
      cast (congrArg (B.obj a) e) (c a t h') = c a b rfl := by
    intro t e h'; subst e; rfl
  exact key _ (by simp) _

theorem tc_sub {n : ℕ} (x y : TotObj B n) (a b : ℕ) (h : a + b = n) :
    tc B (x - y) a b h = tc B x a b h - tc B y a b h := by
  subst h
  exact castB_sub B (by simp) _ _

theorem tc_add {n : ℕ} (x y : TotObj B n) (a b : ℕ) (h : a + b = n) :
    tc B (x + y) a b h = tc B x a b h + tc B y a b h := by
  subst h
  exact castB_add B (by simp) _ _

theorem tc_zero {n : ℕ} (a b : ℕ) (h : a + b = n) : tc B (0 : TotObj B n) a b h = 0 := by
  subst h
  exact castB_zero B (by simp)

theorem totDiff_apply (B : BicomplexData) (n : ℕ) (x : TotObj B (n + 1)) (i : Fin (n + 1)) :
    totDiff B n x i =
      B.dh i.1 (n - i.1) (cast (congrArg (B.obj (i.1 + 1)) (show n + 1 - (i.1 + 1) = n - i.1 by omega))
        (x ⟨i.1 + 1, by omega⟩)) +
        (altSign i.1) • B.dv i.1 (n - i.1)
          (cast (congrArg (B.obj i.1) (show n + 1 - i.1 = (n - i.1) + 1 by omega))
            (x ⟨i.1, by omega⟩)) := rfl

theorem tc_totDiff {n : ℕ} (x : TotObj B (n + 1)) (a b : ℕ) (h : a + b = n) :
    tc B (totDiff B n x) a b h =
      B.dh a b (tc B x (a + 1) b (by omega)) + altSign a • B.dv a b (tc B x a (b + 1) (by omega)) := by
  subst h
  have key : ∀ (t : ℕ) (e : t = b) (u : B.obj (a + 1) t) (v : B.obj a (t + 1)),
      cast (congrArg (B.obj a) e) (B.dh a t u + altSign a • B.dv a t v) =
        B.dh a b (cast (congrArg (B.obj (a + 1)) e) u) +
          altSign a • B.dv a b (cast (congrArg (fun s => B.obj a (s + 1)) e) v) := by
    intro t e u v; subst e; rfl
  unfold tc
  rw [totDiff_apply, key _ (by simp)]
  simp only [cast_cast]

theorem tc_totMap (f : BicomplexHom B B') {n : ℕ} (x : TotObj B n) (a b : ℕ) (h : a + b = n) :
    tc B' (totMap f n x) a b h = f.toFun a b (tc B x a b h) := by
  subst h
  have key : ∀ (t : ℕ) (e : t = b) (u : B.obj a t),
      cast (congrArg (B'.obj a) e) (f.toFun a t u) = f.toFun a b (cast (congrArg (B.obj a) e) u) := by
    intro t e u; subst e; rfl
  exact key _ (by simp) _

theorem inFilt_iff {n : ℕ} (k : ℤ) (x : TotObj B n) :
    InFilt B n k x ↔ ∀ a b (h : a + b = n), k < (a : ℤ) → tc B x a b h = 0 := by
  constructor
  · intro hx a b h hk
    subst h
    unfold tc
    rw [hx ⟨a, by omega⟩ hk]
    exact castB_zero B (by simp)
  · intro H i hi
    exact H i.1 (n - i.1) (by omega) hi

theorem totDiff_zero (n : ℕ) : totDiff B n 0 = 0 := by
  apply tc_ext; intro a b h
  rw [tc_totDiff, tc_zero, tc_zero, tc_zero, map_zero, map_zero, smul_zero, add_zero]

theorem totMap_sub (f : BicomplexHom B B') (n : ℕ) (x y : TotObj B n) :
    totMap f n (x - y) = totMap f n x - totMap f n y := by
  funext i
  exact map_sub (f.toFun i.1 (n - i.1)) (x i) (y i)

theorem totMap_add (f : BicomplexHom B B') (n : ℕ) (x y : TotObj B n) :
    totMap f n (x + y) = totMap f n x + totMap f n y := by
  funext i
  exact map_add (f.toFun i.1 (n - i.1)) (x i) (y i)

theorem totMap_totDiff (f : BicomplexHom B B') (n : ℕ) (x : TotObj B (n + 1)) :
    totMap f n (totDiff B n x) = totDiff B' n (totMap f (n + 1) x) := by
  apply tc_ext; intro a b h
  rw [tc_totMap, tc_totDiff, tc_totDiff, tc_totMap, tc_totMap, map_add, map_zsmul,
    f.comm_dh, f.comm_dv]

theorem totMap_totDiffAll (f : BicomplexHom B B') (n : ℕ) (x : TotObj B n) :
    totMap f (n - 1) (totDiffAll B n x) = totDiffAll B' n (totMap f n x) := by
  cases n with
  | zero => funext i; exact map_zero (f.toFun i.1 (0 - 1 - i.1))
  | succ m => exact totMap_totDiff f m x

theorem inFilt_totMap (f : BicomplexHom B B') {n : ℕ} {k : ℤ} {x : TotObj B n}
    (hx : InFilt B n k x) : InFilt B' n k (totMap f n x) := by
  intro i hi
  simp [totMap, hx i hi]

/-- The map on `Z^r_{p,q}` induced by a bicomplex morphism. -/
def specZMap (f : BicomplexHom B B') (r p q : ℕ) (x : SpecZ B r p q) : SpecZ B' r p q :=
  ⟨totMap f (p + q) x.1, inFilt_totMap f x.2.1,
    x.2.2.imp id (fun h => by rw [← totMap_totDiffAll]; exact inFilt_totMap f h)⟩

/-- The map on `E^r_{p,q}` induced by a bicomplex morphism. -/
def specMap (f : BicomplexHom B B') (r p q : ℕ) : SpecE B r p q → SpecE B' r p q :=
  Quot.map (specZMap f r p q) (fun x y hxy => by
    obtain ⟨z, w, hz, hw, he⟩ := hxy
    refine ⟨totMap f _ z, totMap f _ w, inFilt_totMap f hz, inFilt_totMap f hw, ?_⟩
    change totMap f (p + q) x.1 - totMap f (p + q) y.1 = _
    rw [← totMap_sub, he, totMap_add, totMap_totDiff])

theorem specMap_induced (f : BicomplexHom B B') (r p q : ℕ) :
    IsInducedSpecMap f r p q (specMap f r p q) :=
  fun x => ⟨specZMap f r p q x, rfl, rfl⟩

/-- Composition of bicomplex morphisms. -/
def bcomp (g : BicomplexHom B' B'') (f : BicomplexHom B B') : BicomplexHom B B'' where
  toFun p q := (g.toFun p q).comp (f.toFun p q)
  comm_dv p q x := by simp only [AddMonoidHom.comp_apply, f.comm_dv, g.comm_dv]
  comm_dh p q x := by simp only [AddMonoidHom.comp_apply, f.comm_dh, g.comm_dh]

/-- Identity bicomplex morphism. -/
def bid (B : BicomplexData) : BicomplexHom B B where
  toFun p q := AddMonoidHom.id _
  comm_dv _ _ _ := rfl
  comm_dh _ _ _ := rfl

theorem specMap_comp (g : BicomplexHom B' B'') (f : BicomplexHom B B') (r p q : ℕ) :
    specMap (bcomp g f) r p q = specMap g r p q ∘ specMap f r p q := by
  funext e
  induction e using Quot.ind
  rfl

theorem specMap_id (r p q : ℕ) : specMap (bid B) r p q = id := by
  funext e
  induction e using Quot.ind
  rfl

theorem specMap_congr {f f' : BicomplexHom B B'} (H : ∀ p q y, f.toFun p q y = f'.toFun p q y)
    (r p q : ℕ) : specMap f r p q = specMap f' r p q := by
  funext e
  induction e using Quot.ind with
  | mk x =>
    show Quot.mk _ (specZMap f r p q x) = Quot.mk _ (specZMap f' r p q x)
    congr 1
    apply Subtype.ext
    funext i
    exact H _ _ _

theorem specMap_bij_of_inv (f : BicomplexHom B B') (g : BicomplexHom B' B)
    (h1 : ∀ p q y, g.toFun p q (f.toFun p q y) = y) (h2 : ∀ p q y, f.toFun p q (g.toFun p q y) = y)
    (r p q : ℕ) : Function.Bijective (specMap f r p q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨specMap g r p q, ?_, ?_⟩
  · intro e
    have := congrFun (specMap_comp g f r p q) e
    rw [Function.comp_apply] at this
    rw [← this, specMap_congr (f' := bid B) h1, specMap_id]
    rfl
  · intro e
    have := congrFun (specMap_comp f g r p q) e
    rw [Function.comp_apply] at this
    rw [← this, specMap_congr (f' := bid B') h2, specMap_id]
    rfl

/-- Inverse of a componentwise bijective bicomplex morphism. -/
noncomputable def binv (f : BicomplexHom B B') (hb : ∀ p q, Function.Bijective (f.toFun p q)) :
    BicomplexHom B' B where
  toFun p q := (AddEquiv.ofBijective (f.toFun p q) (hb p q)).symm.toAddMonoidHom
  comm_dv p q x := by
    apply (hb p q).1
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    rw [f.comm_dv]
    simp only [AddEquiv.ofBijective_apply_symm_apply]
  comm_dh p q x := by
    apply (hb p q).1
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    rw [f.comm_dh]
    simp only [AddEquiv.ofBijective_apply_symm_apply]

theorem specMap_bij_of_bij (f : BicomplexHom B B') (hb : ∀ p q, Function.Bijective (f.toFun p q))
    (r p q : ℕ) : Function.Bijective (specMap f r p q) := by
  refine specMap_bij_of_inv f (binv f hb) ?_ ?_ r p q
  · intro p q y
    exact (AddEquiv.ofBijective (f.toFun p q) (hb p q)).symm_apply_apply y
  · intro p q y
    exact (AddEquiv.ofBijective (f.toFun p q) (hb p q)).apply_symm_apply y

section Homotopy

variable (h : ∀ p q, B.obj p q →+ B'.obj (p + 1) q)

/-- The homotopy on total complexes induced by a horizontal homotopy `h`. -/
def HT (n : ℕ) (x : TotObj B n) : TotObj B' (n + 1) :=
  mkTot B' (n + 1) (fun a b hab => match a, hab with
    | 0, _ => 0
    | a' + 1, hab => h a' b (tc B x a' b (by omega)))

theorem tc_HT_zero (n : ℕ) (x : TotObj B n) (b : ℕ) (hb : 0 + b = n + 1) :
    tc B' (HT h n x) 0 b hb = 0 := by
  rw [HT, tc_mkTot]

theorem tc_HT_succ (n : ℕ) (x : TotObj B n) (a b : ℕ) (hb : a + 1 + b = n + 1) :
    tc B' (HT h n x) (a + 1) b hb = h a b (tc B x a b (by omega)) := by
  rw [HT, tc_mkTot]

variable (f g : BicomplexHom B B')

theorem homotopy_tot_succ
    (hv : ∀ p q x, B'.dv (p + 1) q (h p (q + 1) x) = h p q (B.dv p q x))
    (h0 : ∀ q x, f.toFun 0 q x - g.toFun 0 q x = B'.dh 0 q (h 0 q x))
    (hs : ∀ p q x, f.toFun (p + 1) q x - g.toFun (p + 1) q x =
      B'.dh (p + 1) q (h (p + 1) q x) + h p q (B.dh p q x))
    (m : ℕ) (x : TotObj B (m + 1)) :
    totMap f (m + 1) x - totMap g (m + 1) x =
      totDiff B' (m + 1) (HT h (m + 1) x) + HT h m (totDiff B m x) := by
  apply tc_ext; intro a b hab
  rw [tc_sub, tc_add, tc_totMap, tc_totMap, tc_totDiff]
  cases a with
  | zero =>
    rw [tc_HT_succ, tc_HT_zero, tc_HT_zero, h0, map_zero, smul_zero, add_zero, add_zero]
  | succ a =>
    rw [tc_HT_succ, tc_HT_succ, tc_HT_succ, tc_totDiff, hs, map_add, map_zsmul, hv, altSign_succ,
      neg_smul]
    abel

theorem homotopy_tot_zero
    (h0 : ∀ q x, f.toFun 0 q x - g.toFun 0 q x = B'.dh 0 q (h 0 q x))
    (x : TotObj B 0) :
    totMap f 0 x - totMap g 0 x = totDiff B' 0 (HT h 0 x) := by
  apply tc_ext; intro a b hab
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  rw [tc_sub, tc_totMap, tc_totMap, tc_totDiff, tc_HT_succ, tc_HT_zero, h0, map_zero, smul_zero,
    add_zero]

theorem homotopy_key
    (hv : ∀ p q x, B'.dv (p + 1) q (h p (q + 1) x) = h p q (B.dv p q x))
    (h0 : ∀ q x, f.toFun 0 q x - g.toFun 0 q x = B'.dh 0 q (h 0 q x))
    (hs : ∀ p q x, f.toFun (p + 1) q x - g.toFun (p + 1) q x =
      B'.dh (p + 1) q (h (p + 1) q x) + h p q (B.dh p q x))
    (r p : ℕ) (hr : 2 ≤ r) (n : ℕ) (x : TotObj B n) (hx1 : InFilt B n p x)
    (hx2 : n = 0 ∨ InFilt B (n - 1) ((p : ℤ) - (r : ℤ)) (totDiffAll B n x)) :
    ∃ (z : TotObj B' n) (w : TotObj B' (n + 1)), InFilt B' n ((p : ℤ) - 1) z ∧
      InFilt B' (n + 1) ((p : ℤ) + (r : ℤ) - 1) w ∧
      totMap f n x - totMap g n x = z + totDiff B' n w := by
  have hw : InFilt B' (n + 1) ((p : ℤ) + (r : ℤ) - 1) (HT h n x) := by
    rw [inFilt_iff]
    intro a b hab ha
    cases a with
    | zero => exact tc_HT_zero h n x b hab
    | succ a =>
      rw [tc_HT_succ]
      have := (inFilt_iff _ _).1 hx1 a b (by omega) (by push_cast at ha ⊢; omega)
      rw [this, map_zero]
  cases n with
  | zero =>
    exact ⟨0, HT h 0 x, fun _ _ => rfl, hw, by rw [zero_add]; exact homotopy_tot_zero h f g h0 x⟩
  | succ m =>
    refine ⟨HT h m (totDiff B m x), HT h (m + 1) x, ?_, hw, ?_⟩
    · rw [inFilt_iff]
      intro a b hab ha
      cases a with
      | zero => exact tc_HT_zero h m _ b hab
      | succ a =>
        rw [tc_HT_succ]
        rcases hx2 with hx2 | hx2
        · omega
        · change InFilt B m _ (totDiff B m x) at hx2
          have := (inFilt_iff _ _).1 hx2 a b (by omega) (by push_cast at ha ⊢; omega)
          rw [this, map_zero]
    · rw [homotopy_tot_succ h f g hv h0 hs m x]
      exact add_comm _ _

/-- Horizontally homotopic bicomplex morphisms induce the same map on `E^r` for `r ≥ 2`. -/
theorem spec_homotopy
    (hv : ∀ p q x, B'.dv (p + 1) q (h p (q + 1) x) = h p q (B.dv p q x))
    (h0 : ∀ q x, f.toFun 0 q x - g.toFun 0 q x = B'.dh 0 q (h 0 q x))
    (hs : ∀ p q x, f.toFun (p + 1) q x - g.toFun (p + 1) q x =
      B'.dh (p + 1) q (h (p + 1) q x) + h p q (B.dh p q x))
    (r p q : ℕ) (hr : 2 ≤ r) : specMap f r p q = specMap g r p q := by
  funext e
  induction e using Quot.ind with
  | mk x =>
    apply Quot.sound
    obtain ⟨z, w, hz, hw, he⟩ := homotopy_key h f g hv h0 hs r p hr (p + q) x.1 x.2.1 x.2.2
    exact ⟨z, w, hz, hw, he⟩

end Homotopy

end Tot

/-! Part B. The bicomplex axioms. -/

/-- Nat-indexed faces (zero outside the valid range). -/
def dN (X : SemisimplicialCh) (p q i : ℕ) : X.obj (p + 1) q →+ X.obj p q :=
  if h : i < p + 2 then X.d p q ⟨i, h⟩ else 0

theorem dN_eq (X : SemisimplicialCh) {p q i : ℕ} (h : i < p + 2) : dN X p q i = X.d p q ⟨i, h⟩ :=
  dif_pos h

theorem dN_dN (X : SemisimplicialCh) {p q i j : ℕ} (hij : i < j) (hj : j < p + 3)
    (x : X.obj (p + 2) q) :
    dN X p q i (dN X (p + 1) q j x) = dN X p q (j - 1) (dN X (p + 1) q i x) := by
  rw [dN_eq X (show i < p + 2 by omega), dN_eq X hj, dN_eq X (show j - 1 < p + 2 by omega),
    dN_eq X (show i < p + 3 by omega)]
  exact X.d_d p q ⟨i, by omega⟩ ⟨j, hj⟩ hij x

theorem dN_dv (X : SemisimplicialCh) (p q i : ℕ) (x : X.obj (p + 1) (q + 1)) :
    dN X p q i (X.dv (p + 1) q x) = X.dv p q (dN X p (q + 1) i x) := by
  unfold dN
  split_ifs
  · exact X.d_dv p q _ x
  · simp

theorem unnormDh_eq (X : SemisimplicialCh) (p q : ℕ) (x : X.obj (p + 1) q) :
    unnormDh X p q x = ∑ i ∈ Finset.range (p + 2), altSign i • dN X p q i x := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => altSign i • dN X p q i x)]
  show ∑ i : Fin (p + 2), altSign i.1 • X.d p q i x = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dN_eq X i.2]

theorem unnormDh_sq (X : SemisimplicialCh) (p q : ℕ) (x : X.obj (p + 2) q) :
    unnormDh X p q (unnormDh X (p + 1) q x) = 0 := by
  rw [unnormDh_eq, unnormDh_eq]
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun ij _ => if ij.1 < ij.2 then (ij.2 - 1, ij.1) else (ij.2, ij.1 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    dsimp only
    split_ifs with h
    · rw [dN_dN X h (by omega)]
      have : altSign (j - 1) = - altSign j := by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp [altSign_succ]
      rw [this, mul_comm (-altSign j) (altSign i), mul_neg, neg_smul, add_neg_cancel]
    · rw [dN_dN X (show j < i + 1 by omega) (by omega), Nat.add_sub_cancel, ← add_smul,
        altSign_succ, show altSign i * altSign j + altSign j * -altSign i = 0 by ring, zero_smul]
  · rintro ⟨i, j⟩ _ _
    split_ifs with h <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    split_ifs with h <;> simp only [Finset.mem_product, Finset.mem_range] <;> omega
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range] at hij
    by_cases h : i < j
    · have h' : ¬ (j - 1 < i) := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [h, h', if_true, if_false, e]
    · have h' : j < i + 1 := by omega
      simp only [h, h', if_true, if_false, Nat.add_sub_cancel]

theorem isBicomplex_unnorm (X : SemisimplicialCh) : IsBicomplex (unnormBicomplex X) := by
  refine ⟨fun p q x => X.dv_sq p q x, fun p q x => unnormDh_sq X p q x,
    fun p q (x : X.obj (p + 1) (q + 1)) => ?_⟩
  show X.dv p q (unnormDh X p (q + 1) x) = unnormDh X p q (X.dv (p + 1) q x)
  rw [unnormDh_eq, unnormDh_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, dN_dv]

theorem isBicomplex_norm (X : SemisimplicialCh) : IsBicomplex (normBicomplex X) := by
  refine ⟨fun p q x => ?_, fun p q x => ?_, fun p q x => ?_⟩
  · cases p with
    | zero => exact X.dv_sq 0 q x
    | succ p => exact Subtype.ext (X.dv_sq (p + 1) q x.1)
  · cases p with
    | zero =>
      show (altSign 1) • X.d 0 q ⟨1, by omega⟩ ((altSign 2) • X.d 1 q ⟨2, by omega⟩ x.1) = 0
      rw [map_zsmul, X.d_d 0 q ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) x.1]
      have hx : X.d 1 q ⟨1, by omega⟩ x.1 = 0 := x.2 (1 : Fin 2)
      rw [hx, map_zero, smul_zero, smul_zero]
    | succ p =>
      apply Subtype.ext
      show (altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩
          ((altSign (p + 3)) • X.d (p + 2) q ⟨p + 3, by omega⟩ x.1) = 0
      rw [map_zsmul, X.d_d (p + 1) q ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ (by simp) x.1]
      have hx : X.d (p + 2) q ⟨p + 2, by omega⟩ x.1 = 0 := x.2 ⟨p + 2, by omega⟩
      rw [hx, map_zero, smul_zero, smul_zero]
  · cases p with
    | zero =>
      show X.dv 0 q ((altSign 1) • X.d 0 (q + 1) ⟨1, by omega⟩ x.1) =
        (altSign 1) • X.d 0 q ⟨1, by omega⟩ (X.dv 1 q x.1)
      rw [map_zsmul, X.d_dv]
    | succ p =>
      apply Subtype.ext
      show X.dv (p + 1) q ((altSign (p + 2)) • X.d (p + 1) (q + 1) ⟨p + 2, by omega⟩ x.1) =
        (altSign (p + 2)) • X.d (p + 1) q ⟨p + 2, by omega⟩ (X.dv (p + 2) q x.1)
      rw [map_zsmul, X.d_dv]

/-! Part C. The Dold–Kan projection onto the normalized complex. -/

theorem KL_sum {M : Type} [AddCommGroup M] (T U : ℕ → M) (k m n1 n2 : ℕ)
    (h1 : n1 = k + 1 + 1 + m) (h2 : n2 = k + 1 + m)
    (hT : ∀ i < k, T i = 0) (hU : ∀ j < k, U j = 0) (hTk : T k + T (k + 1) = 0)
    (hTU : ∀ x < m, T (k + 1 + 1 + x) + U (k + 1 + x) = 0) :
    ∑ i ∈ Finset.range n1, T i + ∑ j ∈ Finset.range n2, U j = U k := by
  subst h1 h2
  rw [Finset.sum_range_add T (k + 1 + 1) m, Finset.sum_range_add U (k + 1) m,
    Finset.sum_range_succ T (k + 1), Finset.sum_range_succ T k, Finset.sum_range_succ U k,
    Finset.sum_eq_zero (fun i hi => hT i (Finset.mem_range.1 hi)),
    Finset.sum_eq_zero (fun i hi => hU i (Finset.mem_range.1 hi))]
  have h3 : ∑ x ∈ Finset.range m, T (k + 1 + 1 + x) + ∑ x ∈ Finset.range m, U (k + 1 + x) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun x hx => hTU x (Finset.mem_range.1 hx))
  calc _ = (T k + T (k + 1)) + (∑ x ∈ Finset.range m, T (k + 1 + 1 + x) +
        ∑ x ∈ Finset.range m, U (k + 1 + x)) + U k := by abel
    _ = U k := by rw [hTk, h3, zero_add, zero_add]

theorem KL_sum2 {M : Type} [AddCommGroup M] (T : ℕ → M) (k n : ℕ) (h : n = k + 1 + 1)
    (hT : ∀ i < k, T i = 0) (hTk : T k + T (k + 1) = 0) : ∑ i ∈ Finset.range n, T i = 0 := by
  subst h
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => hT i (Finset.mem_range.1 hi)), zero_add, hTk]

section DK

variable (X : SimplicialCh)

/-- Nat-indexed degeneracies (zero outside the valid range). -/
def sN (p q j : ℕ) : X.obj p q →+ X.obj (p + 1) q :=
  if h : j < p + 1 then X.s p q ⟨j, h⟩ else 0

theorem sN_eq {p q j : ℕ} (h : j < p + 1) : sN X p q j = X.s p q ⟨j, h⟩ := dif_pos h

theorem dN_sN_lt {p q i j : ℕ} (hij : i < j) (hj : j < p + 2) (x : X.obj (p + 1) q) :
    dN X.toSemisimplicialCh (p + 1) q i (sN X (p + 1) q j x) =
      sN X p q (j - 1) (dN X.toSemisimplicialCh p q i x) := by
  rw [sN_eq X hj, dN_eq _ (show i < p + 1 + 2 by omega), sN_eq X (show j - 1 < p + 1 by omega),
    dN_eq _ (show i < p + 2 by omega)]
  exact X.d_s_lt p q ⟨i, by omega⟩ ⟨j, hj⟩ hij x

theorem dN_sN_eq {p q j : ℕ} (hj : j < p + 1) (x : X.obj p q) :
    dN X.toSemisimplicialCh p q j (sN X p q j x) = x := by
  rw [sN_eq X hj, dN_eq _ (show j < p + 2 by omega)]
  exact X.d_s_eq p q ⟨j, hj⟩ x

theorem dN_sN_succ {p q j : ℕ} (hj : j < p + 1) (x : X.obj p q) :
    dN X.toSemisimplicialCh p q (j + 1) (sN X p q j x) = x := by
  rw [sN_eq X hj, dN_eq _ (show j + 1 < p + 2 by omega)]
  exact X.d_s_succ p q ⟨j, hj⟩ x

theorem dN_sN_gt {p q i j : ℕ} (hij : j + 1 < i) (hi : i < p + 3) (x : X.obj (p + 1) q) :
    dN X.toSemisimplicialCh (p + 1) q i (sN X (p + 1) q j x) =
      sN X p q j (dN X.toSemisimplicialCh p q (i - 1) x) := by
  rw [sN_eq X (show j < p + 1 + 1 by omega), dN_eq _ (show i < p + 1 + 2 by omega),
    sN_eq X (show j < p + 1 by omega), dN_eq _ (show i - 1 < p + 2 by omega)]
  exact X.d_s_gt p q ⟨i, hi⟩ ⟨j, by omega⟩ hij x

theorem sN_dv (p q j : ℕ) (x : X.obj p (q + 1)) :
    sN X p q j (X.dv p q x) = X.dv (p + 1) q (sN X p (q + 1) j x) := by
  unfold sN
  split_ifs with h
  · exact X.s_dv p q _ x
  · simp

/-- The signed degeneracy `h_k = (-1)^{k+1} s_k` (zero in degrees below `k`). -/
def hh (k p q : ℕ) : X.obj p q →+ X.obj (p + 1) q where
  toFun x := if k ≤ p then altSign (k + 1) • sN X p q k x else 0
  map_zero' := by simp
  map_add' x y := by split_ifs <;> simp [smul_add]

theorem hh_apply (k p q : ℕ) (x : X.obj p q) :
    hh X k p q x = if k ≤ p then altSign (k + 1) • sN X p q k x else 0 := rfl

theorem hh_of_le {k p : ℕ} (h : k ≤ p) (q : ℕ) (x : X.obj p q) :
    hh X k p q x = altSign (k + 1) • sN X p q k x := if_pos h

theorem hh_of_lt {k p : ℕ} (h : p < k) (q : ℕ) (x : X.obj p q) : hh X k p q x = 0 :=
  if_neg (by omega)

/-- `Hσ_k = dh h_k + h_k dh`. -/
def Hs (k : ℕ) : ∀ p q, X.obj p q →+ X.obj p q
  | 0, q => (unnormDh X.toSemisimplicialCh 0 q).comp (hh X k 0 q)
  | p + 1, q => (unnormDh X.toSemisimplicialCh (p + 1) q).comp (hh X k (p + 1) q) +
      (hh X k p q).comp (unnormDh X.toSemisimplicialCh p q)

theorem Hs_zero_apply (k q : ℕ) (x : X.obj 0 q) :
    Hs X k 0 q x = unnormDh X.toSemisimplicialCh 0 q (hh X k 0 q x) := rfl

theorem Hs_succ_apply (k p q : ℕ) (x : X.obj (p + 1) q) :
    Hs X k (p + 1) q x = unnormDh X.toSemisimplicialCh (p + 1) q (hh X k (p + 1) q x) +
      hh X k p q (unnormDh X.toSemisimplicialCh p q x) := rfl

/-- `P_{k+1} = (1 + Hσ_k) P_k`. -/
def Pk : ℕ → ∀ p q, X.obj p q →+ X.obj p q
  | 0, _, _ => AddMonoidHom.id _
  | k + 1, p, q => (AddMonoidHom.id _ + Hs X k p q).comp (Pk k p q)

/-- `G_{k+1} = G_k + h_k P_k`, so that `P_k - 1 = dh G_k + G_k dh`. -/
def Gk : ℕ → ∀ p q, X.obj p q →+ X.obj (p + 1) q
  | 0, _, _ => 0
  | k + 1, p, q => Gk k p q + (hh X k p q).comp (Pk X k p q)

theorem Pk_succ (k p q : ℕ) (x : X.obj p q) :
    Pk X (k + 1) p q x = Pk X k p q x + Hs X k p q (Pk X k p q x) := rfl

theorem Gk_zero (p q : ℕ) (x : X.obj p q) : Gk X 0 p q x = 0 := rfl

theorem Gk_succ (k p q : ℕ) (x : X.obj p q) :
    Gk X (k + 1) p q x = Gk X k p q x + hh X k p q (Pk X k p q x) := rfl

theorem Hs_dh (k p q : ℕ) (z : X.obj (p + 1) q) :
    unnormDh X.toSemisimplicialCh p q (Hs X k (p + 1) q z) =
      Hs X k p q (unnormDh X.toSemisimplicialCh p q z) := by
  rw [Hs_succ_apply, map_add, unnormDh_sq, zero_add]
  cases p with
  | zero => rfl
  | succ p => rw [Hs_succ_apply, unnormDh_sq, map_zero, add_zero]

theorem Pk_dh (k p q : ℕ) (z : X.obj (p + 1) q) :
    unnormDh X.toSemisimplicialCh p q (Pk X k (p + 1) q z) =
      Pk X k p q (unnormDh X.toSemisimplicialCh p q z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Pk_succ, Pk_succ, map_add, Hs_dh, ih]

theorem Pk_homot0 (k q : ℕ) (z : X.obj 0 q) :
    Pk X k 0 q z - z = unnormDh X.toSemisimplicialCh 0 q (Gk X k 0 q z) := by
  induction k with
  | zero => rw [Gk_zero, map_zero]; exact sub_self z
  | succ k ih =>
    rw [Pk_succ, Gk_succ, map_add, Hs_zero_apply, ← ih]
    abel

theorem Pk_homotS (k p q : ℕ) (z : X.obj (p + 1) q) :
    Pk X k (p + 1) q z - z = unnormDh X.toSemisimplicialCh (p + 1) q (Gk X k (p + 1) q z) +
      Gk X k p q (unnormDh X.toSemisimplicialCh p q z) := by
  induction k with
  | zero => rw [Gk_zero, Gk_zero, map_zero, add_zero]; exact sub_self z
  | succ k ih =>
    rw [Pk_succ, Gk_succ, Gk_succ, Hs_succ_apply, map_add, Pk_dh, ← sub_eq_zero]
    have e : Pk X k (p + 1) q z + (unnormDh X.toSemisimplicialCh (p + 1) q
          (hh X k (p + 1) q (Pk X k (p + 1) q z)) +
          hh X k p q (Pk X k p q (unnormDh X.toSemisimplicialCh p q z))) - z -
        (unnormDh X.toSemisimplicialCh (p + 1) q (Gk X k (p + 1) q z) +
          unnormDh X.toSemisimplicialCh (p + 1) q (hh X k (p + 1) q (Pk X k (p + 1) q z)) +
          (Gk X k p q (unnormDh X.toSemisimplicialCh p q z) +
            hh X k p q (Pk X k p q (unnormDh X.toSemisimplicialCh p q z)))) =
        (Pk X k (p + 1) q z - z) -
          (unnormDh X.toSemisimplicialCh (p + 1) q (Gk X k (p + 1) q z) +
            Gk X k p q (unnormDh X.toSemisimplicialCh p q z)) := by abel
    rw [e, ih, sub_self]

theorem KLcore (p q k : ℕ) (hk : k ≤ p) (z : X.obj (p + 1) q)
    (hz : ∀ i < k, dN X.toSemisimplicialCh p q i z = 0) :
    unnormDh X.toSemisimplicialCh (p + 1) q (sN X (p + 1) q k z) +
        sN X p q k (unnormDh X.toSemisimplicialCh p q z) =
      altSign k • sN X p q k (dN X.toSemisimplicialCh p q k z) := by
  rw [unnormDh_eq, unnormDh_eq, map_sum]
  refine (KL_sum _ _ k (p + 1 - k) (p + 1 + 2) (p + 2) (by omega) (by omega) ?_ ?_ ?_ ?_).trans ?_
  · intro i hi
    rw [dN_sN_lt X hi (by omega), hz i hi, map_zero, smul_zero]
  · intro j hj
    rw [hz j hj, smul_zero, map_zero]
  · rw [dN_sN_eq X (by omega), dN_sN_succ X (by omega), altSign_succ, neg_smul, add_neg_cancel]
  · intro x hx
    rw [dN_sN_gt X (by omega) (by omega), map_zsmul, show k + 1 + 1 + x - 1 = k + 1 + x by omega,
      show k + 1 + 1 + x = k + 1 + x + 1 by omega, altSign_succ, neg_smul, neg_add_cancel]
  · rw [map_zsmul]

theorem KLtopS (p q : ℕ) (z : X.obj (p + 1) q)
    (hz : ∀ i < p + 1, dN X.toSemisimplicialCh p q i z = 0) :
    unnormDh X.toSemisimplicialCh (p + 1) q (sN X (p + 1) q (p + 1) z) = 0 := by
  rw [unnormDh_eq]
  refine KL_sum2 _ (p + 1) (p + 1 + 2) (by omega) ?_ ?_
  · intro i hi
    rw [dN_sN_lt X hi (by omega), hz i hi, map_zero, smul_zero]
  · rw [dN_sN_eq X (by omega), dN_sN_succ X (by omega), altSign_succ (p + 1), neg_smul,
      add_neg_cancel]

theorem KLtop0 (q : ℕ) (z : X.obj 0 q) :
    unnormDh X.toSemisimplicialCh 0 q (sN X 0 q 0 z) = 0 := by
  rw [unnormDh_eq]
  refine KL_sum2 _ 0 (0 + 2) (by omega) (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_
  rw [dN_sN_eq X (by omega), dN_sN_succ X (by omega), altSign_succ, neg_smul, add_neg_cancel]

theorem KL1 (p q k : ℕ) (hk : k ≤ p) (z : X.obj (p + 1) q)
    (hz : ∀ i < k, dN X.toSemisimplicialCh p q i z = 0) :
    Hs X k (p + 1) q z = -(sN X p q k (dN X.toSemisimplicialCh p q k z)) := by
  rw [Hs_succ_apply, hh_of_le X (by omega : k ≤ p + 1), hh_of_le X hk, map_zsmul, ← smul_add,
    KLcore X p q k hk z hz, smul_smul, altSign_succ, neg_mul, altSign_mul_self, neg_smul, one_smul]

theorem KL2 (p q k : ℕ) (hk : p + 1 ≤ k) (z : X.obj (p + 1) q)
    (hz : ∀ i < p + 1, dN X.toSemisimplicialCh p q i z = 0) : Hs X k (p + 1) q z = 0 := by
  rw [Hs_succ_apply, hh_of_lt X (show p < k by omega), add_zero]
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h
    rw [hh_of_le X le_rfl, map_zsmul, KLtopS X p q z hz, smul_zero]
  · rw [hh_of_lt X h, map_zero]

theorem Hs0 (k q : ℕ) (z : X.obj 0 q) : Hs X k 0 q z = 0 := by
  rw [Hs_zero_apply]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rw [hh_of_le X le_rfl, map_zsmul, KLtop0 X q z, smul_zero]
  · rw [hh_of_lt X h, map_zero]

theorem Pk0 (k q : ℕ) (z : X.obj 0 q) : Pk X k 0 q z = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Pk_succ, ih, Hs0, add_zero]

theorem Pk_faces (k p q : ℕ) (y : X.obj (p + 1) q) :
    ∀ i < min k (p + 1), dN X.toSemisimplicialCh p q i (Pk X k (p + 1) q y) = 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [Pk_succ]
    by_cases hk : k ≤ p
    · have hz : ∀ i < k, dN X.toSemisimplicialCh p q i (Pk X k (p + 1) q y) = 0 :=
        fun i hi => ih i (by omega)
      rw [KL1 X p q k hk _ hz, map_add, map_neg]
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [hz i hik, zero_add, neg_eq_zero]
        cases p with
        | zero => omega
        | succ p =>
          rw [dN_sN_lt X hik (by omega), dN_dN X.toSemisimplicialCh hik (by omega), hz i hik,
            map_zero, map_zero]
      · obtain rfl : i = k := by omega
        rw [dN_sN_eq X (by omega), add_neg_cancel]
    · have hz : ∀ i < p + 1, dN X.toSemisimplicialCh p q i (Pk X k (p + 1) q y) = 0 :=
        fun i hi => ih i (by omega)
      rw [KL2 X p q k (by omega) _ hz, add_zero]
      exact hz i (by omega)

theorem Pk_on_N (k p q : ℕ) (y : X.obj (p + 1) q)
    (hy : ∀ i < p + 1, dN X.toSemisimplicialCh p q i y = 0) : Pk X k (p + 1) q y = y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Pk_succ, ih]
    by_cases hk : k ≤ p
    · rw [KL1 X p q k hk y (fun i hi => hy i (by omega)), hy k (by omega), map_zero, neg_zero,
        add_zero]
    · rw [KL2 X p q k (by omega) y hy, add_zero]

theorem Pk_stab (p q : ℕ) (y : X.obj p q) : Pk X (p + 1 + 1) p q y = Pk X (p + 1) p q y := by
  cases p with
  | zero => rw [Pk0, Pk0]
  | succ p =>
    rw [Pk_succ X (p + 1 + 1),
      KL2 X p q (p + 1 + 1) (by omega) _ (fun i hi => Pk_faces X (p + 1 + 1) p q y i (by omega)),
      add_zero]

theorem Gk_stab (p q : ℕ) (y : X.obj p q) : Gk X (p + 1 + 1) p q y = Gk X (p + 1) p q y := by
  rw [Gk_succ, hh_of_lt X (by omega : p < p + 1), add_zero]

theorem hh_dv (k p q : ℕ) (x : X.obj p (q + 1)) :
    X.dv (p + 1) q (hh X k p (q + 1) x) = hh X k p q (X.dv p q x) := by
  rw [hh_apply, hh_apply]
  split_ifs
  · rw [map_zsmul, sN_dv]
  · rw [map_zero]

theorem dh_dvX (p q : ℕ) (x : X.obj (p + 1) (q + 1)) :
    X.dv p q (unnormDh X.toSemisimplicialCh p (q + 1) x) =
      unnormDh X.toSemisimplicialCh p q (X.dv (p + 1) q x) :=
  (isBicomplex_unnorm X.toSemisimplicialCh).2.2 p q x

theorem Hs_dv (k p q : ℕ) (x : X.obj p (q + 1)) :
    X.dv p q (Hs X k p (q + 1) x) = Hs X k p q (X.dv p q x) := by
  cases p with
  | zero => rw [Hs_zero_apply, Hs_zero_apply, dh_dvX, hh_dv]
  | succ p => rw [Hs_succ_apply, Hs_succ_apply, map_add, dh_dvX, hh_dv, hh_dv, dh_dvX]

theorem Pk_dv (k p q : ℕ) (x : X.obj p (q + 1)) :
    X.dv p q (Pk X k p (q + 1) x) = Pk X k p q (X.dv p q x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Pk_succ, Pk_succ, map_add, Hs_dv, ih]

theorem Gk_dv (k p q : ℕ) (x : X.obj p (q + 1)) :
    X.dv (p + 1) q (Gk X k p (q + 1) x) = Gk X k p q (X.dv p q x) := by
  induction k with
  | zero => rw [Gk_zero, Gk_zero, map_zero]
  | succ k ih => rw [Gk_succ, Gk_succ, map_add, ih, hh_dv, Pk_dv]

/-- The stable projection `P_∞` in degree `p`. -/
def Pinf (p q : ℕ) : X.obj p q →+ X.obj p q := Pk X (p + 1) p q

/-- The stable homotopy `G_∞` in degree `p`. -/
def Ginf (p q : ℕ) : X.obj p q →+ X.obj (p + 1) q := Gk X (p + 1) p q

theorem Pinf_dh (p q : ℕ) (z : X.obj (p + 1) q) :
    unnormDh X.toSemisimplicialCh p q (Pinf X (p + 1) q z) =
      Pinf X p q (unnormDh X.toSemisimplicialCh p q z) := by
  unfold Pinf
  rw [Pk_dh]
  exact Pk_stab X p q _

theorem Pinf_homotS (p q : ℕ) (z : X.obj (p + 1) q) :
    Pinf X (p + 1) q z - z = unnormDh X.toSemisimplicialCh (p + 1) q (Ginf X (p + 1) q z) +
      Ginf X p q (unnormDh X.toSemisimplicialCh p q z) := by
  unfold Pinf Ginf
  rw [Pk_homotS]
  exact congrArg _ (Gk_stab X p q _)

theorem Pinf_faces (p q : ℕ) (y : X.obj (p + 1) q) (i : Fin (p + 1)) :
    X.d p q ⟨i.1, by omega⟩ (Pinf X (p + 1) q y) = 0 := by
  have h := Pk_faces X (p + 1 + 1) p q y i.1 (by omega)
  rwa [dN_eq _ (by omega)] at h

/-- The projection `C(X) → N(X)` in each bidegree. -/
def piNFun : ∀ p q, X.obj p q →+ NormObj X.toSemisimplicialCh p q
  | 0, q => Pinf X 0 q
  | p + 1, q =>
    { toFun := fun y => ⟨Pinf X (p + 1) q y, Pinf_faces X p q y⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }

theorem normInclFun_inj (Z : SemisimplicialCh) : ∀ p q, Function.Injective (normInclFun Z p q)
  | 0, _ => fun _ _ h => h
  | _ + 1, _ => fun _ _ h => Subtype.ext h

theorem normInclFun_piN (p q : ℕ) (y : X.obj p q) :
    normInclFun X.toSemisimplicialCh p q (piNFun X p q y) = Pinf X p q y := by
  cases p <;> rfl

/-- The projection `C(X) → N(X)` as a bicomplex morphism. -/
def piN : BicomplexHom (unnormBicomplex X.toSemisimplicialCh) (normBicomplex X.toSemisimplicialCh) where
  toFun := piNFun X
  comm_dv p q x := by
    cases p with
    | zero => exact (Pk_dv X 1 0 q x).symm
    | succ p => exact Subtype.ext (Pk_dv X (p + 1 + 1) (p + 1) q x).symm
  comm_dh p q (x : X.obj (p + 1) q) := by
    apply normInclFun_inj _ p q
    have h := (normIncl X.toSemisimplicialCh).comm_dh p q (piNFun X (p + 1) q x)
    refine Eq.trans ?_ h.symm
    show normInclFun X.toSemisimplicialCh p q (piNFun X p q (unnormDh X.toSemisimplicialCh p q x)) =
      unnormDh X.toSemisimplicialCh p q
        (normInclFun X.toSemisimplicialCh (p + 1) q (piNFun X (p + 1) q x))
    rw [normInclFun_piN X p q, normInclFun_piN X (p + 1) q x, Pinf_dh]

theorem piN_normIncl (p q : ℕ) (y : (normBicomplex X.toSemisimplicialCh).obj p q) :
    (bcomp (piN X) (normIncl X.toSemisimplicialCh)).toFun p q y =
      (bid (normBicomplex X.toSemisimplicialCh)).toFun p q y := by
  cases p with
  | zero => exact Pk0 X 1 q y
  | succ p =>
    apply Subtype.ext
    exact Pk_on_N X (p + 1 + 1) p q y.1 (fun i hi => by rw [dN_eq _ (by omega)]; exact y.2 ⟨i, hi⟩)

theorem spec_piN_incl (r p q : ℕ) (e : SpecE (normBicomplex X.toSemisimplicialCh) r p q) :
    specMap (piN X) r p q (specMap (normIncl X.toSemisimplicialCh) r p q e) = e := by
  have h1 := congrFun (specMap_comp (piN X) (normIncl X.toSemisimplicialCh) r p q) e
  rw [Function.comp_apply] at h1
  rw [← h1, specMap_congr (f' := bid _) (piN_normIncl X), specMap_id]
  rfl

theorem spec_incl_piN (r p q : ℕ) (hr : 2 ≤ r)
    (e : SpecE (unnormBicomplex X.toSemisimplicialCh) r p q) :
    specMap (normIncl X.toSemisimplicialCh) r p q (specMap (piN X) r p q e) = e := by
  have h1 := congrFun (specMap_comp (normIncl X.toSemisimplicialCh) (piN X) r p q) e
  rw [Function.comp_apply] at h1
  rw [← h1, spec_homotopy (fun p q => Ginf X p q) (bcomp (normIncl X.toSemisimplicialCh) (piN X))
    (bid _) (fun p q x => Gk_dv X (p + 1) p q x) (fun q x => Pk_homot0 X 1 q x)
    (fun p q x => Pinf_homotS X p q x) r p q hr, specMap_id]
  rfl

theorem normIncl_specBij (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normIncl X.toSemisimplicialCh) r p q) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨specMap (piN X) r p q, spec_piN_incl X r p q, spec_incl_piN X r p q hr⟩

theorem piN_specBij (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (specMap (piN X) r p q) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨specMap (normIncl X.toSemisimplicialCh) r p q, spec_incl_piN X r p q hr, spec_piN_incl X r p q⟩

end DK

/-! Part 4. Isomorphic semisimplicial restrictions. -/

theorem part4 (X X' : SimplicialCh)
    (iso : SemisimplicialChIso X.toSemisimplicialCh X'.toSemisimplicialCh) (r p q : ℕ) :
    (∃ Phi : SpecE (normBicomplex X.toSemisimplicialCh) r p q →
             SpecE (normBicomplex X'.toSemisimplicialCh) r p q,
      IsInducedSpecMap (normMap iso.hom) r p q Phi ∧ Function.Bijective Phi) ∧
    (∃ Psi : SpecE (unnormBicomplex X.toSemisimplicialCh) r p q →
             SpecE (unnormBicomplex X'.toSemisimplicialCh) r p q,
      IsInducedSpecMap (unnormMap iso.hom) r p q Psi ∧ Function.Bijective Psi) := by
  refine ⟨⟨_, specMap_induced _ r p q, ?_⟩, ⟨_, specMap_induced _ r p q, ?_⟩⟩
  · refine specMap_bij_of_inv _ (normMap iso.inv) ?_ ?_ r p q
    · intro p q y
      cases p with
      | zero => exact iso.left_inv 0 q y
      | succ p => exact Subtype.ext (iso.left_inv (p + 1) q y.1)
    · intro p q y
      cases p with
      | zero => exact iso.right_inv 0 q y
      | succ p => exact Subtype.ext (iso.right_inv (p + 1) q y.1)
  · exact specMap_bij_of_inv (unnormMap iso.hom) (unnormMap iso.inv) (fun p q y => iso.left_inv p q y)
      (fun p q y => iso.right_inv p q y) r p q

/-! Part 3. Sharpness at `r = 0, 1`. -/

/-- Coface on natural numbers. -/
def dl (i a : ℕ) : ℕ := if a < i then a else a + 1

/-- Codegeneracy on natural numbers. -/
def sg (j a : ℕ) : ℕ := if a ≤ j then a else a - 1

theorem dl_dl {i j a : ℕ} (h : i < j) : dl j (dl i a) = dl i (dl (j - 1) a) := by
  unfold dl; split_ifs <;> omega

theorem sg_sg {i j a : ℕ} (h : i ≤ j) : sg j (sg i a) = sg i (sg (j + 1) a) := by
  unfold sg; split_ifs <;> omega

theorem sg_dl_lt {i j a : ℕ} (h : i < j) : sg j (dl i a) = dl i (sg (j - 1) a) := by
  unfold sg dl; split_ifs <;> omega

theorem sg_dl_eq {j a : ℕ} : sg j (dl j a) = a := by
  unfold sg dl; split_ifs <;> omega

theorem sg_dl_succ {j a : ℕ} : sg j (dl (j + 1) a) = a := by
  unfold sg dl; split_ifs <;> omega

theorem sg_dl_gt {i j a : ℕ} (h : j + 1 < i) : sg j (dl i a) = dl (i - 1) (sg j a) := by
  unfold sg dl; split_ifs <;> omega

theorem dl_inj {i a b : ℕ} : dl i a = dl i b ↔ a = b := by
  unfold dl; split_ifs <;> omega

/-- Coface on `Fin`. -/
def dF {p : ℕ} (i : Fin (p + 2)) (a : Fin (p + 1)) : Fin (p + 2) :=
  ⟨dl i.1 a.1, by have := i.2; have := a.2; unfold dl; split_ifs <;> omega⟩

/-- Codegeneracy on `Fin`. -/
def sF {p : ℕ} (j : Fin (p + 1)) (a : Fin (p + 2)) : Fin (p + 1) :=
  ⟨sg j.1 a.1, by have := j.2; have := a.2; unfold sg; split_ifs <;> omega⟩

theorem dF_val {p : ℕ} (i : Fin (p + 2)) (a : Fin (p + 1)) : (dF i a).1 = dl i.1 a.1 := rfl

theorem sF_val {p : ℕ} (j : Fin (p + 1)) (a : Fin (p + 2)) : (sF j a).1 = sg j.1 a.1 := rfl

/-- Faces of the test object. -/
def ztD (p : ℕ) (i : Fin (p + 2)) :
    (Fin (p + 2) → Fin (p + 2) → ℤ) →+ (Fin (p + 1) → Fin (p + 1) → ℤ) where
  toFun F a b := F (dF i a) (dF i b)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Degeneracies of the test object. -/
def ztS (p : ℕ) (j : Fin (p + 1)) :
    (Fin (p + 1) → Fin (p + 1) → ℤ) →+ (Fin (p + 2) → Fin (p + 2) → ℤ) where
  toFun F a b := F (sF j a) (sF j b)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ztD_apply (p : ℕ) (i : Fin (p + 2)) (F : Fin (p + 2) → Fin (p + 2) → ℤ)
    (a b : Fin (p + 1)) : ztD p i F a b = F (dF i a) (dF i b) := rfl

theorem ztS_apply (p : ℕ) (j : Fin (p + 1)) (F : Fin (p + 1) → Fin (p + 1) → ℤ)
    (a b : Fin (p + 2)) : ztS p j F a b = F (sF j a) (sF j b) := rfl

theorem app2_congr {α : Type} (x : α → α → ℤ) {a a' b b' : α} (ha : a = a') (hb : b = b') :
    x a b = x a' b' := by rw [ha, hb]

/-- The test simplicial object `p ↦ ℤ^{[p] × [p]}` (constant in `q`, zero vertical differential). -/
def Zt : SimplicialCh where
  obj p _ := Fin (p + 1) → Fin (p + 1) → ℤ
  inst _ _ := inferInstance
  dv _ _ := 0
  dv_sq _ _ _ := rfl
  d p _ i := ztD p i
  d_dv p q i x := by simp
  d_d p q i j hij x := by
    funext a b
    simp only [ztD_apply]
    exact app2_congr x (Fin.ext (by simp only [dF_val]; exact dl_dl hij))
      (Fin.ext (by simp only [dF_val]; exact dl_dl hij))
  s p _ j := ztS p j
  s_dv p q j x := by simp
  s_s p q i j hij x := by
    funext a b
    simp only [ztS_apply]
    exact app2_congr x (Fin.ext (by simp only [sF_val]; exact sg_sg hij))
      (Fin.ext (by simp only [sF_val]; exact sg_sg hij))
  d_s_lt p q i j hij x := by
    funext a b
    simp only [ztS_apply, ztD_apply]
    exact app2_congr x (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_lt hij))
      (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_lt hij))
  d_s_eq p q j x := by
    funext a b
    simp only [ztS_apply, ztD_apply]
    exact app2_congr x (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_eq))
      (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_eq))
  d_s_succ p q j x := by
    funext a b
    simp only [ztS_apply, ztD_apply]
    exact app2_congr x (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_succ))
      (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_succ))
  d_s_gt p q i j hij x := by
    funext a b
    simp only [ztS_apply, ztD_apply]
    exact app2_congr x (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_gt hij))
      (Fin.ext (by simp only [sF_val, dF_val]; exact sg_dl_gt hij))

/-- The constant simplicial chain complex `ℤ`. -/
def X0 : SimplicialCh where
  obj _ _ := ℤ
  inst _ _ := inferInstance
  dv _ _ := 0
  dv_sq _ _ _ := rfl
  d _ _ _ := AddMonoidHom.id ℤ
  d_dv _ _ _ _ := rfl
  d_d _ _ _ _ _ _ := rfl
  s _ _ _ := AddMonoidHom.id ℤ
  s_dv _ _ _ _ := rfl
  s_s _ _ _ _ _ _ := rfl
  d_s_lt _ _ _ _ _ _ := rfl
  d_s_eq _ _ _ _ := rfl
  d_s_succ _ _ _ _ := rfl
  d_s_gt _ _ _ _ _ _ := rfl

/-- The off-diagonal indicator. -/
def zz (p : ℕ) : Fin (p + 1) → Fin (p + 1) → ℤ := fun a b => if a.1 = b.1 then 0 else 1

theorem gZ_comm_dv (p : ℕ) (x : ℤ) :
    zmultiplesHom (Fin (p + 1) → Fin (p + 1) → ℤ) (zz p) ((0 : ℤ →+ ℤ) x) =
      (0 : (Fin (p + 1) → Fin (p + 1) → ℤ) →+ (Fin (p + 1) → Fin (p + 1) → ℤ))
        (zmultiplesHom _ (zz p) x) := by
  rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]

theorem gZ_comm_d (p : ℕ) (i : Fin (p + 2)) (x : ℤ) :
    zmultiplesHom (Fin (p + 1) → Fin (p + 1) → ℤ) (zz p) x =
      ztD p i (zmultiplesHom (Fin (p + 2) → Fin (p + 2) → ℤ) (zz (p + 1)) x) := by
  funext a b
  simp only [zmultiplesHom_apply, ztD_apply, Pi.smul_apply, zz, dF_val, dl_inj]

/-- The semisimplicial map `ℤ → Zt` sending `1` to the off-diagonal indicator. -/
def gZ : SemisimplicialChHom X0.toSemisimplicialCh Zt.toSemisimplicialCh where
  toFun p _ := zmultiplesHom _ (zz p)
  comm_dv p _ x := gZ_comm_dv p x
  comm_d p _ i x := gZ_comm_d p i x

theorem X0_norm1 (a b : NormObj X0.toSemisimplicialCh 1 0) : a = b :=
  Subtype.ext ((a.2 0).trans (b.2 0).symm)

theorem X0_spec_sub (r : ℕ) (u v : SpecE (normBicomplex X0.toSemisimplicialCh) r 1 0) :
    u = v := by
  induction u using Quot.ind with
  | mk x =>
    induction v using Quot.ind with
    | mk y =>
      apply Quot.sound
      refine ⟨x.1 - y.1, 0, ?_, fun _ _ => rfl, by rw [totDiff_zero]; exact (add_zero _).symm⟩
      rintro ⟨i, hi⟩ hi'
      have h1 : i = 1 := by simp only at hi'; omega
      subst h1
      exact X0_norm1 _ _

/-- Evaluation at the off-diagonal entry `(0, 1)`. -/
def ev01 (F : Fin 2 → Fin 2 → ℤ) : ℤ := F 0 1

/-- The inclusion `N(X) → X`, typed on the bicomplex objects. -/
def nInc (X : SemisimplicialCh) (p q : ℕ) : (normBicomplex X).obj p q →+ X.obj p q :=
  normInclFun X p q

theorem nInc_dv (X : SemisimplicialCh) (p q : ℕ) (x : (normBicomplex X).obj p (q + 1)) :
    nInc X p q ((normBicomplex X).dv p q x) = X.dv p q (nInc X p (q + 1) x) :=
  (normIncl X).comm_dv p q x

/-- Build an element of `Z^r_{1,0}` for `r ≤ 1` (all conditions are vacuous). -/
def mkZ1 (B : BicomplexData) (r : ℕ) (hr : r ≤ 1) (x : TotObj B 1) : SpecZ B r 1 0 :=
  ⟨x, fun i hi => absurd hi (by have := i.2; omega),
    Or.inr (fun i hi => absurd hi (by have := i.2; omega))⟩

section Sharp

variable (Y : SimplicialCh) (eta : SemisimplicialChHom X0.toSemisimplicialCh Y.toSemisimplicialCh)

/-- The image of the generator `1 ∈ ℤ = X0_{1,0}`. -/
def eY : Y.obj 1 0 := eta.toFun 1 0 (1 : ℤ)

/-- The normalized element `e - s_0 d_0 e`. -/
def yY : Y.obj 1 0 := eY Y eta - Y.s 0 0 ⟨0, by omega⟩ (Y.d 0 0 ⟨0, by omega⟩ (eY Y eta))

theorem yY_norm : ∀ i : Fin (0 + 1), Y.d 0 0 ⟨i.1, by omega⟩ (yY Y eta) = 0 := by
  rintro ⟨i, hi⟩
  obtain rfl : i = 0 := by omega
  unfold yY
  rw [map_sub, Y.d_s_eq 0 0 ⟨0, by omega⟩, sub_self]

/-- The normalized element as an element of `N_{1,0}(Y)`. -/
def nyY : NormObj Y.toSemisimplicialCh 1 0 := ⟨yY Y eta, yY_norm Y eta⟩

/-- Components of the total element concentrated in bidegree `(1, 0)`. -/
def xyc : ∀ a b, a + b = 1 → (normBicomplex Y.toSemisimplicialCh).obj a b
  | 0, _, _ => 0
  | 1, 0, _ => nyY Y eta
  | 1, _ + 1, h => absurd h (by omega)
  | _ + 2, _, h => absurd h (by omega)

variable (f : SimplicialChHom Y Zt)

/-- The functional on `Tot_1(N Y)` detecting the class of `e - s_0 d_0 e`. -/
def psi (x : TotObj (normBicomplex Y.toSemisimplicialCh) 1) : ℤ :=
  ev01 (f.toFun 1 0 (nInc Y.toSemisimplicialCh 1 0 (tc _ x 1 0 rfl)))

theorem psi_sub (x y : TotObj (normBicomplex Y.toSemisimplicialCh) 1) :
    psi Y f (x - y) = psi Y f x - psi Y f y := by
  unfold psi; rw [tc_sub, map_sub, map_sub]; rfl

theorem psi_add (x y : TotObj (normBicomplex Y.toSemisimplicialCh) 1) :
    psi Y f (x + y) = psi Y f x + psi Y f y := by
  unfold psi; rw [tc_add, map_add, map_add]; rfl

theorem psi_zero : psi Y f 0 = 0 := by
  unfold psi; rw [tc_zero, map_zero, map_zero]; rfl

theorem psi_rel (r : ℕ) (hr : r ≤ 1) (x y : SpecZ (normBicomplex Y.toSemisimplicialCh) r 1 0)
    (h : SpecRel _ r 1 0 x y) : psi Y f x.1 = psi Y f y.1 := by
  obtain ⟨z, w, hz, hw, he⟩ := h
  have h1 : psi Y f z = 0 := by
    unfold psi
    rw [(inFilt_iff _ _).1 hz 1 0 rfl (by omega), map_zero, map_zero]; rfl
  have h2 : psi Y f (totDiff _ 1 w) = 0 := by
    unfold psi
    rw [tc_totDiff, (inFilt_iff _ _).1 hw 2 0 rfl (by omega), map_zero, zero_add,
      map_zsmul, map_zsmul, nInc_dv, f.comm_dv]
    show ev01 (altSign 1 • (0 : Fin 2 → Fin 2 → ℤ)) = 0
    rw [smul_zero]; rfl
  have := congrArg (psi Y f) he
  rw [psi_sub, psi_add, h1, h2] at this
  omega

theorem psi_xy (hf : ∀ p q x, f.toFun p q (eta.toFun p q x) = gZ.toFun p q x) :
    psi Y f (mkTot _ 1 (xyc Y eta)) = 1 := by
  unfold psi
  rw [tc_mkTot]
  show ev01 (f.toFun 1 0 (yY Y eta)) = 1
  have hs : f.toFun 1 0 (Y.s 0 0 ⟨0, by omega⟩ (Y.d 0 0 ⟨0, by omega⟩ (eY Y eta))) =
      Zt.s 0 0 ⟨0, by omega⟩ (f.toFun 0 0 (Y.d 0 0 ⟨0, by omega⟩ (eY Y eta))) :=
    f.comm_s 0 0 _ _
  have hd : f.toFun 0 0 (Y.d 0 0 ⟨0, by omega⟩ (eY Y eta)) =
      Zt.d 0 0 ⟨0, by omega⟩ (f.toFun 1 0 (eY Y eta)) :=
    f.comm_d 0 0 _ _
  have he : f.toFun 1 0 (eY Y eta) = gZ.toFun 1 0 (1 : ℤ) := hf 1 0 (1 : ℤ)
  unfold yY
  rw [map_sub, hs, hd, he]
  first | rfl | decide

end Sharp

theorem sharp (Y : SimplicialCh)
    (eta : SemisimplicialChHom X0.toSemisimplicialCh Y.toSemisimplicialCh)
    (hK : IsLeftKanExtension X0.toSemisimplicialCh Y eta) (r : ℕ) (hr : r ≤ 1)
    (Phi : SpecE (normBicomplex Y.toSemisimplicialCh) r 1 0 →
      SpecE (normBicomplex X0.toSemisimplicialCh) r 1 0) :
    ¬ Function.Bijective Phi := by
  intro hb
  obtain ⟨f, hf, -⟩ := hK Zt gZ
  let L : SpecE (normBicomplex Y.toSemisimplicialCh) r 1 0 → ℤ :=
    Quot.lift (fun x => psi Y f x.1) (fun x y h => psi_rel Y f r hr x y h)
  have e1 : L (Quot.mk _ (mkZ1 _ r hr (mkTot _ 1 (xyc Y eta)))) = 1 := psi_xy Y eta f hf
  have e0 : L (Quot.mk _ (mkZ1 _ r hr 0)) = 0 := psi_zero Y f
  have heq : Quot.mk (SpecRel _ r 1 0) (mkZ1 _ r hr (mkTot _ 1 (xyc Y eta))) =
      Quot.mk _ (mkZ1 _ r hr 0) := hb.1 (X0_spec_sub r _ _)
  have := congrArg L heq
  rw [e1, e0] at this
  exact one_ne_zero this

theorem part3 : ∃ X : SimplicialCh,
      ∀ (Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
        (eps : SimplicialChHom Y X),
        IsLeftKanExtension X.toSemisimplicialCh Y eta →
        (∀ p q x, eps.toFun p q (eta.toFun p q x) = x) →
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 0 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 0 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 0 1 0 Phi →
          ¬ Function.Bijective Phi) ∧
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 1 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 1 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 1 1 0 Phi →
          ¬ Function.Bijective Phi) :=
  ⟨X0, fun Y eta _ hK _ => ⟨fun Phi _ => sharp Y eta hK 0 (by norm_num) Phi,
    fun Phi _ => sharp Y eta hK 1 le_rfl Phi⟩⟩

/-! Part D. The left Kan extension of `ι^* X`. -/

open CategoryTheory SimplexCategoryGenRel

theorem d_eq_dN (Z : SemisimplicialCh) {p q : ℕ} (i : Fin (p + 2)) : Z.d p q i = dN Z p q i.1 :=
  (dN_eq Z i.2).symm

theorem s_eq_sN (Z : SimplicialCh) {p q : ℕ} (j : Fin (p + 1)) : Z.s p q j = sN Z p q j.1 :=
  (sN_eq Z j.2).symm

theorem sN_sN (Z : SimplicialCh) {p q i j : ℕ} (hij : i ≤ j) (hj : j < p + 1) (x : Z.obj p q) :
    sN Z (p + 1) q i (sN Z p q j x) = sN Z (p + 1) q (j + 1) (sN Z p q i x) := by
  rw [sN_eq Z hj, sN_eq Z (show i < p + 1 + 1 by omega), sN_eq Z (show j + 1 < p + 1 + 1 by omega),
    sN_eq Z (show i < p + 1 by omega)]
  exact Z.s_s p q ⟨i, by omega⟩ ⟨j, hj⟩ hij x

section Act

theorem actRel_dd (Z : SimplicialCh) (q : ℕ) {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j)
    (x : Z.obj (n + 1 + 1) q) :
    Z.d n q i (Z.d (n + 1) q j.succ x) = Z.d n q j (Z.d (n + 1) q i.castSucc x) := by
  have H' : i.1 ≤ j.1 := H
  simp only [d_eq_dN, Fin.val_succ, Fin.coe_castSucc]
  rw [dN_dN _ (show i.1 < j.1 + 1 by omega) (by omega), Nat.add_sub_cancel]

theorem actRel_dsle (Z : SimplicialCh) (q : ℕ) {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (H : i ≤ j.castSucc) (x : Z.obj (n + 1) q) :
    Z.d (n + 1) q i.castSucc (Z.s (n + 1) q j.succ x) = Z.s n q j (Z.d n q i x) := by
  have H' : i.1 ≤ j.1 := H
  simp only [d_eq_dN, s_eq_sN, Fin.val_succ, Fin.coe_castSucc]
  rw [dN_sN_lt Z (show i.1 < j.1 + 1 by omega) (by omega), Nat.add_sub_cancel]

theorem actRel_dsself (Z : SimplicialCh) (q : ℕ) {n : ℕ} {i : Fin (n + 1)} (x : Z.obj n q) :
    Z.d n q i.castSucc (Z.s n q i x) = x := by
  simp only [d_eq_dN, s_eq_sN, Fin.coe_castSucc]
  exact dN_sN_eq Z i.2 x

theorem actRel_dssucc (Z : SimplicialCh) (q : ℕ) {n : ℕ} {i : Fin (n + 1)} (x : Z.obj n q) :
    Z.d n q i.succ (Z.s n q i x) = x := by
  simp only [d_eq_dN, s_eq_sN, Fin.val_succ]
  exact dN_sN_succ Z i.2 x

theorem actRel_dsgt (Z : SimplicialCh) (q : ℕ) {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (H : j.castSucc < i) (x : Z.obj (n + 1) q) :
    Z.d (n + 1) q i.succ (Z.s (n + 1) q j.castSucc x) = Z.s n q j (Z.d n q i x) := by
  have H' : j.1 < i.1 := H
  simp only [d_eq_dN, s_eq_sN, Fin.val_succ, Fin.coe_castSucc]
  rw [dN_sN_gt Z (show j.1 + 1 < i.1 + 1 by omega) (by omega), Nat.add_sub_cancel]

theorem actRel_ss (Z : SimplicialCh) (q : ℕ) {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j)
    (x : Z.obj n q) :
    Z.s (n + 1) q i.castSucc (Z.s n q j x) = Z.s (n + 1) q j.succ (Z.s n q i x) := by
  have H' : i.1 ≤ j.1 := H
  simp only [s_eq_sN, Fin.val_succ, Fin.coe_castSucc]
  exact sN_sN Z H' j.2 x

/-- Action of a generating arrow of the free simplex quiver. -/
def genAct (Z : SimplicialCh) (q : ℕ) : ∀ {x y : FreeSimplexQuiver}, FreeSimplexQuiver.Hom x y →
    Z.obj (FreeSimplexQuiver.len y) q → Z.obj (FreeSimplexQuiver.len x) q
  | _, _, FreeSimplexQuiver.Hom.δ i => fun v => Z.d _ q i v
  | _, _, FreeSimplexQuiver.Hom.σ i => fun v => Z.s _ q i v

/-- Action of a path (contravariant). -/
def pathAct (Z : SimplicialCh) (q : ℕ) {x : FreeSimplexQuiver} : ∀ {y : FreeSimplexQuiver},
    Quiver.Path x y → Z.obj (FreeSimplexQuiver.len y) q → Z.obj (FreeSimplexQuiver.len x) q
  | _, Quiver.Path.nil => fun v => v
  | _, Quiver.Path.cons p e => fun v => pathAct Z q p (genAct Z q e v)

theorem pathAct_comp (Z : SimplicialCh) (q : ℕ) {x y : FreeSimplexQuiver} (p : Quiver.Path x y) :
    ∀ {z : FreeSimplexQuiver} (r : Quiver.Path y z) (v : Z.obj (FreeSimplexQuiver.len z) q),
      pathAct Z q (p.comp r) v = pathAct Z q p (pathAct Z q r v)
  | _, Quiver.Path.nil, _ => rfl
  | _, Quiver.Path.cons r e, v => pathAct_comp Z q p r (genAct Z q e v)

theorem genAct_zero (Z : SimplicialCh) (q : ℕ) {x y : FreeSimplexQuiver}
    (e : FreeSimplexQuiver.Hom x y) : genAct Z q e 0 = 0 := by
  cases e with
  | δ i => exact map_zero (Z.d _ q i)
  | σ i => exact map_zero (Z.s _ q i)

theorem genAct_add (Z : SimplicialCh) (q : ℕ) {x y : FreeSimplexQuiver}
    (e : FreeSimplexQuiver.Hom x y) (v w : Z.obj (FreeSimplexQuiver.len y) q) :
    genAct Z q e (v + w) = genAct Z q e v + genAct Z q e w := by
  cases e with
  | δ i => exact map_add (Z.d _ q i) v w
  | σ i => exact map_add (Z.s _ q i) v w

theorem genAct_dv (Z : SimplicialCh) (q : ℕ) {x y : FreeSimplexQuiver}
    (e : FreeSimplexQuiver.Hom x y) (v : Z.obj (FreeSimplexQuiver.len y) (q + 1)) :
    genAct Z q e (Z.dv (FreeSimplexQuiver.len y) q v) =
      Z.dv (FreeSimplexQuiver.len x) q (genAct Z (q + 1) e v) := by
  cases e with
  | δ i => exact Z.d_dv _ q i v
  | σ i => exact Z.s_dv _ q i v

theorem pathAct_zero (Z : SimplicialCh) (q : ℕ) {x : FreeSimplexQuiver} :
    ∀ {y : FreeSimplexQuiver} (p : Quiver.Path x y), pathAct Z q p 0 = 0
  | _, Quiver.Path.nil => rfl
  | _, Quiver.Path.cons p e => by
    show pathAct Z q p (genAct Z q e 0) = 0
    rw [genAct_zero, pathAct_zero Z q p]

theorem pathAct_add (Z : SimplicialCh) (q : ℕ) {x : FreeSimplexQuiver} :
    ∀ {y : FreeSimplexQuiver} (p : Quiver.Path x y) (v w : Z.obj (FreeSimplexQuiver.len y) q),
      pathAct Z q p (v + w) = pathAct Z q p v + pathAct Z q p w
  | _, Quiver.Path.nil, _, _ => rfl
  | _, Quiver.Path.cons p e, v, w => by
    show pathAct Z q p (genAct Z q e (v + w)) =
      pathAct Z q p (genAct Z q e v) + pathAct Z q p (genAct Z q e w)
    rw [genAct_add, pathAct_add Z q p]

theorem pathAct_dv (Z : SimplicialCh) (q : ℕ) {x : FreeSimplexQuiver} :
    ∀ {y : FreeSimplexQuiver} (p : Quiver.Path x y) (v : Z.obj (FreeSimplexQuiver.len y) (q + 1)),
      pathAct Z q p (Z.dv (FreeSimplexQuiver.len y) q v) =
        Z.dv (FreeSimplexQuiver.len x) q (pathAct Z (q + 1) p v)
  | _, Quiver.Path.nil, _ => rfl
  | _, Quiver.Path.cons p e, v => by
    show pathAct Z q p (genAct Z q e (Z.dv _ q v)) =
      Z.dv _ q (pathAct Z (q + 1) p (genAct Z (q + 1) e v))
    rw [genAct_dv, pathAct_dv Z q p]

theorem pathAct_rel (Z : SimplicialCh) (q : ℕ) {a b : Paths FreeSimplexQuiver} (m1 m2 : a ⟶ b)
    (h : FreeSimplexQuiver.homRel m1 m2) (v : Z.obj (FreeSimplexQuiver.len b) q) :
    pathAct Z q m1 v = pathAct Z q m2 v := by
  cases h with
  | @δ_comp_δ n i j H => exact actRel_dd Z q (n := n) (i := i) (j := j) H v
  | @δ_comp_σ_of_le n i j H => exact actRel_dsle Z q (n := n) (i := i) (j := j) H v
  | @δ_comp_σ_self n i => exact actRel_dsself Z q (n := n) (i := i) v
  | @δ_comp_σ_succ n i => exact actRel_dssucc Z q (n := n) (i := i) v
  | @δ_comp_σ_of_gt n i j H => exact actRel_dsgt Z q (n := n) (i := i) (j := j) H v
  | @σ_comp_σ n i j H => exact actRel_ss Z q (n := n) (i := i) (j := j) H v

theorem pathAct_compRel (Z : SimplicialCh) (q : ℕ) {x c d y : FreeSimplexQuiver}
    (f : Quiver.Path x c) (m1 m2 : Quiver.Path c d) (g : Quiver.Path d y)
    (hr : ∀ v, pathAct Z q m1 v = pathAct Z q m2 v) (v : Z.obj (FreeSimplexQuiver.len y) q) :
    pathAct Z q (f.comp (m1.comp g)) v = pathAct Z q (f.comp (m2.comp g)) v := by
  rw [pathAct_comp, pathAct_comp, pathAct_comp, pathAct_comp, hr]

/-- `θ^*` as a function. -/
def gactF (Z : SimplicialCh) (q : ℕ) {a b : ℕ} (θ : mk a ⟶ mk b) : Z.obj b q → Z.obj a q :=
  Quot.lift (fun p : Quiver.Path (FreeSimplexQuiver.mk a) (FreeSimplexQuiver.mk b) => pathAct Z q p)
    (fun p1 p2 h => by
      cases h with
      | intro c d f m1 m2 g hr =>
        funext v
        exact pathAct_compRel Z q f m1 m2 g (pathAct_rel Z q m1 m2 hr) v) θ

theorem gactF_zero (Z : SimplicialCh) (q : ℕ) {a b : ℕ} (θ : mk a ⟶ mk b) :
    gactF Z q θ 0 = 0 := by
  rcases θ with ⟨p⟩
  exact pathAct_zero Z q p

theorem gactF_add (Z : SimplicialCh) (q : ℕ) {a b : ℕ} (θ : mk a ⟶ mk b) (v w : Z.obj b q) :
    gactF Z q θ (v + w) = gactF Z q θ v + gactF Z q θ w := by
  rcases θ with ⟨p⟩
  exact pathAct_add Z q p v w

/-- `θ^* : Z_b(q) → Z_a(q)` for `θ : [a] → [b]`. -/
def gact (Z : SimplicialCh) (q : ℕ) {a b : ℕ} (θ : mk a ⟶ mk b) : Z.obj b q →+ Z.obj a q where
  toFun := gactF Z q θ
  map_zero' := gactF_zero Z q θ
  map_add' := gactF_add Z q θ

theorem gact_comp (Z : SimplicialCh) (q : ℕ) {a b c : ℕ} (α : mk a ⟶ mk b) (β : mk b ⟶ mk c)
    (v : Z.obj c q) : gact Z q (α ≫ β) v = gact Z q α (gact Z q β v) := by
  rcases α with ⟨p1⟩
  rcases β with ⟨p2⟩
  exact pathAct_comp Z q p1 p2 v

theorem gact_id (Z : SimplicialCh) (q n : ℕ) (v : Z.obj n q) : gact Z q (𝟙 (mk n)) v = v := rfl

theorem gact_δ (Z : SimplicialCh) (q : ℕ) {n : ℕ} (i : Fin (n + 2)) (v : Z.obj (n + 1) q) :
    gact Z q (δ i) v = Z.d n q i v := rfl

theorem gact_σ (Z : SimplicialCh) (q : ℕ) {n : ℕ} (i : Fin (n + 1)) (v : Z.obj n q) :
    gact Z q (σ i) v = Z.s n q i v := rfl

theorem gact_dv (Z : SimplicialCh) (q : ℕ) {a b : ℕ} (θ : mk a ⟶ mk b) (v : Z.obj b (q + 1)) :
    gact Z q θ (Z.dv b q v) = Z.dv a q (gact Z (q + 1) θ v) := by
  rcases θ with ⟨p⟩
  exact pathAct_dv Z q p v

/-- Viewing an arrow between arbitrary objects as one between the standard objects. -/
def toMk {A B : SimplexCategoryGenRel} (f : A ⟶ B) : mk A.len ⟶ mk B.len := f

/-- Same, keeping a standard source. -/
def toMkR {n : ℕ} {B : SimplexCategoryGenRel} (f : mk n ⟶ B) : mk n ⟶ mk B.len := f

/-- Induction on arrows between standard objects, composing generators on the left. -/
theorem homIndMk' (P : ∀ {a b : ℕ}, (mk a ⟶ mk b) → Prop)
    (hid : ∀ n, P (𝟙 (mk n)))
    (hδ : ∀ {n m : ℕ} (u : mk (m + 1) ⟶ mk n) (i : Fin (m + 2)), P u → P (δ i ≫ u))
    (hσ : ∀ {n m : ℕ} (u : mk m ⟶ mk n) (i : Fin (m + 1)), P u → P (σ i ≫ u))
    {a b : ℕ} (f : mk a ⟶ mk b) : P f := by
  have key : ∀ {A B : SimplexCategoryGenRel} (g : A ⟶ B), P (toMk g) := by
    intro A B g
    induction g using SimplexCategoryGenRel.hom_induction' with
    | id => exact hid _
    | δ_comp u i hu => exact hδ u i hu
    | σ_comp u i hu => exact hσ u i hu
  exact key f

end Act

/-! Face/degeneracy identities in `SimplexCategoryGenRel`, in the indexing of the statement. -/

theorem gr_dd (p : ℕ) (i : Fin (p + 2)) (j : Fin (p + 3)) (hij : i.1 < j.1) :
    (δ i ≫ δ j : mk p ⟶ mk (p + 1 + 1)) = δ ⟨j.1 - 1, by omega⟩ ≫ δ ⟨i.1, by omega⟩ := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨_ | j, hj⟩
  · exact absurd hij (Nat.not_lt_zero _)
  · have h' : i ≤ j := Nat.lt_succ_iff.1 hij
    exact δ_comp_δ (n := p) (i := ⟨i, hi⟩) (j := ⟨j, by omega⟩) h'

theorem gr_ds_lt (p : ℕ) (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : i.1 < j.1) :
    (δ i ≫ σ j : mk (p + 1) ⟶ mk (p + 1)) = σ ⟨j.1 - 1, by omega⟩ ≫ δ ⟨i.1, by omega⟩ := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨_ | j, hj⟩
  · exact absurd hij (Nat.not_lt_zero _)
  · have h' : i ≤ j := Nat.lt_succ_iff.1 hij
    exact δ_comp_σ_of_le (n := p) (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h'

theorem gr_ds_eq (p : ℕ) (j : Fin (p + 1)) :
    (δ ⟨j.1, by omega⟩ ≫ σ j : mk p ⟶ mk p) = 𝟙 _ :=
  δ_comp_σ_self (i := j)

theorem gr_ds_succ (p : ℕ) (j : Fin (p + 1)) :
    (δ ⟨j.1 + 1, by omega⟩ ≫ σ j : mk p ⟶ mk p) = 𝟙 _ :=
  δ_comp_σ_succ (i := j)

theorem gr_ds_gt (p : ℕ) (i : Fin (p + 3)) (j : Fin (p + 2)) (hij : j.1 + 1 < i.1) :
    (δ i ≫ σ j : mk (p + 1) ⟶ mk (p + 1)) = σ ⟨j.1, by omega⟩ ≫ δ ⟨i.1 - 1, by omega⟩ := by
  rcases i with ⟨_ | i, hi⟩
  · exact absurd hij (Nat.not_lt_zero _)
  · rcases j with ⟨j, hj⟩
    have h' : j < i := Nat.succ_lt_succ_iff.1 hij
    exact δ_comp_σ_of_gt (n := p) (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h'

theorem gr_ss (p : ℕ) (i j : Fin (p + 1)) (h : i.1 ≤ j.1) :
    (σ ⟨i.1, by omega⟩ ≫ σ j : mk (p + 1 + 1) ⟶ mk p) = σ ⟨j.1 + 1, by omega⟩ ≫ σ i :=
  σ_comp_σ (n := p) (i := i) (j := j) h

/-! Degenerate elements and `N ∩ D = 0`. -/

section Deg

/-- `y ∈ X_{p+1}(q)` is a sum of degenerate elements. -/
def IsDeg (Z : SimplicialCh) (p q : ℕ) (y : Z.obj (p + 1) q) : Prop :=
  ∃ z : ℕ → Z.obj p q, y = ∑ j ∈ Finset.range (p + 1), sN Z p q j (z j)

theorem isDeg_zero (Z : SimplicialCh) (p q : ℕ) : IsDeg Z p q 0 :=
  ⟨fun _ => 0, by simp⟩

theorem isDeg_add (Z : SimplicialCh) {p q : ℕ} {a b : Z.obj (p + 1) q} (ha : IsDeg Z p q a)
    (hb : IsDeg Z p q b) : IsDeg Z p q (a + b) := by
  obtain ⟨z1, rfl⟩ := ha
  obtain ⟨z2, rfl⟩ := hb
  exact ⟨fun j => z1 j + z2 j, by simp only [map_add, Finset.sum_add_distrib]⟩

theorem isDeg_neg (Z : SimplicialCh) {p q : ℕ} {a : Z.obj (p + 1) q} (ha : IsDeg Z p q a) :
    IsDeg Z p q (-a) := by
  obtain ⟨z, rfl⟩ := ha
  exact ⟨fun j => -z j, by simp only [map_neg, Finset.sum_neg_distrib]⟩

theorem isDeg_sN (Z : SimplicialCh) {p q j : ℕ} (hj : j < p + 1) (w : Z.obj p q) :
    IsDeg Z p q (sN Z p q j w) := by
  refine ⟨fun i => if i = j then w else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

theorem isDeg_s (Z : SimplicialCh) {p q : ℕ} (j : Fin (p + 1)) (w : Z.obj p q) :
    IsDeg Z p q (Z.s p q j w) := by
  rw [s_eq_sN]
  exact isDeg_sN Z j.2 w

/-- Degenerate in degree `n` (in degree `0` only `0`). -/
def DegAt (Z : SimplicialCh) (q : ℕ) : ∀ n : ℕ, Z.obj n q → Prop
  | 0, w => w = 0
  | p + 1, w => IsDeg Z p q w

theorem degAt_zero (Z : SimplicialCh) (q n : ℕ) : DegAt Z q n 0 := by
  cases n with
  | zero => exact rfl
  | succ p => exact isDeg_zero Z p q

theorem degAt_add (Z : SimplicialCh) {q n : ℕ} {a b : Z.obj n q} (ha : DegAt Z q n a)
    (hb : DegAt Z q n b) : DegAt Z q n (a + b) := by
  cases n with
  | zero =>
    have ha' : a = 0 := ha
    have hb' : b = 0 := hb
    show a + b = 0
    rw [ha', hb', add_zero]
  | succ p => exact isDeg_add Z ha hb

theorem degAt_neg (Z : SimplicialCh) {q n : ℕ} {a : Z.obj n q} (ha : DegAt Z q n a) :
    DegAt Z q n (-a) := by
  cases n with
  | zero =>
    have ha' : a = 0 := ha
    show -a = 0
    rw [ha', neg_zero]
  | succ p => exact isDeg_neg Z ha

theorem degAt_sub (Z : SimplicialCh) {q n : ℕ} {a b : Z.obj n q} (ha : DegAt Z q n a)
    (hb : DegAt Z q n b) : DegAt Z q n (a - b) := by
  rw [sub_eq_add_neg]
  exact degAt_add Z ha (degAt_neg Z hb)

theorem deg_step (Z : SimplicialCh) (p' q k : ℕ) (hk : k ≤ p' + 1) (z : ℕ → Z.obj (p' + 1) q)
    (h0 : dN Z.toSemisimplicialCh (p' + 1) q k
      (∑ j ∈ Finset.Ico k (p' + 2), sN Z (p' + 1) q j (z j)) = 0) :
    ∑ j ∈ Finset.Ico k (p' + 2), sN Z (p' + 1) q j (z j) =
      ∑ j ∈ Finset.Ico (k + 1) (p' + 2),
        sN Z (p' + 1) q j (z j - sN Z p' q k (dN Z.toSemisimplicialCh p' q k (z j))) := by
  have hk' : k < p' + 2 := by omega
  rw [Finset.sum_eq_sum_Ico_succ_bot hk'] at h0 ⊢
  rw [map_add, dN_sN_eq Z hk', map_sum] at h0
  have h1 : ∀ j ∈ Finset.Ico (k + 1) (p' + 2),
      dN Z.toSemisimplicialCh (p' + 1) q k (sN Z (p' + 1) q j (z j)) =
        sN Z p' q (j - 1) (dN Z.toSemisimplicialCh p' q k (z j)) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    exact dN_sN_lt Z (by omega) (by omega) (z j)
  rw [Finset.sum_congr rfl h1] at h0
  have h2 : z k = -∑ j ∈ Finset.Ico (k + 1) (p' + 2),
      sN Z p' q (j - 1) (dN Z.toSemisimplicialCh p' q k (z j)) := eq_neg_of_add_eq_zero_left h0
  have h3 : ∀ j ∈ Finset.Ico (k + 1) (p' + 2),
      sN Z (p' + 1) q k (sN Z p' q (j - 1) (dN Z.toSemisimplicialCh p' q k (z j))) =
        sN Z (p' + 1) q j (sN Z p' q k (dN Z.toSemisimplicialCh p' q k (z j))) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    rw [sN_sN Z (by omega : k ≤ j - 1) (by omega : j - 1 < p' + 1),
      Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rw [h2, map_neg, map_sum, Finset.sum_congr rfl h3]
  simp only [map_sub, Finset.sum_sub_distrib]
  abel

theorem norm_deg_zero (Z : SimplicialCh) (p q : ℕ) (y : Z.obj (p + 1) q)
    (hN : ∀ i < p + 1, dN Z.toSemisimplicialCh p q i y = 0) (hD : IsDeg Z p q y) : y = 0 := by
  obtain ⟨z, rfl⟩ := hD
  cases p with
  | zero =>
    have h := hN 0 (by omega)
    have e : ∑ j ∈ Finset.range (0 + 1), sN Z 0 q j (z j) = sN Z 0 q 0 (z 0) :=
      Finset.sum_range_one _
    rw [e, dN_sN_eq Z (by omega)] at h
    rw [e, h, map_zero]
  | succ p' =>
    have key : ∀ k, k ≤ p' + 2 → ∃ z' : ℕ → Z.obj (p' + 1) q,
        ∑ j ∈ Finset.range (p' + 1 + 1), sN Z (p' + 1) q j (z j) =
          ∑ j ∈ Finset.Ico k (p' + 2), sN Z (p' + 1) q j (z' j) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨z, by rw [Finset.range_eq_Ico]⟩
      | succ k ih =>
        intro hk
        obtain ⟨z', hz'⟩ := ih (by omega)
        refine ⟨fun j => z' j - sN Z p' q k (dN Z.toSemisimplicialCh p' q k (z' j)), ?_⟩
        rw [hz']
        apply deg_step Z p' q k (by omega) z'
        rw [← hz']
        exact hN k (by omega)
    obtain ⟨z', hz'⟩ := key (p' + 2) le_rfl
    rw [hz', Finset.Ico_self, Finset.sum_empty]

theorem Pk_sub_deg (Z : SimplicialCh) (k p q : ℕ) (y : Z.obj (p + 1) q) :
    IsDeg Z p q (Pk Z k (p + 1) q y - y) := by
  induction k with
  | zero =>
    have h : Pk Z 0 (p + 1) q y = y := rfl
    rw [h, sub_self]
    exact isDeg_zero Z p q
  | succ k ih =>
    rw [Pk_succ, add_sub_right_comm]
    refine isDeg_add Z ih ?_
    by_cases hk : k ≤ p
    · rw [KL1 Z p q k hk _ (fun i hi => Pk_faces Z k p q y i (by omega))]
      exact isDeg_neg Z (isDeg_sN Z (by omega) _)
    · rw [KL2 Z p q k (by omega) _ (fun i hi => Pk_faces Z k p q y i (by omega))]
      exact isDeg_zero Z p q

theorem Pinf_sub_degAt (Z : SimplicialCh) (p q : ℕ) (u : Z.obj p q) :
    DegAt Z q p (Pinf Z p q u - u) := by
  cases p with
  | zero =>
    have h : Pinf Z 0 q u = u := Pk0 Z 1 q u
    show Pinf Z 0 q u - u = 0
    rw [h, sub_self]
  | succ p => exact Pk_sub_deg Z (p + 1 + 1) p q u

theorem degAt_norm_zero (Z : SimplicialCh) (p q : ℕ) (a b : NormObj Z.toSemisimplicialCh p q)
    (h : DegAt Z q p (normInclFun Z.toSemisimplicialCh p q a -
      normInclFun Z.toSemisimplicialCh p q b)) : a = b := by
  apply normInclFun_inj Z.toSemisimplicialCh p q
  apply sub_eq_zero.1
  cases p with
  | zero => exact h
  | succ p =>
    refine norm_deg_zero Z p q _ (fun i hi => ?_) h
    show dN Z.toSemisimplicialCh p q i (a.1 - b.1) = 0
    rw [map_sub, dN_eq _ (by omega), a.2 ⟨i, hi⟩, b.2 ⟨i, hi⟩, sub_zero]

end Deg

/-! The construction `L_n = (⊕_{θ : [n] → [k]} X_k) / ⟨[θ ≫ δ_i, x] - [θ, d_i x]⟩`. -/

noncomputable section LanCon

open Classical

variable (X : SimplicialCh)

/-- Indices of the generators of `L_n`. -/
abbrev Idx (n : ℕ) : Type := Σ k : ℕ, (mk n ⟶ mk k)

/-- The free part. -/
abbrev LPre (n q : ℕ) : Type := DirectSum (Idx n) (fun i => X.obj i.1 q)

/-- Generators of the relations. -/
def LGen (n q : ℕ) : Set (LPre X n q) :=
  { w | ∃ (k : ℕ) (θ : mk n ⟶ mk k) (i : Fin (k + 2)) (x : X.obj (k + 1) q),
      w = DirectSum.of (fun j : Idx n => X.obj j.1 q) ⟨k + 1, θ ≫ δ i⟩ x -
        DirectSum.of (fun j : Idx n => X.obj j.1 q) ⟨k, θ⟩ (X.d k q i x) }

/-- The relation subgroup. -/
def LRel (n q : ℕ) : AddSubgroup (LPre X n q) := AddSubgroup.closure (LGen X n q)

/-- The groups of the left Kan extension. -/
abbrev LObj (n q : ℕ) : Type := LPre X n q ⧸ LRel X n q

/-- The class `[θ, x]`. -/
def mkL {n q : ℕ} (i : Idx n) : X.obj i.1 q →+ LObj X n q :=
  (QuotientAddGroup.mk' (LRel X n q)).comp (DirectSum.of (fun j : Idx n => X.obj j.1 q) i)

theorem mkL_apply {n q : ℕ} (i : Idx n) (x : X.obj i.1 q) :
    mkL X i x =
      (QuotientAddGroup.mk (DirectSum.of (fun j : Idx n => X.obj j.1 q) i x) : LObj X n q) :=
  rfl

theorem mkL_rel {n q k : ℕ} (θ : mk n ⟶ mk k) (i : Fin (k + 2)) (x : X.obj (k + 1) q) :
    mkL X ⟨k + 1, θ ≫ δ i⟩ x = mkL X ⟨k, θ⟩ (X.d k q i x) := by
  rw [← sub_eq_zero, mkL_apply, mkL_apply, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨k, θ, i, x, rfl⟩

theorem L_hom_ext {n q : ℕ} {M : Type} [AddCommGroup M] {f g : LObj X n q →+ M}
    (h : ∀ (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k q),
      f (mkL X ⟨k, θ⟩ x) = g (mkL X ⟨k, θ⟩ x)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (DirectSum.addHom_ext fun i x => h i.1 i.2 x)

theorem L_ext_apply {n q : ℕ} {M : Type} [AddCommGroup M] (f g : LObj X n q →+ M)
    (h : ∀ (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k q),
      f (mkL X ⟨k, θ⟩ x) = g (mkL X ⟨k, θ⟩ x)) (w : LObj X n q) : f w = g w :=
  DFunLike.congr_fun (L_hom_ext X h) w

theorem L_induction {n q : ℕ} {P : LObj X n q → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hgen : ∀ (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k q), P (mkL X ⟨k, θ⟩ x))
    (w : LObj X n q) : P w := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective w
  induction z using DirectSum.induction_on with
  | zero => exact h0
  | of i x => exact hgen i.1 i.2 x
  | add a b ha hb => rw [QuotientAddGroup.mk_add]; exact hadd _ _ ha hb

/-- Precomposition on the free part. -/
def LpreMap {n' n q : ℕ} (α : mk n' ⟶ mk n) : LPre X n q →+ LObj X n' q :=
  DirectSum.toAddMonoid (fun i : Idx n => mkL X (q := q) (⟨i.1, α ≫ i.2⟩ : Idx n'))

theorem LpreMap_of {n' n q : ℕ} (α : mk n' ⟶ mk n) (k : ℕ) (θ : mk n ⟶ mk k)
    (x : X.obj k q) :
    LpreMap X α (DirectSum.of (fun j : Idx n => X.obj j.1 q) ⟨k, θ⟩ x) = mkL X ⟨k, α ≫ θ⟩ x :=
  DirectSum.toAddMonoid_of _ _ _

theorem LpreMap_le {n' n q : ℕ} (α : mk n' ⟶ mk n) : LRel X n q ≤ (LpreMap X α).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨k, θ, i, x, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, LpreMap_of, LpreMap_of, sub_eq_zero]
    have h := mkL_rel X (α ≫ θ) i x
    rw [Category.assoc] at h
    exact h

/-- The structure map `α^* : L_n → L_{n'}`. -/
def Lmap {n' n q : ℕ} (α : mk n' ⟶ mk n) : LObj X n q →+ LObj X n' q :=
  QuotientAddGroup.lift (LRel X n q) (LpreMap X α) (LpreMap_le X α)

theorem Lmap_mk {n' n q : ℕ} (α : mk n' ⟶ mk n) (k : ℕ) (θ : mk n ⟶ mk k)
    (x : X.obj k q) : Lmap X α (mkL X ⟨k, θ⟩ x) = mkL X ⟨k, α ≫ θ⟩ x := by
  rw [mkL_apply, Lmap, QuotientAddGroup.lift_mk, LpreMap_of]

theorem Lmap_comp {n'' n' n q : ℕ} (α : mk n'' ⟶ mk n') (β : mk n' ⟶ mk n) (w : LObj X n q) :
    Lmap X α (Lmap X β w) = Lmap X (α ≫ β) w :=
  L_ext_apply X ((Lmap X α).comp (Lmap X β)) (Lmap X (α ≫ β))
    (fun k θ x => by rw [AddMonoidHom.comp_apply, Lmap_mk, Lmap_mk, Lmap_mk, Category.assoc]) w

theorem Lmap_id {n q : ℕ} (w : LObj X n q) : Lmap X (𝟙 (mk n)) w = w :=
  L_ext_apply X (Lmap X (𝟙 (mk n))) (AddMonoidHom.id _)
    (fun k θ x => by rw [Lmap_mk, Category.id_comp, AddMonoidHom.id_apply]) w

/-- The vertical differential on the free part. -/
def LpreDv (n q : ℕ) : LPre X n (q + 1) →+ LObj X n q :=
  DirectSum.toAddMonoid (fun i : Idx n => (mkL X (q := q) i).comp (X.dv i.1 q))

theorem LpreDv_of {n q : ℕ} (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k (q + 1)) :
    LpreDv X n q (DirectSum.of (fun j : Idx n => X.obj j.1 (q + 1)) ⟨k, θ⟩ x) =
      mkL X ⟨k, θ⟩ (X.dv k q x) :=
  DirectSum.toAddMonoid_of _ _ _

theorem LpreDv_le (n q : ℕ) : LRel X n (q + 1) ≤ (LpreDv X n q).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨k, θ, i, x, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, LpreDv_of, LpreDv_of, sub_eq_zero, mkL_rel]
    exact congrArg (mkL X ⟨k, θ⟩) (X.d_dv k q i x)

/-- The vertical differential of `L`. -/
def Ldv (n q : ℕ) : LObj X n (q + 1) →+ LObj X n q :=
  QuotientAddGroup.lift (LRel X n (q + 1)) (LpreDv X n q) (LpreDv_le X n q)

theorem Ldv_mk {n q : ℕ} (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k (q + 1)) :
    Ldv X n q (mkL X ⟨k, θ⟩ x) = mkL X ⟨k, θ⟩ (X.dv k q x) := by
  rw [mkL_apply, Ldv, QuotientAddGroup.lift_mk, LpreDv_of]

/-- The left Kan extension `Lan_ι ι^* X`. -/
abbrev Lan : SimplicialCh where
  obj := LObj X
  inst := fun _ _ => inferInstance
  dv := Ldv X
  dv_sq p q x := L_ext_apply X ((Ldv X p q).comp (Ldv X p (q + 1))) 0
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, Ldv_mk, Ldv_mk, X.dv_sq, map_zero, AddMonoidHom.zero_apply]) x
  d p q i := Lmap X (δ i)
  d_dv p q i x := L_ext_apply X ((Lmap X (δ i)).comp (Ldv X (p + 1) q))
    ((Ldv X p q).comp (Lmap X (δ i)))
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_mk, Lmap_mk, Lmap_mk, Ldv_mk]) x
  d_d p q i j hij x := by
    show Lmap X (δ i) (Lmap X (δ j) x) = Lmap X (δ _) (Lmap X (δ _) x)
    rw [Lmap_comp, Lmap_comp, gr_dd p i j hij]
  s p q j := Lmap X (σ j)
  s_dv p q j x := L_ext_apply X ((Lmap X (σ j)).comp (Ldv X p q))
    ((Ldv X (p + 1) q).comp (Lmap X (σ j)))
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_mk, Lmap_mk, Lmap_mk, Ldv_mk]) x
  s_s p q i j hij x := by
    show Lmap X (σ _) (Lmap X (σ j) x) = Lmap X (σ _) (Lmap X (σ i) x)
    rw [Lmap_comp, Lmap_comp, gr_ss p i j hij]
  d_s_lt p q i j hij x := by
    show Lmap X (δ i) (Lmap X (σ j) x) = Lmap X (σ _) (Lmap X (δ _) x)
    rw [Lmap_comp, Lmap_comp, gr_ds_lt p i j hij]
  d_s_eq p q j x := by
    show Lmap X (δ _) (Lmap X (σ j) x) = x
    rw [Lmap_comp, gr_ds_eq p j, Lmap_id]
  d_s_succ p q j x := by
    show Lmap X (δ _) (Lmap X (σ j) x) = x
    rw [Lmap_comp, gr_ds_succ p j, Lmap_id]
  d_s_gt p q i j hij x := by
    show Lmap X (δ i) (Lmap X (σ j) x) = Lmap X (σ _) (Lmap X (δ _) x)
    rw [Lmap_comp, Lmap_comp, gr_ds_gt p i j hij]

/-- The unit `η : X → ι^* L`. -/
def lanEta : SemisimplicialChHom X.toSemisimplicialCh (Lan X).toSemisimplicialCh where
  toFun p q := mkL X ⟨p, 𝟙 (mk p)⟩
  comm_dv p q x := (Ldv_mk X _ _ x).symm
  comm_d p q i x := by
    show mkL X ⟨p, 𝟙 (mk p)⟩ (X.d p q i x) = Lmap X (δ i) (mkL X ⟨p + 1, 𝟙 _⟩ x)
    rw [Lmap_mk, Category.comp_id, ← mkL_rel, Category.id_comp]

theorem lanPre_le (Z : SimplicialCh)
    (g : SemisimplicialChHom X.toSemisimplicialCh Z.toSemisimplicialCh) (n q : ℕ) :
    LRel X n q ≤
      (DirectSum.toAddMonoid (fun i : Idx n => (gact Z q i.2).comp (g.toFun i.1 q))).ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨k, θ, i, x, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, DirectSum.toAddMonoid_of,
    DirectSum.toAddMonoid_of, sub_eq_zero, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  show gact Z q (θ ≫ δ i) (g.toFun (k + 1) q x) = gact Z q θ (g.toFun k q (X.d k q i x))
  rw [gact_comp, gact_δ, g.comm_d]

/-- The extension of `g : X → ι^* Z` to `L`. -/
def lanFun (Z : SimplicialCh) (g : SemisimplicialChHom X.toSemisimplicialCh Z.toSemisimplicialCh)
    (n q : ℕ) : LObj X n q →+ Z.obj n q :=
  QuotientAddGroup.lift (LRel X n q)
    (DirectSum.toAddMonoid (fun i : Idx n => (gact Z q i.2).comp (g.toFun i.1 q)))
    (lanPre_le X Z g n q)

theorem lanFun_mk (Z : SimplicialCh)
    (g : SemisimplicialChHom X.toSemisimplicialCh Z.toSemisimplicialCh) {n q : ℕ}
    (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k q) :
    lanFun X Z g n q (mkL X ⟨k, θ⟩ x) = gact Z q θ (g.toFun k q x) := by
  rw [mkL_apply, lanFun, QuotientAddGroup.lift_mk, DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply]

/-- The simplicial extension of `g`. -/
def lanHom (Z : SimplicialCh) (g : SemisimplicialChHom X.toSemisimplicialCh Z.toSemisimplicialCh) :
    SimplicialChHom (Lan X) Z where
  toFun := lanFun X Z g
  comm_dv p q x := L_ext_apply X ((lanFun X Z g p q).comp (Ldv X p q))
    ((Z.dv p q).comp (lanFun X Z g p (q + 1)))
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_mk, lanFun_mk, lanFun_mk,
        g.comm_dv]
      exact gact_dv Z q θ _) x
  comm_d p q i x := L_ext_apply X ((lanFun X Z g p q).comp (Lmap X (δ i)))
    ((Z.d p q i).comp (lanFun X Z g (p + 1) q))
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Lmap_mk, lanFun_mk, lanFun_mk,
        gact_comp, gact_δ]) x
  comm_s p q j x := L_ext_apply X ((lanFun X Z g (p + 1) q).comp (Lmap X (σ j)))
    ((Z.s p q j).comp (lanFun X Z g p q))
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Lmap_mk, lanFun_mk, lanFun_mk,
        gact_comp, gact_σ]) x

theorem lan_eta_fac (Z : SimplicialCh)
    (g : SemisimplicialChHom X.toSemisimplicialCh Z.toSemisimplicialCh) (p q : ℕ) (x : X.obj p q) :
    (lanHom X Z g).toFun p q ((lanEta X).toFun p q x) = g.toFun p q x := by
  show lanFun X Z g p q (mkL X ⟨p, 𝟙 (mk p)⟩ x) = g.toFun p q x
  rw [lanFun_mk]
  exact gact_id Z q p _

theorem lan_isLKE : IsLeftKanExtension X.toSemisimplicialCh (Lan X) (lanEta X) := by
  intro Z g
  refine ⟨lanHom X Z g, lan_eta_fac X Z g, fun f' hf' p q y => ?_⟩
  have key : ∀ {a b : ℕ} (θ : mk a ⟶ mk b) (x : X.obj b q),
      f'.toFun a q (mkL X ⟨b, θ⟩ x) = gact Z q θ (g.toFun b q x) := by
    intro a b θ
    refine homIndMk' (fun {a b} θ => ∀ x : X.obj b q,
      f'.toFun a q (mkL X ⟨b, θ⟩ x) = gact Z q θ (g.toFun b q x)) ?_ ?_ ?_ θ
    · intro n x
      rw [gact_id]
      exact hf' n q x
    · intro n m u i hu x
      rw [gact_comp, gact_δ, ← hu x, ← Lmap_mk]
      exact f'.comm_d m q i _
    · intro n m u i hu x
      rw [gact_comp, gact_σ, ← hu x, ← Lmap_mk]
      exact f'.comm_s m q i _
  exact L_ext_apply X (f'.toFun p q) (lanFun X Z g p q) (fun k θ x => by
    rw [lanFun_mk]; exact key θ x) y

/-! The retraction `ρ : L → X` killing degenerate elements. -/

/-- `θ` is injective. -/
def Inj {a b : ℕ} (θ : mk a ⟶ mk b) : Prop := Mono (toSimplexCategory.map θ)

theorem mono_left' {A B C : SimplexCategory} {f : A ⟶ B} {g : B ⟶ C} (h : Mono (f ≫ g)) :
    Mono f := by
  constructor
  intro W u v e
  haveI := h
  exact (cancel_mono (f ≫ g)).1 (by rw [← Category.assoc, e, Category.assoc])

theorem Inj_id (n : ℕ) : Inj (𝟙 (mk n)) := by
  unfold Inj
  rw [CategoryTheory.Functor.map_id]
  infer_instance

theorem Inj_comp_δ {n k : ℕ} (θ : mk n ⟶ mk k) (i : Fin (k + 2)) : Inj (θ ≫ δ i) ↔ Inj θ := by
  unfold Inj
  rw [CategoryTheory.Functor.map_comp]
  constructor
  · intro h
    exact mono_left' h
  · intro h
    haveI := h
    haveI := isSplitMono_toSimplexCategory_map_of_P_δ (P_δ.δ i)
    infer_instance

theorem not_Inj_σ {p k : ℕ} (j : Fin (p + 1)) (θ : mk p ⟶ mk k) : ¬ Inj (σ j ≫ θ) := by
  unfold Inj
  rw [CategoryTheory.Functor.map_comp]
  intro h
  haveI := mono_left' h
  have h3 := SimplexCategory.len_le_of_mono (toSimplexCategory.map (σ j))
  have h4 : p + 1 ≤ p := h3
  omega

/-- `ρ` on the free part. -/
def rhoPre (n q : ℕ) : LPre X n q →+ X.obj n q :=
  DirectSum.toAddMonoid (fun i : Idx n => if Inj i.2 then gact X q i.2 else 0)

theorem rhoPre_of {n q : ℕ} (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k q) :
    rhoPre X n q (DirectSum.of (fun j : Idx n => X.obj j.1 q) ⟨k, θ⟩ x) =
      if Inj θ then gact X q θ x else 0 := by
  rw [rhoPre, DirectSum.toAddMonoid_of]
  show (if Inj θ then gact X q θ else 0) x = if Inj θ then gact X q θ x else 0
  split_ifs <;> simp

theorem rhoPre_le (n q : ℕ) : LRel X n q ≤ (rhoPre X n q).ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨k, θ, i, x, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, rhoPre_of, rhoPre_of, sub_eq_zero]
  by_cases h : Inj θ
  · rw [if_pos ((Inj_comp_δ θ i).2 h), if_pos h, gact_comp, gact_δ]
  · rw [if_neg (fun h' => h ((Inj_comp_δ θ i).1 h')), if_neg h]

/-- The retraction `ρ : L_n → X_n`. -/
def rho (n q : ℕ) : LObj X n q →+ X.obj n q :=
  QuotientAddGroup.lift (LRel X n q) (rhoPre X n q) (rhoPre_le X n q)

theorem rho_mk {n q : ℕ} (k : ℕ) (θ : mk n ⟶ mk k) (x : X.obj k q) :
    rho X n q (mkL X ⟨k, θ⟩ x) = if Inj θ then gact X q θ x else 0 := by
  rw [mkL_apply, rho, QuotientAddGroup.lift_mk, rhoPre_of]

theorem rho_eta (p q : ℕ) (x : X.obj p q) : rho X p q ((lanEta X).toFun p q x) = x := by
  show rho X p q (mkL X ⟨p, 𝟙 (mk p)⟩ x) = x
  rw [rho_mk, if_pos (Inj_id p)]
  exact gact_id X q p x

theorem rho_s {p q : ℕ} (j : Fin (p + 1)) (w : LObj X p q) : rho X (p + 1) q (Lmap X (σ j) w) = 0 := by
  have h := L_ext_apply X ((rho X (p + 1) q).comp (Lmap X (σ j))) 0
    (fun k θ x => by
      rw [AddMonoidHom.comp_apply, Lmap_mk, rho_mk, if_neg (not_Inj_σ j θ),
        AddMonoidHom.zero_apply]) w
  exact h

theorem rho_degAt {n q : ℕ} (w : (Lan X).obj n q) (h : DegAt (Lan X) q n w) : rho X n q w = 0 := by
  cases n with
  | zero =>
    have h' : w = 0 := h
    rw [h', map_zero]
  | succ p =>
    obtain ⟨z, hz⟩ := h
    rw [hz, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [sN_eq (Lan X) (Finset.mem_range.1 hj)]
    exact rho_s X _ _

/-! Every element of `L` is `η ρ` of itself modulo degenerate elements. -/

theorem comp_toMk_id {n : ℕ} {A : SimplexCategoryGenRel} (e : mk n ⟶ mk A.len) :
    e ≫ toMk (𝟙 A) = e :=
  Category.comp_id e

theorem gact_toMk_id {q : ℕ} {A : SimplexCategoryGenRel} (x : X.obj A.len q) :
    gact X q (toMk (𝟙 A)) x = x :=
  gact_id X q A.len x

theorem comp_toMk_comp_δ {n m' : ℕ} {A : SimplexCategoryGenRel} (e : mk n ⟶ mk A.len)
    (f : A ⟶ mk m') (i : Fin (m' + 2)) : e ≫ toMk (f ≫ δ i) = (e ≫ toMk f) ≫ δ i :=
  (Category.assoc e (toMk f) (δ i)).symm

theorem gact_toMk_comp_δ {q m' : ℕ} {A : SimplexCategoryGenRel} (f : A ⟶ mk m')
    (i : Fin (m' + 2)) (x : X.obj (mk (m' + 1)).len q) :
    gact X q (toMk (f ≫ δ i)) x = gact X q (toMk f) (X.d m' q i x) :=
  gact_comp X q (toMk f) (δ i) x

theorem G1 {q : ℕ} {A B : SimplexCategoryGenRel} {m : A ⟶ B} (hm : P_δ m) :
    ∀ {n : ℕ} (e : mk n ⟶ mk A.len) (x : X.obj B.len q),
      mkL X ⟨B.len, e ≫ toMk m⟩ x = mkL X ⟨A.len, e⟩ (gact X q (toMk m) x) := by
  induction hm with
  | of f hf =>
    cases hf with
    | δ i =>
      intro n e x
      exact mkL_rel X e i x
  | id A₀ =>
    intro n e x
    rw [comp_toMk_id, gact_toMk_id]
  | comp_of f g hf hg ih =>
    cases hg with
    | δ i =>
      intro n e x
      rw [comp_toMk_comp_δ, gact_toMk_comp_δ]
      exact (mkL_rel X (e ≫ toMk f) i x).trans (ih e _)

theorem mk_id_eq {q : ℕ} (A : SimplexCategoryGenRel) (y : X.obj A.len q) :
    mkL X (q := q) ⟨A.len, toMk (𝟙 A)⟩ y = (lanEta X).toFun A.len q y :=
  rfl

theorem mk_σ {q m : ℕ} (j : Fin (m + 1)) (y : X.obj (mk m).len q) :
    mkL X (q := q) ⟨(mk m).len, toMk (σ j)⟩ y = Lmap X (σ j) ((lanEta X).toFun m q y) := by
  have h1 := Lmap_mk X (σ j) m (𝟙 (mk m)) y
  have h2 : mkL X (q := q) ⟨m, σ j ≫ 𝟙 (mk m)⟩ y = mkL X ⟨m, σ j⟩ y :=
    congrArg (fun θ => mkL X (q := q) ⟨m, θ⟩ y) (Category.comp_id (σ j))
  exact (h1.trans h2).symm

theorem mk_σ_comp {q m : ℕ} {B : SimplexCategoryGenRel} (j : Fin (m + 1)) (g : mk m ⟶ B)
    (y : X.obj B.len q) :
    mkL X (q := q) ⟨B.len, toMk (σ j ≫ g)⟩ y = Lmap X (σ j) (mkL X ⟨B.len, toMk g⟩ y) :=
  (Lmap_mk X (σ j) B.len (toMk g) y).symm

theorem degAt_Lmap_σ {q m : ℕ} (j : Fin (m + 1)) (w : LObj X m q) :
    DegAt (Lan X) q (m + 1)
      (Lmap X (σ j) w - (lanEta X).toFun (m + 1) q (rho X (m + 1) q (Lmap X (σ j) w))) := by
  rw [rho_s, map_zero, sub_zero]
  exact isDeg_s (Lan X) j w

theorem G2 {q : ℕ} {A B : SimplexCategoryGenRel} {e : A ⟶ B}
    (he : degeneracies.multiplicativeClosure' e) (y : X.obj B.len q) :
    DegAt (Lan X) q A.len (mkL X ⟨B.len, toMk e⟩ y -
      (lanEta X).toFun A.len q (rho X A.len q (mkL X ⟨B.len, toMk e⟩ y))) := by
  cases he with
  | id A₀ =>
    rw [mk_id_eq, rho_eta, sub_self]
    exact degAt_zero (Lan X) q _
  | of f hf =>
    cases hf with
    | σ j =>
      rw [mk_σ]
      exact degAt_Lmap_σ X j _
  | of_comp f g hf hg =>
    cases hf with
    | σ j =>
      rw [mk_σ_comp]
      exact degAt_Lmap_σ X j _

theorem gen (n q : ℕ) (w : (Lan X).obj n q) :
    DegAt (Lan X) q n (w - (lanEta X).toFun n q (rho X n q w)) := by
  refine L_induction X
    (P := fun w => DegAt (Lan X) q n (w - (lanEta X).toFun n q (rho X n q w))) ?_ ?_ ?_ w
  · rw [map_zero, map_zero, sub_zero]
    exact degAt_zero (Lan X) q n
  · intro a b ha hb
    rw [map_add, map_add, add_sub_add_comm]
    exact degAt_add (Lan X) ha hb
  · intro k θ x
    obtain ⟨z, e, m, he, hm, hθ⟩ := exists_P_σ_P_δ_factorization θ
    have he' : degeneracies.multiplicativeClosure' e := by
      rw [← MorphismProperty.multiplicativeClosure_eq_multiplicativeClosure']
      exact he
    have h1 : mkL X (q := q) ⟨k, θ⟩ x = mkL X ⟨z.len, toMkR e⟩ (gact X q (toMk m) x) := by
      subst hθ
      exact G1 X hm (toMkR e) x
    rw [h1]
    exact G2 X he' _

/-! `π_N ∘ C(η) : C(X) → N(L)` is an isomorphism. -/

theorem A_inj (p q : ℕ) :
    Function.Injective ((bcomp (piN (Lan X)) (unnormMap (lanEta X))).toFun p q) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : Pinf (Lan X) p q ((lanEta X).toFun p q x) = 0 := by
    rw [← normInclFun_piN (Lan X) p q]
    exact (congrArg (normInclFun (Lan X).toSemisimplicialCh p q) hx).trans (map_zero _)
  have h2 := Pinf_sub_degAt (Lan X) p q ((lanEta X).toFun p q x)
  rw [h1, zero_sub] at h2
  have h3 := rho_degAt X _ (degAt_neg (Lan X) h2)
  rw [neg_neg] at h3
  exact (rho_eta X p q x).symm.trans h3

theorem A_surj (p q : ℕ) :
    Function.Surjective ((bcomp (piN (Lan X)) (unnormMap (lanEta X))).toFun p q) := by
  intro nn
  refine ⟨rho X p q (normInclFun (Lan X).toSemisimplicialCh p q nn), ?_⟩
  apply degAt_norm_zero (Lan X) p q
  have h1 := Pinf_sub_degAt (Lan X) p q
    ((lanEta X).toFun p q (rho X p q (normInclFun (Lan X).toSemisimplicialCh p q nn)))
  have h2 := gen X p q (normInclFun (Lan X).toSemisimplicialCh p q nn)
  have h3 := degAt_sub (Lan X) h1 h2
  rw [sub_sub_sub_cancel_right, ← normInclFun_piN (Lan X) p q] at h3
  exact h3

end LanCon

/-! Spectral sequences. -/

theorem bij_of_leftInv {α β : Type} (f : α → β) (g : β → α) (hf : Function.Bijective f)
    (h : ∀ a, g (f a) = a) : Function.Bijective g := by
  refine ⟨fun b1 b2 hb => ?_, fun a => ⟨f a, h a⟩⟩
  obtain ⟨a1, rfl⟩ := hf.2 b1
  obtain ⟨a2, rfl⟩ := hf.2 b2
  rw [h, h] at hb
  rw [hb]

/-- Identity of a semisimplicial chain complex. -/
def sid (Z : SemisimplicialCh) : SemisimplicialChHom Z Z where
  toFun p q := AddMonoidHom.id _
  comm_dv _ _ _ := rfl
  comm_d _ _ _ _ := rfl

/-- Identity of a simplicial chain complex. -/
def sidS (Z : SimplicialCh) : SimplicialChHom Z Z where
  toFun p q := AddMonoidHom.id _
  comm_dv _ _ _ := rfl
  comm_d _ _ _ _ := rfl
  comm_s _ _ _ _ := rfl

/-- Composition of simplicial morphisms. -/
def scomp {Z1 Z2 Z3 : SimplicialCh} (g : SimplicialChHom Z2 Z3) (f : SimplicialChHom Z1 Z2) :
    SimplicialChHom Z1 Z3 where
  toFun p q := (g.toFun p q).comp (f.toFun p q)
  comm_dv p q x := by
    simp only [AddMonoidHom.comp_apply]
    rw [f.comm_dv, g.comm_dv]
  comm_d p q i x := by
    simp only [AddMonoidHom.comp_apply]
    rw [f.comm_d, g.comm_d]
  comm_s p q j x := by
    simp only [AddMonoidHom.comp_apply]
    rw [f.comm_s, g.comm_s]

/-- The counit of the construction. -/
noncomputable def epsL (X : SimplicialCh) : SimplicialChHom (Lan X) X :=
  lanHom X X (sid X.toSemisimplicialCh)

theorem epsL_eta (X : SimplicialCh) (p q : ℕ) (x : X.obj p q) :
    (epsL X).toFun p q ((lanEta X).toFun p q x) = x :=
  lan_eta_fac X X (sid X.toSemisimplicialCh) p q x

theorem specC_eta_bij (X : SimplicialCh) (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (specMap (unnormMap (lanEta X)) r p q) := by
  have hA := specMap_bij_of_bij (bcomp (piN (Lan X)) (unnormMap (lanEta X)))
    (fun p q => ⟨A_inj X p q, A_surj X p q⟩) r p q
  rw [specMap_comp] at hA
  exact (Function.Bijective.of_comp_iff' (piN_specBij (Lan X) r p q hr) _).1 hA

theorem specC_epsL_bij (X : SimplicialCh) (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (specMap (unnormMap (epsL X).toSemisimplicialChHom) r p q) := by
  refine bij_of_leftInv (specMap (unnormMap (lanEta X)) r p q) _ (specC_eta_bij X r p q hr)
    (fun e => ?_)
  have h1 := congrFun (specMap_comp (unnormMap (epsL X).toSemisimplicialChHom)
    (unnormMap (lanEta X)) r p q) e
  rw [Function.comp_apply] at h1
  rw [← h1, specMap_congr (f := bcomp (unnormMap (epsL X).toSemisimplicialChHom)
    (unnormMap (lanEta X))) (f' := bid _) (fun p q y => epsL_eta X p q y), specMap_id]
  rfl

theorem specN_epsL_bij (X : SimplicialCh) (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normMap (epsL X).toSemisimplicialChHom) r p q) := by
  have hcomm : specMap (normIncl X.toSemisimplicialCh) r p q ∘
      specMap (normMap (epsL X).toSemisimplicialChHom) r p q =
      specMap (unnormMap (epsL X).toSemisimplicialChHom) r p q ∘
        specMap (normIncl (Lan X).toSemisimplicialCh) r p q := by
    rw [← specMap_comp, ← specMap_comp]
    exact specMap_congr (fun p q y => by cases p <;> rfl) r p q
  have hR : Function.Bijective (specMap (unnormMap (epsL X).toSemisimplicialChHom) r p q ∘
      specMap (normIncl (Lan X).toSemisimplicialCh) r p q) :=
    (specC_epsL_bij X r p q hr).comp (normIncl_specBij (Lan X) r p q hr)
  rw [← hcomm] at hR
  exact (Function.Bijective.of_comp_iff' (normIncl_specBij X r p q hr) _).1 hR

theorem part2_eps (X Y : SimplicialCh)
    (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
    (eps : SimplicialChHom Y X) (hY : IsLeftKanExtension X.toSemisimplicialCh Y eta)
    (heps : ∀ p q x, eps.toFun p q (eta.toFun p q x) = x) (r p q : ℕ) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normMap eps.toSemisimplicialChHom) r p q) := by
  have hα : ∀ p q x, (lanHom X Y eta).toFun p q ((lanEta X).toFun p q x) = eta.toFun p q x :=
    lan_eta_fac X Y eta
  obtain ⟨β, hβ, -⟩ := hY (Lan X) (lanEta X)
  obtain ⟨f0, -, huY⟩ := hY Y eta
  have hab : ∀ p q y, (lanHom X Y eta).toFun p q (β.toFun p q y) = y := by
    intro p q y
    have e1 := huY (scomp (lanHom X Y eta) β) (fun p q x => by
      show (lanHom X Y eta).toFun p q (β.toFun p q (eta.toFun p q x)) = eta.toFun p q x
      rw [hβ, hα]) p q y
    have e2 := huY (sidS Y) (fun p q x => rfl) p q y
    exact e1.trans e2.symm
  obtain ⟨f1, -, huL⟩ := lan_isLKE X (Lan X) (lanEta X)
  have hba : ∀ p q y, β.toFun p q ((lanHom X Y eta).toFun p q y) = y := by
    intro p q y
    have e1 := huL (scomp β (lanHom X Y eta)) (fun p q x => by
      show β.toFun p q ((lanHom X Y eta).toFun p q ((lanEta X).toFun p q x)) =
        (lanEta X).toFun p q x
      rw [hα, hβ]) p q y
    have e2 := huL (sidS (Lan X)) (fun p q x => rfl) p q y
    exact e1.trans e2.symm
  obtain ⟨f2, -, huX⟩ := lan_isLKE X X (sid X.toSemisimplicialCh)
  have hea : ∀ p q y, eps.toFun p q ((lanHom X Y eta).toFun p q y) = (epsL X).toFun p q y := by
    intro p q y
    have e1 := huX (scomp eps (lanHom X Y eta)) (fun p q x => by
      show eps.toFun p q ((lanHom X Y eta).toFun p q ((lanEta X).toFun p q x)) = x
      rw [hα, heps]) p q y
    have e2 := huX (epsL X) (fun p q x => epsL_eta X p q x) p q y
    exact e1.trans e2.symm
  have hE : ∀ p q y, eps.toFun p q y = (epsL X).toFun p q (β.toFun p q y) := by
    intro p q y
    rw [← hea, hab]
  have hspec : specMap (normMap eps.toSemisimplicialChHom) r p q =
      specMap (bcomp (normMap (epsL X).toSemisimplicialChHom) (normMap β.toSemisimplicialChHom))
        r p q :=
    specMap_congr (fun p q y => by
      cases p with
      | zero => exact hE 0 q y
      | succ p => exact Subtype.ext (hE (p + 1) q y.1)) r p q
  rw [hspec, specMap_comp]
  refine (specN_epsL_bij X r p q hr).comp (specMap_bij_of_inv (normMap β.toSemisimplicialChHom)
    (normMap (lanHom X Y eta).toSemisimplicialChHom) ?_ ?_ r p q)
  · intro p q y
    cases p with
    | zero => exact hab 0 q y
    | succ p => exact Subtype.ext (hab (p + 1) q y.1)
  · intro p q y
    cases p with
    | zero => exact hba 0 q y
    | succ p => exact Subtype.ext (hba (p + 1) q y.1)

theorem part1 (X : SimplicialCh) :
    ∃ (Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh),
      IsLeftKanExtension X.toSemisimplicialCh Y eta :=
  ⟨Lan X, lanEta X, lan_isLKE X⟩

theorem part2 (X Y : SimplicialCh)
    (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
    (eps : SimplicialChHom Y X) (hY : IsLeftKanExtension X.toSemisimplicialCh Y eta)
    (heps : ∀ p q x, eps.toFun p q (eta.toFun p q x) = x) :
    IsBicomplex (unnormBicomplex X.toSemisimplicialCh) ∧
    IsBicomplex (normBicomplex X.toSemisimplicialCh) ∧
    (∀ r p q, 2 ≤ r →
      ∃ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) r p q →
              SpecE (normBicomplex X.toSemisimplicialCh) r p q,
        IsInducedSpecMap (normMap eps.toSemisimplicialChHom) r p q Phi ∧
        Function.Bijective Phi) ∧
    (∀ r p q, 2 ≤ r →
      ∃ Psi : SpecE (normBicomplex X.toSemisimplicialCh) r p q →
              SpecE (unnormBicomplex X.toSemisimplicialCh) r p q,
        IsInducedSpecMap (normIncl X.toSemisimplicialCh) r p q Psi ∧
        Function.Bijective Psi) :=
  ⟨isBicomplex_unnorm _, isBicomplex_norm _,
    fun r p q hr => ⟨_, specMap_induced _ r p q, part2_eps X Y eta eps hY heps r p q hr⟩,
    fun r p q hr => ⟨_, specMap_induced _ r p q, normIncl_specBij X r p q hr⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_419193.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, fun X X' iso r p q => Sol.part4 X X' iso r p q⟩
