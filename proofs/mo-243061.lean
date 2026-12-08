import OMAStatements.S_mo_243061

namespace GroupCupProof

open OMA.S_mo_243061
open CategoryTheory

universe u
noncomputable section

private def block {X : Type*} {n : ℕ} (g : Fin n → X)
    (a k : ℕ) (h : a + k ≤ n) : Fin k → X :=
  fun i => g ⟨i.val + a, by have := i.isLt; omega⟩

private theorem block_block {X : Type*} {n : ℕ} (g : Fin n → X)
    (a m : ℕ) (ha : a + m ≤ n) (b k : ℕ) (hb : b + k ≤ m) :
    block (block g a m ha) b k hb = block g (a + b) k (by omega) := by
  funext i
  unfold block
  apply congrArg g
  exact Fin.ext (by change (i.val + b) + a = i.val + (a + b); omega)

private theorem block_before {M : Type*} [Mul M] {n : ℕ} (g : Fin (n + 1) → M)
    (j : Fin (n + 1)) (a k : ℕ) (h : a + k ≤ n) (hj : a + k ≤ j.val) :
    block (Fin.contractNth j (· * ·) g) a k h = block g a k (by omega) := by
  funext i
  have hi : i.val < k := i.isLt
  exact Fin.contractNth_apply_of_lt j (· * ·) g
    ⟨i.val + a, by omega⟩ (by change i.val + a < j.val; omega)

private theorem block_after {M : Type*} [Mul M] {n : ℕ} (g : Fin (n + 1) → M)
    (j : Fin (n + 1)) (a k : ℕ) (h : a + k ≤ n) (hj : j.val < a) :
    block (Fin.contractNth j (· * ·) g) a k h = block g (a + 1) k (by omega) := by
  funext i
  have hi : i.val < k := i.isLt
  exact Fin.contractNth_apply_of_gt j (· * ·) g
    ⟨i.val + a, by omega⟩ (by change j.val < i.val + a; omega)

private theorem block_contract {M : Type*} [Mul M] {n : ℕ} (g : Fin (n + 1) → M)
    (j : Fin (n + 1)) (a k : ℕ) (h : a + k ≤ n) (l : Fin (k + 1))
    (hj : j.val = a + l.val) :
    block (Fin.contractNth j (· * ·) g) a k h =
      Fin.contractNth l (· * ·) (block g a (k + 1) (by omega)) := by
  funext i
  let t : Fin n := ⟨i.val + a, by have := i.isLt; omega⟩
  have hs : (g t.succ) = block g a (k + 1) (by omega) i.succ := by
    apply congrArg g
    exact Fin.ext (by change (i.val + a) + 1 = (i.val + 1) + a; omega)
  change Fin.contractNth j (· * ·) g t =
    Fin.contractNth l (· * ·) (block g a (k + 1) (by omega)) i
  rcases lt_trichotomy i.val l.val with hi | hi | hi
  · rw [Fin.contractNth_apply_of_lt j _ _ t (by change i.val + a < j.val; omega),
      Fin.contractNth_apply_of_lt l _ _ i hi] <;> rfl
  · rw [Fin.contractNth_apply_of_eq j _ _ t (by change i.val + a = j.val; omega),
      Fin.contractNth_apply_of_eq l _ _ i hi, hs] <;> rfl
  · rw [Fin.contractNth_apply_of_gt j _ _ t (by change j.val < i.val + a; omega),
      Fin.contractNth_apply_of_gt l _ _ i hi, hs]

private def tupleProd {M : Type*} [Monoid M] {n : ℕ} (g : Fin n → M) : M :=
  (List.ofFn g).prod

private theorem tupleProd_succ {M : Type*} [Monoid M] {n : ℕ} (g : Fin (n + 1) → M) :
    tupleProd g = g 0 * tupleProd (fun i : Fin n => g i.succ) := by
  simp only [tupleProd, List.ofFn_succ, List.prod_cons]

private theorem tupleProd_add {M : Type*} [Monoid M] {n : ℕ}
    (g : Fin n → M) (a p q : ℕ) (h : a + (p + q) ≤ n) :
    tupleProd (block g a (p + q) h) =
      tupleProd (block g a p (by omega)) * tupleProd (block g (a + p) q (by omega)) := by
  unfold tupleProd
  rw [List.ofFn_add (n := p) (m := q), List.prod_append]
  have hb : (fun i : Fin q => block g a (p + q) h (Fin.natAdd p i)) =
      block g (a + p) q (by omega) := by
    funext i
    unfold block
    apply congrArg g
    exact Fin.ext (by change (p + i.val) + a = i.val + (a + p); omega)
  rw [hb] <;> rfl

private theorem tupleProd_contract {M : Type*} [Monoid M] {n : ℕ}
    (g : Fin (n + 1) → M) (j : Fin (n + 1)) (hj : j.val < n) :
    tupleProd (Fin.contractNth j (· * ·) g) = tupleProd g := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have ht : (fun i : Fin n => Fin.contractNth 0 (· * ·) g i.succ) =
          (fun i : Fin n => g i.succ.succ) :=
        block_after g 0 1 n (by omega) (by change (0 : ℕ) < 1; omega)
      have hh := Fin.contractNth_apply_of_eq (0 : Fin (n + 1 + 1)) (· * ·) g
        (0 : Fin (n + 1)) (by rfl)
      rw [tupleProd_succ (Fin.contractNth 0 (· * ·) g), hh, ht,
        tupleProd_succ g, tupleProd_succ (fun i : Fin (n + 1) => g i.succ)]
      exact mul_assoc _ _ _
    | succ j =>
      have ht : (fun i : Fin n => Fin.contractNth j.succ (· * ·) g i.succ) =
          Fin.contractNth j (· * ·) (fun i : Fin (n + 1) => g i.succ) :=
        block_contract g j.succ 1 n (by omega) j
          (by simp only [Fin.val_succ]; omega)
      have hh := Fin.contractNth_apply_of_lt j.succ (· * ·) g (0 : Fin (n + 1))
        (by simp only [Fin.val_zero, Fin.val_succ]; omega)
      rw [tupleProd_succ (Fin.contractNth j.succ (· * ·) g), hh, ht,
        ih (fun i : Fin (n + 1) => g i.succ) j (by simp only [Fin.val_succ] at hj; omega),
        tupleProd_succ g] <;> rfl

private abbrev Cochain (G A : Type u) (n : ℕ) := (Fin n → G) → A

private def castC {G A : Type u} {m n : ℕ} (e : m = n) (f : Cochain G A m) :
    Cochain G A n :=
  fun g => f (fun i => g (i.cast e))

private theorem uncastC {G A : Type u} {m n : ℕ} (e : m = n)
    (f : Cochain G A m) (h : Cochain G A n) (he : f = castC e.symm h) :
    h = castC e f := by
  cases e
  exact he.symm

variable {G A : Type u} [Group G] [Ring A] [MulSemiringAction G A]

private theorem cup_on {p q n : ℕ} (f : Cochain G A p) (h : Cochain G A q)
    (e : p + q = n) (g : Fin n → G) :
    castC e (cupCochain f h) g =
      f (block g 0 p (by omega)) *
        (tupleProd (block g 0 p (by omega)) • h (block g p q (by omega))) := by
  subst n
  have hb : (fun j : Fin q => g (Fin.natAdd p j)) = block g p q (by omega) := by
    funext j
    apply congrArg g
    exact Fin.ext (by change p + j.val = j.val + p; omega)
  change f (block g 0 p (by omega)) *
    (tupleProd (block g 0 p (by omega)) • h (fun j : Fin q => g (Fin.natAdd p j))) = _
  rw [hb]

private theorem cup_on_same {p q : ℕ} (f : Cochain G A p) (h : Cochain G A q)
    (g : Fin (p + q) → G) :
    cupCochain f h g =
      f (block g 0 p (by omega)) *
        (tupleProd (block g 0 p (by omega)) • h (block g p q (by omega))) :=
  cup_on f h rfl g

private theorem cup_on_block {p q n : ℕ} (f : Cochain G A p) (h : Cochain G A q)
    (g : Fin n → G) (a : ℕ) (ha : a + (p + q) ≤ n) :
    cupCochain f h (block g a (p + q) ha) =
      f (block g a p (by omega)) *
        (tupleProd (block g a p (by omega)) • h (block g (a + p) q (by omega))) := by
  have hcup := cup_on f h rfl (block g a (p + q) ha)
  change cupCochain f h (block g a (p + q) ha) = _ at hcup
  simpa only [block_block, Nat.add_zero] using hcup

private theorem cup_assoc_cochain {p q r : ℕ}
    (f : Cochain G A p) (h : Cochain G A q) (k : Cochain G A r) :
    castC (Nat.add_assoc p q r) (cupCochain (cupCochain f h) k) =
      cupCochain f (cupCochain h k) := by
  funext g
  rw [cup_on (cupCochain f h) k (Nat.add_assoc p q r) g,
    cup_on_block f h, tupleProd_add]
  have hr := cup_on f (cupCochain h k) rfl g
  change cupCochain f (cupCochain h k) g = _ at hr
  rw [hr, cup_on_block h k]
  have hm : block g (0 + p) q (by omega) = block g p q (by omega) := by
    funext i
    unfold block
    exact congrArg g (Fin.ext (by simp only [Fin.val_mk, Nat.zero_add]))
  rw [hm]
  simp only [smul_mul', smul_smul, mul_assoc]

private theorem cup_one_left {n : ℕ} (f : Cochain G A n) :
    castC (Nat.zero_add n) (cupCochain (fun _ : Fin 0 → G => (1 : A)) f) = f := by
  funext g
  rw [cup_on]
  have hg : block g 0 n (by omega) = g := rfl
  simp only [tupleProd, List.ofFn_zero, List.prod_nil, one_smul, one_mul, hg]

private theorem cup_one_right {n : ℕ} (f : Cochain G A n) :
    cupCochain f (fun _ : Fin 0 → G => (1 : A)) = f := by
  funext g
  simp only [cupCochain, smul_one, mul_one] <;> rfl

private def sign (n : ℕ) : ℤ := (-1) ^ n

private theorem sign_succ (n : ℕ) : sign (n + 1) = -sign n := by
  simp only [sign, pow_succ, mul_neg, mul_one]

private theorem sign_square (n : ℕ) : sign n * sign n = 1 := by
  simp only [sign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private abbrev delta {n : ℕ} (f : Cochain G A n) : Cochain G A (n + 1) :=
  inhomogeneousCochains.d (coefficientRep G A) n f

private theorem delta_apply {n : ℕ} (f : Cochain G A n) (g : Fin (n + 1) → G) :
    delta f g = g 0 • f (fun i => g i.succ) +
      ∑ j : Fin (n + 1), sign (j.val + 1) • f (Fin.contractNth j (· * ·) g) := by
  rfl

private theorem delta_leibniz {p q : ℕ} (f : Cochain G A p) (h : Cochain G A q) :
    delta (cupCochain f h) =
      castC (by omega : (p + 1) + q = p + q + 1) (cupCochain (delta f) h) +
        sign p • cupCochain f (delta h) := by
  funext g
  let F := block g 0 p (by omega)
  let F₁ := block g 0 (p + 1) (by omega)
  let B := block g (p + 1) q (by omega)
  let B₁ := block g p (q + 1) (by omega)
  let L : A →+ A :=
    { toFun := fun x => x * (tupleProd F₁ • h B)
      map_zero' := zero_mul _
      map_add' := fun _ _ => add_mul _ _ _ }
  let R : A →+ A :=
    { toFun := fun x => f F * (tupleProd F • x)
      map_zero' := by simp only [smul_zero, mul_zero]
      map_add' := fun _ _ => by simp only [smul_add, mul_add] }
  let x := L (F₁ 0 • f (fun i => F₁ i.succ))
  let a := L (∑ j : Fin p, sign (j.val + 1) •
    f (Fin.contractNth j.castSucc (· * ·) F₁))
  let b := R (∑ j : Fin (q + 1), sign (j.val + 1) •
    h (Fin.contractNth j (· * ·) B₁))
  let c := L (f F)
  have hfront : g 0 * tupleProd (block g 1 p (by omega)) = tupleProd F₁ :=
    (tupleProd_succ F₁).symm
  have hback : tupleProd F * B₁ 0 = tupleProd F₁ := by
    have hs : tupleProd (block g (0 + p) 1 (by omega)) = B₁ 0 := by
      rw [tupleProd_succ]
      simp only [tupleProd, List.ofFn_zero, List.prod_nil, mul_one, Nat.zero_add] <;> rfl
    rw [← hs]
    exact (tupleProd_add g 0 p 1 (by omega)).symm
  have htail : (fun i : Fin q => B₁ i.succ) = B := by
    funext i
    change block g p (q + 1) (by omega) i.succ = block g (p + 1) q (by omega) i
    unfold block
    apply congrArg g
    exact Fin.ext (by change (i.val + 1) + p = i.val + (p + 1); omega)
  have hcross : R (B₁ 0 • h (fun i => B₁ i.succ)) = c := by
    rw [htail]
    change f F * (tupleProd F • (B₁ 0 • h B)) = f F * (tupleProd F₁ • h B)
    rw [smul_smul, hback]
  have hhead : g 0 • cupCochain f h (fun i => g i.succ) = x := by
    have hB : block g (1 + p) q (by omega) = B := by
      funext i
      change block g (1 + p) q (by omega) i = block g (p + 1) q (by omega) i
      unfold block
      apply congrArg g
      exact Fin.ext (by change i.val + (1 + p) = i.val + (p + 1); omega)
    change g 0 • cupCochain f h (block g 1 (p + q) (by omega)) = x
    rw [cup_on_block, hB, smul_mul', smul_smul, hfront] <;> rfl
  have hleft (j : Fin p) :
      cupCochain f h (Fin.contractNth (Fin.castAdd (q + 1) j) (· * ·) g) =
        L (f (Fin.contractNth j.castSucc (· * ·) F₁)) := by
    have hF := block_contract g (Fin.castAdd (q + 1) j) 0 p (by omega) j.castSucc
      (by simp only [Fin.val_castAdd, Fin.val_castSucc, Nat.zero_add])
    have hB := block_after g (Fin.castAdd (q + 1) j) p q (by omega)
      (by exact j.isLt)
    have hp : tupleProd (Fin.contractNth j.castSucc (· * ·) F₁) = tupleProd F₁ :=
      tupleProd_contract F₁ j.castSucc j.isLt
    rw [cup_on_same f h (Fin.contractNth (Fin.castAdd (q + 1) j) (· * ·) g),
      hF, hB, hp] <;> rfl
  have hright (j : Fin (q + 1)) :
      cupCochain f h (Fin.contractNth (Fin.natAdd p j) (· * ·) g) =
        R (h (Fin.contractNth j (· * ·) B₁)) := by
    have hF := block_before g (Fin.natAdd p j) 0 p (by omega)
      (by simp only [Fin.val_natAdd]; omega)
    have hB := block_contract g (Fin.natAdd p j) p q (by omega) j rfl
    rw [cup_on_same f h (Fin.contractNth (Fin.natAdd p j) (· * ·) g), hF, hB] <;> rfl
  have hlast : Fin.contractNth (Fin.last p) (· * ·) F₁ = F := by
    funext i
    exact Fin.contractNth_apply_of_lt (Fin.last p) (· * ·) F₁ i i.isLt
  have hdLeft :
      castC (by omega : (p + 1) + q = p + q + 1) (cupCochain (delta f) h) g =
        x + (a + sign (p + 1) • c) := by
    rw [cup_on]
    change L (delta f F₁) = _
    simp only [delta_apply, Fin.sum_univ_castSucc, hlast, Fin.val_last, Fin.val_castSucc,
      map_add, map_zsmul] <;> rfl
  have hdRight : cupCochain f (delta h) g = c + b := by
    have hc := cup_on f (delta h) rfl g
    change cupCochain f (delta h) g = R (delta h B₁) at hc
    rw [hc, delta_apply, map_add, hcross]
  have hsplit (j : Fin (q + 1)) :
      sign ((Fin.natAdd p j).val + 1) = sign p * sign (j.val + 1) := by
    simp only [Fin.val_natAdd, Nat.add_assoc, sign, pow_add]
  have hdCup : delta (cupCochain f h) g = x + (a + sign p • b) := by
    let term : Fin (p + (q + 1)) → A := fun j =>
      sign (j.val + 1) • cupCochain f h (Fin.contractNth j (· * ·) g)
    have ha : (∑ j : Fin p, term (Fin.castAdd (q + 1) j)) = a := by
      dsimp only [a]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [term]
      simp only [hleft j, Fin.val_castAdd, Fin.val_castSucc, map_zsmul]
    have hb : (∑ j : Fin (q + 1), term (Fin.natAdd p j)) = sign p • b := by
      dsimp only [b]
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [term]
      simp only [hright j, hsplit j, map_zsmul, mul_smul]
    rw [delta_apply, hhead]
    change x + (∑ j, term j) = _
    calc
      x + (∑ j, term j) =
          x + ((∑ j : Fin p, term (Fin.castAdd (q + 1) j)) +
            ∑ j : Fin (q + 1), term (Fin.natAdd p j)) :=
        congrArg (fun t : A => x + t) (Fin.sum_univ_add (a := p) (b := q + 1) term)
      _ = _ := by rw [ha, hb]
  change delta (cupCochain f h) g =
    castC (by omega : (p + 1) + q = p + q + 1) (cupCochain (delta f) h) g +
      sign p • cupCochain f (delta h) g
  rw [hdCup, hdLeft, hdRight, sign_succ, neg_smul, smul_add]
  abel

private def cupLeft {p q : ℕ} (h : Cochain G A q) :
    Cochain G A p →+ Cochain G A (p + q) where
  toFun f := cupCochain f h
  map_zero' := by
    funext g
    simp only [cupCochain, Pi.zero_apply, zero_mul]
  map_add' f k := by
    funext g
    simp only [cupCochain, Pi.add_apply, add_mul]

private def cupRight {p q : ℕ} (f : Cochain G A p) :
    Cochain G A q →+ Cochain G A (p + q) where
  toFun h := cupCochain f h
  map_zero' := by
    funext g
    simp only [cupCochain, Pi.zero_apply, smul_zero, mul_zero]
  map_add' h k := by
    funext g
    simp only [cupCochain, Pi.add_apply, smul_add, mul_add]

private theorem cup_zero_left {p q : ℕ} (h : Cochain G A q) :
    cupCochain (0 : Cochain G A p) h = 0 :=
  (cupLeft h).map_zero

private theorem cup_zero_right {p q : ℕ} (f : Cochain G A p) :
    cupCochain f (0 : Cochain G A q) = 0 :=
  (cupRight f).map_zero

private theorem castC_zero {m n : ℕ} (e : m = n) :
    castC e (0 : Cochain G A m) = 0 :=
  rfl

variable (G A) in
private abbrev V := coefficientRep G A

variable (G A) in
private noncomputable abbrev K := groupCohomology.inhomogeneousCochains (V G A)

variable (G A) in
private noncomputable abbrev Z (n : ℕ) : Type u := groupCohomology.cocycles (V G A) n

variable (G A) in
private noncomputable abbrev H (n : ℕ) : Type u := groupCohomology (V G A) n

private abbrev incl {n : ℕ} (x : Z G A n) : Cochain G A n :=
  (groupCohomology.iCocycles (V G A) n).hom x

private abbrev proj {n : ℕ} (x : Z G A n) : H G A n :=
  (groupCohomology.π (V G A) n).hom x

private theorem incl_injective {n : ℕ} : Function.Injective (incl (G := G) (A := A) (n := n)) :=
  (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (V G A) n)).1 inferInstance

private theorem proj_surjective {n : ℕ} : Function.Surjective (proj (G := G) (A := A) (n := n)) := by
  intro x
  exact groupCohomology_induction_on (A := V G A) (n := n)
    (C := fun w => ∃ z : Z G A n, proj z = w) x (fun z => ⟨z, rfl⟩)

private theorem delta_incl {n : ℕ} (x : Z G A n) : delta (incl x) = 0 := by
  have hd := groupCohomology.inhomogeneousCochains.d_def (V G A) n
  have hw : (K G A).iCycles n ≫ inhomogeneousCochains.d (V G A) n = 0 := by
    rw [← hd]
    exact (K G A).iCycles_d n (n + 1)
  calc
    delta (incl x) =
        ((K G A).iCycles n ≫ inhomogeneousCochains.d (V G A) n) x :=
      (ModuleCat.comp_apply ((K G A).iCycles n) (inhomogeneousCochains.d (V G A) n) x).symm
    _ = (0 : (K G A).cycles n ⟶ (K G A).X (n + 1)) x :=
      congrArg (fun f : (K G A).cycles n ⟶ (K G A).X (n + 1) => f x) hw
    _ = 0 := rfl

private def cycleMk {n : ℕ} (f : Cochain G A n) (hf : delta f = 0) : Z G A n :=
  groupCohomology.cocyclesMk f hf

private theorem incl_mk {n : ℕ} (f : Cochain G A n) (hf : delta f = 0) :
    incl (cycleMk f hf) = f :=
  groupCohomology.iCocycles_mk (A := V G A) (n := n) f hf

private def boundary {n : ℕ} (f : Cochain G A n) : Z G A (n + 1) :=
  groupCohomology.toCocycles (V G A) n (n + 1) f

private theorem incl_boundary {n : ℕ} (f : Cochain G A n) : incl (boundary f) = delta f := by
  have hd := groupCohomology.inhomogeneousCochains.d_def (V G A) n
  have hw := ((K G A).toCycles_i n (n + 1)).trans hd
  calc
    incl (boundary f) = ((K G A).toCycles n (n + 1) ≫ (K G A).iCycles (n + 1)) f :=
      (ModuleCat.comp_apply ((K G A).toCycles n (n + 1)) ((K G A).iCycles (n + 1)) f).symm
    _ = delta f :=
      congrArg (fun k : (K G A).X n ⟶ (K G A).X (n + 1) => k f) hw

private theorem proj_boundary {n : ℕ} (f : Cochain G A n) : proj (boundary f) = 0 := by
  let C := K G A
  change (C.homologyπ (n + 1)).hom ((C.toCycles n (n + 1)).hom f) =
    (0 : C.homology (n + 1))
  have hf := ModuleCat.comp_apply (C.toCycles n (n + 1)) (C.homologyπ (n + 1)) f
  have hz := congrArg (fun k : C.X n ⟶ C.homology (n + 1) => k f)
    (C.toCycles_comp_homologyπ n (n + 1))
  change ((C.toCycles n (n + 1) ≫ C.homologyπ (n + 1)) f) =
    (0 : C.homology (n + 1)) at hz
  exact hf.symm.trans hz

private theorem exists_boundary {n : ℕ} (z : Z G A (n + 1)) (hz : proj z = 0) :
    ∃ f : Cochain G A n, boundary f = z := by
  let C := K G A
  let S := ShortComplex.mk (C.toCycles n (n + 1)) (C.homologyπ (n + 1))
    (C.toCycles_comp_homologyπ n (n + 1))
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (C.homologyIsCokernel n (n + 1) (CochainComplex.prev_nat_succ n))
  exact (ShortComplex.moduleCat_exact_iff S).1 hS z hz

private theorem proj_zero_degree_injective :
    Function.Injective (proj (G := G) (A := A) (n := 0)) := by
  letI : IsIso (groupCohomology.π (V G A) 0) := CochainComplex.isIso_homologyπ₀ (K G A)
  exact (ModuleCat.mono_iff_injective (groupCohomology.π (V G A) 0)).1 inferInstance

private theorem proj_zero_of_delta {m n : ℕ} (e : m + 1 = n) (z : Z G A n)
    (f : Cochain G A m) (hf : incl z = castC e (delta f)) : proj z = 0 := by
  subst n
  have hz : z = boundary f := incl_injective (hf.trans (incl_boundary f).symm)
  rw [hz, proj_boundary]

private theorem delta_const_one :
    delta (fun _ : Fin 0 → G => (1 : A)) = 0 := by
  funext g
  rw [delta_apply, Fin.sum_univ_one]
  change g 0 • (1 : A) + sign 1 • (1 : A) = 0
  simp only [sign, pow_one, smul_one, neg_smul, one_smul, add_neg_cancel]

private def unitZ : Z G A 0 :=
  cycleMk (fun _ => (1 : A)) delta_const_one

private theorem incl_unitZ : incl (unitZ (G := G) (A := A)) = fun _ => (1 : A) :=
  incl_mk _ _

private def cupZ {p q : ℕ} (x : Z G A p) (y : Z G A q) : Z G A (p + q) :=
  cycleMk (cupCochain (incl x) (incl y)) (by
    rw [delta_leibniz, delta_incl x, delta_incl y, cup_zero_left, cup_zero_right,
      castC_zero, smul_zero, add_zero])

private theorem incl_cupZ {p q : ℕ} (x : Z G A p) (y : Z G A q) :
    incl (cupZ x y) = cupCochain (incl x) (incl y) :=
  incl_mk _ _

private def cupZLeft {p q : ℕ} (y : Z G A q) : Z G A p →+ Z G A (p + q) where
  toFun x := cupZ x y
  map_zero' := by
    apply incl_injective
    rw [incl_cupZ]
    simp only [incl, map_zero, cup_zero_left]
  map_add' x x' := by
    apply incl_injective
    rw [incl_cupZ (x + x') y]
    change cupCochain (incl (x + x')) (incl y) = incl (cupZ x y + cupZ x' y)
    rw [show incl (cupZ x y + cupZ x' y) = incl (cupZ x y) + incl (cupZ x' y) from
      map_add (groupCohomology.iCocycles (V G A) (p + q)).hom _ _,
      incl_cupZ x y, incl_cupZ x' y]
    simp only [incl, map_add]
    exact (cupLeft (incl y)).map_add (incl x) (incl x')

private def cupZRight {p q : ℕ} (x : Z G A p) : Z G A q →+ Z G A (p + q) where
  toFun y := cupZ x y
  map_zero' := by
    apply incl_injective
    rw [incl_cupZ]
    simp only [incl, map_zero, cup_zero_right]
  map_add' y y' := by
    apply incl_injective
    rw [incl_cupZ x (y + y')]
    change cupCochain (incl x) (incl (y + y')) = incl (cupZ x y + cupZ x y')
    rw [show incl (cupZ x y + cupZ x y') = incl (cupZ x y) + incl (cupZ x y') from
      map_add (groupCohomology.iCocycles (V G A) (p + q)).hom _ _,
      incl_cupZ x y, incl_cupZ x y']
    simp only [incl, map_add]
    exact (cupRight (incl x)).map_add (incl y) (incl y')

private theorem cupZ_left_zero_class {p q : ℕ} (x : Z G A p) (y : Z G A q)
    (hx : proj x = 0) : proj (cupZ x y) = 0 := by
  cases p with
  | zero =>
    have hx' : x = 0 := proj_zero_degree_injective (hx.trans (map_zero
      (groupCohomology.π (V G A) 0).hom).symm)
    rw [hx']
    change proj (cupZLeft y 0) = 0
    simp only [map_zero, proj]
  | succ p =>
    obtain ⟨f, hf⟩ := exists_boundary x hx
    have hfx : delta f = incl x := (incl_boundary f).symm.trans (congrArg incl hf)
    refine proj_zero_of_delta (by omega : p + q + 1 = (p + 1) + q) (cupZ x y)
      (cupCochain f (incl y)) ?_
    apply uncastC
    rw [delta_leibniz, hfx, delta_incl, cup_zero_right, smul_zero, add_zero, incl_cupZ]

private theorem cupZ_right_zero_class {p q : ℕ} (x : Z G A p) (y : Z G A q)
    (hy : proj y = 0) : proj (cupZ x y) = 0 := by
  cases q with
  | zero =>
    have hy' : y = 0 := proj_zero_degree_injective (hy.trans (map_zero
      (groupCohomology.π (V G A) 0).hom).symm)
    rw [hy']
    change proj (cupZRight x 0) = 0
    simp only [map_zero, proj]
  | succ q =>
    obtain ⟨h, hh⟩ := exists_boundary y hy
    have hhy : delta h = incl y := (incl_boundary h).symm.trans (congrArg incl hh)
    let k : Cochain G A (p + q) := cupCochain (incl x) h
    have hk : delta k = sign p • cupCochain (incl x) (incl y) := by
      change delta (cupCochain (incl x) h) = _
      rw [delta_leibniz, delta_incl x, cup_zero_left, castC_zero, zero_add, hhy]
    have hs : delta (sign p • k) = sign p • delta k :=
      map_zsmul (inhomogeneousCochains.d (V G A) (p + q)).hom (sign p) k
    have hd : delta (sign p • k) = incl (cupZ x y) := by
      rw [hs, hk, smul_smul, sign_square, one_smul, incl_cupZ]
    have hz : cupZ x y = boundary (sign p • k) :=
      (incl_injective (G := G) (A := A) (n := p + q + 1))
        (hd.symm.trans (incl_boundary (sign p • k)).symm)
    rw [hz]
    exact proj_boundary (sign p • k)

private theorem cupZ_congr_left {p q : ℕ} {x x' : Z G A p} (hx : proj x = proj x')
    (y : Z G A q) : proj (cupZ x y) = proj (cupZ x' y) := by
  have hz : proj (x - x') = 0 := by
    simp only [proj, map_sub, sub_eq_zero] at hx ⊢
    exact hx
  have he := cupZ_left_zero_class (x - x') y hz
  change proj (cupZLeft y (x - x')) = 0 at he
  rw [map_sub] at he
  change proj (cupZLeft y x) = proj (cupZLeft y x')
  simpa only [proj, map_sub, sub_eq_zero] using he

private theorem cupZ_congr_right {p q : ℕ} (x : Z G A p) {y y' : Z G A q}
    (hy : proj y = proj y') : proj (cupZ x y) = proj (cupZ x y') := by
  have hz : proj (y - y') = 0 := by
    simp only [proj, map_sub, sub_eq_zero] at hy ⊢
    exact hy
  have he := cupZ_right_zero_class x (y - y') hz
  change proj (cupZRight x (y - y')) = 0 at he
  rw [map_sub] at he
  change proj (cupZRight x y) = proj (cupZRight x y')
  simpa only [proj, map_sub, sub_eq_zero] using he

private def representative {n : ℕ} (x : H G A n) : Z G A n :=
  Classical.choose (proj_surjective x)

private theorem proj_representative {n : ℕ} (x : H G A n) :
    proj (representative x) = x :=
  Classical.choose_spec (proj_surjective x)

private def cupH {p q : ℕ} (x : H G A p) (y : H G A q) : H G A (p + q) :=
  proj (cupZ (representative x) (representative y))

private theorem cupH_proj {p q : ℕ} (x : Z G A p) (y : Z G A q) :
    cupH (proj x) (proj y) = proj (cupZ x y) :=
  (cupZ_congr_left (proj_representative (proj x)) (representative (proj y))).trans
    (cupZ_congr_right x (proj_representative (proj y)))

private theorem cupH_mul_zero {p q : ℕ} (x : H G A p) : cupH x (0 : H G A q) = 0 := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  have hz : proj (0 : Z G A q) = 0 := map_zero (groupCohomology.π (V G A) q).hom
  rw [← hz, cupH_proj]
  change proj (cupZRight a 0) = 0
  simp only [map_zero, proj]

private theorem cupH_zero_mul {p q : ℕ} (y : H G A q) : cupH (0 : H G A p) y = 0 := by
  obtain ⟨b, rfl⟩ := proj_surjective y
  have hz : proj (0 : Z G A p) = 0 := map_zero (groupCohomology.π (V G A) p).hom
  rw [← hz, cupH_proj]
  change proj (cupZLeft b 0) = 0
  simp only [map_zero, proj]

private theorem cupH_mul_add {p q : ℕ} (x : H G A p) (y z : H G A q) :
    cupH x (y + z) = cupH x y + cupH x z := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  obtain ⟨c, rfl⟩ := proj_surjective z
  have ha : proj (b + c) = proj b + proj c := map_add (groupCohomology.π (V G A) q).hom b c
  rw [← ha, cupH_proj, cupH_proj, cupH_proj]
  change proj (cupZRight a (b + c)) = proj (cupZRight a b) + proj (cupZRight a c)
  simp only [map_add, proj]

private theorem cupH_add_mul {p q : ℕ} (x y : H G A p) (z : H G A q) :
    cupH (x + y) z = cupH x z + cupH y z := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  obtain ⟨c, rfl⟩ := proj_surjective z
  have ha : proj (a + b) = proj a + proj b := map_add (groupCohomology.π (V G A) p).hom a b
  rw [← ha, cupH_proj, cupH_proj, cupH_proj]
  change proj (cupZLeft c (a + b)) = proj (cupZLeft c a) + proj (cupZLeft c b)
  simp only [map_add, proj]

private theorem incl_cast {m n : ℕ} (e : m = n) (z : Z G A m) :
    incl (cast (congrArg (Z G A) e) z) = castC e (incl z) := by
  cases e
  rfl

private theorem proj_cast {m n : ℕ} (e : m = n) (z : Z G A m) :
    cast (congrArg (H G A) e) (proj z) = proj (cast (congrArg (Z G A) e) z) := by
  cases e
  rfl

private theorem graded_eq {P : ℕ → Type*} {m n : ℕ} (e : m = n) {x : P m} {y : P n}
    (h : cast (congrArg P e) x = y) : GradedMonoid.mk m x = GradedMonoid.mk n y := by
  cases e
  exact congrArg (GradedMonoid.mk m) h

private theorem cupH_unit_left {n : ℕ} (x : H G A n) :
    GradedMonoid.mk (0 + n) (cupH (proj (unitZ (G := G) (A := A))) x) =
      GradedMonoid.mk n x := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  refine graded_eq (P := H G A) (Nat.zero_add n) ?_
  rw [cupH_proj]
  refine (proj_cast (Nat.zero_add n) (cupZ unitZ a)).trans
    (congrArg (proj (G := G) (A := A) (n := n)) ?_)
  apply incl_injective (n := n)
  rw [incl_cast (Nat.zero_add n) (cupZ unitZ a), incl_cupZ, incl_unitZ, cup_one_left (incl a)] <;> rfl

private theorem cupH_unit_right {n : ℕ} (x : H G A n) :
    cupH x (proj (unitZ (G := G) (A := A))) = x := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  rw [cupH_proj]
  apply congrArg (proj (G := G) (A := A))
  apply incl_injective
  rw [incl_cupZ, incl_unitZ, cup_one_right] <;> rfl

private theorem cupH_assoc {p q r : ℕ} (x : H G A p) (y : H G A q) (z : H G A r) :
    GradedMonoid.mk ((p + q) + r) (cupH (cupH x y) z) =
      GradedMonoid.mk (p + (q + r)) (cupH x (cupH y z)) := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  obtain ⟨c, rfl⟩ := proj_surjective z
  refine graded_eq (P := H G A) (Nat.add_assoc p q r) ?_
  simp only [cupH_proj]
  refine (proj_cast (Nat.add_assoc p q r) (cupZ (cupZ a b) c)).trans
    (congrArg (proj (G := G) (A := A) (n := p + (q + r))) ?_)
  apply incl_injective (n := p + (q + r))
  rw [incl_cast (Nat.add_assoc p q r) (cupZ (cupZ a b) c)]
  simp only [incl_cupZ]
  exact cup_assoc_cochain (incl a) (incl b) (incl c)

private def unitH : H G A 0 := proj (unitZ (G := G) (A := A))

private def gradedRing : DirectSum.GRing (H G A) := by
  letI : GradedMonoid.GOne (H G A) := ⟨unitH⟩
  letI : GradedMonoid.GMul (H G A) := ⟨cupH⟩
  exact
    { one := unitH
      mul := cupH
      mul_zero := cupH_mul_zero
      zero_mul := cupH_zero_mul
      mul_add := cupH_mul_add
      add_mul := cupH_add_mul
      one_mul := fun ⟨_, x⟩ => cupH_unit_left x
      mul_one := fun ⟨_, x⟩ => congrArg (GradedMonoid.mk _) (cupH_unit_right x)
      mul_assoc := fun ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ => cupH_assoc x y z
      gnpow := GradedMonoid.GMonoid.gnpowRec (A := H G A)
      gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero (A := H G A)
      gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ (A := H G A)
      natCast := fun n => n • (unitH (G := G) (A := A))
      natCast_zero := zero_nsmul _
      natCast_succ := fun n => succ_nsmul _ n
      intCast := fun z => z • (unitH (G := G) (A := A))
      intCast_ofNat := fun _ => natCast_zsmul _ _
      intCast_negSucc_ofNat := fun _ => negSucc_zsmul _ _ }

theorem main_proof : ∀ (G A : Type u) [Group G] [Finite G] [Ring A] [MulSemiringAction G A],
    let V := coefficientRep G A
    let H : ℕ → Type u := fun n => groupCohomology V n
    ∃ S : DirectSum.GRing H,
      letI : DirectSum.GRing H := S
      (∃ z : groupCohomology.cocycles V 0,
        (∀ g, groupCohomology.iCocycles V 0 z g = (1 : A)) ∧
        groupCohomology.π V 0 z = GradedMonoid.GOne.one (A := H)) ∧
      (∀ (p q : ℕ) (x : groupCohomology.cocycles V p)
          (y : groupCohomology.cocycles V q),
        ∃ z : groupCohomology.cocycles V (p + q),
          (∀ g, groupCohomology.iCocycles V (p + q) z g =
            cupCochain (G := G) (A := A) (groupCohomology.iCocycles V p x)
              (groupCohomology.iCocycles V q y) g) ∧
          groupCohomology.π V (p + q) z =
            GradedMonoid.GMul.mul (A := H)
              (groupCohomology.π V p x) (groupCohomology.π V q y)) := by
  intro G A _ _ _ _
  refine ⟨gradedRing (G := G) (A := A), ?_, ?_⟩
  · exact ⟨unitZ, fun g => congrFun incl_unitZ g, rfl⟩
  · intro p q x y
    exact ⟨cupZ x y, fun g => congrFun (incl_cupZ x y) g, (cupH_proj x y).symm⟩

end
end GroupCupProof

theorem OMA.solution : type_of% @OMA.S_mo_243061.main := GroupCupProof.main_proof
