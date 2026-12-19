import OMAStatements.S_mo_323719

namespace Sol

open OMA.S_mo_323719

/-! ### Tuples and the mixed vertex map -/

theorem exists_tuple {V : Type} [DecidableEq V] (σ : Finset V) (hσ : σ.Nonempty) :
    ∃ (m : ℕ) (v : Fin (m + 1) → V), Finset.univ.image v = σ := by
  have h1 : Finset.univ.image σ.toList.get = σ := by
    rw [Fin.univ_image_get, Finset.toList_toFinset]
  have hpos : 0 < σ.toList.length := by
    rw [Finset.length_toList]
    exact Finset.card_pos.mpr hσ
  have hm : σ.toList.length = σ.toList.length - 1 + 1 := by omega
  refine ⟨σ.toList.length - 1, fun i => σ.toList.get (Fin.cast hm.symm i), ?_⟩
  refine Eq.trans ?_ h1
  apply Finset.ext
  intro y
  constructor
  · intro hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨Fin.cast hm.symm i, Finset.mem_univ _, rfl⟩
  · intro hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr
      ⟨Fin.cast hm j, Finset.mem_univ _, congrArg σ.toList.get (Fin.ext rfl)⟩

def mixFun {V W : Type} (a b : V → W) {n : ℕ} (v : Fin (n + 1) → V)
    (α : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) : W :=
  if (α i).val = 0 then a (v i) else b (v i)

theorem mixFun_pos {V W : Type} (a b : V → W) {n : ℕ} (v : Fin (n + 1) → V)
    (α : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) (h : (α i).val = 0) :
    mixFun a b v α i = a (v i) := if_pos h

theorem mixFun_neg {V W : Type} (a b : V → W) {n : ℕ} (v : Fin (n + 1) → V)
    (α : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) (h : ¬ (α i).val = 0) :
    mixFun a b v α i = b (v i) := if_neg h

theorem image_mix_subset {V W : Type} [DecidableEq V] [DecidableEq W] (a b : V → W) {n : ℕ}
    (v : Fin (n + 1) → V) (α : Fin (n + 1) →o Fin 2) :
    Finset.univ.image (mixFun a b v α) ⊆
      (Finset.univ.image v).image a ∪ (Finset.univ.image v).image b := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  have hv : v i ∈ Finset.univ.image v := Finset.mem_image_of_mem v (Finset.mem_univ i)
  by_cases h : (α i).val = 0
  · rw [mixFun_pos a b v α i h]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem a hv)
  · rw [mixFun_neg a b v α i h]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem b hv)

theorem mix_mono {V W : Type} [Preorder V] [Preorder W] (a b : V → W) (ha : Monotone a)
    (hb : Monotone b) (hab : ∀ x, a x ≤ b x) {n : ℕ} (v : Fin (n + 1) →o V)
    (α : Fin (n + 1) →o Fin 2) : Monotone (mixFun a b v α) := by
  intro i j hij
  have h1 : (α i).val ≤ (α j).val := Fin.le_iff_val_le_val.mp (α.monotone hij)
  have h2 : v i ≤ v j := v.monotone hij
  by_cases hi : (α i).val = 0
  · rw [mixFun_pos a b v α i hi]
    by_cases hj : (α j).val = 0
    · rw [mixFun_pos a b v α j hj]
      exact ha h2
    · rw [mixFun_neg a b v α j hj]
      exact le_trans (ha h2) (hab _)
  · have hj : ¬ (α j).val = 0 := by omega
    rw [mixFun_neg a b v α i hi, mixFun_neg a b v α j hj]
    exact hb h2

theorem fin_mono {m k : ℕ} (f : Fin m → Fin k)
    (h : ∀ a b : Fin m, a.val ≤ b.val → (f a).val ≤ (f b).val) : Monotone f :=
  fun a b hab => Fin.le_iff_val_le_val.mpr (h a b (Fin.le_iff_val_le_val.mp hab))

/-! ### Part 1: the unordered bridge -/

def symH {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hc : AreContiguous φ ψ) :
    SSetHom (ssetProd (symSSet K) (deltaSimplex 1)) (symSSet L) where
  app n p := ⟨mixFun φ.toFun ψ.toFun p.1.1 p.2,
    L.down_closed (hc _ p.1.2) (image_mix_subset φ.toFun ψ.toFun p.1.1 p.2)
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩⟩
  naturality _ _ := Subtype.ext rfl

theorem sym_forward {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hc : AreContiguous φ ψ) :
    ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) :=
  ⟨symH φ ψ hc,
    fun n x => Subtype.ext (funext fun i => mixFun_pos φ.toFun ψ.toFun x.1 (constZero n) i rfl),
    fun n x => Subtype.ext (funext fun i =>
      mixFun_neg φ.toFun ψ.toFun x.1 (constOne n) i (fun h => Nat.one_ne_zero h))⟩

def incl0 (m : ℕ) : Fin (m + 1) →o Fin (m + 1 + m + 1) :=
  ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fin_mono _ (fun _ _ h => h)⟩

def incl1 (m : ℕ) : Fin (m + 1) →o Fin (m + 1 + m + 1) :=
  ⟨fun i => ⟨i.val + (m + 1), by have := i.isLt; omega⟩,
    fin_mono _ (fun a b h => by
      show a.val + (m + 1) ≤ b.val + (m + 1)
      omega)⟩

def splitHom (m : ℕ) : Fin (m + 1 + m + 1) →o Fin 2 :=
  ⟨fun i => ⟨if i.val < m + 1 then 0 else 1, by split_ifs <;> omega⟩,
    fin_mono _ (fun a b h => by
      show (if a.val < m + 1 then 0 else 1) ≤ (if b.val < m + 1 then 0 else 1)
      split_ifs <;> omega)⟩

def dbl {V : Type} {m : ℕ} (v : Fin (m + 1) → V) : Fin (m + 1 + m + 1) → V :=
  fun i => v ⟨i.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

theorem dbl_incl0 {V : Type} {m : ℕ} (v : Fin (m + 1) → V) (i : Fin (m + 1)) :
    dbl v (incl0 m i) = v i := by
  show v ⟨i.val % (m + 1), _⟩ = v i
  exact congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem dbl_incl1 {V : Type} {m : ℕ} (v : Fin (m + 1) → V) (i : Fin (m + 1)) :
    dbl v (incl1 m i) = v i := by
  show v ⟨(i.val + (m + 1)) % (m + 1), _⟩ = v i
  apply congrArg v
  apply Fin.ext
  show (i.val + (m + 1)) % (m + 1) = i.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem dbl_image_sub {V : Type} [DecidableEq V] {m : ℕ} (v : Fin (m + 1) → V) :
    Finset.univ.image (dbl v) ⊆ Finset.univ.image v := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image_of_mem v (Finset.mem_univ _)

theorem split_incl0 (m : ℕ) : (splitHom m).comp (incl0 m) = constZero m := by
  apply OrderHom.ext
  funext i
  apply Fin.ext
  show (if i.val < m + 1 then 0 else 1) = 0
  rw [if_pos i.isLt]

theorem split_incl1 (m : ℕ) : (splitHom m).comp (incl1 m) = constOne m := by
  apply OrderHom.ext
  funext i
  apply Fin.ext
  show (if i.val + (m + 1) < m + 1 then 0 else 1) = 1
  rw [if_neg (show ¬ (i.val + (m + 1) < m + 1) by omega)]

def dblPt {V : Type} [DecidableEq V] {K : SimplicialComplex V} {m : ℕ} (v : Fin (m + 1) → V)
    (hw : K.simplices (Finset.univ.image (dbl v))) :
    (ssetProd (symSSet K) (deltaSimplex 1)).obj (m + 1 + m) :=
  (⟨dbl v, hw⟩, splitHom m)

theorem dblPt_map0 {V : Type} [DecidableEq V] {K : SimplicialComplex V} {m : ℕ}
    (v : Fin (m + 1) → V) (hw : K.simplices (Finset.univ.image (dbl v)))
    (hσ : K.simplices (Finset.univ.image v)) :
    (ssetProd (symSSet K) (deltaSimplex 1)).map (incl0 m) (dblPt v hw) =
      ((⟨v, hσ⟩, constZero m) : (ssetProd (symSSet K) (deltaSimplex 1)).obj m) :=
  Prod.ext (Subtype.ext (funext fun i => dbl_incl0 v i)) (split_incl0 m)

theorem dblPt_map1 {V : Type} [DecidableEq V] {K : SimplicialComplex V} {m : ℕ}
    (v : Fin (m + 1) → V) (hw : K.simplices (Finset.univ.image (dbl v)))
    (hσ : K.simplices (Finset.univ.image v)) :
    (ssetProd (symSSet K) (deltaSimplex 1)).map (incl1 m) (dblPt v hw) =
      ((⟨v, hσ⟩, constOne m) : (ssetProd (symSSet K) (deltaSimplex 1)).obj m) :=
  Prod.ext (Subtype.ext (funext fun i => dbl_incl1 v i)) (split_incl1 m)

theorem sym_backward {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (h : ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ)) :
    AreContiguous φ ψ := by
  obtain ⟨H, h0, h1⟩ := h
  intro σ hσ
  obtain ⟨m, v, rfl⟩ := exists_tuple σ (K.nonempty_of_mem hσ)
  have hw : K.simplices (Finset.univ.image (dbl v)) :=
    K.down_closed hσ (dbl_image_sub v) ⟨dbl v 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have e0 : ∀ i, (H.app (m + 1 + m) (dblPt v hw)).1 (incl0 m i) = φ.toFun (v i) := by
    intro i
    have hh := (h0 m ⟨v, hσ⟩).symm.trans ((congrArg (H.app m) (dblPt_map0 v hw hσ)).symm.trans
      (H.naturality (incl0 m) (dblPt v hw)))
    exact (congrArg (fun z : (symSSet L).obj m => z.1 i) hh).symm
  have e1 : ∀ i, (H.app (m + 1 + m) (dblPt v hw)).1 (incl1 m i) = ψ.toFun (v i) := by
    intro i
    have hh := (h1 m ⟨v, hσ⟩).symm.trans ((congrArg (H.app m) (dblPt_map1 v hw hσ)).symm.trans
      (H.naturality (incl1 m) (dblPt v hw)))
    exact (congrArg (fun z : (symSSet L).obj m => z.1 i) hh).symm
  refine L.down_closed (H.app (m + 1 + m) (dblPt v hw)).2 ?_ ?_
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨incl0 m i, Finset.mem_univ _, e0 i⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨incl1 m i, Finset.mem_univ _, e1 i⟩
  · obtain ⟨a, ha⟩ := K.nonempty_of_mem hσ
    exact ⟨φ.toFun a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)⟩

theorem contig_symm {V W : Type} [DecidableEq W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hc : AreContiguous φ ψ) : AreContiguous ψ φ := by
  intro σ hσ
  rw [Finset.union_comm]
  exact hc σ hσ

/-! ### Part 2: the ordered bridge -/

def ordH {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ x, φ.toFun x ≤ ψ.toFun x)
    (hC : ∀ (n : ℕ) (v : Fin (n + 1) →o V) (α : Fin (n + 1) →o Fin 2),
      K.simplices (Finset.univ.image v) →
        L.simplices (Finset.univ.image (mixFun φ.toFun ψ.toFun v α))) :
    SSetHom (ssetProd (ordSSet K) (deltaSimplex 1)) (ordSSet L) where
  app n p := ⟨⟨mixFun φ.toFun ψ.toFun p.1.1 p.2, mix_mono φ.toFun ψ.toFun hφ hψ hle p.1.1 p.2⟩,
    hC n p.1.1 p.2 p.1.2⟩
  naturality _ _ := Subtype.ext rfl

theorem ord_homotopy {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ x, φ.toFun x ≤ ψ.toFun x)
    (hC : ∀ (n : ℕ) (v : Fin (n + 1) →o V) (α : Fin (n + 1) →o Fin 2),
      K.simplices (Finset.univ.image v) →
        L.simplices (Finset.univ.image (mixFun φ.toFun ψ.toFun v α))) :
    ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) :=
  ⟨ordH φ ψ hφ hψ hle hC,
    fun n x => Subtype.ext (OrderHom.ext _ _ (funext fun i =>
      mixFun_pos φ.toFun ψ.toFun x.1 (constZero n) i rfl)),
    fun n x => Subtype.ext (OrderHom.ext _ _ (funext fun i =>
      mixFun_neg φ.toFun ψ.toFun x.1 (constOne n) i (fun h => Nat.one_ne_zero h)))⟩

def fullCx (V : Type) : SimplicialComplex V where
  simplices s := s.Nonempty
  nonempty_of_mem h := h
  down_closed _ _ hne := hne

def pairFree {k : ℕ} (a b : Fin k) : SimplicialComplex (Fin k) where
  simplices s := s.Nonempty ∧ ¬ (a ∈ s ∧ b ∈ s)
  nonempty_of_mem h := h.1
  down_closed hσ hsub hne := ⟨hne, fun h => hσ.2 ⟨hsub h.1, hsub h.2⟩⟩

def phi2 : SimplicialMap (fullCx (Fin 2)) (pairFree (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩) where
  toFun x := ⟨x.val, by have := x.isLt; omega⟩
  map_simplex := by
    intro σ hσ
    refine ⟨Finset.Nonempty.image hσ _, ?_⟩
    rintro ⟨_, h2⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h2
    have e : a.val = 2 := congrArg Fin.val ha
    have := a.isLt
    omega

def psi2 : SimplicialMap (fullCx (Fin 2)) (pairFree (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩) where
  toFun x := ⟨x.val + 2, by have := x.isLt; omega⟩
  map_simplex := by
    intro σ hσ
    refine ⟨Finset.Nonempty.image hσ _, ?_⟩
    rintro ⟨h1, _⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
    have e : a.val + 2 = 1 := congrArg Fin.val ha
    omega

theorem phi2_mono : Monotone phi2.toFun := fin_mono _ (fun _ _ h => h)

theorem psi2_mono : Monotone psi2.toFun :=
  fin_mono _ (fun a b h => by
    show a.val + 2 ≤ b.val + 2
    omega)

theorem phi2_le : ∀ x, phi2.toFun x ≤ psi2.toFun x := fun x =>
  Fin.le_iff_val_le_val.mpr (by
    show x.val ≤ x.val + 2
    omega)

theorem mix_val {n : ℕ} (v : Fin (n + 1) → Fin 2) (α : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) :
    (mixFun phi2.toFun psi2.toFun v α i).val = (v i).val + 2 * (α i).val := by
  by_cases h : (α i).val = 0
  · rw [mixFun_pos phi2.toFun psi2.toFun v α i h]
    show (v i).val = (v i).val + 2 * (α i).val
    omega
  · rw [mixFun_neg phi2.toFun psi2.toFun v α i h]
    have := (α i).isLt
    show (v i).val + 2 = (v i).val + 2 * (α i).val
    omega

theorem ex2_hC (n : ℕ) (v : Fin (n + 1) →o Fin 2) (α : Fin (n + 1) →o Fin 2)
    (_hv : (fullCx (Fin 2)).simplices (Finset.univ.image v)) :
    (pairFree (⟨1, by decide⟩ : Fin 4) ⟨2, by decide⟩).simplices
      (Finset.univ.image (mixFun phi2.toFun psi2.toFun v α)) := by
  refine ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, ?_⟩
  rintro ⟨h1, h2⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
  have ei : (v i).val + 2 * (α i).val = 1 := (mix_val v α i).symm.trans (congrArg Fin.val hi)
  have ej : (v j).val + 2 * (α j).val = 2 := (mix_val v α j).symm.trans (congrArg Fin.val hj)
  have bi := (v i).isLt
  have bj := (v j).isLt
  rcases le_total i j with hij | hij
  · have hm : (v i).val ≤ (v j).val := Fin.le_iff_val_le_val.mp (v.monotone hij)
    omega
  · have hm : (α j).val ≤ (α i).val := Fin.le_iff_val_le_val.mp (α.monotone hij)
    omega

theorem ex2_not_contig : ¬ AreContiguous phi2 psi2 := by
  intro hc
  have h := hc Finset.univ ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  apply h.2
  constructor
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩)

/-! ### Part 3 and 5: general simplicial sets -/

def reflH {X Y : SSet} (f : SSetHom X Y) : SSetHom (ssetProd X (deltaSimplex 1)) Y where
  app n p := f.app n p.1
  naturality θ p := f.naturality θ p.1

theorem refl_homotopy {X Y : SSet} (f : SSetHom X Y) : ElemSimplicialHomotopy f f :=
  ⟨reflH f, fun _ _ => rfl, fun _ _ => rfl⟩

def pt (n : ℕ) : Fin (n + 1) →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

theorem pt_eq {n : ℕ} (x y : Fin (n + 1) →o Fin 1) : x = y :=
  OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)

def edgeHom {Y : SSet} (e : Y.obj 1) : SSetHom (ssetProd (deltaSimplex 0) (deltaSimplex 1)) Y where
  app n p := Y.map p.2 e
  naturality θ p := Y.map_comp θ p.2 e

theorem edge_of_homotopy {Y : SSet} (f g : SSetHom (deltaSimplex 0) Y)
    (h : ElemSimplicialHomotopy f g) :
    ∃ e : Y.obj 1, Y.map (constZero 0) e = f.app 0 (pt 0) ∧
      Y.map (constOne 0) e = g.app 0 (pt 0) := by
  obtain ⟨H, h0, h1⟩ := h
  refine ⟨H.app 1 ((pt 1, (OrderHom.id : Fin 2 →o Fin 2)) :
    (ssetProd (deltaSimplex 0) (deltaSimplex 1)).obj 1), ?_, ?_⟩
  · exact (H.naturality (constZero 0) ((pt 1, (OrderHom.id : Fin 2 →o Fin 2)) :
      (ssetProd (deltaSimplex 0) (deltaSimplex 1)).obj 1)).symm.trans (h0 0 (pt 0))
  · exact (H.naturality (constOne 0) ((pt 1, (OrderHom.id : Fin 2 →o Fin 2)) :
      (ssetProd (deltaSimplex 0) (deltaSimplex 1)).obj 1)).symm.trans (h1 0 (pt 0))

theorem homotopy_of_edge {Y : SSet} (f g : SSetHom (deltaSimplex 0) Y) (e : Y.obj 1)
    (h0 : Y.map (constZero 0) e = f.app 0 (pt 0))
    (h1 : Y.map (constOne 0) e = g.app 0 (pt 0)) :
    ElemSimplicialHomotopy f g := by
  refine ⟨edgeHom e, fun n x => ?_, fun n x => ?_⟩
  · show Y.map (constZero n) e = f.app n x
    have hc : constZero n = (constZero 0).comp (pt n) := rfl
    rw [hc, Y.map_comp, h0]
    exact (f.naturality (pt n) (pt 0)).symm.trans
      (congrArg (f.app n) (pt_eq ((deltaSimplex 0).map (pt n) (pt 0)) x))
  · show Y.map (constOne n) e = g.app n x
    have hc : constOne n = (constOne 0).comp (pt n) := rfl
    rw [hc, Y.map_comp, h1]
    exact (g.naturality (pt n) (pt 0)).symm.trans
      (congrArg (g.app n) (pt_eq ((deltaSimplex 0).map (pt n) (pt 0)) x))

def vtx1 (k : Fin 2) : SSetHom (deltaSimplex 0) (deltaSimplex 1) where
  app n _ := (⟨fun _ => k, fun _ _ _ => le_rfl⟩ : Fin (n + 1) →o Fin 2)
  naturality _ _ := rfl

theorem delta1_no_back (e : Fin 2 →o Fin 2) (h0 : e.comp (constZero 0) = constOne 0)
    (h1 : e.comp (constOne 0) = constZero 0) : False := by
  have a0 : (e ⟨0, by decide⟩).val = 1 :=
    congrArg (fun β : Fin 1 →o Fin 2 => (β ⟨0, by decide⟩).val) h0
  have a1 : (e ⟨1, by decide⟩).val = 0 :=
    congrArg (fun β : Fin 1 →o Fin 2 => (β ⟨0, by decide⟩).val) h1
  have hm : (e ⟨0, by decide⟩).val ≤ (e ⟨1, by decide⟩).val :=
    Fin.le_iff_val_le_val.mp (e.monotone (Fin.le_iff_val_le_val.mpr (by decide)))
  omega

theorem part3b : ∃ f g : SSetHom (deltaSimplex 0) (deltaSimplex 1),
    ElemSimplicialHomotopy f g ∧ ¬ ElemSimplicialHomotopy g f := by
  refine ⟨vtx1 ⟨0, by decide⟩, vtx1 ⟨1, by decide⟩, ?_, ?_⟩
  · exact homotopy_of_edge _ _ (OrderHom.id : Fin 2 →o Fin 2) rfl rfl
  · intro h
    obtain ⟨e, he0, he1⟩ := edge_of_homotopy _ _ h
    exact delta1_no_back e he0 he1

def hornPt (k : Fin 3) (n : ℕ) : Fin (n + 1) →o Fin 3 := ⟨fun _ => k, fun _ _ _ => le_rfl⟩

def hornV (k : Fin 3) : SSetHom (deltaSimplex 0) horn21 where
  app n _ := ⟨hornPt k n, by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e1 : k = ⟨0, by decide⟩ := hi
    have e2 : k = ⟨2, by decide⟩ := hj
    exact absurd (congrArg Fin.val (e1.symm.trans e2)) (by decide)⟩
  naturality _ _ := Subtype.ext rfl

def e01 : horn21.obj 1 :=
  ⟨⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fin_mono _ (fun _ _ h => h)⟩, by
    rintro ⟨_, ⟨j, hj⟩⟩
    have e : j.val = 2 := congrArg Fin.val hj
    have := j.isLt
    omega⟩

def e12 : horn21.obj 1 :=
  ⟨⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
      fin_mono _ (fun a b h => by
        show a.val + 1 ≤ b.val + 1
        omega)⟩, by
    rintro ⟨⟨i, hi⟩, _⟩
    have e : i.val + 1 = 0 := congrArg Fin.val hi
    omega⟩

theorem horn_no_edge02 (e : horn21.obj 1)
    (h0 : horn21.map (constZero 0) e = (hornV ⟨0, by decide⟩).app 0 (pt 0))
    (h2 : horn21.map (constOne 0) e = (hornV ⟨2, by decide⟩).app 0 (pt 0)) : False := by
  apply e.2
  refine ⟨⟨⟨0, by decide⟩, ?_⟩, ⟨⟨1, by decide⟩, ?_⟩⟩
  · exact congrArg (fun z : horn21.obj 0 => z.1 ⟨0, by decide⟩) h0
  · exact congrArg (fun z : horn21.obj 0 => z.1 ⟨0, by decide⟩) h2

theorem part3c : ∃ f g h : SSetHom (deltaSimplex 0) horn21,
    ElemSimplicialHomotopy f g ∧ ElemSimplicialHomotopy g h ∧ ¬ ElemSimplicialHomotopy f h := by
  refine ⟨hornV ⟨0, by decide⟩, hornV ⟨1, by decide⟩, hornV ⟨2, by decide⟩, ?_, ?_, ?_⟩
  · exact homotopy_of_edge _ _ e01 (Subtype.ext rfl) (Subtype.ext rfl)
  · exact homotopy_of_edge _ _ e12 (Subtype.ext rfl) (Subtype.ext rfl)
  · intro h
    obtain ⟨e, he0, he1⟩ := edge_of_homotopy _ _ h
    exact horn_no_edge02 e he0 he1

theorem kan_symm {Y : SSet} (hY : SatisfiesKan2 Y) (f g : SSetHom (deltaSimplex 0) Y)
    (h : ElemSimplicialHomotopy f g) : ElemSimplicialHomotopy g f := by
  obtain ⟨e, he0, he1⟩ := edge_of_homotopy f g h
  have hs : Y.map (constZero 0) (Y.map (pt 1) (f.app 0 (pt 0))) = Y.map (constZero 0) e := by
    rw [← Y.map_comp, pt_eq ((pt 1).comp (constZero 0)) OrderHom.id, Y.map_id, he0]
  obtain ⟨σ, hσ1, hσ2⟩ := hY.1 _ e hs
  refine homotopy_of_edge g f (Y.map face2_0 σ) ?_ ?_
  · have k : face2_0.comp (constZero 0) = face2_2.comp (constOne 0) := rfl
    rw [← Y.map_comp, k, Y.map_comp, hσ2, he1]
  · have k : face2_0.comp (constOne 0) = face2_1.comp (constOne 0) := rfl
    rw [← Y.map_comp, k, Y.map_comp, hσ1, ← Y.map_comp,
      pt_eq ((pt 1).comp (constOne 0)) OrderHom.id, Y.map_id]

theorem kan_trans {Y : SSet} (hY : SatisfiesKan2 Y) (f g h : SSetHom (deltaSimplex 0) Y)
    (hfg : ElemSimplicialHomotopy f g) (hgh : ElemSimplicialHomotopy g h) :
    ElemSimplicialHomotopy f h := by
  obtain ⟨e, he0, he1⟩ := edge_of_homotopy f g hfg
  obtain ⟨e', he'0, he'1⟩ := edge_of_homotopy g h hgh
  obtain ⟨σ, hσ0, hσ2⟩ := hY.2 e' e (he'0.trans he1.symm)
  refine homotopy_of_edge f h (Y.map face2_1 σ) ?_ ?_
  · have k : face2_1.comp (constZero 0) = face2_2.comp (constZero 0) := rfl
    rw [← Y.map_comp, k, Y.map_comp, hσ2, he0]
  · have k : face2_1.comp (constOne 0) = face2_0.comp (constOne 0) := rfl
    rw [← Y.map_comp, k, Y.map_comp, hσ0, he'1]

/-! ### Part 4: the path complex -/

def constMap (c : Fin 3) :
    SimplicialMap (fullCx (Fin 1)) (pairFree (⟨0, by decide⟩ : Fin 3) ⟨2, by decide⟩) where
  toFun _ := c
  map_simplex := by
    intro σ hσ
    refine ⟨Finset.Nonempty.image hσ _, ?_⟩
    rintro ⟨h0, h2⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h0
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have e0 : c = ⟨0, by decide⟩ := ha
    have e2 : c = ⟨2, by decide⟩ := hb
    exact absurd (congrArg Fin.val (e0.symm.trans e2)) (by decide)

theorem contig_const (c d : Fin 3)
    (h : ¬ ((c.val = 0 ∨ d.val = 0) ∧ (c.val = 2 ∨ d.val = 2))) :
    AreContiguous (constMap c) (constMap d) := by
  intro σ hσ
  have hne : σ.Nonempty := hσ
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨c, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩, ?_⟩
  rintro ⟨h0, h2⟩
  apply h
  constructor
  · rcases Finset.mem_union.mp h0 with h0 | h0
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h0
      exact Or.inl (congrArg Fin.val ha)
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h0
      exact Or.inr (congrArg Fin.val ha)
  · rcases Finset.mem_union.mp h2 with h2 | h2
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h2
      exact Or.inl (congrArg Fin.val ha)
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h2
      exact Or.inr (congrArg Fin.val ha)

theorem not_contig02 : ¬ AreContiguous (constMap ⟨0, by decide⟩) (constMap ⟨2, by decide⟩) := by
  intro hc
  have h := hc Finset.univ ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  apply h.2
  constructor
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩)

theorem part4b : ∃ (K : SimplicialComplex (Fin 1)) (L : SimplicialComplex (Fin 3))
    (φ ψ χ : SimplicialMap K L),
    ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) ∧
    ElemSimplicialHomotopy (symSSetMap ψ) (symSSetMap χ) ∧
    ¬ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap χ) :=
  ⟨_, _, constMap ⟨0, by decide⟩, constMap ⟨1, by decide⟩, constMap ⟨2, by decide⟩,
    sym_forward _ _ (contig_const _ _ (by decide)),
    sym_forward _ _ (contig_const _ _ (by decide)),
    fun h => not_contig02 (sym_backward _ _ h)⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_323719.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro V W _ _ K L φ ψ
    exact ⟨Sol.sym_forward φ ψ, Sol.sym_backward φ ψ⟩
  · intro V W _ _ K L φ ψ hφ hψ hle hc
    exact Sol.ord_homotopy φ ψ hφ hψ hle (fun n v α hv =>
      L.down_closed (hc _ hv) (Sol.image_mix_subset φ.toFun ψ.toFun v α)
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩)
  · exact ⟨_, _, Sol.phi2, Sol.psi2, Sol.phi2_mono, Sol.psi2_mono, Sol.phi2_le,
      Sol.ord_homotopy Sol.phi2 Sol.psi2 Sol.phi2_mono Sol.psi2_mono Sol.phi2_le Sol.ex2_hC,
      Sol.ex2_not_contig⟩
  · intro X Y f
    exact Sol.refl_homotopy f
  · exact Sol.part3b
  · exact Sol.part3c
  · intro V W _ _ K L φ ψ h
    exact Sol.sym_forward ψ φ (Sol.contig_symm φ ψ (Sol.sym_backward φ ψ h))
  · exact Sol.part4b
  · intro Y hY
    exact ⟨fun f => Sol.refl_homotopy f, Sol.kan_symm hY, Sol.kan_trans hY⟩
