import OMAStatements.S_mo_381668
import Mathlib

open OMA.S_mo_381668

namespace Sol

noncomputable section

/-! Basic objects -/

/-- Regular functions of degree `m` whose poles lie in `P`. -/
def Reg (k : Type) [Field k] (m : ℤ) (P : Fin 6 → Prop) (f : Exp6 → k) : Prop :=
  (∃ L : List Exp6, ∀ α, f α ≠ 0 → α ∈ L) ∧
  (∀ α, f α ≠ 0 → expDeg α = m) ∧
  (∀ α, f α ≠ 0 → ∀ a : Fin 6, α a < 0 → P a)

/-- Componentwise regularity. -/
def RegV (k : Type) [Field k] {ι : Type} (m : ℤ) (P : Fin 6 → Prop) (v : ι → Exp6 → k) :
    Prop :=
  ∀ r, Reg k m P (v r)

/-- All exponents negative. -/
def AllNeg (α : Exp6) : Prop := ∀ i, α i < 0

/-- Support inside a finite set of exponents. -/
def Sup {k : Type} [Field k] {ι : Type} (T : Finset Exp6) (v : ι → Exp6 → k) : Prop :=
  ∀ r α, v r α ≠ 0 → α ∈ T

/-- Exponents of the monomials of degree `m`. -/
def polyT (m : ℤ) : Finset Exp6 :=
  (Fintype.piFinset fun _ : Fin 6 => Finset.Icc (0 : ℤ) m).filter (fun α => expDeg α = m)

/-- Exponents with all entries negative and sum `m`. -/
def negT (m : ℤ) : Finset Exp6 :=
  (Fintype.piFinset fun _ : Fin 6 => Finset.Icc m (-1)).filter (fun α => expDeg α = m)

/-- Restriction of `v` to the exponents in `T`. -/
def resT {k : Type} [Field k] {ι : Type} (T : Finset Exp6) (v : ι → Exp6 → k) :
    ι → Exp6 → k :=
  fun r α => if α ∈ T then v r α else 0

/-- A quotient `Z / B` of dimension `n`, in a general vector space. -/
def HasDim (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (Z B : V → Prop) (n : ℕ) : Prop :=
  ∃ e : Fin n → V, (∀ j, Z (e j)) ∧
    (∀ a : Fin n → k, B (∑ j, a j • e j) → ∀ j, a j = 0) ∧
    ∀ z, Z z → ∃ a : Fin n → k, B (z - ∑ j, a j • e j)

/-- Alternating sums in an additive group. -/
def altSumG {X : Type} [AddCommGroup X] : ∀ {m : ℕ}, (Fin m → X) → X
  | 0, _ => 0
  | _ + 1, f => f 0 - altSumG (fun j => f j.succ)

/-- The Čech differential with values in an additive group. -/
def dG {X : Type} [AddCommGroup X] {q : ℕ} (c : Simplex q → X) (t : Simplex (q + 1)) : X :=
  altSumG (fun j : Fin (q + 2) => c (t.face j))

/-- Multiplication by `Q` on every component. -/
def opQ (k : Type) [Field k] (ι : Type) : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k) where
  toFun v r := mulQ (v r)
  map_add' v w := by
    funext r α
    simp only [mulQ, Pi.add_apply]
    ring
  map_smul' c v := by
    funext r α
    simp only [mulQ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The matrix `M`. -/
def opM (k : Type) [Field k] : (Fin 4 → Exp6 → k) →ₗ[k] (Fin 4 → Exp6 → k) where
  toFun := matM
  map_add' v w := by
    funext r α
    fin_cases r <;> simp [matM, mulP] <;> ring
  map_smul' c v := by
    funext r α
    fin_cases r <;> simp [matM, mulP] <;> ring

/-- The matrix `M̃`. -/
def opMt (k : Type) [Field k] : (Fin 4 → Exp6 → k) →ₗ[k] (Fin 4 → Exp6 → k) where
  toFun := matMtilde
  map_add' v w := by
    funext r α
    fin_cases r <;> simp [matMtilde, mulP] <;> ring
  map_smul' c v := by
    funext r α
    fin_cases r <;> simp [matMtilde, mulP] <;> ring

variable {k : Type} [Field k]

/-! Generic cohomology of a cokernel `coker (L : 𝒪(a)^ι → 𝒪(b)^ι)` -/

/-- Cocycles of the cokernel complex, lifted to cochains of `𝒪(b)^ι`. -/
def GZ {ι : Type} (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (a b : ℤ) (q : ℕ)
    (c : Simplex q → ι → Exp6 → k) : Prop :=
  (∀ s, RegV k b s.hasVert (c s)) ∧
    ∀ t : Simplex (q + 1), ∃ h, RegV k a t.hasVert h ∧ dG c t = L h

/-- Coboundaries of the cokernel complex, lifted to cochains of `𝒪(b)^ι`. -/
def GB {ι : Type} (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (a b : ℤ) :
    ∀ q : ℕ, (Simplex q → ι → Exp6 → k) → Prop
  | 0, c => ∀ s, ∃ h, RegV k a s.hasVert h ∧ c s = L h
  | q + 1, c => ∃ y : Simplex q → ι → Exp6 → k, (∀ s, RegV k b s.hasVert (y s)) ∧
      ∀ t, ∃ h, RegV k a t.hasVert h ∧ c t - dG y t = L h

/-- The properties of the presenting operator that the computation uses. -/
structure GoodOp {ι : Type} (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (e : ℤ) : Prop where
  reg : ∀ m P v, RegV k m P v → RegV k (m + e) P (L v)
  inj : ∀ m P v, RegV k m P v → L v = 0 → v = 0
  neg : ∀ v : ι → Exp6 → k, (∀ r α, AllNeg α → v r α = 0) → ∀ r α, AllNeg α → L v r α = 0
  surj : ∀ m (w : ι → Exp6 → k), Sup (negT (m + e)) w →
    ∃ u, Sup (negT m) u ∧ ∀ r α, α ∈ negT (m + e) → L u r α = w r α

/-- The dimensions of the cokernel cohomology. -/
def gdim (ι : Type) [Fintype ι] (a b : ℤ) (q : ℕ) : ℕ :=
  if q = 0 then Fintype.card ι * (polyT b).card - Fintype.card ι * (polyT a).card
  else if q = 4 then Fintype.card ι * (negT a).card - Fintype.card ι * (negT b).card
  else 0

/-! The three sheaves in a common form -/

/-- Cocycles of a subsheaf of `𝒪_G(m)^ι` with sections `Sec`. -/
def AZ {ι : Type} (Sec : ∀ q : ℕ, Simplex q → (ι → Exp6 → k) → Prop) (m : ℤ) (q : ℕ)
    (c : Simplex q → ι → Exp6 → k) : Prop :=
  (∀ s, Sec q s (c s)) ∧ ∀ (t : Simplex (q + 1)) (r : ι), IsOGRel k m t (dG c t r) (fun _ => 0)

/-- Coboundaries of a subsheaf of `𝒪_G(m)^ι` with sections `Sec`. -/
def AB {ι : Type} (Sec : ∀ q : ℕ, Simplex q → (ι → Exp6 → k) → Prop) (m : ℤ) :
    ∀ q : ℕ, (Simplex q → ι → Exp6 → k) → Prop
  | 0, c => ∀ s r, IsOGRel k m s (c s r) (fun _ => 0)
  | q + 1, c => ∃ b : Simplex q → ι → Exp6 → k, (∀ s, Sec q s (b s)) ∧
      ∀ t r, IsOGRel k m t (c t r) (dG b t r)

/-- Sections of `𝒪_G(d)` as a rank-one family. -/
def SecO (k : Type) [Field k] (d : ℤ) (q : ℕ) (s : Simplex q) (v : Fin 1 → Exp6 → k) : Prop :=
  ∀ r, IsOP5 k d s (v r)

/-- Sections of `𝒮(d)`. -/
def SecS (k : Type) [Field k] (d : ℤ) (q : ℕ) (s : Simplex q) (v : Fin 4 → Exp6 → k) : Prop :=
  IsSubSec k d s v

/-- Sections of `𝒬(d)`. -/
def SecE (k : Type) [Field k] (d : ℤ) (q : ℕ) (s : Simplex q) (v : Fin 4 → Exp6 → k) : Prop :=
  IsQuotSec k d s v

/-- Scalar cochains as rank-one cochains. -/
def lift1 {q : ℕ} (c : Simplex q → Exp6 → k) : Simplex q → Fin 1 → Exp6 → k :=
  fun s _ => c s

/-! Simplices as vertex sets -/

/-- The vertex set of a simplex. -/
def toFS {q : ℕ} (s : Simplex q) : Finset (Fin 6) := Finset.univ.image s.verts

/-- Number of elements of `S` below `v`. -/
def posF (S : Finset (Fin 6)) (v : Fin 6) : ℕ := (S.filter (· < v)).card

/-- The Čech differential on functions of vertex sets. -/
def dF {Y : Type} [AddCommGroup Y] (y : Finset (Fin 6) → Y) (S : Finset (Fin 6)) : Y :=
  ∑ v ∈ S, ((-1 : ℤ) ^ posF S v) • y (S.erase v)

/-- The cone homotopy with apex `v`. -/
def homF {Y : Type} [AddCommGroup Y] (v : Fin 6) (y : Finset (Fin 6) → Y)
    (S : Finset (Fin 6)) : Y :=
  if v ∈ S then 0 else ((-1 : ℤ) ^ posF S v) • y (insert v S)

open Classical in
/-- A cochain on `q`-simplices as a function of vertex sets. -/
def liftF {Y : Type} [AddCommGroup Y] {q : ℕ} (x : Simplex q → Y) (S : Finset (Fin 6)) : Y :=
  if h : ∃ s : Simplex q, toFS s = S then x h.choose else 0

/-- The simplex with all six vertices. -/
def top5 : Simplex 5 where
  verts i := ⟨i.val, i.isLt⟩
  strictMono _ _ h := h

/-! Linear algebra -/

theorem hasDim_rel {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (Z B : V → Prop) (X D : W → Prop) (R : V → W → Prop)
    (h0 : R 0 0) (hadd : ∀ z x z' x', R z x → R z' x' → R (z + z') (x + x'))
    (hsmul : ∀ (c : k) z x, R z x → R (c • z) (c • x))
    (h1 : ∀ x, X x → ∃ z, Z z ∧ R z x)
    (h2 : ∀ z, Z z → ∃ x, X x ∧ R z x)
    (h3 : ∀ z x, R z x → (B z ↔ D x))
    (n : ℕ) (H : HasDim k X D n) : HasDim k Z B n := by
  obtain ⟨e, he, hind, hspan⟩ := H
  choose c hc using fun j => h1 (e j) (he j)
  have hsum : ∀ (a : Fin n → k) (S : Finset (Fin n)),
      R (∑ j ∈ S, a j • c j) (∑ j ∈ S, a j • e j) := by
    intro a S
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact hadd _ _ _ _ (hsmul _ _ _ (hc j).2) ih
  refine ⟨c, fun j => (hc j).1, fun a hB => hind a ((h3 _ _ (hsum a _)).1 hB), ?_⟩
  intro z hz
  obtain ⟨x, hx, hzx⟩ := h2 z hz
  obtain ⟨a, ha⟩ := hspan x hx
  refine ⟨a, (h3 _ _ ?_).2 ha⟩
  have := hadd _ _ _ _ hzx (hsmul (-1) _ _ (hsum a Finset.univ))
  simpa [sub_eq_add_neg] using this

theorem hasDim_zero {V : Type} [AddCommGroup V] [Module k V] (Z B : V → Prop)
    (h : ∀ z, Z z → B z) : HasDim k Z B 0 :=
  ⟨Fin.elim0, fun j => j.elim0, fun _ _ j => j.elim0,
    fun z hz => ⟨Fin.elim0, by simpa using h z hz⟩⟩

theorem hasDim_congr {V : Type} [AddCommGroup V] [Module k V] {Z B Z' B' : V → Prop} {n : ℕ}
    (hZ : ∀ z, Z z ↔ Z' z) (hB : ∀ z, B z ↔ B' z) (H : HasDim k Z B n) :
    HasDim k Z' B' n := by
  obtain ⟨e, he, hind, hspan⟩ := H
  refine ⟨e, fun j => (hZ _).1 (he j), fun a ha => hind a ((hB _).2 ha), fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := hspan z ((hZ z).2 hz)
  exact ⟨a, (hB _).1 ha⟩

theorem sup_add {ι : Type} {T : Finset Exp6} {u v : ι → Exp6 → k} (hu : Sup T u)
    (hv : Sup T v) : Sup T (u + v) := by
  intro r α h
  by_contra hα
  have h1 : u r α = 0 := by
    by_contra h'
    exact hα (hu r α h')
  have h2 : v r α = 0 := by
    by_contra h'
    exact hα (hv r α h')
  exact h (by simp [h1, h2])

theorem sup_smul {ι : Type} {T : Finset Exp6} (c : k) {v : ι → Exp6 → k} (hv : Sup T v) :
    Sup T (c • v) := by
  intro r α h
  by_contra hα
  have h2 : v r α = 0 := by
    by_contra h'
    exact hα (hv r α h')
  exact h (by simp [h2])

theorem sup_zero {ι : Type} (T : Finset Exp6) : Sup T (0 : ι → Exp6 → k) :=
  fun _ _ h => absurd rfl h

/-- Vectors supported on `T`, as a subspace. -/
def supSub (ι : Type) (T : Finset Exp6) : Submodule k (ι → Exp6 → k) where
  carrier := {v | Sup T v}
  add_mem' := fun hu hv => sup_add hu hv
  zero_mem' := sup_zero T
  smul_mem' := fun c _ hv => sup_smul c hv

/-- Coordinates of a vector supported on `T`. -/
def supEquiv (ι : Type) (T : Finset Exp6) : supSub (k := k) ι T ≃ₗ[k] (ι × T → k) where
  toFun v p := (v : ι → Exp6 → k) p.1 p.2
  invFun w := ⟨fun r α => if h : α ∈ T then w (r, ⟨α, h⟩) else 0, by
    intro r α hne
    by_contra hα
    exact hne (dif_neg hα)⟩
  map_add' u v := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext r α
    show (if h : α ∈ T then (v : ι → Exp6 → k) r α else 0) = (v : ι → Exp6 → k) r α
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (v.2 r α (Ne.symm hne))
  right_inv w := by
    funext p
    obtain ⟨r, α, hα⟩ := p
    show (if h : α ∈ T then w (r, ⟨α, h⟩) else 0) = w (r, ⟨α, hα⟩)
    rw [dif_pos hα]

theorem finrank_supSub (ι : Type) [Fintype ι] (T : Finset Exp6) :
    Module.finrank k (supSub (k := k) ι T) = Fintype.card ι * T.card := by
  rw [(supEquiv (k := k) ι T).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_coe]

theorem hasDim_sub {V : Type} [AddCommGroup V] [Module k V] (Z B : Submodule k V)
    (hBZ : B ≤ Z) [FiniteDimensional k Z] :
    HasDim k (· ∈ Z) (· ∈ B) (Module.finrank k Z - Module.finrank k B) := by
  have hB' : Module.finrank k (B.comap Z.subtype) = Module.finrank k B :=
    (Submodule.comapSubtypeEquivOfLe hBZ).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank (B.comap Z.subtype)
  have hn : Module.finrank k (Z ⧸ B.comap Z.subtype) =
      Module.finrank k Z - Module.finrank k B := by omega
  let bQ := Module.finBasisOfFinrankEq k (Z ⧸ B.comap Z.subtype) hn
  choose ez hez using fun j => (B.comap Z.subtype).mkQ_surjective (bQ j)
  have hmem : ∀ x : Z, (B.comap Z.subtype).mkQ x = 0 ↔ (x : V) ∈ B := fun x =>
    (Submodule.Quotient.mk_eq_zero (p := B.comap Z.subtype) (x := x)).trans Iff.rfl
  refine ⟨fun j => (ez j : V), fun j => (ez j).2, fun a ha => ?_, fun z hz => ?_⟩
  · have ha' : ((∑ j, a j • ez j : Z) : V) ∈ B := by
      have e : ((∑ j, a j • ez j : Z) : V) = ∑ j, a j • (ez j : V) := by simp
      rw [e]
      exact ha
    have h2 := (hmem _).2 ha'
    rw [map_sum] at h2
    simp only [map_smul, hez] at h2
    exact Fintype.linearIndependent_iff.1 bQ.linearIndependent a h2
  · obtain ⟨a, ha⟩ : ∃ a, a = bQ.repr ((B.comap Z.subtype).mkQ ⟨z, hz⟩) := ⟨_, rfl⟩
    refine ⟨a, ?_⟩
    have h1 : (B.comap Z.subtype).mkQ (⟨z, hz⟩ - ∑ j, a j • ez j) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hez]
      rw [ha, bQ.sum_repr, sub_self]
    have h2 := (hmem _).1 h1
    have h3 : ((⟨z, hz⟩ - ∑ j, a j • ez j : Z) : V) = z - ∑ j, a j • (ez j : V) := by simp
    rw [h3] at h2
    exact h2

theorem hasDim_coker {ι : Type} [Fintype ι] (T1 T2 : Finset Exp6)
    (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k))
    (hmap : ∀ u, Sup T1 u → Sup T2 (L u)) (hinj : ∀ u, Sup T1 u → L u = 0 → u = 0) :
    HasDim k (Sup T2) (fun g => ∃ h, Sup T1 h ∧ g = L h)
      (Fintype.card ι * T2.card - Fintype.card ι * T1.card) := by
  haveI : FiniteDimensional k (supSub (k := k) ι T1) :=
    LinearEquiv.finiteDimensional (supEquiv (k := k) ι T1).symm
  haveI : FiniteDimensional k (supSub (k := k) ι T2) :=
    LinearEquiv.finiteDimensional (supEquiv (k := k) ι T2).symm
  have hle : (supSub (k := k) ι T1).map L ≤ supSub (k := k) ι T2 := by
    rintro g ⟨h, hh, rfl⟩
    exact hmap h hh
  have hinj' : Function.Injective (L.domRestrict (supSub (k := k) ι T1)) := by
    intro u v huv
    have h1 : L ((u : ι → Exp6 → k) - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact huv
    have h2 : (u : ι → Exp6 → k) - v = 0 := hinj _ (u - v).2 h1
    exact Subtype.ext (sub_eq_zero.1 h2)
  have hrank : Module.finrank k ((supSub (k := k) ι T1).map L) = Fintype.card ι * T1.card := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj', finrank_supSub]
  have H := hasDim_sub (supSub (k := k) ι T2) ((supSub (k := k) ι T1).map L) hle
  rw [finrank_supSub, hrank] at H
  refine hasDim_congr (fun z => Iff.rfl) (fun g => ?_) H
  show g ∈ (supSub (k := k) ι T1).map L ↔ ∃ h, Sup T1 h ∧ g = L h
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩

theorem hasDim_ker {ι : Type} [Fintype ι] (T1 T2 : Finset Exp6)
    (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k))
    (hsurj : ∀ w, Sup T2 w → ∃ u, Sup T1 u ∧ ∀ r α, α ∈ T2 → L u r α = w r α) :
    HasDim k (fun u => Sup T1 u ∧ ∀ r α, α ∈ T2 → L u r α = 0) (fun u => u = 0)
      (Fintype.card ι * T1.card - Fintype.card ι * T2.card) := by
  haveI : FiniteDimensional k (supSub (k := k) ι T1) :=
    LinearEquiv.finiteDimensional (supEquiv (k := k) ι T1).symm
  let φ : supSub (k := k) ι T1 →ₗ[k] (ι × T2 → k) :=
    { toFun := fun u p => L (u : ι → Exp6 → k) p.1 p.2
      map_add' := fun u v => by
        funext p
        simp
      map_smul' := fun c u => by
        funext p
        simp }
  have hφ : Function.Surjective φ := by
    intro w
    obtain ⟨u, hu, hLu⟩ := hsurj (((supEquiv (k := k) ι T2).symm w : supSub (k := k) ι T2) :
      ι → Exp6 → k) ((supEquiv (k := k) ι T2).symm w).2
    refine ⟨⟨u, hu⟩, ?_⟩
    funext p
    obtain ⟨r, α, hα⟩ := p
    show L u r α = w (r, ⟨α, hα⟩)
    rw [hLu r α hα]
    show (if h : α ∈ T2 then w (r, ⟨α, h⟩) else 0) = w (r, ⟨α, hα⟩)
    rw [dif_pos hα]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hφ, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_coe, finrank_supSub] at hrn
  have hK : Module.finrank k ((LinearMap.ker φ).map (supSub (k := k) ι T1).subtype) =
      Module.finrank k (LinearMap.ker φ) :=
    (Submodule.equivMapOfInjective _ (supSub (k := k) ι T1).injective_subtype _).finrank_eq.symm
  haveI : FiniteDimensional k ((LinearMap.ker φ).map (supSub (k := k) ι T1).subtype) :=
    Module.Finite.equiv
      (Submodule.equivMapOfInjective _ (supSub (k := k) ι T1).injective_subtype (LinearMap.ker φ))
  have H := hasDim_sub ((LinearMap.ker φ).map (supSub (k := k) ι T1).subtype) ⊥ bot_le
  rw [finrank_bot, hK, Nat.sub_zero] at H
  rw [show Fintype.card ι * T1.card - Fintype.card ι * T2.card =
    Module.finrank k (LinearMap.ker φ) by omega]
  refine hasDim_congr (fun u => ?_) (fun u => by simp) H
  show u ∈ (LinearMap.ker φ).map (supSub (k := k) ι T1).subtype ↔
    Sup T1 u ∧ ∀ r α, α ∈ T2 → L u r α = 0
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, fun r α hα => congrFun (LinearMap.mem_ker.1 hx) (r, ⟨α, hα⟩)⟩
  · rintro ⟨hu, h0⟩
    exact ⟨⟨u, hu⟩, LinearMap.mem_ker.2 (funext fun p => h0 p.1 p.2 p.2.2), rfl⟩

/-! Regularity -/

theorem reg_zero (m : ℤ) (P : Fin 6 → Prop) : Reg k m P (fun _ => 0) :=
  ⟨⟨[], fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

theorem reg_add {m : ℤ} {P : Fin 6 → Prop} {f g : Exp6 → k} (hf : Reg k m P f)
    (hg : Reg k m P g) : Reg k m P (f + g) := by
  obtain ⟨⟨L1, h1⟩, d1, p1⟩ := hf
  obtain ⟨⟨L2, h2⟩, d2, p2⟩ := hg
  have key : ∀ α, (f + g) α ≠ 0 → f α ≠ 0 ∨ g α ≠ 0 := by
    intro α h
    by_contra hc
    push_neg at hc
    simp [hc.1, hc.2] at h
  refine ⟨⟨L1 ++ L2, fun α h => ?_⟩, fun α h => ?_, fun α h => ?_⟩
  · rcases key α h with h' | h'
    · exact List.mem_append_left _ (h1 α h')
    · exact List.mem_append_right _ (h2 α h')
  · rcases key α h with h' | h'
    · exact d1 α h'
    · exact d2 α h'
  · rcases key α h with h' | h'
    · exact p1 α h'
    · exact p2 α h'

theorem reg_smul {m : ℤ} {P : Fin 6 → Prop} {f : Exp6 → k} (c : k) (hf : Reg k m P f) :
    Reg k m P (c • f) := by
  obtain ⟨⟨L1, h1⟩, d1, p1⟩ := hf
  have key : ∀ α, (c • f) α ≠ 0 → f α ≠ 0 := by
    intro α h hf0
    simp [hf0] at h
  exact ⟨⟨L1, fun α h => h1 α (key α h)⟩, fun α h => d1 α (key α h),
    fun α h => p1 α (key α h)⟩

theorem reg_neg {m : ℤ} {P : Fin 6 → Prop} {f : Exp6 → k} (hf : Reg k m P f) :
    Reg k m P (-f) := by
  have := reg_smul (-1 : k) hf
  simpa using this

theorem reg_sub {m : ℤ} {P : Fin 6 → Prop} {f g : Exp6 → k} (hf : Reg k m P f)
    (hg : Reg k m P g) : Reg k m P (f - g) := by
  rw [sub_eq_add_neg]
  exact reg_add hf (reg_neg hg)

theorem reg_mono {m : ℤ} {P P' : Fin 6 → Prop} {f : Exp6 → k} (h : ∀ a, P a → P' a)
    (hf : Reg k m P f) : Reg k m P' f :=
  ⟨hf.1, hf.2.1, fun α hα a ha => h a (hf.2.2 α hα a ha)⟩

theorem regV_zero {ι : Type} (m : ℤ) (P : Fin 6 → Prop) : RegV k m P (0 : ι → Exp6 → k) :=
  fun _ => reg_zero m P

theorem regV_add {ι : Type} {m : ℤ} {P : Fin 6 → Prop} {v w : ι → Exp6 → k}
    (hv : RegV k m P v) (hw : RegV k m P w) : RegV k m P (v + w) :=
  fun r => reg_add (hv r) (hw r)

theorem regV_sub {ι : Type} {m : ℤ} {P : Fin 6 → Prop} {v w : ι → Exp6 → k}
    (hv : RegV k m P v) (hw : RegV k m P w) : RegV k m P (v - w) :=
  fun r => reg_sub (hv r) (hw r)

theorem regV_neg {ι : Type} {m : ℤ} {P : Fin 6 → Prop} {v : ι → Exp6 → k}
    (hv : RegV k m P v) : RegV k m P (-v) :=
  fun r => reg_neg (hv r)

theorem regV_smul {ι : Type} {m : ℤ} {P : Fin 6 → Prop} {v : ι → Exp6 → k} (c : k)
    (hv : RegV k m P v) : RegV k m P (c • v) :=
  fun r => reg_smul c (hv r)

theorem regV_mono {ι : Type} {m : ℤ} {P P' : Fin 6 → Prop} {v : ι → Exp6 → k}
    (h : ∀ a, P a → P' a) (hv : RegV k m P v) : RegV k m P' v :=
  fun r => reg_mono h (hv r)

theorem regV_altSumG {ι : Type} {m : ℤ} {P : Fin 6 → Prop} :
    ∀ {n : ℕ} (f : Fin n → ι → Exp6 → k), (∀ j, RegV k m P (f j)) → RegV k m P (altSumG f)
  | 0, _, _ => regV_zero m P
  | _ + 1, f, h => by
    show RegV k m P (f 0 - altSumG (fun j => f j.succ))
    exact regV_sub (h 0) (regV_altSumG (fun j => f j.succ) (fun j => h j.succ))

theorem face_hasVert {q : ℕ} (t : Simplex (q + 1)) (j : Fin (q + 2)) (a : Fin 6)
    (h : (t.face j).hasVert a) : t.hasVert a := by
  obtain ⟨i, hi⟩ := h
  exact ⟨_, hi⟩

theorem reg_dG {ι : Type} {q : ℕ} (m : ℤ) (x : Simplex q → ι → Exp6 → k)
    (hx : ∀ s, RegV k m s.hasVert (x s)) (t : Simplex (q + 1)) :
    RegV k m t.hasVert (dG x t) :=
  regV_altSumG _ (fun j => regV_mono (face_hasVert t j) (hx (t.face j)))

/-! The Čech differential -/

theorem altSumG_apply {X Y : Type} [AddCommGroup Y] :
    ∀ {n : ℕ} (f : Fin n → X → Y) (x : X), altSumG f x = altSumG (fun j => f j x)
  | 0, _, _ => rfl
  | _ + 1, f, x => by
    show f 0 x - altSumG (fun j => f j.succ) x = f 0 x - altSumG (fun j => f (Fin.succ j) x)
    rw [altSumG_apply]

theorem altSum_eq : ∀ {n : ℕ} (f : Fin n → k), altSum f = altSumG f
  | 0, _ => rfl
  | _ + 1, f => by
    show f 0 - altSum (fun j => f j.succ) = f 0 - altSumG (fun j => f j.succ)
    rw [altSum_eq]

theorem altSumG_map {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (φ : X →+ X') :
    ∀ {n : ℕ} (f : Fin n → X), φ (altSumG f) = altSumG (fun j => φ (f j))
  | 0, _ => map_zero φ
  | _ + 1, f => by
    show φ (f 0 - altSumG (fun j => f j.succ)) = φ (f 0) - altSumG (fun j => φ (f j.succ))
    rw [map_sub, altSumG_map]

theorem dG_map {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (φ : X →+ X') {q : ℕ}
    (c : Simplex q → X) (t : Simplex (q + 1)) : dG (fun s => φ (c s)) t = φ (dG c t) :=
  (altSumG_map φ _).symm

theorem dG_apply {X Y : Type} [AddCommGroup Y] {q : ℕ} (c : Simplex q → X → Y)
    (t : Simplex (q + 1)) (x : X) : dG c t x = dG (fun s => c s x) t :=
  altSumG_apply _ x

theorem cech1_eq {q : ℕ} (c : Simplex q → Exp6 → k) (t : Simplex (q + 1)) :
    cechDiff1 c t = dG c t := by
  funext α
  rw [dG_apply]
  exact altSum_eq _

theorem cech4_eq {q : ℕ} (c : Simplex q → Fin 4 → Exp6 → k) (t : Simplex (q + 1))
    (r : Fin 4) : cechDiff4 c t r = dG c t r := by
  funext α
  rw [dG_apply, dG_apply]
  exact altSum_eq _

/-! Simplices as vertex sets -/

theorem mem_toFS {q : ℕ} (s : Simplex q) (a : Fin 6) : a ∈ toFS s ↔ s.hasVert a := by
  simp [toFS, Simplex.hasVert]

theorem verts_inj {q : ℕ} (s : Simplex q) : Function.Injective s.verts := by
  intro a b h
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · have := s.strictMono a b hab
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact Fin.ext hab
  · have := s.strictMono b a hab
    rw [h] at this
    exact absurd this (lt_irrefl _)

theorem verts_mono {q : ℕ} (s : Simplex q) : StrictMono s.verts :=
  fun a b hab => s.strictMono a b hab

theorem toFS_card {q : ℕ} (s : Simplex q) : (toFS s).card = q + 1 := by
  rw [toFS, Finset.card_image_of_injective _ (verts_inj s), Finset.card_univ, Fintype.card_fin]

theorem toFS_inj {q : ℕ} {s t : Simplex q} (h : toFS s = toFS t) : s = t := by
  have hs := Finset.orderEmbOfFin_unique (toFS_card t) (f := s.verts)
    (fun x => by rw [← h]; exact (mem_toFS _ _).2 ⟨x, rfl⟩) (verts_mono s)
  have ht := Finset.orderEmbOfFin_unique (toFS_card t) (f := t.verts)
    (fun x => (mem_toFS _ _).2 ⟨x, rfl⟩) (verts_mono t)
  have hv : s.verts = t.verts := hs.trans ht.symm
  obtain ⟨vs, ms⟩ := s
  obtain ⟨vt, mt⟩ := t
  have hv' : vs = vt := hv
  subst hv'
  rfl

theorem toFS_surj {q : ℕ} (S : Finset (Fin 6)) (h : S.card = q + 1) :
    ∃ s : Simplex q, toFS s = S :=
  ⟨⟨fun i => S.orderEmbOfFin h i, fun a b hab => (S.orderEmbOfFin h).strictMono hab⟩,
    Finset.image_orderEmbOfFin_univ S h⟩

theorem simplex_empty {q : ℕ} (hq : 6 ≤ q) (s : Simplex q) : False := by
  have h1 := toFS_card s
  have h2 := Finset.card_le_univ (toFS s)
  simp only [Fintype.card_fin] at h2
  omega

theorem simplex5_full (t : Simplex 5) (a : Fin 6) : t.hasVert a := by
  have h : toFS t = Finset.univ := Finset.eq_univ_of_card _ (by simp [toFS_card t])
  rw [← mem_toFS, h]
  exact Finset.mem_univ a

theorem simplex_miss {q : ℕ} (hq : q ≤ 4) (s : Simplex q) : ∃ a, ¬ s.hasVert a := by
  by_contra h
  push_neg at h
  have hu : toFS s = Finset.univ := Finset.eq_univ_of_forall (fun a => (mem_toFS s a).2 (h a))
  have hc := toFS_card s
  rw [hu, Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem vanish_neg {ι : Type} {q : ℕ} (hq : q ≤ 4) (s : Simplex q) (m : ℤ)
    (v : ι → Exp6 → k) (hv : RegV k m s.hasVert v) (r : ι) (α : Exp6) (hα : AllNeg α) :
    v r α = 0 := by
  by_contra h
  obtain ⟨a, ha⟩ := simplex_miss hq s
  exact ha ((hv r).2.2 α h a (hα a))

theorem liftF_toFS {Y : Type} [AddCommGroup Y] {q : ℕ} (x : Simplex q → Y) (s : Simplex q) :
    liftF x (toFS s) = x s := by
  have h : ∃ t : Simplex q, toFS t = toFS s := ⟨s, rfl⟩
  unfold liftF
  rw [dif_pos h, toFS_inj h.choose_spec]

theorem liftF_card {Y : Type} [AddCommGroup Y] {q : ℕ} (x : Simplex q → Y)
    (S : Finset (Fin 6)) (h : S.card ≠ q + 1) : liftF x S = 0 := by
  unfold liftF
  rw [dif_neg]
  rintro ⟨s, rfl⟩
  exact h (toFS_card s)

theorem altSumG_eq {X : Type} [AddCommGroup X] :
    ∀ {n : ℕ} (f : Fin n → X), altSumG f = ∑ j, ((-1 : ℤ) ^ j.val) • f j
  | 0, _ => by simp [altSumG]
  | n + 1, f => by
    rw [Fin.sum_univ_succ]
    show f 0 - altSumG (fun j => f j.succ) = _
    rw [altSumG_eq]
    simp [pow_succ, sub_eq_add_neg]

theorem toFS_face {q : ℕ} (t : Simplex (q + 1)) (j : Fin (q + 2)) :
    toFS (t.face j) = (toFS t).erase (t.verts j) := by
  ext a
  rw [Finset.mem_erase, mem_toFS, mem_toFS]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨fun h => ?_, ⟨_, rfl⟩⟩
    change t.verts (if i.val < j.val then _ else _) = t.verts j at h
    split_ifs at h with hij
    · have := congrArg Fin.val (verts_inj t h)
      dsimp only at this
      omega
    · have := congrArg Fin.val (verts_inj t h)
      dsimp only at this
      omega
  · rintro ⟨hne, i, rfl⟩
    have hij : i.val ≠ j.val := fun h => hne (by rw [Fin.ext h])
    by_cases hlt : i.val < j.val
    · refine ⟨⟨i.val, by have := j.isLt; omega⟩, ?_⟩
      change t.verts (if i.val < j.val then _ else _) = t.verts i
      rw [if_pos hlt]
    · refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
      change t.verts (if i.val - 1 < j.val then _ else _) = t.verts i
      rw [if_neg (by omega)]
      congr 1
      apply Fin.ext
      show i.val - 1 + 1 = i.val
      omega

theorem posF_verts {q : ℕ} (t : Simplex q) (j : Fin (q + 1)) :
    posF (toFS t) (t.verts j) = j.val := by
  unfold posF toFS
  rw [Finset.filter_image, Finset.card_image_of_injective _ (verts_inj t)]
  have h : ∀ i : Fin (q + 1), t.verts i < t.verts j ↔ (i : ℕ) < j.val :=
    fun i => (verts_mono t).lt_iff_lt.trans Fin.lt_iff_val_lt_val
  simp only [h]
  rw [Fin.card_filter_val_lt]
  have := j.isLt
  omega

theorem dG_eq_dF {Y : Type} [AddCommGroup Y] {q : ℕ} (x : Simplex q → Y)
    (t : Simplex (q + 1)) : dG x t = dF (liftF x) (toFS t) := by
  have h := Finset.sum_image (s := Finset.univ)
    (f := fun v => ((-1 : ℤ) ^ posF (toFS t) v) • liftF x ((toFS t).erase v))
    (g := t.verts) (verts_inj t).injOn
  have e : dF (liftF x) (toFS t) = ∑ j, ((-1 : ℤ) ^ posF (toFS t) (t.verts j)) •
      liftF x ((toFS t).erase (t.verts j)) := h
  rw [e]
  unfold dG
  rw [altSumG_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [posF_verts, ← toFS_face, liftF_toFS]

theorem posF_erase_lt (S : Finset (Fin 6)) (v w : Fin 6) (hv : v ∈ S) (h : v < w) :
    posF (S.erase v) w + 1 = posF S w := by
  unfold posF
  rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hv, h⟩)]
  have : 0 < (S.filter (· < w)).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, h⟩⟩
  omega

theorem posF_erase_gt (S : Finset (Fin 6)) (v w : Fin 6) (h : v < w) :
    posF (S.erase w) v = posF S v := by
  unfold posF
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp only [Finset.mem_filter, not_and]
  intro _
  exact not_lt.2 h.le

theorem posF_erase_self (S : Finset (Fin 6)) (v : Fin 6) : posF (S.erase v) v = posF S v := by
  unfold posF
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp

theorem posF_insert_lt (S : Finset (Fin 6)) (v w : Fin 6) (hv : v ∉ S) (h : v < w) :
    posF (insert v S) w = posF S w + 1 := by
  unfold posF
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
  simp [hv]

theorem posF_insert_gt (S : Finset (Fin 6)) (v w : Fin 6) (h : w < v) :
    posF (insert v S) w = posF S w := by
  unfold posF
  rw [Finset.filter_insert, if_neg (not_lt.2 h.le)]

theorem posF_insert_self (S : Finset (Fin 6)) (v : Fin 6) : posF (insert v S) v = posF S v := by
  unfold posF
  rw [Finset.filter_insert, if_neg (lt_irrefl v)]

theorem sgn_cancel {Y : Type} [AddCommGroup Y] (a b c d : ℕ) (h : c + d = a + b + 1) (Z : Y) :
    ((-1 : ℤ) ^ a) • ((-1 : ℤ) ^ b) • Z + ((-1 : ℤ) ^ c) • ((-1 : ℤ) ^ d) • Z = 0 := by
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add, h, pow_succ, mul_neg_one, neg_smul,
    add_neg_cancel]

theorem sgn_sq {Y : Type} [AddCommGroup Y] (a : ℕ) (Z : Y) :
    ((-1 : ℤ) ^ a) • ((-1 : ℤ) ^ a) • Z = Z := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The terms of `dF (dF y) S`, indexed by ordered pairs. -/
def ddTerm {Y : Type} [AddCommGroup Y] (y : Finset (Fin 6) → Y) (S : Finset (Fin 6))
    (p : Fin 6 × Fin 6) : Y :=
  if p.1 = p.2 then 0 else
    ((-1 : ℤ) ^ posF S p.1) • ((-1 : ℤ) ^ posF (S.erase p.1) p.2) • y ((S.erase p.1).erase p.2)

theorem ddTerm_anti {Y : Type} [AddCommGroup Y] (y : Finset (Fin 6) → Y) (S : Finset (Fin 6))
    (v w : Fin 6) (hv : v ∈ S) (hvw : v < w) : ddTerm y S (v, w) + ddTerm y S (w, v) = 0 := by
  unfold ddTerm
  rw [if_neg (ne_of_lt hvw), if_neg (ne_of_gt hvw)]
  dsimp only
  rw [Finset.erase_right_comm (a := w), posF_erase_gt S v w hvw]
  have h1 := posF_erase_lt S v w hv hvw
  exact sgn_cancel _ _ _ _ (by omega) _

theorem dF_dF {Y : Type} [AddCommGroup Y] (y : Finset (Fin 6) → Y) (S : Finset (Fin 6)) :
    dF (dF y) S = 0 := by
  have e1 : dF (dF y) S = ∑ v ∈ S, ∑ w ∈ S, ddTerm y S (v, w) := by
    unfold dF
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.smul_sum]
    rw [← Finset.sum_erase S (f := fun w => ddTerm y S (v, w)) (a := v) (by simp [ddTerm])]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold ddTerm
    rw [if_neg (Finset.ne_of_mem_erase hw).symm]
  rw [e1, ← Finset.sum_product (s := S) (t := S) (f := ddTerm y S)]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    rw [Finset.mem_product] at hp
    show ddTerm y S (v, w) + ddTerm y S (w, v) = 0
    rcases lt_trichotomy v w with h | h | h
    · exact ddTerm_anti y S v w hp.1 h
    · subst h
      simp [ddTerm]
    · rw [add_comm]
      exact ddTerm_anti y S w v hp.2 h
  · rintro ⟨v, w⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    apply hne
    simp [ddTerm, heq.2]
  · rintro ⟨v, w⟩ hp
    rw [Finset.mem_product] at hp ⊢
    exact ⟨hp.2, hp.1⟩
  · rintro ⟨v, w⟩ _
    rfl

theorem dF_homF {Y : Type} [AddCommGroup Y] (v : Fin 6) (y : Finset (Fin 6) → Y)
    (S : Finset (Fin 6)) : dF (homF v y) S + homF v (dF y) S = y S := by
  by_cases hv : v ∈ S
  · have h2 : homF v (dF y) S = 0 := by
      unfold homF
      rw [if_pos hv]
    rw [h2, add_zero]
    unfold dF
    rw [Finset.sum_eq_single v]
    · have h3 : homF v y (S.erase v) = ((-1 : ℤ) ^ posF S v) • y S := by
        unfold homF
        rw [if_neg (Finset.notMem_erase v S), posF_erase_self, Finset.insert_erase hv]
      rw [h3, sgn_sq]
    · intro u _ huv
      have : homF v y (S.erase u) = 0 := by
        unfold homF
        rw [if_pos (Finset.mem_erase.2 ⟨huv.symm, hv⟩)]
      rw [this, smul_zero]
    · intro h
      exact absurd hv h
  · have h2 : homF v (dF y) S = ((-1 : ℤ) ^ posF S v) • dF y (insert v S) := by
      unfold homF
      rw [if_neg hv]
    have h3 : ∀ u ∈ S, homF v y (S.erase u) =
        ((-1 : ℤ) ^ posF (S.erase u) v) • y (insert v (S.erase u)) := by
      intro u _
      unfold homF
      rw [if_neg (fun h => hv (Finset.mem_of_mem_erase h))]
    have h4 : dF y (insert v S) = ((-1 : ℤ) ^ posF S v) • y S +
        ∑ u ∈ S, ((-1 : ℤ) ^ posF (insert v S) u) • y ((insert v S).erase u) := by
      unfold dF
      rw [Finset.sum_insert hv, posF_insert_self, Finset.erase_insert hv]
    rw [h2, h4, smul_add, sgn_sq, Finset.smul_sum]
    unfold dF
    rw [add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro u hu
    rw [h3 u hu]
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    rw [← Finset.erase_insert_of_ne huv.symm]
    rcases lt_or_gt_of_ne huv with h | h
    · have h5 := posF_erase_lt S u v hu h
      rw [posF_insert_gt S v u h]
      exact sgn_cancel _ _ _ _ (by omega) _
    · rw [posF_erase_gt S v u h, posF_insert_lt S v u hv h]
      exact sgn_cancel _ _ _ _ (by omega) _

/-! Acyclicity of the Čech complex of `𝒪(m)` -/

theorem liftF_dG {Y : Type} [AddCommGroup Y] {q : ℕ} (x : Simplex q → Y) (S : Finset (Fin 6)) :
    liftF (dG x) S = dF (liftF x) S := by
  by_cases h : S.card = q + 1 + 1
  · obtain ⟨t, rfl⟩ := toFS_surj S h
    rw [liftF_toFS, dG_eq_dF]
  · rw [liftF_card _ _ h]
    unfold dF
    refine (Finset.sum_eq_zero fun u hu => ?_).symm
    have := Finset.card_pos.2 ⟨u, hu⟩
    rw [liftF_card, smul_zero]
    rw [Finset.card_erase_of_mem hu]
    omega

theorem dd_zero {Y : Type} [AddCommGroup Y] {q : ℕ} (x : Simplex q → Y)
    (t : Simplex (q + 2)) : dG (dG x) t = 0 := by
  rw [dG_eq_dF, show liftF (dG x) = dF (liftF x) from funext (liftF_dG x), dF_dF]

theorem comb {Y : Type} [AddCommGroup Y] (N : Fin 6 → Prop) (v : Fin 6) (hv : ¬ N v) (q : ℕ)
    (x : Simplex (q + 1) → Y) (hx : ∀ s, x s ≠ 0 → ∀ a, N a → s.hasVert a)
    (hcoc : ∀ t : Simplex (q + 2), dG x t = 0) :
    ∃ y : Simplex q → Y, (∀ s, y s ≠ 0 → ∀ a, N a → s.hasVert a) ∧ ∀ s, dG y s = x s := by
  have hX : ∀ S, dF (liftF x) S = 0 := by
    intro S
    by_cases h : S.card = q + 2 + 1
    · obtain ⟨t, rfl⟩ := toFS_surj S h
      rw [← dG_eq_dF, hcoc]
    · unfold dF
      refine Finset.sum_eq_zero fun u hu => ?_
      have := Finset.card_pos.2 ⟨u, hu⟩
      rw [liftF_card, smul_zero]
      rw [Finset.card_erase_of_mem hu]
      omega
  have hY : ∀ S, liftF (fun s : Simplex q => homF v (liftF x) (toFS s)) S =
      homF v (liftF x) S := by
    intro S
    by_cases h : S.card = q + 1
    · obtain ⟨s, rfl⟩ := toFS_surj S h
      rw [liftF_toFS]
    · rw [liftF_card _ _ h]
      unfold homF
      split_ifs with hvS
      · rfl
      · rw [liftF_card, smul_zero]
        rw [Finset.card_insert_of_notMem hvS]
        omega
  refine ⟨fun s => homF v (liftF x) (toFS s), ?_, fun s => ?_⟩
  · intro s hs a ha
    change homF v (liftF x) (toFS s) ≠ 0 at hs
    unfold homF at hs
    split_ifs at hs with hvS
    · exact absurd rfl hs
    · have hne : liftF x (insert v (toFS s)) ≠ 0 := fun h => hs (by rw [h, smul_zero])
      have hc : (insert v (toFS s)).card = q + 1 + 1 := by
        by_contra hc
        exact hne (liftF_card _ _ hc)
      obtain ⟨t, ht⟩ := toFS_surj _ hc
      rw [← ht, liftF_toFS] at hne
      have := hx t hne a ha
      rw [← mem_toFS, ht, Finset.mem_insert] at this
      rcases this with h | h
      · exact absurd (h ▸ ha) hv
      · exact (mem_toFS s a).1 h
  · rw [dG_eq_dF, show liftF (fun s : Simplex q => homF v (liftF x) (toFS s)) =
      homF v (liftF x) from funext hY]
    have := dF_homF v (liftF x) (toFS s)
    have h0 : homF v (dF (liftF x)) (toFS s) = 0 := by
      unfold homF
      split_ifs
      · rfl
      · rw [hX, smul_zero]
    rw [h0, add_zero, liftF_toFS] at this
    exact this

theorem simplex_finite (n : ℕ) : Finite (Simplex n) :=
  Finite.of_injective (fun s : Simplex n => s.verts) (fun s t h => by
    obtain ⟨vs, ms⟩ := s
    obtain ⟨vt, mt⟩ := t
    have h' : vs = vt := h
    subst h'
    rfl)

theorem dG_zero {Y : Type} [AddCommGroup Y] {q : ℕ} (t : Simplex (q + 1)) :
    dG (fun _ : Simplex q => (0 : Y)) t = 0 := by
  unfold dG
  rw [altSumG_eq]
  simp

theorem acyc {ι : Type} [Finite ι] (m : ℤ) (q : ℕ) (x : Simplex (q + 1) → ι → Exp6 → k)
    (hx : ∀ s, RegV k m s.hasVert (x s)) (hcoc : ∀ t : Simplex (q + 2), dG x t = 0)
    (hneg : ∀ s r α, AllNeg α → x s r α = 0) :
    ∃ y : Simplex q → ι → Exp6 → k, (∀ s, RegV k m s.hasVert (y s)) ∧ ∀ s, dG y s = x s := by
  classical
  haveI := simplex_finite (q + 1)
  have hfin : Set.Finite {α | ∃ s r, x s r α ≠ 0} := by
    have e : {α | ∃ s r, x s r α ≠ 0} = ⋃ s, ⋃ r, {α | x s r α ≠ 0} := by
      ext α
      simp
    rw [e]
    refine Set.finite_iUnion fun s => Set.finite_iUnion fun r => ?_
    obtain ⟨L, hL⟩ := (hx s r).1
    exact L.toFinset.finite_toSet.subset fun α h => List.mem_toFinset.2 (hL α h)
  have key : ∀ α : Exp6, ∃ z : Simplex q → ι → k,
      (∀ s, z s ≠ 0 → ∀ a, α a < 0 → s.hasVert a) ∧ (∀ s, dG z s = fun r => x s r α) ∧
      ((∀ s r, x s r α = 0) → z = 0) := by
    intro α
    by_cases h0 : ∀ s r, x s r α = 0
    · refine ⟨fun _ => 0, fun s hs => absurd rfl hs, fun s => ?_, fun _ => rfl⟩
      rw [dG_zero]
      funext r
      exact (h0 s r).symm
    · push_neg at h0
      obtain ⟨s0, r0, hs0⟩ := h0
      have hv : ∃ v, ¬ α v < 0 := by
        by_contra hc
        push_neg at hc
        exact hs0 (hneg s0 r0 α hc)
      obtain ⟨v, hv⟩ := hv
      obtain ⟨z, hz1, hz2⟩ := comb (fun a => α a < 0) v hv q (fun s r => x s r α)
        (fun s hs a ha => by
          have : ∃ r, x s r α ≠ 0 := by
            by_contra hc
            push_neg at hc
            exact hs (funext hc)
          obtain ⟨r, hr⟩ := this
          exact (hx s r).2.2 α hr a ha)
        (fun t => by
          funext r
          have := congrFun (congrFun (hcoc t) r) α
          rw [dG_apply, dG_apply] at this
          rw [dG_apply]
          exact this)
      exact ⟨z, hz1, hz2, fun h => absurd (h s0 r0) hs0⟩
  choose z hz1 hz2 hz3 using key
  refine ⟨fun s r α => z α s r, fun s r => ⟨?_, ?_, ?_⟩, fun s => ?_⟩
  · refine ⟨hfin.toFinset.toList, fun α hα => ?_⟩
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hα (by simp [hz3 α hc])
  · intro α hα
    by_contra hd
    have h0 : ∀ s' r', x s' r' α = 0 := fun s' r' => by
      by_contra hne
      exact hd ((hx s' r').2.1 α hne)
    exact hα (by simp [hz3 α h0])
  · intro α hα a ha
    exact hz1 α s (fun h => hα (by simp [h])) a ha
  · funext r α
    rw [dG_apply, dG_apply]
    have := congrFun (hz2 α s) r
    rw [dG_apply] at this
    exact this

/-- The vertex simplex. -/
def vtx (u : Fin 6) : Simplex 0 where
  verts _ := u
  strictMono a b h := by
    have := a.isLt
    have := b.isLt
    omega

/-- The edge simplex. -/
def edge (u w : Fin 6) (h : u < w) : Simplex 1 where
  verts i := if i.val = 0 then u else w
  strictMono a b hab := by
    have ha := a.isLt
    have hb := b.isLt
    show (if a.val = 0 then u else w).val < (if b.val = 0 then u else w).val
    rw [if_pos (by omega), if_neg (by omega)]
    exact h

theorem simplex0_eq (s : Simplex 0) : s = vtx (s.verts 0) := by
  cases s with
  | mk verts sm =>
    simp only [vtx]
    congr 1
    funext i
    obtain ⟨iv, hi⟩ := i
    obtain rfl : iv = 0 := by omega
    rfl

theorem dG_edge {Y : Type} [AddCommGroup Y] (x : Simplex 0 → Y) (u w : Fin 6) (h : u < w) :
    dG x (edge u w h) = x (vtx w) - x (vtx u) := by
  have e0 : (edge u w h).face 0 = vtx w := by
    rw [simplex0_eq ((edge u w h).face 0)]
    rfl
  have e1 : (edge u w h).face 1 = vtx u := by
    rw [simplex0_eq ((edge u w h).face 1)]
    rfl
  show x ((edge u w h).face 0) - (x ((edge u w h).face 1) - 0) = _
  rw [e0, e1, sub_zero]

theorem acyc0 {ι : Type} (m : ℤ) (x : Simplex 0 → ι → Exp6 → k)
    (hx : ∀ s, RegV k m s.hasVert (x s)) (hcoc : ∀ t : Simplex 1, dG x t = 0) :
    ∃ g : ι → Exp6 → k, RegV k m (fun _ => False) g ∧ ∀ s, x s = g := by
  have hall : ∀ u, x (vtx u) = x (vtx 0) := by
    intro u
    rcases lt_trichotomy u 0 with h | h | h
    · exact absurd h (Fin.not_lt_zero u)
    · rw [h]
    · have := hcoc (edge 0 u h)
      rw [dG_edge, sub_eq_zero] at this
      exact this
  refine ⟨x (vtx 0), fun r => ⟨(hx _ r).1, (hx _ r).2.1, fun α hα a ha => ?_⟩, fun s => ?_⟩
  · have h0 := (hx (vtx 0) r).2.2 α hα a ha
    have h1 := (hx (vtx 1) r).2.2 α (by rw [hall 1]; exact hα) a ha
    obtain ⟨_, e0⟩ := h0
    obtain ⟨_, e1⟩ := h1
    have : (0 : Fin 6) = 1 := e0.trans e1.symm
    exact absurd this (by decide)
  · rw [simplex0_eq s]
    exact hall _

/-! Exponent sets -/

theorem mem_polyT (m : ℤ) (α : Exp6) : α ∈ polyT m ↔ (∀ i, 0 ≤ α i) ∧ expDeg α = m := by
  simp only [polyT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨fun i => (h i).1, hd⟩
  · rintro ⟨h, hd⟩
    refine ⟨fun i => ⟨h i, ?_⟩, hd⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    unfold expDeg at hd
    fin_cases i <;> simp <;> omega

theorem mem_negT (m : ℤ) (α : Exp6) : α ∈ negT m ↔ AllNeg α ∧ expDeg α = m := by
  simp only [negT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, AllNeg]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨fun i => by have := (h i).2; omega, hd⟩
  · rintro ⟨h, hd⟩
    refine ⟨fun i => ⟨?_, by have := h i; omega⟩, hd⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    unfold expDeg at hd
    fin_cases i <;> simp <;> omega

theorem card_polyT (m : ℤ) :
    (polyT m).card = if 0 ≤ m then Nat.choose (m.toNat + 5) 5 else 0 := by
  classical
  split_ifs with hm
  · have hc := Finset.card_finsuppAntidiag_nat_eq_choose
      (s := (Finset.univ : Finset (Fin 6))) m.toNat
    rw [Finset.card_univ, Fintype.card_fin, show 6 + m.toNat - 1 = m.toNat + 5 by omega,
      Nat.choose_symm_add] at hc
    rw [← hc]
    have em := Int.toNat_of_nonneg hm
    refine Finset.card_nbij' (fun α => Finsupp.equivFunOnFinite.symm (fun i => (α i).toNat))
      (fun f i => ((f i : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_coe, mem_polyT] at hα
      obtain ⟨hn, hd⟩ := hα
      rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Fin.sum_univ_six]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      unfold expDeg at hd
      have e0 := Int.toNat_of_nonneg (hn 0)
      have e1 := Int.toNat_of_nonneg (hn 1)
      have e2 := Int.toNat_of_nonneg (hn 2)
      have e3 := Int.toNat_of_nonneg (hn 3)
      have e4 := Int.toNat_of_nonneg (hn 4)
      have e5 := Int.toNat_of_nonneg (hn 5)
      omega
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_finsuppAntidiag, Fin.sum_univ_six] at hf
      obtain ⟨hs, -⟩ := hf
      rw [Finset.mem_coe, mem_polyT]
      refine ⟨fun i => Int.natCast_nonneg _, ?_⟩
      show ((f 0 : ℕ) : ℤ) + (f 1 : ℕ) + (f 2 : ℕ) + (f 3 : ℕ) + (f 4 : ℕ) + (f 5 : ℕ) = m
      omega
    · intro α hα
      rw [Finset.mem_coe, mem_polyT] at hα
      funext i
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      exact Int.toNat_of_nonneg (hα.1 i)
    · intro f _
      ext i
      simp
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro α hα
    rw [mem_polyT] at hα
    obtain ⟨hn, hd⟩ := hα
    unfold expDeg at hd
    have := hn 0
    have := hn 1
    have := hn 2
    have := hn 3
    have := hn 4
    have := hn 5
    omega

theorem card_negT (m : ℤ) : (negT m).card = Nat.choose (-m - 1).toNat 5 := by
  have h1 : (negT m).card = (polyT (-m - 6)).card := by
    refine Finset.card_nbij' (fun α i => -α i - 1) (fun β i => -β i - 1) ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_coe, mem_negT] at hα
      rw [Finset.mem_coe, mem_polyT]
      obtain ⟨hn, hd⟩ := hα
      refine ⟨fun i => ?_, ?_⟩
      · show 0 ≤ -α i - 1
        have := hn i
        omega
      · simp only [expDeg] at hd ⊢
        omega
    · intro β hβ
      rw [Finset.mem_coe, mem_polyT] at hβ
      rw [Finset.mem_coe, mem_negT]
      obtain ⟨hn, hd⟩ := hβ
      refine ⟨fun i => ?_, ?_⟩
      · show -β i - 1 < 0
        have := hn i
        omega
      · simp only [expDeg] at hd ⊢
        omega
    · intro α _
      funext i
      show -(-α i - 1) - 1 = α i
      ring
    · intro β _
      funext i
      show -(-β i - 1) - 1 = β i
      ring
  rw [h1, card_polyT]
  split_ifs with h
  · congr 1
    omega
  · symm
    apply Nat.choose_eq_zero_of_lt
    omega

theorem sup_polyT_iff {ι : Type} (m : ℤ) (u : ι → Exp6 → k) :
    Sup (polyT m) u ↔ RegV k m (fun _ => False) u := by
  constructor
  · intro h r
    refine ⟨⟨(polyT m).toList, fun α hα => Finset.mem_toList.2 (h r α hα)⟩,
      fun α hα => ((mem_polyT m α).1 (h r α hα)).2, fun α hα a ha => ?_⟩
    have := ((mem_polyT m α).1 (h r α hα)).1 a
    omega
  · intro h r α hα
    rw [mem_polyT]
    refine ⟨fun i => ?_, (h r).2.1 α hα⟩
    by_contra hi
    exact (h r).2.2 α hα i (lt_of_not_ge hi)

theorem sup_negT_reg {ι : Type} (m : ℤ) (u : ι → Exp6 → k) (hu : Sup (negT m) u) :
    RegV k m (fun _ => True) u := fun r =>
  ⟨⟨(negT m).toList, fun α hα => Finset.mem_toList.2 (hu r α hα)⟩,
    fun α hα => ((mem_negT m α).1 (hu r α hα)).2, fun _ _ _ _ => trivial⟩

/-! The operators `Q`, `M`, `M̃` -/

theorem expDeg_shift1 (a : Fin 6) (α : Exp6) : expDeg (expShift1 a α) = expDeg α - 1 := by
  unfold expDeg expShift1
  fin_cases a <;> simp <;> ring

theorem reg_shift1 {m : ℤ} {P : Fin 6 → Prop} {f : Exp6 → k} (a : Fin 6) (hf : Reg k m P f) :
    Reg k (m + 1) P (mulP a f) := by
  obtain ⟨⟨L, hL⟩, hd, hp⟩ := hf
  refine ⟨⟨L.map (fun β i => β i + if i = a then 1 else 0), fun α hα => ?_⟩,
    fun α hα => ?_, fun α hα b hb => ?_⟩
  · refine List.mem_map.2 ⟨expShift1 a α, hL _ hα, ?_⟩
    funext i
    simp only [expShift1]
    ring
  · have := hd _ hα
    rw [expDeg_shift1] at this
    omega
  · apply hp _ hα b
    simp only [expShift1]
    split_ifs <;> omega

theorem reg_shift2 {m : ℤ} {P : Fin 6 → Prop} {f : Exp6 → k} (a b : Fin 6)
    (hf : Reg k m P f) : Reg k (m + 2) P (mulP a (mulP b f)) := by
  have := reg_shift1 a (reg_shift1 b hf)
  rwa [show m + 1 + 1 = m + 2 by ring] at this

theorem mulQ_eq (f : Exp6 → k) :
    mulQ f = mulP 0 (mulP 5 f) - mulP 1 (mulP 4 f) + mulP 2 (mulP 3 f) := by
  funext α
  rfl

theorem regQ {ι : Type} (m : ℤ) (P : Fin 6 → Prop) (v : ι → Exp6 → k) (hv : RegV k m P v) :
    RegV k (m + 2) P (opQ k ι v) := by
  intro r
  show Reg k (m + 2) P (mulQ (v r))
  rw [mulQ_eq]
  exact reg_add (reg_sub (reg_shift2 _ _ (hv r)) (reg_shift2 _ _ (hv r))) (reg_shift2 _ _ (hv r))

theorem regM (m : ℤ) (P : Fin 6 → Prop) (v : Fin 4 → Exp6 → k) (hv : RegV k m P v) :
    RegV k (m + 1) P (opM k v) := by
  intro r
  have h : ∀ a r', Reg k (m + 1) P (mulP a (v r')) := fun a r' => reg_shift1 a (hv r')
  fin_cases r
  · exact reg_add (reg_add (h 0 1) (h 1 2)) (h 2 3)
  · exact reg_add (reg_add (reg_neg (h 0 0)) (h 3 2)) (h 4 3)
  · exact reg_add (reg_sub (reg_neg (h 1 0)) (h 3 1)) (h 5 3)
  · exact reg_sub (reg_sub (reg_neg (h 2 0)) (h 4 1)) (h 5 2)

theorem regMt (m : ℤ) (P : Fin 6 → Prop) (v : Fin 4 → Exp6 → k) (hv : RegV k m P v) :
    RegV k (m + 1) P (opMt k v) := by
  intro r
  have h : ∀ a r', Reg k (m + 1) P (mulP a (v r')) := fun a r' => reg_shift1 a (hv r')
  fin_cases r
  · exact reg_add (reg_sub (h 5 1) (h 4 2)) (h 3 3)
  · exact reg_sub (reg_add (reg_neg (h 5 0)) (h 2 2)) (h 1 3)
  · exact reg_add (reg_sub (h 4 0) (h 2 1)) (h 0 3)
  · exact reg_sub (reg_add (reg_neg (h 3 0)) (h 1 1)) (h 0 2)

theorem injQ1 (f : Exp6 → k) (hf : ∃ L : List Exp6, ∀ α, f α ≠ 0 → α ∈ L)
    (h : ∀ α, mulQ f α = 0) (α0 : Exp6) : f α0 = 0 := by
  classical
  obtain ⟨L, hL⟩ := hf
  by_contra hα0
  let S := L.toFinset.filter (fun α => f α ≠ 0)
  have hS : S.Nonempty := ⟨α0, by simp [S, hL α0 hα0, hα0]⟩
  obtain ⟨α, hαS, hmax⟩ := Finset.exists_max_image S (fun α => α 0) hS
  have hα : f α ≠ 0 := (Finset.mem_filter.1 hαS).2
  let β : Exp6 := fun i => α i + (if i = 0 then 1 else 0) + (if i = 5 then 1 else 0)
  have e1 : expShift 0 5 β = α := by
    funext i
    simp only [expShift, β]
    ring
  have z : ∀ γ : Exp6, α 0 < γ 0 → f γ = 0 := by
    intro γ hγ
    by_contra hγ0
    have hmem : γ ∈ S := by simp [S, hL γ hγ0, hγ0]
    have := hmax γ hmem
    omega
  have e2 : f (expShift 1 4 β) = 0 := z _ (by simp [expShift, β])
  have e3 : f (expShift 2 3 β) = 0 := z _ (by simp [expShift, β])
  have := h β
  simp only [mulQ, e1, e2, e3] at this
  apply hα
  simpa using this

theorem injQ {ι : Type} (m : ℤ) (P : Fin 6 → Prop) (v : ι → Exp6 → k) (hv : RegV k m P v)
    (h : opQ k ι v = 0) : v = 0 := by
  funext r α
  exact injQ1 (v r) (hv r).1 (fun β => congrFun (congrFun h r) β) α

theorem shift_comm (a b : Fin 6) (β : Exp6) :
    expShift1 a (expShift1 b β) = expShift1 b (expShift1 a β) := by
  funext i
  simp only [expShift1]
  ring

theorem expShift_eq (a b : Fin 6) (β : Exp6) : expShift a b β = expShift1 b (expShift1 a β) :=
  rfl

theorem MtM (v : Fin 4 → Exp6 → k) : opMt k (opM k v) = -opQ k (Fin 4) v := by
  funext r α
  fin_cases r <;>
    simp [opM, opMt, opQ, matM, matMtilde, mulP, mulQ, expShift_eq, shift_comm] <;> ring

theorem MMt (v : Fin 4 → Exp6 → k) : opM k (opMt k v) = -opQ k (Fin 4) v := by
  funext r α
  fin_cases r <;>
    simp [opM, opMt, opQ, matM, matMtilde, mulP, mulQ, expShift_eq, shift_comm] <;> ring

theorem allNeg_shift1 (a : Fin 6) (α : Exp6) (h : AllNeg α) : AllNeg (expShift1 a α) := by
  intro i
  simp only [expShift1]
  have := h i
  split_ifs <;> omega

theorem allNeg_shift (a b : Fin 6) (α : Exp6) (h : AllNeg α) : AllNeg (expShift a b α) := by
  intro i
  simp only [expShift]
  have := h i
  split_ifs <;> omega

theorem negQ {ι : Type} (v : ι → Exp6 → k) (hv : ∀ r α, AllNeg α → v r α = 0) :
    ∀ r α, AllNeg α → opQ k ι v r α = 0 := by
  intro r α hα
  show mulQ (v r) α = 0
  simp only [mulQ]
  rw [hv r _ (allNeg_shift 0 5 α hα), hv r _ (allNeg_shift 1 4 α hα),
    hv r _ (allNeg_shift 2 3 α hα)]
  ring

theorem negM (v : Fin 4 → Exp6 → k) (hv : ∀ r α, AllNeg α → v r α = 0) :
    ∀ r α, AllNeg α → opM k v r α = 0 := by
  intro r α hα
  have h1 : ∀ a r', mulP a (v r') α = 0 := fun a r' => hv r' _ (allNeg_shift1 a α hα)
  show matM v r α = 0
  fin_cases r <;> simp [matM, h1]

theorem negMt (v : Fin 4 → Exp6 → k) (hv : ∀ r α, AllNeg α → v r α = 0) :
    ∀ r α, AllNeg α → opMt k v r α = 0 := by
  intro r α hα
  have h1 : ∀ a r', mulP a (v r') α = 0 := fun a r' => hv r' _ (allNeg_shift1 a α hα)
  show matMtilde v r α = 0
  fin_cases r <;> simp [matMtilde, h1]

/-- Raise exponents `0` and `5` by one. -/
def upQ (γ : Exp6) : Exp6 := fun i => γ i + (if i = 0 then 1 else 0) + (if i = 5 then 1 else 0)

/-- The recursive preimage under `Q` on the all-negative monomials. -/
def solQ (m : ℤ) (w : Exp6 → k) : ℕ → Exp6 → k
  | 0 => fun _ => 0
  | n + 1 => fun γ =>
    if γ ∈ negT m ∧ γ 0 ≤ -2 ∧ γ 5 ≤ -2 then
      w (upQ γ) + solQ m w n (expShift 1 4 (upQ γ)) - solQ m w n (expShift 2 3 (upQ γ))
    else 0

/-- The preimage with the right amount of fuel. -/
def uQ (m : ℤ) (w : Exp6 → k) (γ : Exp6) : k := solQ m w (-γ 0).toNat γ

theorem uQ_eq (m : ℤ) (w : Exp6 → k) (γ : Exp6) (h : γ ∈ negT m ∧ γ 0 ≤ -2 ∧ γ 5 ≤ -2) :
    uQ m w γ = w (upQ γ) + uQ m w (expShift 1 4 (upQ γ)) - uQ m w (expShift 2 3 (upQ γ)) := by
  obtain ⟨n, hn⟩ : ∃ n, (-γ 0).toNat = n + 1 := ⟨(-γ 0).toNat - 1, by omega⟩
  have h1 : (-(expShift 1 4 (upQ γ)) 0).toNat = n := by
    simp [expShift, upQ]
    omega
  have h2 : (-(expShift 2 3 (upQ γ)) 0).toNat = n := by
    simp [expShift, upQ]
    omega
  unfold uQ
  rw [hn, h1, h2]
  simp only [solQ, if_pos h]

theorem uQ_zero (m : ℤ) (w : Exp6 → k) (γ : Exp6) (h : ¬ (γ ∈ negT m ∧ γ 0 ≤ -2 ∧ γ 5 ≤ -2)) :
    uQ m w γ = 0 := by
  unfold uQ
  cases (-γ 0).toNat with
  | zero => rfl
  | succ n => simp only [solQ, if_neg h]

theorem expDeg_shift (a b : Fin 6) (α : Exp6) : expDeg (expShift a b α) = expDeg α - 2 := by
  rw [expShift_eq, expDeg_shift1, expDeg_shift1]
  ring

theorem uQ_mulQ (m : ℤ) (w : Exp6 → k) (β : Exp6) (hβ : β ∈ negT (m + 2)) :
    mulQ (uQ m w) β = w β := by
  rw [mem_negT] at hβ
  obtain ⟨hn, hd⟩ := hβ
  have hγ : expShift 0 5 β ∈ negT m ∧ (expShift 0 5 β) 0 ≤ -2 ∧ (expShift 0 5 β) 5 ≤ -2 := by
    refine ⟨(mem_negT m _).2 ⟨allNeg_shift 0 5 β hn, ?_⟩, ?_, ?_⟩
    · rw [expDeg_shift, hd]
      ring
    · have := hn 0
      simp [expShift]
      omega
    · have := hn 5
      simp [expShift]
      omega
  have hup : upQ (expShift 0 5 β) = β := by
    funext i
    simp only [upQ, expShift]
    ring
  have := uQ_eq m w _ hγ
  rw [hup] at this
  simp only [mulQ]
  rw [this]
  ring

theorem surjQ {ι : Type} (m : ℤ) (w : ι → Exp6 → k) (hw : Sup (negT (m + 2)) w) :
    ∃ u, Sup (negT m) u ∧ ∀ r α, α ∈ negT (m + 2) → opQ k ι u r α = w r α := by
  refine ⟨fun r => uQ m (w r), fun r γ hγ => ?_, fun r β hβ => uQ_mulQ m (w r) β hβ⟩
  by_contra h
  exact hγ (uQ_zero m (w r) γ (fun h' => h h'.1))

theorem surjM (m : ℤ) (w : Fin 4 → Exp6 → k) (hw : Sup (negT (m + 1)) w) :
    ∃ u, Sup (negT m) u ∧ ∀ r α, α ∈ negT (m + 1) → opM k u r α = w r α := by
  obtain ⟨u, hu, hQ⟩ := surjQ (ι := Fin 4) (m - 1) w
    (by rwa [show m - 1 + 2 = m + 1 by ring])
  rw [show m - 1 + 2 = m + 1 by ring] at hQ
  refine ⟨resT (negT m) (opMt k (-u)), fun r α h => ?_, fun r α hα => ?_⟩
  · by_contra hα
    exact h (by simp [resT, hα])
  · have hreg : RegV k m (fun _ => True) (opMt k (-u)) := by
      have := regMt (m - 1) _ (-u) (regV_neg (sup_negT_reg (m - 1) u hu))
      rwa [show m - 1 + 1 = m by ring] at this
    have hdiff : ∀ r α, AllNeg α →
        (opMt k (-u) - resT (negT m) (opMt k (-u))) r α = 0 := by
      intro r α hα
      simp only [Pi.sub_apply, resT]
      split_ifs with h
      · ring
      · by_contra hne
        apply h
        rw [mem_negT]
        exact ⟨hα, (hreg r).2.1 α (by simpa using hne)⟩
    have h1 := negM _ hdiff r α ((mem_negT _ α).1 hα).1
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, MMt, sub_eq_zero] at h1
    rw [← h1]
    simp only [map_neg, neg_neg, Pi.neg_apply]
    exact hQ r α hα

theorem surjMt (m : ℤ) (w : Fin 4 → Exp6 → k) (hw : Sup (negT (m + 1)) w) :
    ∃ u, Sup (negT m) u ∧ ∀ r α, α ∈ negT (m + 1) → opMt k u r α = w r α := by
  obtain ⟨u, hu, hQ⟩ := surjQ (ι := Fin 4) (m - 1) w
    (by rwa [show m - 1 + 2 = m + 1 by ring])
  rw [show m - 1 + 2 = m + 1 by ring] at hQ
  refine ⟨resT (negT m) (opM k (-u)), fun r α h => ?_, fun r α hα => ?_⟩
  · by_contra hα
    exact h (by simp [resT, hα])
  · have hreg : RegV k m (fun _ => True) (opM k (-u)) := by
      have := regM (m - 1) _ (-u) (regV_neg (sup_negT_reg (m - 1) u hu))
      rwa [show m - 1 + 1 = m by ring] at this
    have hdiff : ∀ r α, AllNeg α →
        (opM k (-u) - resT (negT m) (opM k (-u))) r α = 0 := by
      intro r α hα
      simp only [Pi.sub_apply, resT]
      split_ifs with h
      · ring
      · by_contra hne
        apply h
        rw [mem_negT]
        exact ⟨hα, (hreg r).2.1 α (by simpa using hne)⟩
    have h1 := negMt _ hdiff r α ((mem_negT _ α).1 hα).1
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, MtM, sub_eq_zero] at h1
    rw [← h1]
    simp only [map_neg, neg_neg, Pi.neg_apply]
    exact hQ r α hα

theorem injM (m : ℤ) (P : Fin 6 → Prop) (v : Fin 4 → Exp6 → k) (hv : RegV k m P v)
    (h : opM k v = 0) : v = 0 := by
  apply injQ m P v hv
  have := congrArg (opMt k) h
  rw [MtM, map_zero, neg_eq_zero] at this
  exact this

theorem injMt (m : ℤ) (P : Fin 6 → Prop) (v : Fin 4 → Exp6 → k) (hv : RegV k m P v)
    (h : opMt k v = 0) : v = 0 := by
  apply injQ m P v hv
  have := congrArg (opM k) h
  rw [MMt, map_zero, neg_eq_zero] at this
  exact this

theorem goodQ (ι : Type) : GoodOp (opQ k ι) 2 := ⟨regQ, injQ, negQ, surjQ⟩

theorem goodM : GoodOp (opM k) 1 := ⟨regM, injM, negM, surjM⟩

theorem goodMt : GoodOp (opMt k) 1 := ⟨regMt, injMt, negMt, surjMt⟩

/-! The generic computation -/

theorem altSumG_sub {X : Type} [AddCommGroup X] :
    ∀ {n : ℕ} (f g : Fin n → X), altSumG (fun j => f j - g j) = altSumG f - altSumG g
  | 0, _, _ => by simp [altSumG]
  | _ + 1, f, g => by
    show f 0 - g 0 - altSumG (fun j => f j.succ - g j.succ) =
      (f 0 - altSumG (fun j => f j.succ)) - (g 0 - altSumG (fun j => g j.succ))
    rw [altSumG_sub]
    abel

theorem dG_sub {X : Type} [AddCommGroup X] {q : ℕ} (f g : Simplex q → X) (t : Simplex (q + 1)) :
    dG (fun s => f s - g s) t = dG f t - dG g t :=
  altSumG_sub _ _

theorem dG_lin {ι : Type} (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) {q : ℕ}
    (c : Simplex q → ι → Exp6 → k) (t : Simplex (q + 1)) :
    dG (fun s => L (c s)) t = L (dG c t) :=
  dG_map L.toAddMonoidHom c t

theorem simplex5_eq (s : Simplex 5) : s = top5 := by
  apply toFS_inj
  rw [Finset.eq_univ_of_forall (fun a => (mem_toFS s a).2 (simplex5_full s a)),
    Finset.eq_univ_of_forall (fun a => (mem_toFS top5 a).2 (simplex5_full top5 a))]

theorem gen0_rel {ι : Type} [Finite ι] (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (e : ℤ)
    (hL : GoodOp L e) (a : ℤ) (n : ℕ)
    (H : HasDim k (Sup (polyT (a + e))) (fun g => ∃ h, Sup (polyT a) h ∧ g = L h) n) :
    HasDim k (GZ L a (a + e) 0) (GB L a (a + e) 0) n := by
  refine hasDim_rel _ _ _ _ (fun c g => Sup (polyT (a + e)) g ∧
      ∃ x : Simplex 0 → ι → Exp6 → k, (∀ s, RegV k a s.hasVert (x s)) ∧ ∀ s, c s = g + L (x s))
    ⟨sup_zero _, 0, fun s => regV_zero a _, fun s => by simp⟩ ?_ ?_ ?_ ?_ ?_ n H
  · rintro c g c' g' ⟨hg, x, hx, hcx⟩ ⟨hg', x', hx', hcx'⟩
    refine ⟨sup_add hg hg', x + x', fun s => regV_add (hx s) (hx' s), fun s => ?_⟩
    simp only [Pi.add_apply, hcx s, hcx' s, map_add]
    abel
  · rintro cc c g ⟨hg, x, hx, hcx⟩
    refine ⟨sup_smul cc hg, cc • x, fun s => regV_smul cc (hx s), fun s => ?_⟩
    simp only [Pi.smul_apply, hcx s, map_smul, smul_add]
  · intro g hg
    have hgr : RegV k (a + e) (fun _ => False) g := (sup_polyT_iff (a + e) g).1 hg
    refine ⟨fun _ => g, ⟨fun s => regV_mono (fun _ h => h.elim) hgr,
      fun t => ⟨0, regV_zero a _, ?_⟩⟩, hg, 0, fun s => regV_zero a _, fun s => by simp⟩
    show g - (g - 0) = L 0
    simp
  · rintro c ⟨hc, hcd⟩
    choose x hx hxe using hcd
    have hxc : ∀ u : Simplex (0 + 2), dG x u = 0 := by
      intro u
      apply hL.inj a u.hasVert _ (reg_dG a x hx u)
      rw [← dG_lin]
      have h2 : (fun s => L (x s)) = dG c := funext fun t => (hxe t).symm
      rw [h2, dd_zero]
    obtain ⟨z, hz, hzx⟩ := acyc a 0 x hx hxc
      (fun s r α hα => vanish_neg (by omega) s a (x s) (hx s) r α hα)
    have hcz : ∀ t : Simplex 1, dG (fun s => c s - L (z s)) t = 0 := by
      intro t
      rw [dG_sub, dG_lin, hzx, hxe, sub_self]
    obtain ⟨g, hg, hgc⟩ := acyc0 (a + e) (fun s => c s - L (z s))
      (fun s => regV_sub (hc s) (hL.reg a _ _ (hz s))) hcz
    refine ⟨g, (sup_polyT_iff (a + e) g).2 hg, (sup_polyT_iff (a + e) g).2 hg, z, hz, fun s => ?_⟩
    have h3 : c s - L (z s) = g := hgc s
    rw [← h3, sub_add_cancel]
  · rintro c g ⟨hg, x, hx, hcx⟩
    constructor
    · intro hB
      have hB' : ∀ s, ∃ h, RegV k a s.hasVert h ∧ c s = L h := hB
      choose h hh hhe using hB'
      have hw : ∀ s, g = L (h s - x s) := by
        intro s
        rw [map_sub, ← hhe s, hcx s]
        abel
      have hwc : ∀ t : Simplex 1, dG (fun s => h s - x s) t = 0 := by
        intro t
        apply hL.inj a t.hasVert _ (reg_dG a _ (fun s => regV_sub (hh s) (hx s)) t)
        rw [← dG_lin]
        have : (fun s => L (h s - x s)) = fun _ => g := funext fun s => (hw s).symm
        rw [this]
        show g - (g - 0) = 0
        simp
      obtain ⟨w, hw', hwe⟩ := acyc0 a (fun s => h s - x s) (fun s => regV_sub (hh s) (hx s)) hwc
      refine ⟨w, (sup_polyT_iff a w).2 hw', ?_⟩
      rw [hw (vtx 0)]
      congr 1
      exact hwe (vtx 0)
    · rintro ⟨h, hh, rfl⟩ s
      have hr : RegV k a (fun _ => False) h := (sup_polyT_iff a h).1 hh
      refine ⟨h + x s, regV_add (regV_mono (fun _ h => h.elim) hr) (hx s), ?_⟩
      rw [hcx s, map_add]

theorem dG_add' {X : Type} [AddCommGroup X] {q : ℕ} (f g : Simplex q → X)
    (t : Simplex (q + 1)) : dG (f + g) t = dG f t + dG g t := by
  simp only [dG, altSumG_eq, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem dG_smul' {X : Type} [AddCommGroup X] [Module k X] {q : ℕ} (c : k) (f : Simplex q → X)
    (t : Simplex (q + 1)) : dG (c • f) t = c • dG f t :=
  dG_map (DistribMulAction.toAddMonoidHom X c) f t

theorem dG_neg0 {ι : Type} {q : ℕ} (c : Simplex q → ι → Exp6 → k)
    (hc : ∀ s r α, AllNeg α → c s r α = 0) (t : Simplex (q + 1)) (r : ι) (α : Exp6)
    (hα : AllNeg α) : dG c t r α = 0 := by
  rw [dG_apply, dG_apply]
  have : (fun s => c s r α) = fun _ => (0 : k) := funext fun s => hc s r α hα
  rw [this, dG_zero]

theorem gen4_rel {ι : Type} [Finite ι] (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (e : ℤ)
    (hL : GoodOp L e) (a : ℤ) (n : ℕ)
    (H : HasDim k (fun u : ι → Exp6 → k => Sup (negT a) u ∧
        ∀ r α, α ∈ negT (a + e) → L u r α = 0) (fun u => u = 0) n) :
    HasDim k (GZ L a (a + e) 4) (GB L a (a + e) 4) n := by
  refine hasDim_rel _ _ _ _ (fun c u => (∀ s, RegV k (a + e) s.hasVert (c s)) ∧ Sup (negT a) u ∧
      ∃ x, RegV k a (fun _ => True) x ∧ dG c top5 = L x ∧ ∀ r α, AllNeg α → x r α = u r α)
    ⟨fun s => regV_zero _ _, sup_zero _, 0, regV_zero _ _,
      by rw [map_zero]; exact dG_zero top5, fun _ _ _ => rfl⟩ ?_ ?_ ?_ ?_ ?_ n H
  · rintro c u c' u' ⟨hc, hu, x, hx, hcx, hxu⟩ ⟨hc', hu', x', hx', hcx', hxu'⟩
    refine ⟨fun s => regV_add (hc s) (hc' s), sup_add hu hu', x + x', regV_add hx hx', ?_,
      fun r α hα => ?_⟩
    · rw [dG_add', hcx, hcx', map_add]
    · simp only [Pi.add_apply]
      rw [hxu r α hα, hxu' r α hα]
  · rintro cc c u ⟨hc, hu, x, hx, hcx, hxu⟩
    refine ⟨fun s => regV_smul cc (hc s), sup_smul cc hu, cc • x, regV_smul cc hx, ?_,
      fun r α hα => ?_⟩
    · rw [dG_smul', hcx, map_smul]
    · simp only [Pi.smul_apply]
      rw [hxu r α hα]
  · rintro u ⟨hu, hLu⟩
    have hur : RegV k a (fun _ => True) u := sup_negT_reg a u hu
    have hLr : RegV k (a + e) (fun _ => True) (L u) := hL.reg a _ u hur
    have hLneg : ∀ r α, AllNeg α → L u r α = 0 := by
      intro r α hα
      by_cases hd : expDeg α = a + e
      · exact hLu r α ((mem_negT _ _).2 ⟨hα, hd⟩)
      · by_contra hne
        exact hd ((hLr r).2.1 α hne)
    obtain ⟨c, hc, hcd⟩ := acyc (a + e) 4 (fun _ => L u)
      (fun s => regV_mono (fun b _ => simplex5_full s b) hLr)
      (fun t => (simplex_empty (by norm_num) t).elim)
      (fun s r α hα => hLneg r α hα)
    exact ⟨c, ⟨hc, fun t => ⟨u, regV_mono (fun b _ => simplex5_full t b) hur, hcd t⟩⟩,
      hc, hu, u, hur, hcd top5, fun _ _ _ => rfl⟩
  · rintro c ⟨hc, hcd⟩
    obtain ⟨h, hh, hhe⟩ := hcd top5
    have hhr : RegV k a (fun _ => True) h := regV_mono (fun _ _ => trivial) hh
    have hdneg : ∀ r α, AllNeg α → dG c top5 r α = 0 :=
      dG_neg0 c (fun s r α hα => vanish_neg (le_refl 4) s (a + e) (c s) (hc s) r α hα) top5
    obtain ⟨u, hu_def⟩ : ∃ u, u = resT (negT a) h := ⟨_, rfl⟩
    have hsup : Sup (negT a) u := by
      intro r α hne
      by_contra hα
      exact hne (by simp [hu_def, resT, hα])
    have hdiff : ∀ r α, AllNeg α → (h - u) r α = 0 := by
      intro r α hα
      simp only [Pi.sub_apply, hu_def, resT]
      split_ifs with hm
      · exact sub_self _
      · have : h r α = 0 := by
          by_contra hne
          exact hm ((mem_negT _ _).2 ⟨hα, (hhr r).2.1 α hne⟩)
        rw [this, sub_zero]
    refine ⟨u, ⟨hsup, fun r α hα => ?_⟩, hc, hsup, h, hhr, hhe, fun r α hα => ?_⟩
    · have h1 := hL.neg (h - u) hdiff r α ((mem_negT _ _).1 hα).1
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, ← hhe, hdneg r α ((mem_negT _ _).1 hα).1,
        zero_sub, neg_eq_zero] at h1
      exact h1
    · have := hdiff r α hα
      rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at this
      exact this
  · rintro c u ⟨hc, hu, x, hx, hcx, hxu⟩
    constructor
    · rintro ⟨y, hy, hyc⟩
      choose h hh hhe using hyc
      have e1 : dG c top5 = L (dG h top5) := by
        have h2 : (fun t => c t - L (h t)) = dG y := funext fun t => by rw [← hhe t]; abel
        have h3 := dG_sub c (fun t => L (h t)) top5
        rw [h2, dd_zero, dG_lin] at h3
        exact sub_eq_zero.1 h3.symm
      have hxd : x = dG h top5 := by
        have := hL.inj a (fun _ => True) (x - dG h top5)
          (regV_sub hx (regV_mono (fun _ _ => trivial) (reg_dG a h hh top5)))
          (by rw [map_sub, ← hcx, e1, sub_self])
        exact sub_eq_zero.1 this
      funext r α
      by_contra hne
      have hα := ((mem_negT _ _).1 (hu r α hne)).1
      apply hne
      rw [← hxu r α hα, hxd]
      exact dG_neg0 h (fun s r α hα => vanish_neg (le_refl 4) s a (h s) (hh s) r α hα) top5 r α hα
    · rintro rfl
      have hxneg : ∀ r α, AllNeg α → x r α = 0 := fun r α hα => hxu r α hα
      obtain ⟨h, hh, hhd⟩ := acyc a 4 (fun _ => x)
        (fun s => regV_mono (fun b _ => simplex5_full s b) hx)
        (fun t => (simplex_empty (by norm_num) t).elim)
        (fun s r α hα => hxneg r α hα)
      have hcz : ∀ t : Simplex 5, dG (fun s => c s - L (h s)) t = 0 := by
        intro t
        rw [simplex5_eq t, dG_sub, dG_lin, hhd top5, hcx, sub_self]
      obtain ⟨y, hy, hyd⟩ := acyc (a + e) 3 (fun s => c s - L (h s))
        (fun s => regV_sub (hc s) (hL.reg a _ _ (hh s))) hcz
        (fun s r α hα => vanish_neg (le_refl 4) s (a + e) _
          (regV_sub (hc s) (hL.reg a _ _ (hh s))) r α hα)
      exact ⟨y, hy, fun t => ⟨h t, hh t, by rw [hyd t]; abel⟩⟩

theorem gen_mid {ι : Type} [Finite ι] (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (e : ℤ)
    (hL : GoodOp L e) (a : ℤ) (q : ℕ) (hq1 : 1 ≤ q) (hq3 : q ≤ 3)
    (c : Simplex q → ι → Exp6 → k) (hc : GZ L a (a + e) q c) : GB L a (a + e) q c := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨hcr, hcd⟩ := hc
  choose x hx hxe using hcd
  have hxc : ∀ u : Simplex (p + 1 + 2), dG x u = 0 := by
    intro u
    apply hL.inj a u.hasVert _ (reg_dG a x hx u)
    rw [← dG_lin]
    have h2 : (fun s => L (x s)) = dG c := funext fun t => (hxe t).symm
    rw [h2, dd_zero]
  obtain ⟨z, hz, hzx⟩ := acyc a (p + 1) x hx hxc
    (fun s r α hα => vanish_neg (by omega) s a (x s) (hx s) r α hα)
  have hcz : ∀ t : Simplex (p + 2), dG (fun s => c s - L (z s)) t = 0 := by
    intro t
    rw [dG_sub, dG_lin, hzx, hxe, sub_self]
  have hczr : ∀ s, RegV k (a + e) s.hasVert (c s - L (z s)) :=
    fun s => regV_sub (hcr s) (hL.reg a _ _ (hz s))
  obtain ⟨y, hy, hyc⟩ := acyc (a + e) p (fun s => c s - L (z s)) hczr hcz
    (fun s r α hα => vanish_neg (by omega) s (a + e) _ (hczr s) r α hα)
  refine ⟨y, hy, fun t => ⟨z t, hz t, ?_⟩⟩
  rw [hyc t]
  abel

theorem gen5 {ι : Type} [Finite ι] (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (e : ℤ)
    (hL : GoodOp L e) (a : ℤ) (c : Simplex 5 → ι → Exp6 → k) (hc : GZ L a (a + e) 5 c) :
    GB L a (a + e) 5 c := by
  obtain ⟨hcr, -⟩ := hc
  have hw : Sup (negT (a + e)) (resT (negT (a + e)) (c top5)) := by
    intro r α h
    by_contra hα
    exact h (by simp [resT, hα])
  obtain ⟨u, hu, hLu⟩ := hL.surj a _ hw
  have hur : RegV k a (fun _ => True) u := sup_negT_reg a u hu
  have hx : ∀ s : Simplex 5, RegV k (a + e) s.hasVert (c s - L u) := fun s =>
    regV_sub (hcr s) (regV_mono (fun b _ => simplex5_full s b) (hL.reg a _ u hur))
  have hneg : ∀ (s : Simplex 5) r α, AllNeg α → (c s - L u) r α = 0 := by
    intro s r α hα
    rw [simplex5_eq s]
    by_cases hd : expDeg α = a + e
    · have hmem : α ∈ negT (a + e) := (mem_negT _ _).2 ⟨hα, hd⟩
      have := hLu r α hmem
      simp only [resT, if_pos hmem] at this
      simp only [Pi.sub_apply, this, sub_self]
    · have h1 : c top5 r α = 0 := by
        by_contra h
        exact hd ((hcr top5 r).2.1 α h)
      have h2 : L u r α = 0 := by
        by_contra h
        exact hd ((hL.reg a _ u hur r).2.1 α h)
      simp [h1, h2]
  obtain ⟨y, hy, hyx⟩ := acyc (a + e) 4 (fun s => c s - L u) hx
    (fun t => (simplex_empty (by norm_num) t).elim) hneg
  exact ⟨y, hy, fun t => ⟨u, regV_mono (fun b _ => simplex5_full t b) hur, by rw [hyx t]; abel⟩⟩

theorem gen_high {ι : Type} (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (a b : ℤ) (q : ℕ)
    (hq : 6 ≤ q) (c : Simplex q → ι → Exp6 → k) : GB L a b q c := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  exact ⟨0, fun _ => regV_zero b _, fun t => (simplex_empty hq t).elim⟩

theorem generic {ι : Type} [Fintype ι] (L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (e : ℤ)
    (hL : GoodOp L e) (a : ℤ) (q : ℕ) :
    HasDim k (GZ L a (a + e) q) (GB L a (a + e) q) (gdim ι a (a + e) q) := by
  rcases Nat.lt_or_ge q 6 with hq | hq
  · interval_cases q
    · have hg : gdim ι a (a + e) 0 = Fintype.card ι * (polyT (a + e)).card
          - Fintype.card ι * (polyT a).card := by simp [gdim]
      rw [hg]
      apply gen0_rel L e hL a
      apply hasDim_coker (polyT a) (polyT (a + e)) L
      · intro u hu
        exact (sup_polyT_iff (a + e) (L u)).2 (hL.reg a _ u ((sup_polyT_iff a u).1 hu))
      · intro u hu h0
        exact hL.inj a _ u ((sup_polyT_iff a u).1 hu) h0
    · have hg : gdim ι a (a + e) 1 = 0 := by simp [gdim]
      rw [hg]
      exact hasDim_zero _ _ (gen_mid L e hL a 1 le_rfl (by norm_num))
    · have hg : gdim ι a (a + e) 2 = 0 := by simp [gdim]
      rw [hg]
      exact hasDim_zero _ _ (gen_mid L e hL a 2 (by norm_num) (by norm_num))
    · have hg : gdim ι a (a + e) 3 = 0 := by simp [gdim]
      rw [hg]
      exact hasDim_zero _ _ (gen_mid L e hL a 3 (by norm_num) le_rfl)
    · have hg : gdim ι a (a + e) 4 = Fintype.card ι * (negT a).card
          - Fintype.card ι * (negT (a + e)).card := by simp [gdim]
      rw [hg]
      apply gen4_rel L e hL a
      exact hasDim_ker (negT a) (negT (a + e)) L (hL.surj a)
    · have hg : gdim ι a (a + e) 5 = 0 := by simp [gdim]
      rw [hg]
      exact hasDim_zero _ _ (gen5 L e hL a)
  · have hg : gdim ι a (a + e) q = 0 := by
      simp only [gdim]
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hg]
    exact hasDim_zero _ _ (fun c _ => gen_high L a (a + e) q hq c)

/-! From the three sheaves to the generic computation -/

theorem transfer {ι : Type} (Sec : ∀ q : ℕ, Simplex q → (ι → Exp6 → k) → Prop) (m a b : ℤ)
    (hma : a = m - 2) (ψ L : (ι → Exp6 → k) →ₗ[k] (ι → Exp6 → k)) (σ : k) (hσ : σ * σ = 1)
    (hSec : ∀ q (s : Simplex q) v, Sec q s v ↔ ∃ w, RegV k b s.hasVert w ∧ v = ψ w)
    (hψinj : ∀ P w, RegV k b P w → ψ w = 0 → w = 0)
    (hL : ∀ P h, RegV k a P h → RegV k b P (L h))
    (hQ : ∀ h, opQ k ι h = ψ (L (σ • h)))
    (q n : ℕ) (H : HasDim k (GZ L a b q) (GB L a b q) n) :
    HasDim k (AZ Sec m q) (AB Sec m q) n := by
  subst hma
  have hrel : ∀ {q' : ℕ} (t : Simplex q') (f g : ι → Exp6 → k),
      (∀ r, IsOGRel k m t (f r) (g r)) ↔
        ∃ h, RegV k (m - 2) t.hasVert h ∧ f - g = opQ k ι h := by
    intro q' t f g
    constructor
    · intro H'
      have H'' : ∀ r, ∃ h : Exp6 → k, IsOP5 k (m - 2) t h ∧
          ∀ α, f r α - g r α = mulQ h α := H'
      choose h hh he using H''
      exact ⟨h, hh, funext fun r => funext fun α => he r α⟩
    · rintro ⟨h, hh, he⟩ r
      exact ⟨h r, hh r, fun α => congrFun (congrFun he r) α⟩
  have hdown : ∀ (P : Fin 6 → Prop) f h, RegV k b P f → RegV k (m - 2) P h →
      ψ f = opQ k ι h → f = L (σ • h) := by
    intro P f h hf hh he
    have h1 : ψ (f - L (σ • h)) = 0 := by
      rw [map_sub, he, hQ, sub_self]
    exact sub_eq_zero.1 (hψinj P _ (regV_sub hf (hL P _ (regV_smul σ hh))) h1)
  have hup : ∀ h, ψ (L h) = opQ k ι (σ • h) := by
    intro h
    rw [hQ, smul_smul, hσ, one_smul]
  have hdG : ∀ {q' : ℕ} (x : Simplex q' → ι → Exp6 → k) (t : Simplex (q' + 1)),
      dG (fun s => ψ (x s)) t = ψ (dG x t) := fun x t => dG_lin ψ x t
  refine hasDim_rel _ _ _ _
    (fun z x => (∀ s, RegV k b s.hasVert (x s)) ∧ z = fun s => ψ (x s))
    ⟨fun s => regV_zero b _, by funext s; simp⟩ ?_ ?_ ?_ ?_ ?_ n H
  · rintro z x z' x' ⟨hx, rfl⟩ ⟨hx', rfl⟩
    exact ⟨fun s => regV_add (hx s) (hx' s), by funext s; simp⟩
  · rintro c z x ⟨hx, rfl⟩
    exact ⟨fun s => regV_smul c (hx s), by funext s; simp⟩
  · rintro x ⟨hx, hxc⟩
    refine ⟨fun s => ψ (x s), ⟨fun s => (hSec q s _).2 ⟨x s, hx s, rfl⟩, fun t => ?_⟩, hx, rfl⟩
    obtain ⟨h, hh, he⟩ := hxc t
    exact (hrel t _ 0).2 ⟨σ • h, regV_smul σ hh, by rw [sub_zero, hdG, he, hup]⟩
  · rintro z ⟨hz, hzc⟩
    have : ∀ s, ∃ w, RegV k b s.hasVert w ∧ z s = ψ w := fun s => (hSec q s (z s)).1 (hz s)
    choose x hx hxz using this
    have hzx : z = fun s => ψ (x s) := funext hxz
    refine ⟨x, ⟨hx, fun t => ?_⟩, hx, hzx⟩
    obtain ⟨h, hh, he⟩ := (hrel t _ 0).1 (hzc t)
    refine ⟨σ • h, regV_smul σ hh, hdown t.hasVert _ h (reg_dG b x hx t) hh ?_⟩
    rw [← hdG, ← hzx, ← he, sub_zero]
  · rintro z x ⟨hx, rfl⟩
    cases q with
    | zero =>
      constructor
      · intro hB
        have hB' : ∀ s : Simplex 0, ∀ r, IsOGRel k m s (ψ (x s) r) (fun _ => 0) := hB
        intro s
        obtain ⟨h, hh, he⟩ := (hrel s _ 0).1 (hB' s)
        exact ⟨σ • h, regV_smul σ hh, hdown s.hasVert _ h (hx s) hh (by rw [← he, sub_zero])⟩
      · intro hD
        have hD' : ∀ s : Simplex 0, ∃ h, RegV k (m - 2) s.hasVert h ∧ x s = L h := hD
        intro s
        obtain ⟨h, hh, he⟩ := hD' s
        exact (hrel s _ 0).2 ⟨σ • h, regV_smul σ hh, by
          show ψ (x s) - 0 = opQ k ι (σ • h)
          rw [sub_zero, he, hup]⟩
    | succ p =>
      constructor
      · rintro ⟨bb, hbb, hbc⟩
        have : ∀ s, ∃ w, RegV k b s.hasVert w ∧ bb s = ψ w :=
          fun s => (hSec p s (bb s)).1 (hbb s)
        choose y hy hyb using this
        have hby : bb = fun s => ψ (y s) := funext hyb
        refine ⟨y, hy, fun t => ?_⟩
        obtain ⟨h, hh, he⟩ := (hrel t _ _).1 (hbc t)
        refine ⟨σ • h, regV_smul σ hh,
          hdown t.hasVert _ h (regV_sub (hx t) (reg_dG b y hy t)) hh ?_⟩
        rw [map_sub, ← hdG, ← hby, ← he]
      · rintro ⟨y, hy, hyc⟩
        refine ⟨fun s => ψ (y s), fun s => (hSec p s _).2 ⟨y s, hy s, rfl⟩, fun t => ?_⟩
        obtain ⟨h, hh, he⟩ := hyc t
        refine (hrel t _ _).2 ⟨σ • h, regV_smul σ hh, ?_⟩
        show ψ (x t) - dG (fun s => ψ (y s)) t = opQ k ι (σ • h)
        rw [hdG, ← map_sub, he, hup]

theorem hSecO (d : ℤ) (q : ℕ) (s : Simplex q) (v : Fin 1 → Exp6 → k) :
    SecO k d q s v ↔
      ∃ w, RegV k d s.hasVert w ∧ v = (LinearMap.id : (Fin 1 → Exp6 → k) →ₗ[k] _) w :=
  ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, hw, he⟩ => he ▸ hw⟩

theorem hSecS (d : ℤ) (q : ℕ) (s : Simplex q) (v : Fin 4 → Exp6 → k) :
    SecS k d q s v ↔ ∃ w, RegV k (d - 1) s.hasVert w ∧ v = opMt k w := by
  constructor
  · rintro ⟨hv, hrel⟩
    simp only [IsOGRel] at hrel
    choose h hh hhe using hrel
    have hreg : RegV k (d - 1) s.hasVert h := by
      intro r
      have := hh r
      rwa [show d + 1 - 2 = d - 1 by ring] at this
    have e1 : opM k v = opQ k (Fin 4) h := by
      funext r α
      show matM v r α = mulQ (h r) α
      simpa using hhe r α
    refine ⟨-h, regV_neg hreg, ?_⟩
    have e2 : opM k (v + opMt k h) = 0 := by
      rw [map_add, e1, MMt]
      abel
    have hreg2 : RegV k d s.hasVert (v + opMt k h) := by
      refine regV_add hv ?_
      have := regMt (d - 1) _ h hreg
      rwa [show d - 1 + 1 = d by ring] at this
    have := injM d _ _ hreg2 e2
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left this
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, fun r => ⟨-(w r), ?_, fun α => ?_⟩⟩
    · have := regMt (d - 1) _ w hw
      rwa [show d - 1 + 1 = d by ring] at this
    · have := reg_neg (hw r)
      rwa [show d + 1 - 2 = d - 1 by ring]
    · have h1 : matM (opMt k w) r α = -mulQ (w r) α := congrFun (congrFun (MMt w) r) α
      rw [h1]
      simp only [mulQ, Pi.neg_apply]
      ring

theorem hSecE (d : ℤ) (q : ℕ) (s : Simplex q) (v : Fin 4 → Exp6 → k) :
    SecE k d q s v ↔ ∃ w, RegV k d s.hasVert w ∧ v = opM k w := by
  constructor
  · rintro ⟨hv, hrel⟩
    simp only [IsOGRel] at hrel
    choose h hh hhe using hrel
    have hreg : RegV k d s.hasVert h := by
      intro r
      have := hh r
      rwa [show d + 2 - 2 = d by ring] at this
    have e1 : opMt k v = opQ k (Fin 4) h := by
      funext r α
      show matMtilde v r α = mulQ (h r) α
      simpa using hhe r α
    refine ⟨-h, regV_neg hreg, ?_⟩
    have e2 : opMt k (v + opM k h) = 0 := by
      rw [map_add, e1, MtM]
      abel
    have hreg2 : RegV k (d + 1) s.hasVert (v + opM k h) := by
      refine regV_add hv ?_
      exact regM d _ h hreg
    have := injMt (d + 1) _ _ hreg2 e2
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left this
  · rintro ⟨w, hw, rfl⟩
    refine ⟨regM d _ w hw, fun r => ⟨-(w r), ?_, fun α => ?_⟩⟩
    · have := reg_neg (hw r)
      rwa [show d + 2 - 2 = d by ring]
    · have h1 : matMtilde (opM k w) r α = -mulQ (w r) α := congrFun (congrFun (MtM w) r) α
      rw [h1]
      simp only [mulQ, Pi.neg_apply]
      ring

theorem cocS (d : ℤ) (q : ℕ) (c : Simplex q → Fin 4 → Exp6 → k) :
    IsSubCocycle k d q c ↔ AZ (SecS k d) d q c := by
  unfold IsSubCocycle AZ SecS
  simp only [cech4_eq]

theorem cobS (d : ℤ) : ∀ (q : ℕ) (c : Simplex q → Fin 4 → Exp6 → k),
    IsSubCoboundary k d q c ↔ AB (SecS k d) d q c
  | 0, _ => Iff.rfl
  | _ + 1, _ => by simp only [IsSubCoboundary, AB, SecS, cech4_eq]

theorem cocE (d : ℤ) (q : ℕ) (c : Simplex q → Fin 4 → Exp6 → k) :
    IsQuotCocycle k d q c ↔ AZ (SecE k d) (d + 1) q c := by
  unfold IsQuotCocycle AZ SecE
  simp only [cech4_eq]

theorem cobE (d : ℤ) : ∀ (q : ℕ) (c : Simplex q → Fin 4 → Exp6 → k),
    IsQuotCoboundary k d q c ↔ AB (SecE k d) (d + 1) q c
  | 0, _ => Iff.rfl
  | _ + 1, _ => by simp only [IsQuotCoboundary, AB, SecE, cech4_eq]

/-! Dimensions -/

theorem binom_eq : ∀ n m : ℕ, binom n m = Nat.choose n m
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, m + 1 => by
    simp only [binom, Nat.choose_succ_succ, binom_eq n m, binom_eq n (m + 1)]

theorem dimO_eq (i : ℕ) (d : ℤ) : gdim (Fin 1) (d - 2) d i = dimO i d := by
  unfold gdim dimO
  simp only [Fintype.card_fin, one_mul, card_polyT, card_negT, binom_eq,
    show -(d - 2) - 1 = -d + 1 by ring]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl]
    by_cases hd : 0 ≤ d
    · rw [if_pos (show 0 = 0 ∧ 0 ≤ d by omega), if_pos hd]
      by_cases hd2 : 0 ≤ d - 2
      · rw [if_pos hd2, show (d - 2).toNat + 5 = d.toNat + 3 by omega]
      · rw [if_neg hd2, Nat.choose_eq_zero_of_lt (show d.toNat + 3 < 5 by omega)]
    · rw [if_neg (show ¬(0 = 0 ∧ 0 ≤ d) by omega), if_neg hd, if_neg (show ¬(0 ≤ d - 2) by omega),
        if_neg (show ¬((0 : ℕ) = 4 ∧ d ≤ -4) by omega)]
  · rw [if_neg h0, if_neg (show ¬(i = 0 ∧ 0 ≤ d) by omega)]
    by_cases h4 : i = 4
    · subst h4
      rw [if_pos rfl]
      by_cases hd : d ≤ -4
      · rw [if_pos (show 4 = 4 ∧ d ≤ -4 by omega)]
      · rw [if_neg (show ¬((4 : ℕ) = 4 ∧ d ≤ -4) by omega),
          Nat.choose_eq_zero_of_lt (show (-d + 1).toNat < 5 by omega),
          Nat.choose_eq_zero_of_lt (show (-d - 1).toNat < 5 by omega)]
    · rw [if_neg h4, if_neg (show ¬(i = 4 ∧ d ≤ -4) by omega)]

theorem dimS_eq (i : ℕ) (d : ℤ) : gdim (Fin 4) (d - 2) (d - 1) i = dimS i d := by
  unfold gdim dimS
  simp only [Fintype.card_fin, card_polyT, card_negT, binom_eq,
    show -(d - 2) - 1 = -d + 1 by ring, show -(d - 1) - 1 = -d by ring]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl]
    by_cases hd : 1 ≤ d
    · rw [if_pos (show 0 = 0 ∧ 1 ≤ d by omega), if_pos (show 0 ≤ d - 1 by omega),
        show (d - 1).toNat + 5 = d.toNat + 3 + 1 by omega]
      have hP : Nat.choose (d.toNat + 3 + 1) 5 =
          Nat.choose (d.toNat + 3) 4 + Nat.choose (d.toNat + 3) 5 := Nat.choose_succ_succ _ _
      have hB : (if 0 ≤ d - 2 then Nat.choose ((d - 2).toNat + 5) 5 else 0) =
          Nat.choose (d.toNat + 3) 5 := by
        split_ifs with hd2
        · rw [show (d - 2).toNat + 5 = d.toNat + 3 by omega]
        · rw [Nat.choose_eq_zero_of_lt (show d.toNat + 3 < 5 by omega)]
      rw [hB]
      omega
    · rw [if_neg (show ¬(0 = 0 ∧ 1 ≤ d) by omega), if_neg (show ¬(0 ≤ d - 1) by omega),
        if_neg (show ¬(0 ≤ d - 2) by omega), if_neg (show ¬((0 : ℕ) = 4 ∧ d ≤ -4) by omega)]
  · rw [if_neg h0, if_neg (show ¬(i = 0 ∧ 1 ≤ d) by omega)]
    by_cases h4 : i = 4
    · subst h4
      rw [if_pos rfl]
      by_cases hd : d ≤ -4
      · rw [if_pos (show 4 = 4 ∧ d ≤ -4 by omega), show (-d + 1).toNat = (-d).toNat + 1 by omega]
        have hP : Nat.choose ((-d).toNat + 1) 5 =
            Nat.choose (-d).toNat 4 + Nat.choose (-d).toNat 5 := Nat.choose_succ_succ _ _
        omega
      · rw [if_neg (show ¬((4 : ℕ) = 4 ∧ d ≤ -4) by omega),
          Nat.choose_eq_zero_of_lt (show (-d + 1).toNat < 5 by omega),
          Nat.choose_eq_zero_of_lt (show (-d).toNat < 5 by omega)]
    · rw [if_neg h4, if_neg (show ¬(i = 4 ∧ d ≤ -4) by omega)]

theorem dimE_eq (i : ℕ) (d : ℤ) : gdim (Fin 4) (d - 1) d i = dimE i d := by
  unfold gdim dimE
  simp only [Fintype.card_fin, card_polyT, card_negT, binom_eq,
    show -(d - 1) - 1 = -d by ring]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl]
    by_cases hd : 0 ≤ d
    · rw [if_pos (show 0 = 0 ∧ 0 ≤ d by omega), if_pos hd,
        show d.toNat + 5 = d.toNat + 4 + 1 by omega]
      have hP : Nat.choose (d.toNat + 4 + 1) 5 =
          Nat.choose (d.toNat + 4) 4 + Nat.choose (d.toNat + 4) 5 := Nat.choose_succ_succ _ _
      have hB : (if 0 ≤ d - 1 then Nat.choose ((d - 1).toNat + 5) 5 else 0) =
          Nat.choose (d.toNat + 4) 5 := by
        split_ifs with hd1
        · rw [show (d - 1).toNat + 5 = d.toNat + 4 by omega]
        · rw [Nat.choose_eq_zero_of_lt (show d.toNat + 4 < 5 by omega)]
      rw [hB]
      omega
    · rw [if_neg (show ¬(0 = 0 ∧ 0 ≤ d) by omega), if_neg hd,
        if_neg (show ¬(0 ≤ d - 1) by omega), if_neg (show ¬((0 : ℕ) = 4 ∧ d ≤ -5) by omega)]
  · rw [if_neg h0, if_neg (show ¬(i = 0 ∧ 0 ≤ d) by omega)]
    by_cases h4 : i = 4
    · subst h4
      rw [if_pos rfl]
      by_cases hd : d ≤ -5
      · rw [if_pos (show 4 = 4 ∧ d ≤ -5 by omega), show (-d).toNat = (-d - 1).toNat + 1 by omega]
        have hP : Nat.choose ((-d - 1).toNat + 1) 5 =
            Nat.choose (-d - 1).toNat 4 + Nat.choose (-d - 1).toNat 5 := Nat.choose_succ_succ _ _
        omega
      · rw [if_neg (show ¬((4 : ℕ) = 4 ∧ d ≤ -5) by omega),
          Nat.choose_eq_zero_of_lt (show (-d).toNat < 5 by omega),
          Nat.choose_eq_zero_of_lt (show (-d - 1).toNat < 5 by omega)]
    · rw [if_neg h4, if_neg (show ¬(i = 4 ∧ d ≤ -5) by omega)]

/-! Assembly -/

theorem finSum_eq : ∀ {n : ℕ} (f : Fin n → k), finSum f = ∑ j, f j
  | 0, _ => by simp [finSum]
  | _ + 1, f => by
    rw [Fin.sum_univ_succ, ← finSum_eq (fun j => f j.succ)]
    rfl

theorem hc1 {q : ℕ} {Z B : (Simplex q → Exp6 → k) → Prop} {n : ℕ} (H : HasDim k Z B n) :
    HasCohomDim1 k Z B n := by
  obtain ⟨e, he, hind, hspan⟩ := H
  have key : ∀ a : Fin n → k,
      (fun s α => finSum (fun j => a j * e j s α)) = ∑ j, a j • e j := by
    intro a
    funext s α
    simp [finSum_eq, Finset.sum_apply]
  refine ⟨e, he, fun a ha => hind a (by rw [← key]; exact ha), fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := hspan z hz
  refine ⟨a, ?_⟩
  have key2 : (fun s α => z s α - finSum (fun j => a j * e j s α)) = z - ∑ j, a j • e j := by
    funext s α
    simp [finSum_eq, Finset.sum_apply]
  rw [key2]
  exact ha

theorem hc4 {q : ℕ} {Z B : (Simplex q → Fin 4 → Exp6 → k) → Prop} {n : ℕ}
    (H : HasDim k Z B n) : HasCohomDim4 k Z B n := by
  obtain ⟨e, he, hind, hspan⟩ := H
  have key : ∀ a : Fin n → k,
      (fun s r α => finSum (fun j => a j * e j s r α)) = ∑ j, a j • e j := by
    intro a
    funext s r α
    simp [finSum_eq, Finset.sum_apply]
  refine ⟨e, he, fun a ha => hind a (by rw [← key]; exact ha), fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := hspan z hz
  refine ⟨a, ?_⟩
  have key2 : (fun s r α => z s r α - finSum (fun j => a j * e j s r α)) =
      z - ∑ j, a j • e j := by
    funext s r α
    simp [finSum_eq, Finset.sum_apply]
  rw [key2]
  exact ha

theorem dG_lift1 {q : ℕ} (c : Simplex q → Exp6 → k) (t : Simplex (q + 1)) (r : Fin 1) :
    dG (lift1 c) t r = cechDiff1 c t := by
  rw [cech1_eq, dG_apply]
  rfl

theorem mainO (k : Type) [Field k] (i : ℕ) (d : ℤ) :
    HasCohomDim1 k (IsOGCocycle k d i) (IsOGCoboundary k d i) (dimO i d) := by
  have h1 := generic (opQ k (Fin 1)) 2 (goodQ (Fin 1)) (d - 2) i
  rw [show d - 2 + 2 = d by ring] at h1
  have h2 := transfer (SecO k d) d (d - 2) d rfl LinearMap.id (opQ k (Fin 1)) 1 (by norm_num)
    (hSecO d) (fun _ _ _ h => h)
    (fun P h hh => by
      have := regQ (d - 2) P h hh
      rwa [show d - 2 + 2 = d by ring] at this)
    (fun h => by simp) i _ h1
  rw [dimO_eq] at h2
  apply hc1
  refine hasDim_rel _ _ _ _ (fun c w => w = lift1 c) (by funext s r; rfl) ?_ ?_ ?_ ?_ ?_ _ h2
  · rintro z x z' x' rfl rfl
    funext s r
    rfl
  · rintro c z x rfl
    funext s r
    rfl
  · intro w hw
    refine ⟨fun s => w s 0, ⟨fun s => hw.1 s 0, fun t => ?_⟩, ?_⟩
    · rw [cech1_eq, ← dG_apply]
      exact hw.2 t 0
    · funext s r
      rw [Subsingleton.elim r 0]
      rfl
  · intro c hc
    refine ⟨lift1 c, ⟨fun s _ => hc.1 s, fun t r => ?_⟩, rfl⟩
    rw [dG_lift1]
    exact hc.2 t
  · rintro c w rfl
    cases i with
    | zero =>
      constructor
      · intro h s _
        exact h s
      · intro h s
        exact h s 0
    | succ p =>
      constructor
      · rintro ⟨b, hb, hcb⟩
        refine ⟨lift1 b, fun s _ => hb s, fun t r => ?_⟩
        rw [dG_lift1]
        exact hcb t
      · rintro ⟨b, hb, hcb⟩
        refine ⟨fun s => b s 0, fun s => hb s 0, fun t => ?_⟩
        rw [cech1_eq, ← dG_apply]
        exact hcb t 0

theorem mainS (k : Type) [Field k] (i : ℕ) (d : ℤ) :
    HasCohomDim4 k (IsSubCocycle k d i) (IsSubCoboundary k d i) (dimS i d) := by
  have h1 := generic (opM k) 1 goodM (d - 2) i
  rw [show d - 2 + 1 = d - 1 by ring] at h1
  have h2 := transfer (SecS k d) d (d - 2) (d - 1) rfl (opMt k) (opM k) (-1) (by norm_num)
    (hSecS d) (fun P w hw h => injMt (d - 1) P w hw h)
    (fun P h hh => by
      have := regM (d - 2) P h hh
      rwa [show d - 2 + 1 = d - 1 by ring] at this)
    (fun h => by rw [map_smul, map_smul, MtM]; simp) i _ h1
  rw [dimS_eq] at h2
  apply hc4
  exact hasDim_congr (fun c => (cocS d i c).symm) (fun c => (cobS d i c).symm) h2

theorem mainE (k : Type) [Field k] (i : ℕ) (d : ℤ) :
    HasCohomDim4 k (IsQuotCocycle k d i) (IsQuotCoboundary k d i) (dimE i d) := by
  have h1 := generic (opMt k) 1 goodMt (d - 1) i
  rw [show d - 1 + 1 = d by ring] at h1
  have h2 := transfer (SecE k d) (d + 1) (d - 1) d (by ring) (opM k) (opMt k) (-1)
    (by norm_num) (hSecE d) (fun P w hw h => injM d P w hw h)
    (fun P h hh => by
      have := regMt (d - 1) P h hh
      rwa [show d - 1 + 1 = d by ring] at this)
    (fun h => by rw [map_smul, map_smul, MMt]; simp) i _ h1
  rw [dimE_eq] at h2
  apply hc4
  exact hasDim_congr (fun c => (cocE d i c).symm) (fun c => (cobE d i c).symm) h2

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_381668.main := by
  intro k _ _ i d
  exact ⟨Sol.mainO k i d, Sol.mainS k i d, Sol.mainE k i d⟩
