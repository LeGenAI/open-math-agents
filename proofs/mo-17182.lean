import OMAStatements.S_mo_17182
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

namespace Sol

open OMA.S_mo_17182

/-! The ring structure of the base field -/

theorem k_mul_zero (K : FieldCharNe23) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

instance kRing (K : FieldCharNe23) : CommRing K.carrier where
  add := K.add
  add_assoc := K.add_assoc
  zero := K.zero
  zero_add := K.zero_add
  add_zero := fun a => by
    show K.add a K.zero = a
    rw [K.add_comm]
    exact K.zero_add a
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  neg := K.neg
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
  neg_add_cancel := K.add_left_neg
  add_comm := K.add_comm
  mul := K.mul
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul := fun a => by
    show K.mul K.zero a = K.zero
    rw [K.mul_comm]
    exact k_mul_zero K a
  mul_zero := k_mul_zero K
  mul_assoc := K.mul_assoc
  one := K.one
  one_mul := K.one_mul
  mul_one := fun a => by
    show K.mul a K.one = a
    rw [K.mul_comm]
    exact K.one_mul a
  mul_comm := K.mul_comm

instance kNontriv (K : FieldCharNe23) : Nontrivial K.carrier := ⟨⟨K.zero, K.one, K.zero_ne_one⟩⟩

theorem kadd (K : FieldCharNe23) (a b : K.carrier) : K.add a b = a + b := rfl
theorem kmul (K : FieldCharNe23) (a b : K.carrier) : K.mul a b = a * b := rfl
theorem kneg (K : FieldCharNe23) (a : K.carrier) : K.neg a = -a := rfl
theorem kzero (K : FieldCharNe23) : K.zero = 0 := rfl

def khalf (K : FieldCharNe23) : K.carrier := K.inv (K.add K.one K.one)
def kthird (K : FieldCharNe23) : K.carrier := K.inv (K.add (K.add K.one K.one) K.one)

theorem khalf_spec (K : FieldCharNe23) : (1 + 1) * khalf K = 1 :=
  K.mul_inv_cancel _ K.two_ne_zero

theorem kthird_spec (K : FieldCharNe23) : (1 + 1 + 1) * kthird K = 1 :=
  K.mul_inv_cancel _ K.three_ne_zero

theorem c2z (K : FieldCharNe23) (a : K.carrier) (h : (1 + 1) * a = 0) : a = 0 := by
  linear_combination khalf K * h - a * khalf_spec K

theorem vadd_apply (K : FieldCharNe23) {n : Nat} (u v : Vec K n) (i : Fin n) :
    vecAdd K u v i = u i + v i := rfl

theorem vsmul_apply (K : FieldCharNe23) {n : Nat} (c : K.carrier) (u : Vec K n) (i : Fin n) :
    vecSmul K c u i = c * u i := rfl

/-! Part 1: a field of characteristic not 2 or 3 -/

def ratK : FieldCharNe23 where
  carrier := ℚ
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a⁻¹
  decEq := inferInstance
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_comm := fun a b => add_comm a b
  add_left_neg := fun a => neg_add_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_comm := fun a b => mul_comm a b
  left_distrib := fun a b c => mul_add a b c
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun a ha => mul_inv_cancel₀ ha
  two_ne_zero := by norm_num
  three_ne_zero := by norm_num

/-! Part 2: symplectic splittings -/

section Split

variable {K : FieldCharNe23} {n : Nat}

theorem bl_addl (B : BilinForm K n) (u1 u2 v : Vec K n) :
    B.eval (vecAdd K u1 u2) v = B.eval u1 v + B.eval u2 v := B.add_left u1 u2 v

theorem bl_smull (B : BilinForm K n) (c : K.carrier) (u v : Vec K n) :
    B.eval (vecSmul K c u) v = c * B.eval u v := B.smul_left c u v

theorem bl_addr (B : BilinForm K n) (u v1 v2 : Vec K n) :
    B.eval u (vecAdd K v1 v2) = B.eval u v1 + B.eval u v2 := B.add_right u v1 v2

theorem bl_smulr (B : BilinForm K n) (c : K.carrier) (u v : Vec K n) :
    B.eval u (vecSmul K c v) = c * B.eval u v := B.smul_right c u v

theorem sym_anti (S : SymplecticSpace K n) (u v : Vec K n) :
    S.form.eval v u = -(S.form.eval u v) := by
  have h := S.alt (vecAdd K u v)
  rw [bl_addl, bl_addr, bl_addr, S.alt u, S.alt v] at h
  have h' : (0 + S.form.eval u v) + (S.form.eval v u + 0) = 0 := h
  linear_combination h'

theorem linMap_ext {m k : Nat} {f g : LinMap K m k} (h : ∀ u, f.toFun u = g.toFun u) :
    f = g := by
  rcases f with ⟨f, _, _⟩
  rcases g with ⟨g, _, _⟩
  have e : f = g := funext h
  subst e
  rfl

theorem alt_ext {A B : Alt2Form K n} (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) :
    A = B := by
  rcases A with ⟨⟨a, _, _, _, _⟩, _⟩
  rcases B with ⟨⟨b, _, _, _, _⟩, _⟩
  have e : a = b := funext fun u => funext fun v => h u v
  subst e
  rfl

theorem sym2_ext {A B : Sym2Form K n} (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) :
    A = B := by
  rcases A with ⟨⟨a, _, _, _, _⟩, _⟩
  rcases B with ⟨⟨b, _, _, _, _⟩, _⟩
  have e : a = b := funext fun u => funext fun v => h u v
  subst e
  rfl

theorem sym3_ext {A B : Sym3Form K n} (h : ∀ u v w, A.eval u v w = B.eval u v w) : A = B := by
  rcases A with ⟨a, _, _, _, _⟩
  rcases B with ⟨b, _, _, _, _⟩
  have e : a = b := funext fun u => funext fun v => funext fun w => h u v w
  subst e
  rfl

/-- The vector `σ`-dual to the functional `w ↦ C(w, v)`. -/
def lobFun (S : SymplecticSpace K n) (C : BilinForm K n) (v : Vec K n) : Vec K n :=
  S.sharp (fun w => C.eval w v)

theorem lob_spec (S : SymplecticSpace K n) (C : BilinForm K n) (u v : Vec K n) :
    S.form.eval u (lobFun S C v) = C.eval u v :=
  S.form_sharp (fun w => C.eval w v) (fun a b => C.add_left a b v)
    (fun c a => C.smul_left c a v) u

def linOfBilin (S : SymplecticSpace K n) (C : BilinForm K n) : LinMap K n n where
  toFun := lobFun S C
  map_add := fun v1 v2 => S.sharp_unique _ _ (fun u => by
    rw [lob_spec, bl_addr, bl_addr, lob_spec, lob_spec])
  map_smul := fun c v => S.sharp_unique _ _ (fun u => by
    rw [lob_spec, bl_smulr, bl_smulr, lob_spec])

def bsumEval (A B : BilinForm K n) (u v : Vec K n) : K.carrier := A.eval u v + B.eval u v

def bsum (A B : BilinForm K n) : BilinForm K n where
  eval := bsumEval A B
  add_left := fun u1 u2 v => by simp only [bsumEval, bl_addl, kadd] <;> ring
  smul_left := fun c u v => by simp only [bsumEval, bl_smull, kmul] <;> ring
  add_right := fun u v1 v2 => by simp only [bsumEval, bl_addr, kadd] <;> ring
  smul_right := fun c u v => by simp only [bsumEval, bl_smulr, kmul] <;> ring

def altEval (S : SymplecticSpace K n) (f : LinMap K n n) (u v : Vec K n) : K.carrier :=
  khalf K * (S.form.eval u (f.toFun v) - S.form.eval v (f.toFun u))

def symEval (S : SymplecticSpace K n) (f : LinMap K n n) (u v : Vec K n) : K.carrier :=
  khalf K * (S.form.eval u (f.toFun v) + S.form.eval v (f.toFun u))

def toAltF (S : SymplecticSpace K n) (f : LinMap K n n) : Alt2Form K n where
  toBilin :=
    { eval := altEval S f
      add_left := fun u1 u2 v => by
        simp only [altEval, bl_addl, bl_addr, f.map_add, kadd] <;> ring
      smul_left := fun c u v => by
        simp only [altEval, bl_smull, bl_smulr, f.map_smul, kmul] <;> ring
      add_right := fun u v1 v2 => by
        simp only [altEval, bl_addl, bl_addr, f.map_add, kadd] <;> ring
      smul_right := fun c u v => by
        simp only [altEval, bl_smull, bl_smulr, f.map_smul, kmul] <;> ring }
  isAlt := fun u v => by simp only [altEval, kneg] <;> ring

def toSymF (S : SymplecticSpace K n) (f : LinMap K n n) : Sym2Form K n where
  toBilin :=
    { eval := symEval S f
      add_left := fun u1 u2 v => by
        simp only [symEval, bl_addl, bl_addr, f.map_add, kadd] <;> ring
      smul_left := fun c u v => by
        simp only [symEval, bl_smull, bl_smulr, f.map_smul, kmul] <;> ring
      add_right := fun u v1 v2 => by
        simp only [symEval, bl_addl, bl_addr, f.map_add, kadd] <;> ring
      smul_right := fun c u v => by
        simp only [symEval, bl_smull, bl_smulr, f.map_smul, kmul] <;> ring }
  isSym := fun u v => by simp only [symEval] <;> ring

theorem end_split (S : SymplecticSpace K n) : HasSymplecticEndSplitting K n S := by
  refine ⟨toAltF S, toSymF S, fun A B => linOfBilin S (bsum A.toBilin B.toBilin),
    fun f => ?_, fun A B => ?_, fun A B => ?_, fun u v => ?_, ?_⟩
  · apply linMap_ext
    intro v
    apply S.sharp_unique
    intro u
    show S.form.eval u (lobFun S (bsum (toAltF S f).toBilin (toSymF S f).toBilin) v) =
      S.form.eval u (f.toFun v)
    rw [lob_spec]
    show altEval S f u v + symEval S f u v = S.form.eval u (f.toFun v)
    simp only [altEval, symEval]
    linear_combination S.form.eval u (f.toFun v) * khalf_spec K
  · apply alt_ext
    intro u v
    show khalf K * (S.form.eval u (lobFun S (bsum A.toBilin B.toBilin) v) -
      S.form.eval v (lobFun S (bsum A.toBilin B.toBilin) u)) = A.toBilin.eval u v
    rw [lob_spec, lob_spec]
    show khalf K * ((A.toBilin.eval u v + B.toBilin.eval u v) -
      (A.toBilin.eval v u + B.toBilin.eval v u)) = A.toBilin.eval u v
    rw [A.isAlt v u, B.isSym v u]
    simp only [kneg]
    linear_combination A.toBilin.eval u v * khalf_spec K
  · apply sym2_ext
    intro u v
    show khalf K * (S.form.eval u (lobFun S (bsum A.toBilin B.toBilin) v) +
      S.form.eval v (lobFun S (bsum A.toBilin B.toBilin) u)) = B.toBilin.eval u v
    rw [lob_spec, lob_spec]
    show khalf K * ((A.toBilin.eval u v + B.toBilin.eval u v) +
      (A.toBilin.eval v u + B.toBilin.eval v u)) = B.toBilin.eval u v
    rw [A.isAlt v u, B.isSym v u]
    simp only [kneg]
    linear_combination B.toBilin.eval u v * khalf_spec K
  · show khalf K * (S.form.eval u v - S.form.eval v u) = S.form.eval u v
    rw [sym_anti S u v]
    linear_combination S.form.eval u v * khalf_spec K
  · apply sym2_ext
    intro u v
    show khalf K * (S.form.eval u v + S.form.eval v u) = K.zero
    rw [sym_anti S u v, kzero]
    ring

theorem s3_add2 (C : Sym3Form K n) (w u1 u2 v : Vec K n) :
    C.eval w (vecAdd K u1 u2) v = C.eval w u1 v + C.eval w u2 v := by
  rw [C.sym12 w, C.add_first, C.sym12 u1 w, C.sym12 u2 w] <;> rfl

theorem s3_smul2 (C : Sym3Form K n) (w : Vec K n) (c : K.carrier) (u v : Vec K n) :
    C.eval w (vecSmul K c u) v = c * C.eval w u v := by
  rw [C.sym12 w, C.smul_first, C.sym12 u w] <;> rfl

theorem c3_rot1 (C : Sym3Form K n) (u v w : Vec K n) : C.eval w u v = C.eval u v w := by
  rw [C.sym12 w u v, C.sym23 u w v]

theorem c3_rot2 (C : Sym3Form K n) (u v w : Vec K n) : C.eval v w u = C.eval u v w := by
  rw [C.sym23 v w u, C.sym12 v u w]

/-- The bracket attached to a cubic form: `σ(incl(u, v), w) = C(u, v, w)`. -/
def inclEval (S : SymplecticSpace K n) (C : Sym3Form K n) (u v : Vec K n) : Vec K n :=
  S.sharp (fun w => -(C.eval w u v))

theorem incl_spec (S : SymplecticSpace K n) (C : Sym3Form K n) (u v w : Vec K n) :
    S.form.eval w (inclEval S C u v) = -(C.eval w u v) :=
  S.form_sharp (fun w => -(C.eval w u v))
    (fun a b => by
      show -(C.eval (vecAdd K a b) u v) = -(C.eval a u v) + -(C.eval b u v)
      rw [C.add_first, kadd]
      ring)
    (fun c a => by
      show -(C.eval (vecSmul K c a) u v) = c * -(C.eval a u v)
      rw [C.smul_first, kmul]
      ring) w

def inclS (S : SymplecticSpace K n) (C : Sym3Form K n) : Sym2ToVec K n where
  eval := inclEval S C
  add_left := fun u1 u2 v => S.sharp_unique _ _ (fun w => by
    rw [incl_spec, bl_addr, incl_spec, incl_spec, s3_add2]
    ring)
  smul_left := fun c u v => S.sharp_unique _ _ (fun w => by
    rw [incl_spec, bl_smulr, incl_spec, s3_smul2]
    ring)
  sym := fun u v => by
    show S.sharp (fun w => -(C.eval w u v)) = S.sharp (fun w => -(C.eval w v u))
    have e : (fun w => -(C.eval w u v)) = (fun w => -(C.eval w v u)) := by
      funext w
      rw [C.sym23 w u v]
    rw [e]

theorem s2_addr (α : Sym2ToVec K n) (u v1 v2 : Vec K n) :
    α.eval u (vecAdd K v1 v2) = vecAdd K (α.eval u v1) (α.eval u v2) := by
  rw [α.sym, α.add_left, α.sym v1, α.sym v2]

theorem s2_smulr (α : Sym2ToVec K n) (c : K.carrier) (u v : Vec K n) :
    α.eval u (vecSmul K c v) = vecSmul K c (α.eval u v) := by
  rw [α.sym, α.smul_left, α.sym v]

def projEval (S : SymplecticSpace K n) (α : Sym2ToVec K n) (u v w : Vec K n) : K.carrier :=
  kthird K * (S.form.eval (α.eval u v) w + S.form.eval (α.eval v w) u +
    S.form.eval (α.eval w u) v)

def projS (S : SymplecticSpace K n) (α : Sym2ToVec K n) : Sym3Form K n where
  eval := projEval S α
  add_first := fun u1 u2 v w => by
    simp only [projEval, α.add_left, s2_addr, bl_addl, bl_addr, kadd] <;> ring
  smul_first := fun c u v w => by
    simp only [projEval, α.smul_left, s2_smulr, bl_smull, bl_smulr, kmul] <;> ring
  sym12 := fun u v w => by
    simp only [projEval]
    rw [α.sym v u, α.sym u w, α.sym w v] <;> ring
  sym23 := fun u v w => by
    simp only [projEval]
    rw [α.sym u w, α.sym w v, α.sym v u] <;> ring

theorem cub_split (S : SymplecticSpace K n) : HasCubicSymmetrySplitting K n S := by
  refine ⟨inclS S, projS S, fun C => ?_, fun α => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply sym3_ext
    intro u v w
    show kthird K * (S.form.eval (inclEval S C u v) w + S.form.eval (inclEval S C v w) u +
      S.form.eval (inclEval S C w u) v) = C.eval u v w
    rw [sym_anti S w (inclEval S C u v), sym_anti S u (inclEval S C v w),
      sym_anti S v (inclEval S C w u), incl_spec, incl_spec, incl_spec,
      c3_rot1 C u v w, c3_rot2 C u v w]
    linear_combination C.eval u v w * kthird_spec K
  · intro u v w
    show kthird K * (S.form.eval (α.eval u v) w + S.form.eval (α.eval v w) u +
      S.form.eval (α.eval w u) v) = S.form.eval (α.eval u v) w
    rw [h v w u, α.sym v u, α.sym w u, ← h u v w]
    linear_combination S.form.eval (α.eval u v) w * kthird_spec K
  · intro u v w
    rw [← h u v w, ← h u w v]
    exact (projS S α).sym23 u v w

end Split

/-! Part 3: the simple Lie algebra `sl_2` -/

def i0 : Fin 3 := ⟨0, by decide⟩
def i1 : Fin 3 := ⟨1, by decide⟩
def i2 : Fin 3 := ⟨2, by decide⟩

theorem vec3_ext {K : FieldCharNe23} {u v : Vec K 3} (h0 : u i0 = v i0) (h1 : u i1 = v i1)
    (h2 : u i2 = v i2) : u = v := by
  funext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact absurd hk (by omega)

def bh (K : FieldCharNe23) : Vec K 3 := fun i => match i.val with
  | 0 => 1
  | _ => 0

def be (K : FieldCharNe23) : Vec K 3 := fun i => match i.val with
  | 1 => 1
  | _ => 0

def bf (K : FieldCharNe23) : Vec K 3 := fun i => match i.val with
  | 2 => 1
  | _ => 0

theorem bh0 (K : FieldCharNe23) : bh K i0 = 1 := rfl
theorem bh1 (K : FieldCharNe23) : bh K i1 = 0 := rfl
theorem bh2 (K : FieldCharNe23) : bh K i2 = 0 := rfl
theorem be0 (K : FieldCharNe23) : be K i0 = 0 := rfl
theorem be1 (K : FieldCharNe23) : be K i1 = 1 := rfl
theorem be2 (K : FieldCharNe23) : be K i2 = 0 := rfl
theorem bf0 (K : FieldCharNe23) : bf K i0 = 0 := rfl
theorem bf1 (K : FieldCharNe23) : bf K i1 = 0 := rfl
theorem bf2 (K : FieldCharNe23) : bf K i2 = 1 := rfl

theorem brc0 (K : FieldCharNe23) (u v : Vec K 3) :
    sl2Bracket K u v i0 = u i1 * v i2 + -(u i2 * v i1) := rfl

theorem brc1 (K : FieldCharNe23) (u v : Vec K 3) :
    sl2Bracket K u v i1 = (1 + 1) * (u i0 * v i1 + -(u i1 * v i0)) := rfl

theorem brc2 (K : FieldCharNe23) (u v : Vec K 3) :
    sl2Bracket K u v i2 = (1 + 1) * (u i2 * v i0 + -(u i0 * v i2)) := rfl

theorem fe_def (K : FieldCharNe23) (u v : Vec K 3) :
    sl2FormEval K u v = (1 + 1) * (u i0 * v i0) + (u i1 * v i2 + u i2 * v i1) := rfl

theorem decomp3 (K : FieldCharNe23) (x : Vec K 3) :
    x = vecAdd K (vecAdd K (vecSmul K (x i0) (bh K)) (vecSmul K (x i1) (be K)))
      (vecSmul K (x i2) (bf K)) := by
  apply vec3_ext <;>
    simp only [vadd_apply, vsmul_apply, bh0, bh1, bh2, be0, be1, be2, bf0, bf1, bf2] <;> ring

theorem br_hh (K : FieldCharNe23) : sl2Bracket K (bh K) (bh K) = vecSmul K 0 (bh K) := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, vsmul_apply, bh0, bh1, bh2] <;> ring

theorem br_he (K : FieldCharNe23) : sl2Bracket K (bh K) (be K) = vecSmul K (1 + 1) (be K) := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, vsmul_apply, bh0, bh1, bh2, be0, be1, be2] <;> ring

theorem br_hf (K : FieldCharNe23) :
    sl2Bracket K (bh K) (bf K) = vecSmul K (-(1 + 1)) (bf K) := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, vsmul_apply, bh0, bh1, bh2, bf0, bf1, bf2] <;> ring

theorem br_ef (K : FieldCharNe23) : sl2Bracket K (be K) (bf K) = bh K := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, bh0, bh1, bh2, be0, be1, be2, bf0, bf1, bf2] <;> ring

theorem br_eh (K : FieldCharNe23) :
    sl2Bracket K (be K) (bh K) = vecSmul K (-(1 + 1)) (be K) := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, vsmul_apply, bh0, bh1, bh2, be0, be1, be2] <;> ring

theorem br_fh (K : FieldCharNe23) : sl2Bracket K (bf K) (bh K) = vecSmul K (1 + 1) (bf K) := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, vsmul_apply, bh0, bh1, bh2, bf0, bf1, bf2] <;> ring

theorem br_fe (K : FieldCharNe23) : sl2Bracket K (bf K) (be K) = vecSmul K (-1) (bh K) := by
  apply vec3_ext <;>
    simp only [brc0, brc1, brc2, vsmul_apply, bh0, bh1, bh2, be0, be1, be2, bf0, bf1, bf2] <;>
    ring

def sl2Form (K : FieldCharNe23) : BilinForm K 3 where
  eval := sl2FormEval K
  add_left := fun u1 u2 v => by simp only [fe_def, vadd_apply, kadd] <;> ring
  smul_left := fun c u v => by simp only [fe_def, vsmul_apply, kmul] <;> ring
  add_right := fun u v1 v2 => by simp only [fe_def, vadd_apply, kadd] <;> ring
  smul_right := fun c u v => by simp only [fe_def, vsmul_apply, kmul] <;> ring

theorem sl2Form_eval (K : FieldCharNe23) (u v : Vec K 3) :
    (sl2Form K).eval u v = sl2FormEval K u v := rfl

def sl2L (K : FieldCharNe23) : QuadraticLieAlg K 3 where
  br := sl2Bracket K
  br_add_left := fun u1 u2 v => by
    apply vec3_ext <;> simp only [brc0, brc1, brc2, vadd_apply] <;> ring
  br_smul_left := fun c u v => by
    apply vec3_ext <;> simp only [brc0, brc1, brc2, vsmul_apply] <;> ring
  br_add_right := fun u v1 v2 => by
    apply vec3_ext <;> simp only [brc0, brc1, brc2, vadd_apply] <;> ring
  br_smul_right := fun c u v => by
    apply vec3_ext <;> simp only [brc0, brc1, brc2, vsmul_apply] <;> ring
  br_alt := fun u => by
    apply vec3_ext <;> simp only [brc0, brc1, brc2, kzero] <;> ring
  jacobi := fun u v w => by
    apply vec3_ext <;> simp only [brc0, brc1, brc2, vadd_apply, kzero] <;> ring
  form := sl2Form K
  form_sym := fun u v => by simp only [sl2Form_eval, fe_def] <;> ring
  form_nondeg := fun u hu => by
    have e0 := hu (bh K)
    have e1 := hu (bf K)
    have e2 := hu (be K)
    simp only [sl2Form_eval, fe_def, bh0, bh1, bh2, be0, be1, be2, bf0, bf1, bf2, kzero]
      at e0 e1 e2
    have a0 : u i0 = 0 := c2z K _ (by linear_combination e0)
    have a1 : u i1 = 0 := by linear_combination e1
    have a2 : u i2 = 0 := by linear_combination e2
    exact vec3_ext a0 a1 a2
  form_inv := fun u v w => by
    simp only [sl2Form_eval, fe_def, brc0, brc1, brc2] <;> ring

theorem vs1 (K : FieldCharNe23) (f : LinMap K 3 3)
    (hf : ∀ x y, f.toFun (sl2Bracket K x y) = sl2Bracket K x (f.toFun y)) :
    ∃ c : K.carrier, ∀ x, f.toFun x = vecSmul K c x := by
  have E1 := hf (bh K) (be K)
  have E2 := hf (bh K) (bf K)
  have E3 := hf (be K) (bf K)
  have E4 := hf (be K) (bh K)
  rw [br_he, f.map_smul] at E1
  rw [br_hf, f.map_smul] at E2
  rw [br_ef] at E3
  rw [br_eh, f.map_smul] at E4
  have E1a := congrFun E1 i0
  have E1b := congrFun E1 i2
  have E2a := congrFun E2 i0
  have E2b := congrFun E2 i1
  have E3a := congrFun E3 i0
  have E3b := congrFun E3 i1
  have E3c := congrFun E3 i2
  have E4a := congrFun E4 i1
  simp only [vsmul_apply, brc0, brc1, brc2, bh0, bh1, bh2, be0, be1, be2]
    at E1a E1b E2a E2b E3a E3b E3c E4a
  have q0 : f.toFun (be K) i0 = 0 := c2z K _ (by linear_combination E1a)
  have q2 : f.toFun (be K) i2 = 0 := c2z K _ (c2z K _ (by linear_combination E1b))
  have r0 : f.toFun (bf K) i0 = 0 := c2z K _ (by linear_combination -E2a)
  have r1 : f.toFun (bf K) i1 = 0 := c2z K _ (c2z K _ (by linear_combination -E2b))
  have p0 : f.toFun (bh K) i0 = f.toFun (bf K) i2 := by linear_combination E3a
  have p1 : f.toFun (bh K) i1 = 0 := by linear_combination E3b - (1 + 1) * r0
  have p2 : f.toFun (bh K) i2 = 0 := by linear_combination E3c
  have q1 : f.toFun (be K) i1 = f.toFun (bf K) i2 := by
    have h := c2z K (f.toFun (be K) i1 - f.toFun (bf K) i2)
      (by linear_combination -E4a + (1 + 1) * E3a)
    linear_combination h
  refine ⟨f.toFun (bf K) i2, fun x => ?_⟩
  have hx := congrArg f.toFun (decomp3 K x)
  rw [f.map_add, f.map_add, f.map_smul, f.map_smul, f.map_smul] at hx
  rw [hx]
  apply vec3_ext
  · simp only [vadd_apply, vsmul_apply]
    linear_combination x i0 * p0 + x i1 * q0 + x i2 * r0
  · simp only [vadd_apply, vsmul_apply]
    linear_combination x i0 * p1 + x i1 * q1 + x i2 * r1
  · simp only [vadd_apply, vsmul_apply]
    linear_combination x i0 * p2 + x i1 * q2

theorem vs2 (K : FieldCharNe23) (φ : LieAlt2Map (sl2L K)) :
    ∃ c : K.carrier, ∀ x y, φ.eval x y = vecSmul K c (sl2Bracket K x y) := by
  have heq : ∀ x y z, sl2Bracket K x (φ.eval y z) =
      vecAdd K (φ.eval (sl2Bracket K x y) z) (φ.eval y (sl2Bracket K x z)) := φ.equivariant
  have halt : ∀ u, φ.eval u u = fun _ => K.zero := φ.alt
  have asym : ∀ u v, φ.eval v u = vecSmul K (-1) (φ.eval u v) := by
    intro u v
    have h := halt (vecAdd K u v)
    rw [φ.add_left, φ.add_right, φ.add_right, halt u, halt v] at h
    funext i
    have hi := congrFun h i
    simp only [vadd_apply, kzero] at hi
    rw [vsmul_apply]
    linear_combination hi
  have Ea := heq (bh K) (bh K) (be K)
  have Eb := heq (bh K) (bh K) (bf K)
  have Ec := heq (bh K) (be K) (bf K)
  have Ed := heq (be K) (bh K) (bf K)
  have Ee := heq (bf K) (bh K) (be K)
  rw [br_hh, br_he, φ.smul_left, φ.smul_right] at Ea
  rw [br_hh, br_hf, φ.smul_left, φ.smul_right] at Eb
  rw [br_he, br_hf, φ.smul_left, φ.smul_right] at Ec
  rw [br_eh, br_ef, φ.smul_left, halt (bh K)] at Ed
  rw [br_fh, br_fe, φ.smul_left, φ.smul_right, halt (bh K), asym (be K) (bf K)] at Ee
  have Ea0 := congrFun Ea i0
  have Ea2 := congrFun Ea i2
  have Eb0 := congrFun Eb i0
  have Eb1 := congrFun Eb i1
  have Ec1 := congrFun Ec i1
  have Ec2 := congrFun Ec i2
  have Ed0 := congrFun Ed i0
  have Ee0 := congrFun Ee i0
  simp only [vadd_apply, vsmul_apply, brc0, brc1, brc2, bh0, bh1, bh2, be0, be1, be2, bf0, bf1,
    bf2, kzero] at Ea0 Ea2 Eb0 Eb1 Ec1 Ec2 Ed0 Ee0
  have a0 : φ.eval (bh K) (be K) i0 = 0 := c2z K _ (by linear_combination -Ea0)
  have a2 : φ.eval (bh K) (be K) i2 = 0 := c2z K _ (c2z K _ (by linear_combination -Ea2))
  have b0 : φ.eval (bh K) (bf K) i0 = 0 := c2z K _ (by linear_combination Eb0)
  have b1 : φ.eval (bh K) (bf K) i1 = 0 := c2z K _ (c2z K _ (by linear_combination Eb1))
  have c1 : φ.eval (be K) (bf K) i1 = 0 := c2z K _ (by linear_combination Ec1)
  have c2 : φ.eval (be K) (bf K) i2 = 0 := c2z K _ (by linear_combination -Ec2)
  have b2 : φ.eval (bh K) (bf K) i2 = -((1 + 1) * φ.eval (be K) (bf K) i0) := by
    linear_combination Ed0
  have a1 : φ.eval (bh K) (be K) i1 = (1 + 1) * φ.eval (be K) (bf K) i0 := by
    linear_combination -Ee0
  refine ⟨φ.eval (be K) (bf K) i0, fun x y => ?_⟩
  have hx := congrArg (fun z => φ.eval z y) (decomp3 K x)
  simp only [φ.add_left, φ.smul_left] at hx
  have hy : ∀ u, φ.eval u y = vecAdd K (vecAdd K (vecSmul K (y i0) (φ.eval u (bh K)))
      (vecSmul K (y i1) (φ.eval u (be K)))) (vecSmul K (y i2) (φ.eval u (bf K))) := by
    intro u
    have h := congrArg (fun z => φ.eval u z) (decomp3 K y)
    simp only [φ.add_right, φ.smul_right] at h
    exact h
  rw [hx, hy (bh K), hy (be K), hy (bf K), halt (bh K), halt (be K), halt (bf K),
    asym (bh K) (be K), asym (bh K) (bf K), asym (be K) (bf K)]
  apply vec3_ext
  · simp only [vadd_apply, vsmul_apply, brc0, kzero]
    linear_combination (x i0 * y i1 - x i1 * y i0) * a0 + (x i0 * y i2 - x i2 * y i0) * b0
  · simp only [vadd_apply, vsmul_apply, brc1, kzero]
    linear_combination (x i0 * y i1 - x i1 * y i0) * a1 + (x i0 * y i2 - x i2 * y i0) * b1 +
      (x i1 * y i2 - x i2 * y i1) * c1
  · simp only [vadd_apply, vsmul_apply, brc2, kzero]
    linear_combination (x i0 * y i1 - x i1 * y i0) * a2 + (x i0 * y i2 - x i2 * y i0) * b2 +
      (x i1 * y i2 - x i2 * y i1) * c2

/-! Part 4: Hodge numbers of `Hilb^2(K3)` -/

theorem hh00 : (hilb2Hodge K3Hodge).dim 0 0 = 1 := by decide
theorem hh01 : (hilb2Hodge K3Hodge).dim 0 1 = 0 := by decide
theorem hh02 : (hilb2Hodge K3Hodge).dim 0 2 = 1 := by decide
theorem hh03 : (hilb2Hodge K3Hodge).dim 0 3 = 0 := by decide
theorem hh04 : (hilb2Hodge K3Hodge).dim 0 4 = 1 := by decide
theorem hh20 : (hilb2Hodge K3Hodge).dim 2 0 = 1 := by decide
theorem hh22 : (hilb2Hodge K3Hodge).dim 2 2 = 232 := by decide

/-! Parts 5-7: dimension counting -/

theorem lin_inj_le (K : FieldCharNe23) {m k : Nat} (f : LinMap K m k) (g : Vec K k → Vec K m)
    (h : ∀ u, g (f.toFun u) = u) : m ≤ k := by
  let F : (Fin m → K.carrier) →ₗ[K.carrier] (Fin k → K.carrier) :=
    { toFun := f.toFun
      map_add' := f.map_add
      map_smul' := f.map_smul }
  refine le_of_fin_injective K.carrier F (fun a b hab => ?_)
  have e : f.toFun a = f.toFun b := hab
  have e2 := congrArg g e
  rwa [h, h] at e2

theorem split_equiv_le (K : FieldCharNe23) {m k j : Nat} (S : LinSplitInj K m k)
    (E : LinEquiv K j k) : m ≤ j := by
  let f : LinMap K m j :=
    { toFun := fun u => E.invMap.toFun (S.incl.toFun u)
      map_add := fun u v => by
        show E.invMap.toFun (S.incl.toFun (vecAdd K u v)) =
          vecAdd K (E.invMap.toFun (S.incl.toFun u)) (E.invMap.toFun (S.incl.toFun v))
        rw [S.incl.map_add, E.invMap.map_add]
      map_smul := fun c u => by
        show E.invMap.toFun (S.incl.toFun (vecSmul K c u)) =
          vecSmul K c (E.invMap.toFun (S.incl.toFun u))
        rw [S.incl.map_smul, E.invMap.map_smul] }
  exact lin_inj_le K f (fun w => S.retr.toFun (E.toMap.toFun w)) (fun u => by
    show S.retr.toFun (E.toMap.toFun (E.invMap.toFun (S.incl.toFun u))) = u
    rw [E.right_inv, S.retr_incl])

theorem p5 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (h : D.hodge.dim 0 2 < D.hodge.dim 2 2) : ¬ VogelDerivedSimple1 D := by
  intro hV
  obtain ⟨E⟩ := hV 2
  have := split_equiv_le K (D.omega2Summand 2) E
  omega

theorem p6 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (hD : D.hodge = hilb2Hodge K3Hodge) : 232 ≤ D.extTT 2 ∧ ¬ VogelDerivedSimple1 D := by
  have h22 : D.hodge.dim 2 2 = 232 := by rw [hD]; exact hh22
  have h02 : D.hodge.dim 0 2 = 1 := by rw [hD]; exact hh02
  refine ⟨?_, p5 K D (by omega)⟩
  have := lin_inj_le K (D.omega2Summand 2).incl (D.omega2Summand 2).retr.toFun
    (D.omega2Summand 2).retr_incl
  omega

theorem p7 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K) (h : 2 ≤ D.h1S3T) :
    ¬ VogelDerivedSimple2 D := by
  rintro ⟨E⟩
  have := split_equiv_le K D.sym3Summand E
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_17182.main :=
  ⟨⟨Sol.ratK⟩, fun _ _ S => ⟨Sol.end_split S, Sol.cub_split S⟩,
    fun K => ⟨Sol.sl2L K, rfl, rfl, fun f hf => Sol.vs1 K f hf, fun φ => Sol.vs2 K φ⟩,
    ⟨Sol.hh00, Sol.hh01, Sol.hh02, Sol.hh03, Sol.hh04, Sol.hh20, Sol.hh22⟩,
    Sol.p5, Sol.p6, Sol.p7⟩
