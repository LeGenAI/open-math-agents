import OMAStatements.S_mo_371724
import Mathlib

namespace Sol

open OMA.S_mo_371724

universe u

noncomputable section

section TrivExtPart

variable {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]

theorem te_ext {u v : TrivExt K B} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  first
  | exact congrArg₂ TrivExt.mk h1 h2
  | (cases u; cases v; simp only [TrivExt.mk.injEq]; exact ⟨h1, h2⟩)

theorem te_eta (y : TrivExt K B) : (⟨y.fst, y.snd⟩ : TrivExt K B) = y := rfl

theorem te_mul_fst (u v : TrivExt K B) : (trivExtMul u v).fst = u.fst * v.fst := rfl

theorem te_mul_snd (u v : TrivExt K B) (x : B) :
    (trivExtMul u v).snd x = v.snd (x * u.fst) + u.snd (v.fst * x) := rfl

theorem te_assoc (u v w : TrivExt K B) :
    trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w) := by
  apply te_ext
  · simp only [te_mul_fst, mul_assoc]
  · apply LinearMap.ext
    intro x
    simp only [te_mul_snd, te_mul_fst, mul_assoc, add_assoc]

theorem te_one_mul (u : TrivExt K B) : trivExtMul ⟨1, 0⟩ u = u := by
  apply te_ext
  · simp only [te_mul_fst, one_mul]
  · apply LinearMap.ext
    intro x
    simp only [te_mul_snd, mul_one, LinearMap.zero_apply, add_zero]

theorem te_mul_one (u : TrivExt K B) : trivExtMul u ⟨1, 0⟩ = u := by
  apply te_ext
  · simp only [te_mul_fst, mul_one]
  · apply LinearMap.ext
    intro x
    simp only [te_mul_snd, one_mul, LinearMap.zero_apply, zero_add]

theorem te_sq_zero (q q' : Module.Dual K B) : trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩ := by
  apply te_ext
  · simp only [te_mul_fst, mul_zero]
  · apply LinearMap.ext
    intro x
    simp only [te_mul_snd, mul_zero, zero_mul, map_zero, add_zero, LinearMap.zero_apply]

theorem te_trace_symm (u v : TrivExt K B) :
    trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u) := by
  simp only [trivExtTrace, te_mul_snd, one_mul, mul_one]
  first
  | exact add_comm _ _
  | ring

theorem te_trace_nondeg (u : TrivExt K B)
    (h : ∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) : u = ⟨0, 0⟩ := by
  have h1 : u.snd = 0 := by
    apply LinearMap.ext
    intro x
    have hx := h ⟨x, 0⟩
    simp only [trivExtTrace, te_mul_snd, mul_one, LinearMap.zero_apply, zero_add] at hx
    rw [LinearMap.zero_apply]
    exact hx
  have h2 : u.fst = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff K u.fst]
    intro φ
    have hφ := h ⟨0, φ⟩
    simp only [trivExtTrace, te_mul_snd, one_mul, mul_one, map_zero, add_zero] at hφ
    exact hφ
  apply te_ext
  · exact h2
  · exact h1

end TrivExtPart

theorem part1 : ∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v w : TrivExt K B,
        trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w)) ∧
      (∀ u : TrivExt K B, trivExtMul ⟨1, 0⟩ u = u ∧ trivExtMul u ⟨1, 0⟩ = u) ∧
      (∀ q q' : Module.Dual K B, trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩) := by
  intro K _ B _ _
  exact ⟨te_assoc, fun u => ⟨te_one_mul u, te_mul_one u⟩, te_sq_zero⟩

theorem part2 : ∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v : TrivExt K B,
        trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)) ∧
      (∀ u : TrivExt K B,
        (∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩) := by
  intro K _ B _ _
  exact ⟨te_trace_symm, te_trace_nondeg⟩

/-! Dual numbers as the trivial extension of the field. -/

def dnTo (K : Type u) [Field K] (x : DualNumbers K) : TrivExt K K :=
  ⟨x.a0, x.a1 • LinearMap.id⟩

def dnFrom (K : Type u) [Field K] (y : TrivExt K K) : DualNumbers K :=
  ⟨y.fst, y.snd 1⟩

theorem dnTo_fst (K : Type u) [Field K] (x : DualNumbers K) : (dnTo K x).fst = x.a0 := rfl

theorem dnTo_snd_apply (K : Type u) [Field K] (x : DualNumbers K) (z : K) :
    (dnTo K x).snd z = x.a1 * z := rfl

theorem dual_smul_apply (K : Type u) [Field K] (c : K) (q : Module.Dual K K) (z : K) :
    (c • q) z = c * q z := rfl

theorem dn_iso (K : Type u) [Field K] : IsDualNumTrivExtIso K (dnTo K) (dnFrom K) := by
  unfold IsDualNumTrivExtIso
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x
    simp only [dnFrom, dnTo_fst, dnTo_snd_apply, mul_one]
  · intro y
    apply te_ext
    · rfl
    · apply LinearMap.ext_ring
      simp only [dnTo_snd_apply, dnFrom, mul_one]
  · intro x y
    apply te_ext
    · rfl
    · apply LinearMap.ext
      intro z
      simp only [te_mul_snd, dnTo_snd_apply, dnTo_fst, dualNumMul]
      ring
  · intro c x
    apply te_ext
    · rfl
    · apply LinearMap.ext
      intro z
      simp only [dnTo_snd_apply, dual_smul_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
  · intro x y
    apply te_ext
    · rfl
    · apply LinearMap.ext
      intro z
      simp only [dnTo_snd_apply, LinearMap.add_apply]
      ring

theorem part3 : ∀ (K : Type u) [Field K],
      ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
        IsDualNumTrivExtIso K f g := by
  intro K _
  exact ⟨dnTo K, dnFrom K, dn_iso K⟩

/-! The truncated polynomial algebra of dimension three. -/

theorem tp_eta {K : Type u} [Field K] (x : TruncPoly3 K) :
    (⟨x.a0, x.a1, x.a2⟩ : TruncPoly3 K) = x := rfl

theorem tp_symm (K : Type u) [Field K] (u v : TruncPoly3 K) :
    (truncPoly3Mul u v).a2 = (truncPoly3Mul v u).a2 := by
  simp only [truncPoly3Mul]
  ring

theorem tp_nondeg (K : Type u) [Field K] (u : TruncPoly3 K)
    (h : ∀ v : TruncPoly3 K, (truncPoly3Mul u v).a2 = 0) : u = ⟨0, 0, 0⟩ := by
  obtain ⟨a, b, c⟩ := u
  have h0 : a = 0 := by
    have hv := h ⟨0, 0, 1⟩
    simp only [truncPoly3Mul] at hv
    linear_combination hv
  have h1 : b = 0 := by
    have hv := h ⟨0, 1, 0⟩
    simp only [truncPoly3Mul] at hv
    linear_combination hv
  have h2 : c = 0 := by
    have hv := h ⟨1, 0, 0⟩
    simp only [truncPoly3Mul] at hv
    linear_combination hv
  subst h0
  subst h1
  subst h2
  rfl

/-- A linear bijection between `K × K × K` and `B × Dual B` built from the data. -/
def tpEquiv {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (hadd : ∀ x y, f ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩ =
      ⟨(f x).fst + (f y).fst, (f x).snd + (f y).snd⟩)
    (hsmul : ∀ (c : K) x, f ⟨c * x.a0, c * x.a1, c * x.a2⟩ =
      ⟨c • (f x).fst, c • (f x).snd⟩) :
    (K × K × K) ≃ₗ[K] (B × Module.Dual K B) where
  toFun v := ((f ⟨v.1, v.2.1, v.2.2⟩).fst, (f ⟨v.1, v.2.1, v.2.2⟩).snd)
  invFun p := ((g ⟨p.1, p.2⟩).a0, (g ⟨p.1, p.2⟩).a1, (g ⟨p.1, p.2⟩).a2)
  map_add' v w := by
    have e := hadd ⟨v.1, v.2.1, v.2.2⟩ ⟨w.1, w.2.1, w.2.2⟩
    dsimp only at e
    simp only [Prod.fst_add, Prod.snd_add, e, Prod.mk_add_mk]
  map_smul' c v := by
    have e := hsmul c ⟨v.1, v.2.1, v.2.2⟩
    dsimp only at e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e, RingHom.id_apply, Prod.smul_mk]
  left_inv v := by
    have e := hgf ⟨v.1, v.2.1, v.2.2⟩
    simp only [te_eta, e, Prod.mk.eta]
  right_inv p := by
    have e := hfg ⟨p.1, p.2⟩
    simp only [tp_eta, e, Prod.mk.eta]

theorem no_equiv {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (e : (K × K × K) ≃ₗ[K] (V × Module.Dual K V)) : False := by
  haveI h0 : Module.Finite K (V × Module.Dual K V) := Module.Finite.equiv e
  haveI h1 : Module.Finite K V :=
    Module.Finite.of_surjective (LinearMap.fst K V (Module.Dual K V)) (fun x => ⟨(x, 0), rfl⟩)
  have h2 := e.finrank_eq
  have h3 : Module.finrank K (K × K × K) = 3 := by
    first
    | simp
    | rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  rw [h3, Module.finrank_prod, Subspace.dual_finrank_eq] at h2
  omega

theorem tp_no_equiv (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B]
    (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K) :
    ¬ IsTruncPoly3LinearEquiv f g := by
  intro h
  unfold IsTruncPoly3LinearEquiv at h
  obtain ⟨hgf, hfg, hadd, hsmul⟩ := h
  exact no_equiv (tpEquiv f g hgf hfg hadd hsmul)

theorem part4 : ∀ (K : Type u) [Field K],
      (∀ u v : TruncPoly3 K, (truncPoly3Mul u v).a2 = (truncPoly3Mul v u).a2) ∧
      (∀ u : TruncPoly3 K, (∀ v : TruncPoly3 K, (truncPoly3Mul u v).a2 = 0) → u = ⟨0, 0, 0⟩) ∧
      (∀ (B : Type u) [Ring B] [Algebra K B]
        (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K),
        ¬ IsTruncPoly3LinearEquiv f g) := by
  intro K _
  exact ⟨tp_symm K, tp_nondeg K, tp_no_equiv K⟩

/-! The Cartan form of a trivial extension is even. -/

theorem quad_eq (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
    (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
      (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
        (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) := by
  have h1 : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
      (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
        (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j) =
      (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]

theorem part5 : ∀ (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ),
      Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
      (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3 := by
  intro r C v
  have hq := quad_eq r C v
  refine ⟨⟨_, hq⟩, ?_⟩
  rw [hq]
  omega

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_371724.main :=
  ⟨Sol.part1, Sol.part2, Sol.part3, Sol.part4, Sol.part5⟩
