import OMAStatements.S_mo_79528

namespace LeGenAI79528

open OMA.S_mo_79528

/-- The shift `k ↦ k + 1` on the generators of `FreeGroup ℤ`. -/
noncomputable def shift : MulAut (FreeGroup ℤ) :=
  FreeGroup.freeGroupCongr (Equiv.addRight (1 : ℤ))

/-- `ℤ` acts on `FreeGroup ℤ` by shifting the generators. -/
noncomputable def act : Multiplicative ℤ →* MulAut (FreeGroup ℤ) :=
  zpowersHom (MulAut (FreeGroup ℤ)) shift

/-- The semidirect product `FreeGroup ℤ ⋊ ℤ`, which is a copy of the free group of rank two. -/
abbrev SD := FreeGroup ℤ ⋊[act] Multiplicative ℤ

lemma act_gen_pow (n : ℕ) : act (Multiplicative.ofAdd (1 : ℤ) ^ n) = shift ^ n := by
  rw [map_pow]
  congr 1

lemma shift_pow_of (n : ℕ) (k : ℤ) : (shift ^ n) (FreeGroup.of k) = FreeGroup.of (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    simp only [shift, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, Equiv.coe_addRight]
    congr 1
    push_cast
    ring

/-- The generator `a` of `FreeGroup (Fin 2)`. -/
def a : FreeGroup (Fin 2) := FreeGroup.of 0
/-- The generator `b` of `FreeGroup (Fin 2)`. -/
def b : FreeGroup (Fin 2) := FreeGroup.of 1

/-- `xₙ ↦ bⁿ a b⁻ⁿ`. -/
def emb : FreeGroup ℕ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n => b ^ n * a * (b ^ n)⁻¹

/-- `a ↦ (x₀, 0)`, `b ↦ (1, 1)`. -/
noncomputable def ψ : FreeGroup (Fin 2) →* SD :=
  FreeGroup.lift ![SemidirectProduct.inl (FreeGroup.of 0),
    SemidirectProduct.inr (Multiplicative.ofAdd 1)]

lemma ψ_a : ψ a = SemidirectProduct.inl (FreeGroup.of 0) := by
  simp [ψ, a, FreeGroup.lift_apply_of]

lemma ψ_b : ψ b = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  simp [ψ, b, FreeGroup.lift_apply_of]

lemma ψ_emb_of (n : ℕ) :
    ψ (emb (FreeGroup.of n)) = SemidirectProduct.inl (FreeGroup.of (n : ℤ)) := by
  rw [emb, FreeGroup.lift_apply_of, map_mul, map_mul, map_inv, map_pow, ψ_a, ψ_b,
    ← map_pow, ← map_inv, ← SemidirectProduct.inl_aut, act_gen_pow, shift_pow_of, zero_add]

lemma ψ_comp_emb :
    ψ.comp emb = (SemidirectProduct.inl : FreeGroup ℤ →* SD).comp
      (FreeGroup.map fun n : ℕ => (n : ℤ)) := by
  refine FreeGroup.ext_hom _ _ fun n => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
  exact ψ_emb_of n

lemma emb_injective : Function.Injective emb := by
  intro x y hxy
  have h : (ψ.comp emb) x = (ψ.comp emb) y := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hxy]
  rw [ψ_comp_emb, MonoidHom.comp_apply, MonoidHom.comp_apply] at h
  exact FreeGroup.map_injective Nat.cast_injective (SemidirectProduct.inl_injective h)

theorem main_proof :
    (∃ f : FreeGroup ℕ →* FreeGroup (Fin 2), Function.Injective f) ∧
    (∀ n : ℕ, ∃ f : FreeGroup (Fin n) →* FreeGroup (Fin 2), Function.Injective f) :=
  ⟨⟨emb, emb_injective⟩, fun _ =>
    ⟨emb.comp (FreeGroup.map Fin.val),
      emb_injective.comp (FreeGroup.map_injective Fin.val_injective)⟩⟩

end LeGenAI79528

theorem OMA.solution : type_of% @OMA.S_mo_79528.main := LeGenAI79528.main_proof
