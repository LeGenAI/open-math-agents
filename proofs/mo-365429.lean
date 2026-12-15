import OMAStatements.S_mo_365429

namespace WhiteheadProof

open OMA.S_mo_365429

theorem free_whitehead (I : Type) : IsWhitehead (I →₀ ℤ) := by
  intro E instE i p hi hp hexact
  let e : I → E := fun j => Classical.choose (hp (Finsupp.single j 1))
  have he (j : I) : p (e j) = Finsupp.single j 1 :=
    Classical.choose_spec (hp (Finsupp.single j 1))
  let L : I → ℤ →+ E := fun j => zmultiplesHom E (e j)
  refine ⟨Finsupp.liftAddHom L, ?_⟩
  apply Finsupp.addHom_ext'
  intro j
  apply AddMonoidHom.ext_int
  change p (Finsupp.liftAddHom L (Finsupp.single j (1 : ℤ))) = Finsupp.single j 1
  rw [Finsupp.liftAddHom_apply_single]
  change p ((1 : ℤ) • e j) = Finsupp.single j 1
  rw [one_zsmul, he]

section Pullback

variable {A : Type} [AddCommGroup A] {n : ℕ} (f : A →+ ZMod n)

def pullbackGroup : AddSubgroup (A × ℤ) where
  carrier := {x | (x.2 : ZMod n) = f x.1}
  zero_mem' := by
    change ((0 : ℤ) : ZMod n) = f 0
    rw [Int.cast_zero, map_zero]
  add_mem' := by
    intro x y hx hy
    change (x.2 : ZMod n) = f x.1 at hx
    change (y.2 : ZMod n) = f y.1 at hy
    change ((x.2 + y.2 : ℤ) : ZMod n) = f (x.1 + y.1)
    rw [Int.cast_add, map_add, hx, hy]
  neg_mem' := by
    intro x hx
    change (x.2 : ZMod n) = f x.1 at hx
    change ((-x.2 : ℤ) : ZMod n) = f (-x.1)
    rw [Int.cast_neg, map_neg, hx]

def projA : pullbackGroup f →+ A where
  toFun x := x.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def projZ : pullbackGroup f →+ ℤ where
  toFun x := x.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

def kernelMap : ℤ →+ pullbackGroup f where
  toFun k := ⟨(0, (n : ℤ) * k), by
    change (((n : ℤ) * k : ℤ) : ZMod n) = f 0
    rw [map_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr ⟨k, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact mul_zero (n : ℤ)
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (zero_add (0 : A)).symm
    · exact mul_add (n : ℤ) x y

theorem kernelMap_injective (hn : 0 < n) : Function.Injective (kernelMap f) := by
  intro x y h
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  apply mul_left_cancel₀ hn'
  exact congrArg (fun u : pullbackGroup f => u.val.2) h

theorem projA_surjective : Function.Surjective (projA f) := by
  intro a
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (f a)
  exact ⟨⟨(a, z), hz⟩, rfl⟩

theorem pullback_exact : (kernelMap f).range = (projA f).ker := by
  apply AddSubgroup.ext
  intro x
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨k, rfl⟩
    rfl
  · intro hx
    change x.val.1 = 0 at hx
    have hz : (x.val.2 : ZMod n) = f x.val.1 := x.property
    rw [hx, map_zero] at hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.val.2 n).mp hz
    refine ⟨k, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hx.symm
    · exact hk.symm

theorem lift_mod (hA : IsWhitehead A) (hn : 0 < n) :
    ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
  obtain ⟨s, hs⟩ := hA (pullbackGroup f) (kernelMap f) (projA f)
    (kernelMap_injective f hn) (projA_surjective f) (pullback_exact f)
  refine ⟨(projZ f).comp s, ?_⟩
  intro a
  have ha : (s a).val.1 = a := DFunLike.congr_fun hs a
  have hz : ((s a).val.2 : ZMod n) = f (s a).val.1 := (s a).property
  exact hz.trans (congrArg f ha)

end Pullback

theorem zmod_whitehead (n : ℕ) (hn : 0 < n) : IsWhitehead (ZMod n) ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := lift_mod (AddMonoidHom.id (ZMod n)) h hn
    have hkill : n • (1 : ZMod n) = 0 := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    have hmul := congrArg g hkill
    rw [map_nsmul, nsmul_eq_mul, map_zero] at hmul
    have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hg0 : g 1 = 0 := (mul_eq_zero_iff_left hn').mp hmul
    have h1 : (g 1 : ZMod n) = 1 := hg 1
    rw [hg0, Int.cast_zero] at h1
    exact ZMod.one_eq_zero_iff.mp h1.symm
  · intro hn1
    letI : Subsingleton (ZMod n) := ZMod.subsingleton_iff.mpr hn1
    intro E instE i p hi hp hexact
    refine ⟨0, ?_⟩
    apply AddMonoidHom.ext
    intro a
    exact Subsingleton.elim _ _

theorem main_proof :
    (∀ (I : Type), IsWhitehead (I →₀ ℤ)) ∧
    (∀ (A : Type) [AddCommGroup A], IsWhitehead A →
      ∀ (n : ℕ), 0 < n → ∀ (f : A →+ ZMod n),
        ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a) ∧
    (∀ (n : ℕ), 0 < n → (IsWhitehead (ZMod n) ↔ n = 1)) := by
  refine ⟨free_whitehead, ?_, zmod_whitehead⟩
  intro A instA hA n hn f
  exact lift_mod f hA hn

end WhiteheadProof

theorem OMA.solution : type_of% @OMA.S_mo_365429.main := WhiteheadProof.main_proof
