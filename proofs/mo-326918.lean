import OMAStatements.S_mo_326918

namespace Sol

open OMA.S_mo_326918

/-! Part I: the augmentation of a nontrivial primitive idempotent vanishes. -/

theorem augHom_single (R : Type*) [CommRing R] (H : Type*) [Group H] (h : H) (r : R) :
    augHom R H (MonoidAlgebra.single h r) = r := by
  first
  | (unfold augHom
     rw [MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply, mul_one])
  | simp [augHom]

theorem single_mul_sum_single {R : Type*} [CommRing R] {H : Type*} [Group H] [Fintype H]
    (h : H) (r c : R) :
    MonoidAlgebra.single h r * (∑ δ : H, MonoidAlgebra.single δ c) =
      ∑ δ : H, MonoidAlgebra.single δ (r * c) := by
  rw [Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single]
  first
  | exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun δ => rfl)
  | exact (Equiv.mulLeft h).sum_comp (fun δ => MonoidAlgebra.single δ (r * c))
  | exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun δ => by simp)

theorem sum_single_mul_single {R : Type*} [CommRing R] {H : Type*} [Group H] [Fintype H]
    (h : H) (r c : R) :
    (∑ δ : H, MonoidAlgebra.single δ c) * MonoidAlgebra.single h r =
      ∑ δ : H, MonoidAlgebra.single δ (c * r) := by
  rw [Finset.sum_mul]
  simp only [MonoidAlgebra.single_mul_single]
  first
  | exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun δ => rfl)
  | exact (Equiv.mulRight h).sum_comp (fun δ => MonoidAlgebra.single δ (c * r))
  | exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun δ => by simp)

theorem mul_sum_single {R : Type*} [CommRing R] {H : Type*} [Group H] [Fintype H]
    (c : R) (x : MonoidAlgebra R H) :
    x * (∑ δ : H, MonoidAlgebra.single δ c) =
      ∑ δ : H, MonoidAlgebra.single δ (augHom R H x * c) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, map_zero, MonoidAlgebra.single_zero, Finset.sum_const_zero]
  | add a b ha hb =>
    first
    | (rw [add_mul, ha, hb, map_add, ← Finset.sum_add_distrib]
       simp only [add_mul, MonoidAlgebra.single_add])
    | simp only [add_mul, ha, hb, map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  | single h r => rw [single_mul_sum_single, augHom_single]

theorem sum_single_mul {R : Type*} [CommRing R] {H : Type*} [Group H] [Fintype H]
    (c : R) (x : MonoidAlgebra R H) :
    (∑ δ : H, MonoidAlgebra.single δ c) * x =
      ∑ δ : H, MonoidAlgebra.single δ (c * augHom R H x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [mul_zero, map_zero, MonoidAlgebra.single_zero, Finset.sum_const_zero]
  | add a b ha hb =>
    first
    | (rw [mul_add, ha, hb, map_add, ← Finset.sum_add_distrib]
       simp only [mul_add, MonoidAlgebra.single_add])
    | simp only [mul_add, ha, hb, map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  | single h r => rw [sum_single_mul_single, augHom_single]

theorem aug_sum_single {R : Type*} [CommRing R] {H : Type*} [Group H] [Fintype H] (c : R) :
    augHom R H (∑ δ : H, MonoidAlgebra.single δ c) = (Fintype.card H : R) * c := by
  rw [map_sum]
  simp only [augHom_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem aug_eq_zero_of_primitive {R : Type*} [CommRing R] [IsDomain R]
    {H : Type*} [Group H] [Fintype H]
    (c : R) (hc : (Fintype.card H : R) * c = 1) (e : MonoidAlgebra R H)
    (he : IsPrimitiveIdem e) (hne : e ≠ ∑ δ : H, MonoidAlgebra.single δ c) :
    augHom R H e = 0 := by
  unfold IsPrimitiveIdem at he
  obtain ⟨hee, -, hprim⟩ := he
  have hidem : augHom R H e * augHom R H e = augHom R H e := by rw [← map_mul, hee]
  have h' : augHom R H e * (augHom R H e - 1) = 0 := by
    rw [mul_sub, mul_one, hidem, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact h0
  · exfalso
    have h1' : augHom R H e = 1 := sub_eq_zero.mp h1
    have hSaug : augHom R H (∑ δ : H, MonoidAlgebra.single δ c) = 1 := by
      rw [aug_sum_single, hc]
    have heS : e * (∑ δ : H, MonoidAlgebra.single δ c) = ∑ δ : H, MonoidAlgebra.single δ c := by
      rw [mul_sum_single, h1', one_mul]
    have hSe : (∑ δ : H, MonoidAlgebra.single δ c) * e = ∑ δ : H, MonoidAlgebra.single δ c := by
      rw [sum_single_mul, h1', mul_one]
    have hSS : (∑ δ : H, MonoidAlgebra.single δ c) * (∑ δ : H, MonoidAlgebra.single δ c) =
        ∑ δ : H, MonoidAlgebra.single δ c := by
      rw [mul_sum_single, hSaug, one_mul]
    have hS0 : (∑ δ : H, MonoidAlgebra.single δ c) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hSaug
      exact zero_ne_one hSaug
    have hbb : (e - ∑ δ : H, MonoidAlgebra.single δ c) * (e - ∑ δ : H, MonoidAlgebra.single δ c) =
        e - ∑ δ : H, MonoidAlgebra.single δ c := by
      rw [sub_mul, mul_sub, mul_sub, hee, heS, hSe, hSS, sub_self, sub_zero]
    have hab : (∑ δ : H, MonoidAlgebra.single δ c) * (e - ∑ δ : H, MonoidAlgebra.single δ c) = 0 := by
      rw [mul_sub, hSe, hSS, sub_self]
    have hsum : (∑ δ : H, MonoidAlgebra.single δ c) + (e - ∑ δ : H, MonoidAlgebra.single δ c) = e := by
      first
      | abel
      | exact add_sub_cancel _ _
      | simp
    rcases hprim _ _ hSS hbb hab hsum with h | h
    · exact hS0 h
    · exact hne (sub_eq_zero.mp h)

theorem trivialIdem_spec (p : ℕ) [Fact p.Prime] (Δ : Type*) [Group Δ] [Fintype Δ]
    (hcop : p.Coprime (Fintype.card Δ)) :
    ∃ c : ℤ_[p], (Fintype.card Δ : ℤ_[p]) * c = 1 ∧
      trivialIdem p Δ hcop = ∑ δ : Δ, MonoidAlgebra.single δ c := by
  have hu : IsUnit (Fintype.card Δ : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  refine ⟨((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_, rfl⟩
  exact hu.mul_val_inv

theorem aug_padicToZMod (K E F : Type*) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) :
    augHom (ZMod (p ^ n)) (F ≃ₐ[K] F) (padicToZModGroupHom K E F p n α) =
      PadicInt.toZModPow n (augHom ℤ_[p] (F ≃ₐ[E] F) α) := by
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single δ c =>
    have h1 : padicToZModGroupHom K E F p n (MonoidAlgebra.single δ c) =
        MonoidAlgebra.single (1 : F ≃ₐ[K] F) (PadicInt.toZModPow n c) *
          MonoidAlgebra.single (δ.restrictScalars K) (1 : ZMod (p ^ n)) := by
      unfold padicToZModGroupHom
      rw [MonoidAlgebra.liftNCRingHom_single]
      rfl
    first
    | rw [h1, map_mul, augHom_single, augHom_single, augHom_single, mul_one]
    | simp only [h1, map_mul, augHom_single, mul_one]

theorem part1 (K E F : Type*) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (e : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F))
    (he : augHom ℤ_[p] (F ≃ₐ[E] F) e = 0) (n : ℕ)
    (y : MonoidAlgebra (ZMod (p ^ n)) (F ≃ₐ[K] F)) :
    padicToZModGroupHom K E F p n e * y ∈ RingHom.ker (augHom (ZMod (p ^ n)) (F ≃ₐ[K] F)) := by
  rw [RingHom.mem_ker, map_mul, aug_padicToZMod, he, map_zero, zero_mul]

/-! Part II: `Gal(F/E)` fixes the image of the units of `K`. -/

theorem galActUnit_inclUnits (K E F : Type*) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (δ : F ≃ₐ[E] F) (u : UnitAdd K) :
    galActUnit E F δ (inclUnits K F u) = inclUnits K F u := by
  have h : ∀ k : K, (δ : F →+* F) (algebraMap K F k) = algebraMap K F k := by
    intro k
    rw [IsScalarTower.algebraMap_apply K E F]
    exact δ.commutes _
  apply Additive.toMul.injective
  apply Units.ext
  apply NumberField.RingOfIntegers.ext
  first
  | exact h (((Additive.toMul u : (NumberField.RingOfIntegers K)ˣ) :
      NumberField.RingOfIntegers K) : K)
  | exact h _
  | (simp only [galActUnit, inclUnits]
     exact h _)

theorem galActModPow_mapOK (K E F : Type*) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p m : ℕ) (u : UnitAdd K) (δ : F ≃ₐ[E] F) :
    galActModPow E F p m δ (mapOKModPow K F p m u) = mapOKModPow K F p m u := by
  show (QuotientAddGroup.mk (galActUnit E F δ (inclUnits K F u)) : UnitModPow F p m) =
    QuotientAddGroup.mk (inclUnits K F u)
  rw [galActUnit_inclUnits]

theorem actModPow_fixed (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (p : ℕ) [Fact p.Prime] (m : ℕ) (x : UnitModPow F p m)
    (hx : ∀ δ : F ≃ₐ[E] F, galActModPow E F p m δ x = x)
    (α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) :
    actModPow E F p m α x =
      actModPow E F p m (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) α)) x := by
  have hsingle : ∀ (δ : F ≃ₐ[E] F) (c : ℤ_[p]) (y : UnitModPow F p m),
      actModPow E F p m (MonoidAlgebra.single δ c) y =
        (PadicInt.toZModPow m c).val • (galActModPow E F p m δ y) := by
    intro δ c y
    unfold actModPow
    rw [MonoidAlgebra.liftNCRingHom_single]
    rfl
  induction α using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, MonoidAlgebra.single_zero]
  | add a b ha hb =>
    first
    | (simp only [map_add, MonoidAlgebra.single_add]
       show actModPow E F p m a x + actModPow E F p m b x =
         actModPow E F p m _ x + actModPow E F p m _ x
       rw [ha, hb])
    | (have e1 : actModPow E F p m (a + b) x =
          actModPow E F p m a x + actModPow E F p m b x := by
         rw [map_add]
         try rfl
       have e2 : actModPow E F p m
            (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) (a + b))) x =
          actModPow E F p m (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) a)) x +
            actModPow E F p m (MonoidAlgebra.single 1 (augHom ℤ_[p] (F ≃ₐ[E] F) b)) x := by
         rw [map_add, MonoidAlgebra.single_add, map_add]
         try rfl
       rw [e1, e2, ha, hb])
  | single δ c =>
    first
    | rw [hsingle, hsingle, hx, hx, augHom_single]
    | simp only [hsingle, hx, augHom_single]

theorem actModPow_mapOK_eq_zero (K E F : Type*) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (m : ℕ) (u : UnitAdd K) (e : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F))
    (he : augHom ℤ_[p] (F ≃ₐ[E] F) e = 0) :
    actModPow E F p m e (mapOKModPow K F p m u) = 0 := by
  have h := actModPow_fixed E F p m (mapOKModPow K F p m u)
    (fun δ => galActModPow_mapOK K E F p m u δ) e
  rw [he, MonoidAlgebra.single_zero, map_zero] at h
  first
  | exact h
  | exact h.trans (AddMonoid.End.zero_apply _)

theorem padicUnits_ext {F : Type*} [Field F] [NumberField F] {p : ℕ} (a b : PadicUnits F p)
    (h : ∀ m, a.val m = b.val m) : a = b := by
  cases a; cases b; congr 1; exact funext h

theorem part2a (K E F : Type*) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (e : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F))
    (he : augHom ℤ_[p] (F ≃ₐ[E] F) e = 0)
    (W : AddSubgroup (PadicUnits F p)) (hW : W ≤ rhoEigenspace E F p e)
    (u : UnitAdd K) (v : W ⧸ nsmulSubgroup W (p ^ n))
    (huv : mapOKModPow K F p n u = mapV F p n W v) : mapOKModPow K F p n u = 0 := by
  revert huv
  refine QuotientAddGroup.induction_on v (fun w => ?_)
  intro huv
  have hfix : actPadic E F p e (w : PadicUnits F p) = w := hW w.2
  have hcomp : actModPow E F p n e ((w : PadicUnits F p).val n) = (w : PadicUnits F p).val n :=
    congrArg (fun z : PadicUnits F p => z.val n) hfix
  have hx : mapOKModPow K F p n u = (w : PadicUnits F p).val n := huv
  rw [hx, ← hcomp, ← hx]
  exact actModPow_mapOK_eq_zero K E F p n u e he

theorem part2b (K E F : Type*) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (e : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F))
    (he : augHom ℤ_[p] (F ≃ₐ[E] F) e = 0)
    (W : AddSubgroup (PadicUnits F p)) (hW : W ≤ rhoEigenspace E F p e)
    (u : UnitAdd K) (w : PadicUnits F p) (hwW : w ∈ W) (hu : mapOKPadic K F p u = w) :
    w = 0 := by
  have hfix : actPadic E F p e w = w := hW hwW
  apply padicUnits_ext
  intro m
  have hcomp : actModPow E F p m e (w.val m) = w.val m :=
    congrArg (fun z : PadicUnits F p => z.val m) hfix
  have hval : w.val m = mapOKModPow K F p m u := by
    subst hu
    rfl
  show w.val m = 0
  rw [← hcomp, hval]
  exact actModPow_mapOK_eq_zero K E F p m u e he

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_326918.main := by
  intro p _ K E F _ _ _ _ _ _ _ _ _ _ _ _ hcop e_ρ hprim hne n
  obtain ⟨c, hc, htriv⟩ := Sol.trivialIdem_spec p (F ≃ₐ[E] F) hcop
  have haug := Sol.aug_eq_zero_of_primitive c hc e_ρ hprim (by rw [← htriv]; exact hne)
  refine ⟨fun y => Sol.part1 K E F p e_ρ haug n y, fun W hW => ⟨?_, ?_⟩⟩
  · intro u v huv
    exact Sol.part2a K E F p n e_ρ haug W hW u v huv
  · intro u w hwW hu
    exact Sol.part2b K E F p e_ρ haug W hW u w hwW hu
