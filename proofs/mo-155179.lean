import OMAStatements.S_mo_155179

namespace PotentialIdentityProof

open OMA.S_mo_155179

private theorem zmod_baer (n : ℕ) (hn : n ≠ 0) :
    Module.Baer (ZMod n) (ZMod n) := by
  intro I g
  let f : ℤ →+* ZMod n := Int.castRingHom (ZMod n)
  let J : Ideal ℤ := I.comap f
  let d : ℤ := Submodule.IsPrincipal.generator J
  have hJ : Ideal.span ({d} : Set ℤ) = J := Ideal.span_singleton_generator J
  have hd : d ∈ J := Submodule.IsPrincipal.generator_mem J
  let p : I := ⟨(d : ZMod n), (Ideal.mem_comap (f := f) (K := I)).mp hd⟩
  have dvd_of_mem (a : ℤ) (ha : a ∈ J) : d ∣ a := by
    apply Ideal.mem_span_singleton.mp
    rw [hJ]
    exact ha
  have hnJ : (n : ℤ) ∈ J := by
    apply (Ideal.mem_comap (f := f) (K := I)).mpr
    change ((n : ℤ) : ZMod n) ∈ I
    rw [Int.cast_natCast, ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨q, hq⟩ := dvd_of_mem (n : ℤ) hnJ
  have hq0 : q ≠ 0 := by
    intro h
    apply hn
    rw [h, mul_zero] at hq
    exact_mod_cast hq
  have hqp : (q : ZMod n) • p = 0 := by
    apply Subtype.ext
    change (q : ZMod n) * (d : ZMod n) = 0
    rw [mul_comm (q : ZMod n) (d : ZMod n), ← Int.cast_mul, ← hq,
      Int.cast_natCast, ZMod.natCast_self]
  have hgq : (q : ZMod n) * g p = 0 := calc
    _ = g ((q : ZMod n) • p) := (g.map_smul _ _).symm
    _ = 0 := by rw [hqp, map_zero]
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (g p)
  have hqb : (n : ℤ) ∣ q * b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (q * b) n).mp
    rw [Int.cast_mul, hb]
    exact hgq
  have hdb : d ∣ b := by
    apply (mul_dvd_mul_iff_right hq0).mp
    rw [← hq, mul_comm b q]
    exact hqb
  obtain ⟨k, hk⟩ := hdb
  have hgp : g p = (d : ZMod n) * (k : ZMod n) := by
    rw [← hb, hk, Int.cast_mul]
  refine ⟨(LinearMap.id : ZMod n →ₗ[ZMod n] ZMod n).smulRight (k : ZMod n), ?_⟩
  intro y hy
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective y
  have haJ : a ∈ J := by
    apply (Ideal.mem_comap (f := f) (K := I)).mpr
    change (a : ZMod n) ∈ I
    rw [ha]
    exact hy
  obtain ⟨c, hc⟩ := dvd_of_mem a haJ
  have hyc : y = (c : ZMod n) * (d : ZMod n) := by
    rw [← ha, hc, Int.cast_mul, mul_comm (d : ZMod n) (c : ZMod n)]
  have hycp : (⟨y, hy⟩ : I) = (c : ZMod n) • p := Subtype.ext hyc
  change y * (k : ZMod n) = g (⟨y, hy⟩ : I)
  calc
    _ = ((c : ZMod n) * (d : ZMod n)) * (k : ZMod n) := by rw [hyc]
    _ = (c : ZMod n) * ((d : ZMod n) * (k : ZMod n)) := mul_assoc _ _ _
    _ = g (⟨y, hy⟩ : I) := by simp only [hycp, g.map_smul, hgp, smul_eq_mul]

private theorem exists_retraction {n : ℕ} [NeZero n] {A : Type} [AddCommGroup A]
    [Module (ZMod n) A] (x : A) (hx : addOrderOf x = n) :
    ∃ p : A →ₗ[ZMod n] ZMod n, p x = 1 := by
  let s : ZMod n →ₗ[ZMod n] A := (LinearMap.id : ZMod n →ₗ[ZMod n] ZMod n).smulRight x
  have hs : Function.Injective s := by
    apply (injective_iff_map_eq_zero s).mpr
    intro r hr
    have hr' : r.val • x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod n) r.val x, ZMod.natCast_zmod_val]
      exact hr
    have hdiv : addOrderOf x ∣ r.val := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr'
    rw [hx] at hdiv
    calc
      r = (r.val : ZMod n) := (ZMod.natCast_zmod_val r).symm
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  obtain ⟨p, hp⟩ := (zmod_baer n (NeZero.ne n)).extension_property s hs
    (LinearMap.id : ZMod n →ₗ[ZMod n] ZMod n)
  have hs1 : s 1 = x := one_smul (ZMod n) x
  have hp1 : p (s 1) = 1 := LinearMap.congr_fun hp (1 : ZMod n)
  exact ⟨p, by simpa only [hs1] using hp1⟩

private theorem multiplication_of_addEquiv {A R : Type} [AddCommGroup A] [Ring R]
    (e : A ≃+ R) (x : A) (hx : e x = 1) :
    ∃ m : A → A → A,
      (∀ a b c, m (m a b) c = m a (m b c)) ∧
      (∀ a b c, m a (b + c) = m a b + m a c) ∧
      (∀ a b c, m (a + b) c = m a c + m b c) ∧
      (∀ a, m x a = a) ∧ (∀ a, m a x = a) := by
  let m : A → A → A := fun a b => e.symm (e a * e b)
  have hm (a b : A) : e (m a b) = e a * e b := e.apply_symm_apply _
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    apply e.injective
    simp only [hm, mul_assoc]
  · intro a b c
    apply e.injective
    simp only [hm, map_add, mul_add]
  · intro a b c
    apply e.injective
    simp only [hm, map_add, add_mul]
  · intro a
    apply e.injective
    simp only [hm, hx, one_mul]
  · intro a
    apply e.injective
    simp only [hm, hx, mul_one]

private theorem multiplication_of_retraction {A R : Type} [AddCommGroup A] [CommRing R]
    [Module R A] (p : A →ₗ[R] R) (x : A) (hp : p x = 1) :
    ∃ m : A → A → A,
      (∀ a b c, m (m a b) c = m a (m b c)) ∧
      (∀ a b c, m a (b + c) = m a b + m a c) ∧
      (∀ a b c, m (a + b) c = m a c + m b c) ∧
      (∀ a, m x a = a) ∧ (∀ a, m a x = a) := by
  let K := LinearMap.ker p
  letI : Module (MulOpposite R) K := Module.compHom K (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R K := ⟨fun _ _ => rfl⟩
  letI : CommRing (TrivSqZeroExt R K) := TrivSqZeroExt.commRing
  have hpx (r : R) : p (r • x) = r := calc
    _ = r * p x := p.map_smul _ _
    _ = r := by rw [hp, mul_one]
  let rem (a : A) : K :=
    ⟨a - p a • x, (LinearMap.mem_ker (f := p)).mpr (by rw [map_sub, hpx, sub_self])⟩
  let e : A ≃+ TrivSqZeroExt R K :=
    { toFun := fun a => (p a, rem a)
      invFun := fun u => u.fst • x + (u.snd : A)
      left_inv := by
        intro a
        change p a • x + (a - p a • x) = a
        rw [add_comm (p a • x) (a - p a • x), sub_add_cancel]
      right_inv := by
        intro u
        have hker : p (u.snd : A) = 0 := (LinearMap.mem_ker (f := p)).mp (u.snd).property
        have hu : p (u.fst • x + (u.snd : A)) = u.fst := by
          rw [map_add, hpx, hker, add_zero]
        apply TrivSqZeroExt.ext
        · exact hu
        · apply Subtype.ext
          change u.fst • x + (u.snd : A) - p (u.fst • x + (u.snd : A)) • x = (u.snd : A)
          rw [hu, add_comm (u.fst • x) (u.snd : A), add_sub_cancel_right]
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · exact p.map_add a b
        · apply Subtype.ext
          change a + b - p (a + b) • x = (a - p a • x) + (b - p b • x)
          rw [p.map_add, add_smul, add_sub_add_comm] }
  have hx : e x = 1 := by
    apply TrivSqZeroExt.ext
    · exact hp
    · apply Subtype.ext
      change x - p x • x = 0
      rw [hp, one_smul, sub_self]
  exact multiplication_of_addEquiv e x hx

theorem main_proof : ∀ (A : Type) [AddCommGroup A] (x : A), 0 < addOrderOf x →
    ((∃ m : A → A → A,
        (∀ a b c, m (m a b) c = m a (m b c)) ∧
        (∀ a b c, m a (b + c) = m a b + m a c) ∧
        (∀ a b c, m (a + b) c = m a c + m b c) ∧
        (∀ a, m x a = a) ∧ (∀ a, m a x = a)) ↔
      addOrderOf x = AddMonoid.exponent A) := by
  intro A _ x hx
  constructor
  · rintro ⟨m, _, _, hadd, hunit, _⟩
    have hkill (a : A) : addOrderOf x • a = 0 := by
      let f : A →+ A := AddMonoidHom.mk' (fun b => m b a) (fun b c => hadd b c a)
      have hf : f x = a := hunit a
      calc
        _ = addOrderOf x • f x := by rw [hf]
        _ = f (addOrderOf x • x) := (map_nsmul f (addOrderOf x) x).symm
        _ = 0 := by rw [addOrderOf_nsmul_eq_zero, map_zero]
    exact Nat.dvd_antisymm (AddMonoid.addOrder_dvd_exponent x)
      (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr hkill)
  · intro heq
    have hkill (a : A) : addOrderOf x • a = 0 := by
      rw [heq]
      exact AddMonoid.exponent_nsmul_eq_zero a
    letI : NeZero (addOrderOf x) := ⟨Nat.ne_of_gt hx⟩
    letI : Module (ZMod (addOrderOf x)) A := AddCommGroup.zmodModule hkill
    obtain ⟨p, hp⟩ := exists_retraction (n := addOrderOf x) x rfl
    exact multiplication_of_retraction p x hp

end PotentialIdentityProof

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := PotentialIdentityProof.main_proof
