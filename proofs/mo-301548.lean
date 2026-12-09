import OMAStatements.S_mo_301548

namespace QuaternionNormProof

open OMA.S_mo_301548

private def gen (k : Type) [Field k] (a b : k) (i : Fin 2) : Quat k a b :=
  RingQuot.mkAlgHom k (OMA.S_mo_301548.Rel k a b) (FreeAlgebra.ι k i)

private theorem gen_sqx (k : Type) [Field k] (a b : k) :
    gen k a b 0 * gen k a b 0 + gen k a b 0 = algebraMap k (Quat k a b) a := by
  let f : FreeAlgebra k (Fin 2) →ₐ[k] Quat k a b :=
    RingQuot.mkAlgHom k (OMA.S_mo_301548.Rel k a b)
  let x := FreeAlgebra.ι k (0 : Fin 2)
  change f x * f x + f x = algebraMap k (Quat k a b) a
  calc
    f x * f x + f x = f (x * x) + f x :=
      congrArg (fun z => z + f x) (map_mul f x x).symm
    _ = f (x * x + x) := (map_add f (x * x) x).symm
    _ = f (algebraMap k (FreeAlgebra k (Fin 2)) a) :=
      RingQuot.mkAlgHom_rel k (@OMA.S_mo_301548.Rel.sqx k ‹Field k› a b)
    _ = algebraMap k (Quat k a b) a := f.commutes a

private theorem gen_sqy (k : Type) [Field k] (a b : k) :
    gen k a b 1 * gen k a b 1 = algebraMap k (Quat k a b) b := by
  let f : FreeAlgebra k (Fin 2) →ₐ[k] Quat k a b :=
    RingQuot.mkAlgHom k (OMA.S_mo_301548.Rel k a b)
  let y := FreeAlgebra.ι k (1 : Fin 2)
  change f y * f y = algebraMap k (Quat k a b) b
  calc
    f y * f y = f (y * y) := (map_mul f y y).symm
    _ = f (algebraMap k (FreeAlgebra k (Fin 2)) b) :=
      RingQuot.mkAlgHom_rel k (@OMA.S_mo_301548.Rel.sqy k ‹Field k› a b)
    _ = algebraMap k (Quat k a b) b := f.commutes b

private theorem gen_comm (k : Type) [Field k] (a b : k) :
    gen k a b 0 * gen k a b 1 = gen k a b 1 * gen k a b 0 + gen k a b 1 := by
  let f : FreeAlgebra k (Fin 2) →ₐ[k] Quat k a b :=
    RingQuot.mkAlgHom k (OMA.S_mo_301548.Rel k a b)
  let x := FreeAlgebra.ι k (0 : Fin 2)
  let y := FreeAlgebra.ι k (1 : Fin 2)
  change f x * f y = f y * f x + f y
  calc
    f x * f y = f (x * y) := (map_mul f x y).symm
    _ = f (y * x + y) :=
      RingQuot.mkAlgHom_rel k (@OMA.S_mo_301548.Rel.comm k ‹Field k› a b)
    _ = f (y * x) + f y := map_add f (y * x) y
    _ = f y * f x + f y := congrArg (fun z => z + f y) (map_mul f y x)

private def genValues {A : Type} (X Y : A) (i : Fin 2) : A :=
  if i = 0 then X else Y

private theorem genValues_zero {A : Type} (X Y : A) : genValues X Y 0 = X :=
  if_pos rfl

private theorem genValues_one {A : Type} (X Y : A) : genValues X Y 1 = Y :=
  if_neg (show (1 : Fin 2) ≠ 0 by decide)

private noncomputable def quatLift (k : Type) [Field k] (a b : k)
    {A : Type} [Ring A] [Algebra k A] (X Y : A)
    (hx : X * X + X = algebraMap k A a) (hy : Y * Y = algebraMap k A b)
    (hxy : X * Y = Y * X + Y) : Quat k a b →ₐ[k] A :=
  RingQuot.liftAlgHom k (s := OMA.S_mo_301548.Rel k a b) ⟨FreeAlgebra.lift k (genValues X Y), by
    intro x y h
    cases h with
    | sqx => simpa only [map_add, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply,
        genValues_zero] using hx
    | sqy => simpa only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply,
        genValues_one] using hy
    | comm => simpa only [map_add, map_mul, FreeAlgebra.lift_ι_apply,
        genValues_zero, genValues_one] using hxy⟩

private theorem quatLift_apply (k : Type) [Field k] (a b : k)
    {A : Type} [Ring A] [Algebra k A] (X Y : A)
    (hx : X * X + X = algebraMap k A a) (hy : Y * Y = algebraMap k A b)
    (hxy : X * Y = Y * X + Y) (i : Fin 2) :
    quatLift k a b X Y hx hy hxy (gen k a b i) = genValues X Y i := by
  simp only [quatLift, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

private theorem quat_hom_ext (k : Type) [Field k] (a b : k)
    {A : Type} [Ring A] [Algebra k A] (f g : Quat k a b →ₐ[k] A)
    (h0 : f (gen k a b 0) = g (gen k a b 0))
    (h1 : f (gen k a b 1) = g (gen k a b 1)) : f = g := by
  apply RingQuot.ringQuot_ext' k f g
  apply FreeAlgebra.hom_ext
  funext i
  change f (gen k a b i) = g (gen k a b i)
  have h : ∀ j : Fin 2, f (gen k a b j) = g (gen k a b j) :=
    Fin.forall_fin_two.2 ⟨h0, h1⟩
  exact h i

private theorem algebra_double_zero (k : Type) [Field k] [CharP k 2]
    {A : Type} [Ring A] [Algebra k A] (x : A) : x + x = 0 := by
  have h : (1 : A) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (algebraMap k A) (CharTwo.add_self_eq_zero (1 : k))
  calc
    x + x = ((1 : A) + 1) * x := by rw [add_mul, one_mul]
    _ = 0 := by rw [h, zero_mul]

private theorem shift_square {k A : Type} [Field k] [CharP k 2] [Ring A] [Algebra k A]
    (x : A) (a u : k) (hx : x * x + x = algebraMap k A a) :
    (x + algebraMap k A u) * (x + algebraMap k A u) + (x + algebraMap k A u) =
      algebraMap k A (a + (u ^ 2 + u)) := by
  let U := algebraMap k A u
  change (x + U) * (x + U) + (x + U) = algebraMap k A (a + (u ^ 2 + u))
  have hUx : x * U = U * x := (Algebra.commutes u x).symm
  calc
    (x + U) * (x + U) + (x + U) =
        (x * x + U * x) + (U * x + U * U) + (x + U) := by
      simp only [add_mul, mul_add, hUx]
    _ = (x * x + x) + (U * U + U) + (U * x + U * x) := by abel
    _ = algebraMap k A (a + (u ^ 2 + u)) := by
      rw [algebra_double_zero k (U * x), add_zero, hx]
      simp only [U, pow_two, map_add, map_mul]

private theorem shift_comm {k A : Type} [Field k] [Ring A] [Algebra k A]
    (x y : A) (u : k) (hxy : x * y = y * x + y) :
    (x + algebraMap k A u) * y = y * (x + algebraMap k A u) + y := by
  calc
    (x + algebraMap k A u) * y = x * y + algebraMap k A u * y := by rw [add_mul]
    _ = y * (x + algebraMap k A u) + y := by
      rw [hxy, Algebra.commutes u y, mul_add]
      abel

private noncomputable def shiftMap (k : Type) [Field k] [CharP k 2]
    (a a' b u : k) (h : a = a' + (u ^ 2 + u)) : Quat k a b →ₐ[k] Quat k a' b :=
  quatLift k a b (gen k a' b 0 + algebraMap k (Quat k a' b) u) (gen k a' b 1)
    (by
      calc
        _ = algebraMap k (Quat k a' b) (a' + (u ^ 2 + u)) :=
          shift_square (gen k a' b 0) a' u (gen_sqx k a' b)
        _ = algebraMap k (Quat k a' b) a := congrArg (algebraMap k (Quat k a' b)) h.symm)
    (gen_sqy k a' b)
    (shift_comm (gen k a' b 0) (gen k a' b 1) u (gen_comm k a' b))

private theorem shiftMap_zero (k : Type) [Field k] [CharP k 2]
    (a a' b u : k) (h : a = a' + (u ^ 2 + u)) :
    shiftMap k a a' b u h (gen k a b 0) = gen k a' b 0 + algebraMap k (Quat k a' b) u := by
  simp only [shiftMap, quatLift_apply, genValues_zero]

private theorem shiftMap_one (k : Type) [Field k] [CharP k 2]
    (a a' b u : k) (h : a = a' + (u ^ 2 + u)) :
    shiftMap k a a' b u h (gen k a b 1) = gen k a' b 1 := by
  simp only [shiftMap, quatLift_apply, genValues_one]

private noncomputable def shiftEquiv (k : Type) [Field k] [CharP k 2]
    (a a' b u : k) (h : a = a' + (u ^ 2 + u)) : Quat k a b ≃ₐ[k] Quat k a' b := by
  have h' : a' = a + (u ^ 2 + u) := (CharTwo.eq_add_iff_add_eq.mp h).symm
  refine AlgEquiv.ofAlgHom (shiftMap k a a' b u h) (shiftMap k a' a b u h') ?_ ?_
  · apply quat_hom_ext k a' b
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftMap_zero, map_add, AlgHom.commutes]
      rw [add_assoc, algebra_double_zero k (algebraMap k (Quat k a' b) u), add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftMap_one]
  · apply quat_hom_ext k a b
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftMap_zero, map_add, AlgHom.commutes]
      rw [add_assoc, algebra_double_zero k (algebraMap k (Quat k a b) u), add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, shiftMap_one]

private def quatNorm {k : Type} [Field k] (a p q : k) : k :=
  p ^ 2 + p * q + a * q ^ 2

private def line {k A : Type} [Field k] [Ring A] [Algebra k A] (x : A) (p q : k) : A :=
  algebraMap k A p + algebraMap k A q * x

private theorem commute_line {k A : Type} [Field k] [Ring A] [Algebra k A]
    (x : A) (p q : k) : Commute x (line x p q) :=
  (Algebra.commute_algebraMap_right p x).add_right
    ((Algebra.commute_algebraMap_right q x).mul_right (Commute.refl x))

private theorem commute_lines {k A : Type} [Field k] [Ring A] [Algebra k A]
    (x : A) (p q r s : k) : Commute (line x p q) (line x r s) :=
  (Algebra.commute_algebraMap_right r (line x p q)).add_right
    ((Algebra.commute_algebraMap_right s (line x p q)).mul_right (commute_line x p q).symm)

private theorem line_scale {k A : Type} [Field k] [Ring A] [Algebra k A]
    (x : A) (t p q : k) : line x (t * p) (t * q) = algebraMap k A t * line x p q := by
  simp only [line, map_mul, mul_add, mul_assoc]

private theorem map_line {k A B : Type} [Field k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (x : A) (p q : k) :
    f (line x p q) = line (f x) p q := by
  simp only [line, map_add, map_mul, AlgHom.commutes]

private theorem line_norm {k A : Type} [Field k] [CharP k 2] [Ring A] [Algebra k A]
    (x : A) (a p q : k) (hx : x * x + x = algebraMap k A a) :
    line x p q * line x (p + q) q = algebraMap k A (quatNorm a p q) := by
  let P : Polynomial k := Polynomial.C p
  let Q : Polynomial k := Polynomial.C q
  let T : Polynomial k := Polynomial.X
  have hpoly : (P + Q * T) * (P + Q + Q * T) = P * P + P * Q + Q * Q * (T * T + T) := by
    calc
      _ = P * P + P * Q + Q * Q * (T * T + T) + (P * Q * T + P * Q * T) := by ring
      _ = _ := by rw [algebra_double_zero k (P * Q * T), add_zero]
  have heval : line x p q * line x (p + q) q =
      algebraMap k A p * algebraMap k A p + algebraMap k A p * algebraMap k A q +
        algebraMap k A q * algebraMap k A q * (x * x + x) := by
    simpa only [P, Q, T, line, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using
      congrArg (fun f : Polynomial k => Polynomial.aeval x f) hpoly
  rw [heval, hx]
  simp only [quatNorm, pow_two, map_add, map_mul]
  rw [Algebra.commutes a (algebraMap k A q * algebraMap k A q)]

private theorem mul_gen_shift {k A : Type} [Field k] [CharP k 2] [Ring A] [Algebra k A]
    (x y : A) (hxy : x * y = y * x + y) : y * x = (x + 1) * y := by
  calc
    y * x = y * x + (y + y) := by rw [algebra_double_zero k y, add_zero]
    _ = (y * x + y) + y := (add_assoc (y * x) y y).symm
    _ = (x + 1) * y := by rw [← hxy, add_mul, one_mul]

private theorem mul_line {k A : Type} [Field k] [Ring A] [Algebra k A]
    (x y : A) (p q : k) (hy : y * x = (x + 1) * y) :
    y * line x p q = line x (p + q) q * y := by
  calc
    y * line x p q = algebraMap k A p * y + algebraMap k A q * (y * x) := by
      rw [line, mul_add, ← Algebra.commutes p y, Algebra.left_comm y q x]
    _ = line x (p + q) q * y := by
      rw [hy, line]
      simp only [map_add, add_mul, mul_add, mul_assoc, one_mul]
      abel

private theorem twist_square {A : Type} [Ring A] (d e y : A) (h : y * d = e * y) :
    (d * y) * (d * y) = (d * e) * (y * y) := by
  calc
    (d * y) * (d * y) = (d * (y * d)) * y := by simp only [mul_assoc]
    _ = (d * e) * (y * y) := by simp only [h, mul_assoc]

private theorem twist_comm {A : Type} [Ring A] (x d y : A)
    (hd : Commute x d) (hxy : x * y = y * x + y) : x * (d * y) = (d * y) * x + d * y := by
  calc
    x * (d * y) = (x * d) * y := (mul_assoc x d y).symm
    _ = d * (x * y) := by rw [hd.eq, mul_assoc]
    _ = (d * y) * x + d * y := by rw [hxy, mul_add, mul_assoc]

private noncomputable def lineMap (k : Type) [Field k] [CharP k 2] (a b b' p q : k)
    (hb : b = quatNorm a p q * b') : Quat k a b →ₐ[k] Quat k a b' := by
  let x := gen k a b' 0
  let y := gen k a b' 1
  refine quatLift k a b x (line x p q * y) (gen_sqx k a b') ?_ ?_
  · have hxy : x * y = y * x + y := gen_comm k a b'
    have hyy : y * y = algebraMap k (Quat k a b') b' := gen_sqy k a b'
    have hy := mul_line x y p q (mul_gen_shift (k := k) x y hxy)
    rw [twist_square (line x p q) (line x (p + q) q) y hy,
      line_norm x a p q (gen_sqx k a b'), hyy,
      ← map_mul (algebraMap k (Quat k a b')) (quatNorm a p q) b', ← hb]
  · exact twist_comm x (line x p q) y (commute_line x p q) (gen_comm k a b')

private theorem lineMap_zero (k : Type) [Field k] [CharP k 2] (a b b' p q : k)
    (hb : b = quatNorm a p q * b') : lineMap k a b b' p q hb (gen k a b 0) = gen k a b' 0 := by
  simp only [lineMap, quatLift_apply, genValues_zero]

private theorem lineMap_one (k : Type) [Field k] [CharP k 2] (a b b' p q : k)
    (hb : b = quatNorm a p q * b') :
    lineMap k a b b' p q hb (gen k a b 1) = line (gen k a b' 0) p q * gen k a b' 1 := by
  simp only [lineMap, quatLift_apply, genValues_one]

private theorem quatNorm_add {k : Type} [Field k] [CharP k 2] (a p q : k) :
    quatNorm a (p + q) q = quatNorm a p q := by
  unfold quatNorm
  calc
    _ = p ^ 2 + p * q + a * q ^ 2 + ((p * q + p * q) + (q ^ 2 + q ^ 2)) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

private theorem quatNorm_scale {k : Type} [Field k] (a t p q : k) :
    quatNorm a (t * p) (t * q) = t ^ 2 * quatNorm a p q := by
  unfold quatNorm
  ring

private noncomputable def lineEquiv (k : Type) [Field k] [CharP k 2] (a b b' p q : k)
    (hn : quatNorm a p q ≠ 0) (hb : b = quatNorm a p q * b') : Quat k a b ≃ₐ[k] Quat k a b' := by
  let n := quatNorm a p q
  let r := n⁻¹ * (p + q)
  let s := n⁻¹ * q
  have hnInv : n⁻¹ * n = 1 := inv_mul_cancel₀ hn
  have hrs : quatNorm a r s = n⁻¹ := by
    change quatNorm a (n⁻¹ * (p + q)) (n⁻¹ * q) = n⁻¹
    rw [quatNorm_scale, quatNorm_add]
    change (n⁻¹) ^ 2 * n = n⁻¹
    rw [pow_two, mul_assoc, hnInv, mul_one]
  have hb' : b' = quatNorm a r s * b := by
    rw [hrs, hb, ← mul_assoc]
    change b' = n⁻¹ * n * b'
    rw [hnInv, one_mul]
  have hprod (c : k) : line (gen k a c 0) r s * line (gen k a c 0) p q = 1 := by
    let x := gen k a c 0
    change line x (n⁻¹ * (p + q)) (n⁻¹ * q) * line x p q = 1
    rw [line_scale, mul_assoc, (commute_lines x (p + q) q p q).eq,
      line_norm x a p q (gen_sqx k a c)]
    change algebraMap k (Quat k a c) (n⁻¹) * algebraMap k (Quat k a c) n = 1
    rw [← map_mul, hnInv, map_one]
  refine AlgEquiv.ofAlgHom (lineMap k a b b' p q hb) (lineMap k a b' b r s hb') ?_ ?_
  · apply quat_hom_ext k a b'
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, lineMap_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, lineMap_one, map_mul, map_line, lineMap_zero]
      rw [← mul_assoc, hprod b', one_mul]
  · apply quat_hom_ext k a b
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, lineMap_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, lineMap_one, map_mul, map_line, lineMap_zero]
      rw [← mul_assoc, (commute_lines (gen k a b 0) p q r s).eq, hprod b, one_mul]

theorem main_proof : ∀ (k : Type) [Field k] [CharP k 2] (a b a' b' u p q : k),
    b ≠ 0 → b' ≠ 0 → a = a' + (u ^ 2 + u) → p ^ 2 + p * q + a' * q ^ 2 ≠ 0 →
    b = (p ^ 2 + p * q + a' * q ^ 2) * b' →
    Nonempty (Quat k a b ≃ₐ[k] Quat k a' b') := by
  intro k _ _ a b a' b' u p q _ _ ha hn hb
  exact ⟨(shiftEquiv k a a' b u ha).trans (lineEquiv k a' b b' p q hn hb)⟩

end QuaternionNormProof

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := QuaternionNormProof.main_proof
