import OMAStatements.S_mo_88900

namespace CyclicGraphLimitProof

open OMA.S_mo_88900

private def period (k : ℕ) : ℕ := 3 * 4 ^ k

private theorem growth (k : ℕ) : k < 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (4 : ℕ) k]
    omega

private theorem growth_int (k : ℕ) : (k : ℤ) < (4 : ℤ) ^ k := by
  have h : (k : ℤ) < ((4 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr (growth k)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

private theorem period_pos (k : ℕ) : 0 < period k := by
  have h := growth k
  unfold period
  omega

private theorem period_cast (k : ℕ) : (period k : ℤ) = 3 * (4 : ℤ) ^ k := by
  simp only [period, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem period_dvd {i j : ℕ} (h : i ≤ j) : (period i : ℤ) ∣ (period j : ℤ) := by
  refine ⟨(4 : ℤ) ^ (j - i), ?_⟩
  rw [period_cast, period_cast, mul_assoc, ← pow_add, show i + (j - i) = j by omega]

private def residue (k : ℕ) (a : ℤ) : Fin (period k) :=
  ⟨(a % (period k : ℤ)).toNat,
    (Int.toNat_lt_toNat (Int.ofNat_lt.mpr (period_pos k))).mpr
      (Int.emod_lt_of_pos _ (Int.ofNat_lt.mpr (period_pos k)))⟩

private theorem residue_val (k : ℕ) (a : ℤ) :
    ((residue k a).val : ℤ) = a % (period k : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt (Int.ofNat_lt.mpr (period_pos k))))

private theorem fin_eq_of_int_eq {n : ℕ} {a b : Fin n}
    (h : (a.val : ℤ) = (b.val : ℤ)) : a = b :=
  Fin.ext (Int.ofNat_inj.mp h)

private theorem residue_cast (k : ℕ) (a : Fin (period k)) : residue k (a.val : ℤ) = a := by
  apply fin_eq_of_int_eq
  rw [residue_val, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.isLt)]

private theorem residue_reduce {i j : ℕ} (h : i ≤ j) (a : ℤ) :
    residue i ((residue j a).val : ℤ) = residue i a := by
  apply fin_eq_of_int_eq
  simp only [residue_val]
  exact Int.emod_emod_of_dvd a (period_dvd h)

private theorem residue_add (k : ℕ) (a z : ℤ) :
    residue k (((residue k a).val : ℤ) + z) = residue k (a + z) := by
  apply fin_eq_of_int_eq
  simp only [residue_val]
  let m : ℤ := period k
  change (a % m + z) % m = (a + z) % m
  calc
    (a % m + z) % m = (a % m + z % m) % m := by
      conv_lhs => rw [Int.add_emod, Int.emod_emod]
    _ = (a + z) % m := by
      conv_rhs => rw [Int.add_emod]

private theorem residue_add_multiple (k : ℕ) (a t : ℤ) :
    residue k (a + (period k : ℤ) * t) = residue k a := by
  apply fin_eq_of_int_eq
  simp only [residue_val, Int.add_mul_emod_self_left]

private theorem residue_period (k : ℕ) : residue k (period k : ℤ) = residue k 0 := by
  simpa only [zero_add, mul_one] using residue_add_multiple k 0 1

private theorem residue_inj_window (k : ℕ) {a b : ℤ} (h : residue k a = residue k b)
    (hl : -(period k : ℤ) < a - b) (hr : a - b < (period k : ℤ)) : a = b := by
  have hmod : a % (period k : ℤ) = b % (period k : ℤ) := by
    simpa only [residue_val] using congrArg (fun x : Fin (period k) => (x.val : ℤ)) h
  have hd : (period k : ℤ) ∣ a - b := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact hmod
  have hn : (a - b).natAbs < (period k : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    apply Int.ofNat_lt.mp
    rcases Int.natAbs_eq (a - b) with hab | hab <;> omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn)

private def step (k : ℕ) (a : Fin (period k)) : Fin (period k) :=
  residue k ((a.val : ℤ) + 1)

private def cycle (k : ℕ) : OrientedGraph where
  V := Fin (period k)
  E := Fin (period k)
  src := id
  tgt := step k

private theorem hom_eq {G H : OrientedGraph} {f g : G.Hom H}
    (hV : f.toV = g.toV) (hE : f.toE = g.toE) : f = g := by
  cases f with
  | mk fV fE fs ft =>
    cases g with
    | mk gV gE gs gt =>
      change fV = gV at hV
      change fE = gE at hE
      subst gV
      subst gE
      rfl

private def system : InverseSystem where
  obj := cycle
  map i j h :=
    { toV := fun a : Fin (period j) => residue i (a.val : ℤ)
      toE := fun a : Fin (period j) => residue i (a.val : ℤ)
      map_src _ := rfl
      map_tgt a := by
        change residue i ((residue j ((a.val : ℤ) + 1)).val : ℤ) =
          residue i (((residue i (a.val : ℤ)).val : ℤ) + 1)
        rw [residue_reduce h, residue_add] }
  map_id i := by
    apply hom_eq
    · exact funext (residue_cast i)
    · exact funext (residue_cast i)
  map_comp i j k hij hjk := by
    apply hom_eq
    · funext a
      exact (residue_reduce hij (a.val : ℤ)).symm
    · funext a
      exact (residue_reduce hij (a.val : ℤ)).symm

private theorem finiteV (k : ℕ) : Finite (system.obj k).V :=
  inferInstanceAs (Finite (Fin (period k)))

private theorem finiteE (k : ℕ) : Finite (system.obj k).E :=
  inferInstanceAs (Finite (Fin (period k)))

private theorem cycle_locallyFinite (k : ℕ) : (system.obj k).IsLocallyFinite := by
  letI := finiteE k
  intro v
  exact ⟨inferInstance, inferInstance⟩

private abbrev Vertex :=
  {x : ∀ k, Fin (period k) // ∀ i j : ℕ, i ≤ j → residue i ((x j).val : ℤ) = x i}

private def shift (x : Vertex) (z : ℤ) : Vertex :=
  ⟨fun k => residue k (((x.val k).val : ℤ) + z), by
    intro i j h
    change residue i ((residue j (((x.val j).val : ℤ) + z)).val : ℤ) =
      residue i (((x.val i).val : ℤ) + z)
    have hx := x.property i j h
    change residue i ((x.val j).val : ℤ) = x.val i at hx
    rw [residue_reduce h, ← residue_add, hx]⟩

private theorem shift_zero (x : Vertex) : shift x 0 = x := by
  apply Subtype.ext
  funext k
  change residue k (((x.val k).val : ℤ) + 0) = x.val k
  rw [add_zero, residue_cast]

private theorem shift_add (x : Vertex) (z w : ℤ) :
    shift (shift x z) w = shift x (z + w) := by
  apply Subtype.ext
  funext k
  change residue k (((residue k (((x.val k).val : ℤ) + z)).val : ℤ) + w) =
    residue k (((x.val k).val : ℤ) + (z + w))
  rw [residue_add, add_assoc]

private theorem shift_back (x : Vertex) : shift (shift x 1) (-1) = x := by
  calc
    shift (shift x 1) (-1) = shift x (1 + -1) := shift_add x 1 (-1)
    _ = x := (congrArg (shift x) (show (1 : ℤ) + -1 = 0 by decide)).trans (shift_zero x)

private theorem shift_free (x : Vertex) : Function.Injective (shift x) := by
  intro z w h
  let k := (z - w).natAbs
  have hb : ((z - w).natAbs : ℤ) < (4 : ℤ) ^ k := growth_int k
  have hp := period_cast k
  have hl : -(period k : ℤ) < z - w := by
    rcases Int.natAbs_eq (z - w) with hh | hh <;> omega
  have hr : z - w < (period k : ℤ) := by
    rcases Int.natAbs_eq (z - w) with hh | hh <;> omega
  have he : residue k (((x.val k).val : ℤ) + z) =
      residue k (((x.val k).val : ℤ) + w) :=
    congrArg (fun y : Vertex => y.val k) h
  have hz := residue_inj_window k he (by omega) (by omega)
  omega

private theorem limit_locallyFinite : system.projLimit.IsLocallyFinite := by
  intro v
  constructor
  · refine Finite.of_injective (fun _ => ()) ?_
    intro a b _
    apply Subtype.ext
    exact a.property.trans b.property.symm
  · refine Finite.of_injective (fun _ => ()) ?_
    intro a b _
    apply Subtype.ext
    have hab : shift (a.val : Vertex) 1 = shift (b.val : Vertex) 1 :=
      a.property.trans b.property.symm
    have he := congrArg (fun x : Vertex => shift x (-1)) hab
    exact (shift_back (a.val : Vertex)).symm.trans (he.trans (shift_back (b.val : Vertex)))

private def origin : Vertex :=
  ⟨fun k => residue k 0, fun _ _ h => residue_reduce h 0⟩

private theorem offset_compatible (i j : ℕ) (h : i ≤ j) :
    residue i ((4 : ℤ) ^ j) = residue i ((4 : ℤ) ^ i) := by
  refine Nat.le_induction rfl (fun j hij ih => ?_) j h
  obtain ⟨t, ht⟩ := period_dvd hij
  have he : (4 : ℤ) ^ (j + 1) = (4 : ℤ) ^ j + (period j : ℤ) := by
    rw [pow_succ, period_cast]
    ring
  rw [he, ht, residue_add_multiple]
  exact ih

private def offset : Vertex :=
  ⟨fun k => residue k ((4 : ℤ) ^ k), by
    intro i j h
    exact (residue_reduce h ((4 : ℤ) ^ j)).trans (offset_compatible i j h)⟩

private theorem shift_origin_ne_offset (z : ℤ) : shift origin z ≠ offset := by
  intro h
  let k := z.natAbs
  have hb : (z.natAbs : ℤ) < (4 : ℤ) ^ k := growth_int k
  have hp := period_cast k
  have he := congrArg (fun x : Vertex => x.val k) h
  change residue k (((residue k 0).val : ℤ) + z) = residue k ((4 : ℤ) ^ k) at he
  rw [residue_add, zero_add] at he
  have hl : -(period k : ℤ) < z - (4 : ℤ) ^ k := by
    rcases Int.natAbs_eq z with hz | hz <;> omega
  have hr : z - (4 : ℤ) ^ k < (period k : ℤ) := by
    rcases Int.natAbs_eq z with hz | hz <;> omega
  have hz := residue_inj_window k he hl hr
  rcases Int.natAbs_eq z with hsign | hsign <;> omega

private def orbit : Setoid Vertex where
  r x y := ∃ z : ℤ, shift x z = y
  iseqv := ⟨fun x => ⟨0, shift_zero x⟩, by
    rintro x y ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [← hz, shift_add, add_neg_cancel, shift_zero], by
    rintro x y u ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    rw [← shift_add, hz, hw]⟩

private noncomputable def orbitBase (x : Vertex) : Vertex :=
  (Quotient.mk orbit x).out

private theorem orbitBase_spec (x : Vertex) : ∃ z : ℤ, shift (orbitBase x) z = x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk orbit x))

private theorem orbitBase_shift (x : Vertex) (z : ℤ) : orbitBase (shift x z) = orbitBase x := by
  have h : Quotient.mk orbit x = Quotient.mk orbit (shift x z) :=
    Quotient.sound (show orbit.r x (shift x z) from ⟨z, rfl⟩)
  exact congrArg (fun q : Quotient orbit => q.out) h.symm

private noncomputable def coordinate (x : Vertex) : ℤ :=
  Classical.choose (orbitBase_spec x)

private theorem coordinate_spec (x : Vertex) : shift (orbitBase x) (coordinate x) = x :=
  Classical.choose_spec (orbitBase_spec x)

private theorem coordinate_shift (x : Vertex) (z : ℤ) :
    coordinate (shift x z) = coordinate x + z := by
  apply shift_free (orbitBase x)
  rw [← shift_add, coordinate_spec]
  simpa only [orbitBase_shift] using coordinate_spec (shift x z)

private noncomputable def intPotential (g : ℤ → ℂ) (z : ℤ) : ℂ :=
  Int.inductionOn' (motive := fun _ => ℂ) z 0 0
    (fun n _ a => a + g n) (fun n _ a => a - g (n - 1))

private theorem intPotential_succ (g : ℤ → ℂ) (z : ℤ) :
    intPotential g (z + 1) - intPotential g z = g z := by
  by_cases hz : 0 ≤ z
  · have h : intPotential g (z + 1) = intPotential g z + g z :=
      Int.inductionOn'_add_one (motive := fun _ => ℂ) (zero := 0)
        (succ := fun n _ a => a + g n) (pred := fun n _ a => a - g (n - 1)) hz
    rw [h]
    ring
  · have hz' : z + 1 ≤ 0 := by omega
    have h : intPotential g (z + 1 - 1) = intPotential g (z + 1) - g (z + 1 - 1) :=
      Int.inductionOn'_sub_one (motive := fun _ => ℂ) (zero := 0)
        (succ := fun n _ a => a + g n) (pred := fun n _ a => a - g (n - 1)) hz'
    rw [show z + 1 - 1 = z by omega] at h
    rw [h]
    ring

private theorem ordinary_limit_zero (x : H1 system.projLimit) : x = 0 := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro g
  let cochain : Vertex → ℂ := g
  let potential (b : Vertex) (n : ℤ) := intPotential (fun z => cochain (shift b z)) n
  let f : Vertex → ℂ := fun v => potential (orbitBase v) (coordinate v)
  have hf (v : Vertex) : f (shift v 1) - f v = cochain v := by
    have hs : f (shift v 1) = potential (orbitBase v) (coordinate v + 1) :=
      congrArg₂ potential (orbitBase_shift v 1) (coordinate_shift v 1)
    calc
      f (shift v 1) - f v = potential (orbitBase v) (coordinate v + 1) - f v :=
        congrArg (fun t : ℂ => t - f v) hs
      _ = cochain (shift (orbitBase v) (coordinate v)) :=
        intPotential_succ (fun z => cochain (shift (orbitBase v) z)) (coordinate v)
      _ = cochain v := congrArg cochain (coordinate_spec v)
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range (coboundary system.projLimit))).mpr
  refine LinearMap.mem_range.mpr ⟨f, ?_⟩
  change (fun v : Vertex => f (shift v 1) - f v) = cochain
  exact funext hf

private theorem ray_zero (f : Vertex →₀ ℂ) (v : ℕ → Vertex) (hv : Function.Injective v)
    (h : ∀ n, f (v (n + 1)) = f (v n)) : f (v 0) = 0 := by
  by_contra h₀
  have hne (n : ℕ) : f (v n) ≠ 0 := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact (h n).trans_ne ih
  letI : Finite (↑f.support : Set Vertex) := Set.finite_coe_iff.mpr f.support.finite_toSet
  let emb : ℕ → (↑f.support : Set Vertex) :=
    fun n => ⟨v n, Finsupp.mem_support_iff.mpr (hne n)⟩
  letI : Finite ℕ := Finite.of_injective emb (by
    intro a b hab
    exact hv (congrArg Subtype.val hab))
  exact not_finite ℕ

private theorem compact_jump_zero (f : Vertex →₀ ℂ) (a : Vertex)
    (h : ∀ z : ℤ, z ≠ 0 → f (shift a (z + 1)) - f (shift a z) = 0) :
    f (shift a 1) - f (shift a 0) = 0 := by
  have hpos := ray_zero f (fun n => shift a ((n : ℤ) + 1)) (by
    intro i j eq
    have hi := shift_free a eq
    omega) (by
    intro n
    change f (shift a (((n + 1 : ℕ) : ℤ) + 1)) = f (shift a ((n : ℤ) + 1))
    rw [show (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 1 + 1 by omega]
    exact sub_eq_zero.mp (h ((n : ℤ) + 1) (by omega)))
  have hneg := ray_zero f (fun n => shift a (-(n : ℤ))) (by
    intro i j eq
    have hi := shift_free a eq
    omega) (by
    intro n
    have hn := h (-((n + 1 : ℕ) : ℤ)) (by omega)
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hn
    exact (sub_eq_zero.mp hn).symm)
  simpa only [Nat.cast_zero, zero_add, neg_zero] using sub_eq_zero.mpr (hpos.trans hneg.symm)

private noncomputable def ordinaryQ (G : OrientedGraph) : (G.E → ℂ) →ₗ[ℂ] H1 G :=
  (LinearMap.range (coboundary G)).mkQ

private noncomputable def compactQ (G : OrientedGraph) (h : G.IsLocallyFinite) :
    (G.E →₀ ℂ) →ₗ[ℂ] Hc1 G h :=
  (LinearMap.range (coboundaryC G h)).mkQ

private theorem compact_class_ne_zero (a : Vertex) (g : Vertex →₀ ℂ)
    (hg : ∀ z : ℤ, z ≠ 0 → g (shift a z) = 0) (ha : g a ≠ 0) :
    compactQ system.projLimit limit_locallyFinite g ≠ 0 := by
  intro he
  change (Submodule.Quotient.mk g : Hc1 system.projLimit limit_locallyFinite) = 0 at he
  let d := coboundaryC system.projLimit limit_locallyFinite
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero d.range).mp he)
  have heval (z : ℤ) : f (shift a (z + 1)) - f (shift a z) = g (shift a z) := by
    have hx := congrArg (fun u : Vertex →₀ ℂ => u (shift a z)) hf
    change f (shift (shift a z) 1) - f (shift a z) = g (shift a z) at hx
    simpa only [shift_add] using hx
  have hz := compact_jump_zero f a (fun z hz => (heval z).trans (hg z hz))
  apply ha
  simpa only [zero_add, shift_zero] using (heval 0).symm.trans hz

private noncomputable def spike (a : Vertex) : Vertex →₀ ℂ :=
  Finsupp.single a 1

private noncomputable def spikeClass (a : Vertex) : Hc1 system.projLimit limit_locallyFinite :=
  compactQ system.projLimit limit_locallyFinite (spike a)

private theorem spikeClass_ne_zero (a : Vertex) : spikeClass a ≠ 0 := by
  apply compact_class_ne_zero a (spike a)
  · intro z hz
    exact Finsupp.single_eq_of_ne (fun he => hz (shift_free a (he.trans (shift_zero a).symm)))
  · change Finsupp.single a (1 : ℂ) a ≠ 0
    rw [Finsupp.single_eq_same]
    exact one_ne_zero

private theorem originClass_ne_smul (c : ℂ) : spikeClass origin ≠ c • spikeClass offset := by
  intro h
  have hsep : origin ≠ offset := by
    simpa only [shift_zero] using shift_origin_ne_offset 0
  have hn := compact_class_ne_zero origin (spike origin - c • spike offset) (by
    intro z hz
    have hne : shift origin z ≠ origin :=
      fun he => hz (shift_free origin (he.trans (shift_zero origin).symm))
    change Finsupp.single origin (1 : ℂ) (shift origin z) -
      c * Finsupp.single offset (1 : ℂ) (shift origin z) = 0
    rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne (shift_origin_ne_offset z),
      mul_zero, sub_zero]) (by
    change Finsupp.single origin (1 : ℂ) origin - c * Finsupp.single offset (1 : ℂ) origin ≠ 0
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hsep, mul_zero, sub_zero]
    exact one_ne_zero)
  apply hn
  let Q : (Vertex →₀ ℂ) →ₗ[ℂ] Hc1 system.projLimit limit_locallyFinite :=
    compactQ system.projLimit limit_locallyFinite
  change Q (spike origin - c • spike offset) = 0
  calc
    Q (spike origin - c • spike offset) = Q (spike origin) - Q (c • spike offset) :=
      Q.map_sub _ _
    _ = Q (spike origin) - c • Q (spike offset) :=
      congrArg (fun t => Q (spike origin) - t) (Q.map_smul c (spike offset))
    _ = 0 := sub_eq_zero.mpr h

private noncomputable def partialSum (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => partialSum g n + g n

private theorem partialSum_succ (g : ℕ → ℂ) (n : ℕ) :
    partialSum g (n + 1) = partialSum g n + g n := rfl

private theorem period_complex_ne_zero (k : ℕ) : (period k : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (period_pos k))

private theorem cycle_decompose (k : ℕ) (g : Fin (period k) → ℂ) :
    ∃ (c : ℂ) (f : Fin (period k) → ℂ), ∀ e, f (step k e) - f e = g e - c := by
  let u : ℕ → ℂ := fun n => g (residue k (n : ℤ))
  let c : ℂ := partialSum u (period k) / (period k : ℂ)
  let f : Fin (period k) → ℂ := fun e => partialSum u e.val - (e.val : ℂ) * c
  have hc : (period k : ℂ) * c = partialSum u (period k) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (period_complex_ne_zero k)
  have hf (n : ℕ) (hn : n ≤ period k) :
      f (residue k (n : ℤ)) = partialSum u n - (n : ℂ) * c := by
    rcases lt_or_eq_of_le hn with hlt | heq
    · have hval : (residue k (n : ℤ)).val = n := by
        apply Int.ofNat_inj.mp
        rw [residue_val, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]
      change partialSum u (residue k (n : ℤ)).val - ((residue k (n : ℤ)).val : ℂ) * c = _
      rw [hval]
    · subst n
      rw [residue_period, hc, sub_self]
      have hval : (residue k 0).val = 0 := by
        apply Int.ofNat_inj.mp
        simp only [residue_val, Int.zero_emod, Nat.cast_zero]
      change partialSum u (residue k 0).val - ((residue k 0).val : ℂ) * c = 0
      rw [hval]
      simp only [partialSum, Nat.cast_zero, zero_mul, sub_zero]
  refine ⟨c, f, fun e => ?_⟩
  have h₀ := hf e.val e.isLt.le
  rw [residue_cast] at h₀
  have h₁ := hf (e.val + 1) (by have := e.isLt; omega)
  have hs : step k e = residue k ((e.val + 1 : ℕ) : ℤ) := by
    change residue k ((e.val : ℤ) + 1) = residue k ((e.val + 1 : ℕ) : ℤ)
    rw [Nat.cast_succ]
  have hu : u e.val = g e := by
    change g (residue k (e.val : ℤ)) = g e
    rw [residue_cast]
  rw [hs, h₁, h₀, partialSum_succ, hu, Nat.cast_succ]
  ring

private noncomputable def constantMap (k : ℕ) : ℂ →ₗ[ℂ] H1 (system.obj k) :=
  (ordinaryQ (system.obj k)).comp
    (LinearMap.const : ℂ →ₗ[ℂ] ((system.obj k).E → ℂ))

private theorem constantMap_surjective (k : ℕ) : Function.Surjective (constantMap k) := by
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro g
  obtain ⟨c, f, hf⟩ := cycle_decompose k g
  refine ⟨c, Eq.symm ?_⟩
  change (Submodule.Quotient.mk g : H1 (system.obj k)) =
    Submodule.Quotient.mk (fun _ : (system.obj k).E => c)
  apply (Submodule.Quotient.eq _).mpr
  let p : (system.obj k).V → ℂ := f
  refine LinearMap.mem_range.mpr ⟨p, ?_⟩
  funext e
  exact hf e

private theorem constantMap_eq_zero (k : ℕ) (c : ℂ) (h : constantMap k c = 0) : c = 0 := by
  change (Submodule.Quotient.mk (fun _ : (system.obj k).E => c) : H1 (system.obj k)) = 0 at h
  let d := coboundary (system.obj k)
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero d.range).mp h)
  let f : Fin (period k) → ℂ := p
  have htel (n : ℕ) :
      f (residue k (n : ℤ)) = f (residue k 0) + (n : ℂ) * c := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      have he := congrFun hp (residue k (n : ℤ))
      change f (step k (residue k (n : ℤ))) - f (residue k (n : ℤ)) = c at he
      change f (residue k (((residue k (n : ℤ)).val : ℤ) + 1)) -
        f (residue k (n : ℤ)) = c at he
      rw [residue_add] at he
      rw [Nat.cast_succ (R := ℤ) n, Nat.cast_succ (R := ℂ) n, sub_eq_iff_eq_add.mp he, ih]
      ring
  have hm := htel (period k)
  rw [residue_period] at hm
  have hc : (period k : ℂ) * c = 0 :=
    add_left_cancel (hm.symm.trans (add_zero _).symm)
  exact (mul_eq_zero.mp hc).resolve_left (period_complex_ne_zero k)

private theorem constantMap_injective (k : ℕ) : Function.Injective (constantMap k) := by
  intro a b h
  apply sub_eq_zero.mp
  apply constantMap_eq_zero k
  rw [map_sub, h, sub_self]

private abbrev CompactStage (k : ℕ) := Hc1 (system.obj k) (cycle_locallyFinite k)

private noncomputable def finiteCochain (k : ℕ) (g : Fin (period k) → ℂ) :
    Fin (period k) →₀ ℂ :=
  Finsupp.ofSupportFinite g (Set.toFinite _)

private noncomputable def compactGenerator (k : ℕ) : CompactStage k :=
  compactQ (system.obj k) (cycle_locallyFinite k) (finiteCochain k (fun _ => 1))

private theorem compactStage_span (k : ℕ) (x : CompactStage k) :
    ∃ c : ℂ, x = c • compactGenerator k := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro g
  obtain ⟨c, f, hf⟩ := cycle_decompose k g
  refine ⟨c, ?_⟩
  let Q := compactQ (system.obj k) (cycle_locallyFinite k)
  let u : (system.obj k).E →₀ ℂ := finiteCochain k (fun _ => 1)
  change Q g = c • Q u
  refine Eq.trans ?_ (Q.map_smul c u)
  change (Submodule.Quotient.mk g : CompactStage k) = Submodule.Quotient.mk (c • u)
  apply (Submodule.Quotient.eq _).mpr
  let p : (system.obj k).V →₀ ℂ := finiteCochain k f
  refine LinearMap.mem_range.mpr ⟨p, Finsupp.ext fun e => ?_⟩
  change f (step k e) - f e = g e - c * 1
  exact (hf e).trans (congrArg (fun t : ℂ => g e - t) (mul_one c).symm)

private noncomputable def compactTransition (i j : ℕ) (h : i ≤ j) :
    CompactStage i →ₗ[ℂ] CompactStage j :=
  letI := finiteV j
  letI := finiteE j
  pullbackHc1 (cycle_locallyFinite j) (cycle_locallyFinite i) (system.map i j h)

private abbrev CompactLimit := Module.DirectLimit CompactStage compactTransition

private theorem compact_not_equiv :
    IsEmpty (Hc1 system.projLimit limit_locallyFinite ≃ₗ[ℂ] CompactLimit) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨i, x, y, hx, hy⟩ :=
    Module.DirectLimit.exists_of₂ (e (spikeClass origin)) (e (spikeClass offset))
  obtain ⟨a, ha⟩ := compactStage_span i x
  obtain ⟨b, hb⟩ := compactStage_span i y
  let w := Module.DirectLimit.of ℂ ℕ CompactStage compactTransition i (compactGenerator i)
  have h₁ : e (spikeClass origin) = a • w := hx.symm.trans (by rw [ha, map_smul])
  have h₂ : e (spikeClass offset) = b • w := hy.symm.trans (by rw [hb, map_smul])
  have hb₀ : b ≠ 0 := by
    intro hbzero
    apply spikeClass_ne_zero offset
    apply e.injective
    rw [h₂, hbzero, zero_smul, map_zero]
  apply originClass_ne_smul (a * b⁻¹)
  apply e.injective
  rw [map_smul, h₁, h₂, smul_smul, mul_assoc, inv_mul_cancel₀ hb₀, mul_one]

private abbrev OrdinaryStage (k : ℕ) := H1 (system.obj k)

private noncomputable def ordinaryTransition (i j : ℕ) (h : i ≤ j) :
    OrdinaryStage i →ₗ[ℂ] OrdinaryStage j :=
  pullbackH1 (system.map i j h)

private abbrev OrdinaryLimit := Module.DirectLimit OrdinaryStage ordinaryTransition

private noncomputable def stageReadout (k : ℕ) : OrdinaryStage k →ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (constantMap k)
    ⟨constantMap_injective k, constantMap_surjective k⟩).symm.toLinearMap

private theorem stageReadout_const (k : ℕ) (c : ℂ) : stageReadout k (constantMap k c) = c :=
  LinearEquiv.ofBijective_symm_apply_apply (constantMap k) c

private theorem ordinaryTransition_const (i j : ℕ) (h : i ≤ j) (c : ℂ) :
    ordinaryTransition i j h (constantMap i c) = constantMap j c := by
  change pullbackH1 (system.map i j h)
    (Submodule.Quotient.mk (fun _ : (system.obj i).E => c)) =
      Submodule.Quotient.mk (fun _ : (system.obj j).E => c)
  simp only [pullbackH1, Submodule.mapQ_apply] <;> rfl

private theorem stageReadout_compatible (i j : ℕ) (h : i ≤ j) (x : OrdinaryStage i) :
    stageReadout j (ordinaryTransition i j h x) = stageReadout i x := by
  obtain ⟨c, rfl⟩ := constantMap_surjective i x
  rw [ordinaryTransition_const, stageReadout_const, stageReadout_const]

private noncomputable def limitReadout : OrdinaryLimit →ₗ[ℂ] ℂ :=
  Module.DirectLimit.lift ℂ ℕ OrdinaryStage ordinaryTransition stageReadout stageReadout_compatible

private theorem ordinary_not_equiv : IsEmpty (H1 system.projLimit ≃ₗ[ℂ] OrdinaryLimit) := by
  refine ⟨fun e => ?_⟩
  let w := Module.DirectLimit.of ℂ ℕ OrdinaryStage ordinaryTransition 0 (constantMap 0 1)
  have hw : limitReadout w = 1 := by
    change Module.DirectLimit.lift ℂ ℕ OrdinaryStage ordinaryTransition
      stageReadout stageReadout_compatible
      (Module.DirectLimit.of ℂ ℕ OrdinaryStage ordinaryTransition 0 (constantMap 0 1)) = 1
    rw [Module.DirectLimit.lift_of, stageReadout_const]
  have hzero : w = 0 := by
    calc
      w = e (e.symm w) := (e.apply_symm_apply w).symm
      _ = 0 := by rw [ordinary_limit_zero (e.symm w), map_zero]
  rw [hzero, map_zero] at hw
  exact zero_ne_one hw

theorem main_proof :
    ∃ (S : InverseSystem) (hfinV : ∀ k, Finite (S.obj k).V) (hfinE : ∀ k, Finite (S.obj k).E)
      (hloc : ∀ k, (S.obj k).IsLocallyFinite) (hX : S.projLimit.IsLocallyFinite),
      IsEmpty (Hc1 S.projLimit hX ≃ₗ[ℂ]
        Module.DirectLimit (fun k => Hc1 (S.obj k) (hloc k))
          (fun i j hij =>
            letI := hfinV j
            letI := hfinE j
            pullbackHc1 (hloc j) (hloc i) (S.map i j hij))) ∧
      IsEmpty (H1 S.projLimit ≃ₗ[ℂ]
        Module.DirectLimit (fun k => H1 (S.obj k))
          (fun i j hij => pullbackH1 (S.map i j hij))) := by
  exact ⟨system, finiteV, finiteE, cycle_locallyFinite, limit_locallyFinite,
    compact_not_equiv, ordinary_not_equiv⟩

end CyclicGraphLimitProof

theorem OMA.solution : type_of% @OMA.S_mo_88900.main := CyclicGraphLimitProof.main_proof
