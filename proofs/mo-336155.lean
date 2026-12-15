import OMAStatements.S_mo_336155

namespace PrimeUltraproduct

open OMA.S_mo_336155

abbrev Family := ∀ p : Primes, ZMod p.1

variable (U : Ultrafilter Primes)

theorem mk_eq_iff (f g : Family) :
    mkUltra U f = mkUltra U g ↔ {p : Primes | f p = g p} ∈ (U : Filter Primes) :=
  Quotient.eq (r := ultraSetoid U) (x := f) (y := g)

theorem pointwise (f g : Family) (h : ∀ p, f p = g p) :
    mkUltra U f = mkUltra U g :=
  congrArg (mkUltra U) (funext h)

theorem representative (x : UltraFp U) : ∃ f : Family, mkUltra U f = x :=
  Quotient.exists_rep (show Quotient (ultraSetoid U) from x)

-- Unary and binary operations descend because a filter is closed under intersections.
def unary (op : ∀ p : Primes, ZMod p.1 → ZMod p.1) : UltraFp U → UltraFp U :=
  Quotient.map' (s₁ := ultraSetoid U) (s₂ := ultraSetoid U)
    (fun f p => op p (f p)) (by
      intro f g h
      change {p : Primes | f p = g p} ∈ (U : Filter Primes) at h
      change {p : Primes | op p (f p) = op p (g p)} ∈ (U : Filter Primes)
      exact Filter.mem_of_superset h fun p hp => congrArg (op p) hp)

def binary (op : ∀ p : Primes, ZMod p.1 → ZMod p.1 → ZMod p.1) :
    UltraFp U → UltraFp U → UltraFp U :=
  Quotient.map₂' (s₁ := ultraSetoid U) (s₂ := ultraSetoid U) (s₃ := ultraSetoid U)
    (fun f g p => op p (f p) (g p)) (by
      intro f f' hf g g' hg
      change {p : Primes | f p = f' p} ∈ (U : Filter Primes) at hf
      change {p : Primes | g p = g' p} ∈ (U : Filter Primes) at hg
      change {p : Primes | op p (f p) (g p) = op p (f' p) (g' p)} ∈ (U : Filter Primes)
      refine Filter.mem_of_superset (Filter.inter_mem hf hg) ?_
      intro p hp
      change f p = f' p ∧ g p = g' p at hp
      change op p (f p) (g p) = op p (f' p) (g' p)
      rw [hp.1, hp.2])

theorem coordinate_cancel (p : Primes) (a : ZMod p.1) (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  letI : NeZero p.1 := ⟨p.2.ne_zero⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
  apply ZMod.coe_mul_inv_eq_one
  apply Nat.Coprime.symm
  exact p.2.coprime_iff_not_dvd.mpr fun h => ha ((ZMod.natCast_eq_zero_iff k p.1).mpr h)

theorem cancel_on_representative (f : Family)
    (hf : mkUltra U f ≠ mkUltra U (fun _ => 0)) :
    mkUltra U (fun p => f p * (f p)⁻¹) = mkUltra U (fun _ => 1) := by
  have h : {p : Primes | f p = 0} ∉ U :=
    fun he => hf ((mk_eq_iff U f (fun _ => 0)).mpr he)
  have hc : {p : Primes | f p = 0}ᶜ ∈ (U : Filter Primes) :=
    (Ultrafilter.compl_mem_iff_notMem (f := U) (s := {p : Primes | f p = 0})).mpr h
  apply (mk_eq_iff U (fun p => f p * (f p)⁻¹) (fun _ => 1)).mpr
  exact Filter.mem_of_superset hc fun p hp => coordinate_cancel p (f p) hp

theorem distinct_constants : mkUltra U (fun _ => 1) ≠ mkUltra U (fun _ => 0) := by
  intro h
  obtain ⟨p, hp⟩ := Filter.nonempty_of_mem ((mk_eq_iff U (fun _ => 1) (fun _ => 0)).mp h)
  exact p.2.ne_one ((ZMod.one_eq_zero_iff (n := p.1)).mp hp)

def residues (n : ℕ) : Family := fun p => (n : ZMod p.1)

section Operations

local instance ultraZero : Zero (UltraFp U) := ⟨mkUltra U (fun _ => 0)⟩
local instance ultraOne : One (UltraFp U) := ⟨mkUltra U (fun _ => 1)⟩
local instance ultraAdd : Add (UltraFp U) := ⟨binary U (fun _ a b => a + b)⟩
local instance ultraNeg : Neg (UltraFp U) := ⟨unary U (fun _ a => -a)⟩
local instance ultraMul : Mul (UltraFp U) := ⟨binary U (fun _ a b => a * b)⟩
local instance ultraInv : Inv (UltraFp U) := ⟨unary U (fun _ a => a⁻¹)⟩

noncomputable local instance ultraRing : CommRing (UltraFp U) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := fun n => mkUltra U (residues n)
  natCast_zero := pointwise U (residues 0) (fun _ => 0) (fun p => Nat.cast_zero (R := ZMod p.1))
  natCast_succ n := pointwise U (residues (n + 1)) (fun p => residues n p + 1)
    (fun p => Nat.cast_succ (R := ZMod p.1) n)
  add_assoc x y z := by
    obtain ⟨f, rfl⟩ := representative U x
    obtain ⟨g, rfl⟩ := representative U y
    obtain ⟨k, rfl⟩ := representative U z
    exact pointwise U (fun p => f p + g p + k p) (fun p => f p + (g p + k p))
      (fun p => add_assoc (f p) (g p) (k p))
  add_comm x y := by
    obtain ⟨f, rfl⟩ := representative U x
    obtain ⟨g, rfl⟩ := representative U y
    exact pointwise U (fun p => f p + g p) (fun p => g p + f p) (fun p => add_comm (f p) (g p))
  zero_add x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => 0 + f p) f (fun p => zero_add (f p))
  add_zero x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => f p + 0) f (fun p => add_zero (f p))
  neg_add_cancel x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => -f p + f p) (fun _ => 0) (fun p => neg_add_cancel (f p))
  mul_assoc x y z := by
    obtain ⟨f, rfl⟩ := representative U x
    obtain ⟨g, rfl⟩ := representative U y
    obtain ⟨k, rfl⟩ := representative U z
    exact pointwise U (fun p => f p * g p * k p) (fun p => f p * (g p * k p))
      (fun p => mul_assoc (f p) (g p) (k p))
  mul_comm x y := by
    obtain ⟨f, rfl⟩ := representative U x
    obtain ⟨g, rfl⟩ := representative U y
    exact pointwise U (fun p => f p * g p) (fun p => g p * f p) (fun p => mul_comm (f p) (g p))
  one_mul x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => 1 * f p) f (fun p => one_mul (f p))
  mul_one x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => f p * 1) f (fun p => mul_one (f p))
  zero_mul x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => 0 * f p) (fun _ => 0) (fun p => zero_mul (f p))
  mul_zero x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact pointwise U (fun p => f p * 0) (fun _ => 0) (fun p => mul_zero (f p))
  left_distrib x y z := by
    obtain ⟨f, rfl⟩ := representative U x
    obtain ⟨g, rfl⟩ := representative U y
    obtain ⟨k, rfl⟩ := representative U z
    exact pointwise U (fun p => f p * (g p + k p)) (fun p => f p * g p + f p * k p)
      (fun p => left_distrib (f p) (g p) (k p))
  right_distrib x y z := by
    obtain ⟨f, rfl⟩ := representative U x
    obtain ⟨g, rfl⟩ := representative U y
    obtain ⟨k, rfl⟩ := representative U z
    exact pointwise U (fun p => (f p + g p) * k p) (fun p => f p * k p + g p * k p)
      (fun p => right_distrib (f p) (g p) (k p))

noncomputable def ultraField : Field (UltraFp U) where
  exists_pair_ne := ⟨mkUltra U (fun _ => 1), mkUltra U (fun _ => 0), distinct_constants U⟩
  inv_zero := pointwise U (fun p => (0 : ZMod p.1)⁻¹) (fun _ => 0) (fun p => ZMod.inv_zero p.1)
  mul_inv_cancel x := by
    obtain ⟨f, rfl⟩ := representative U x
    exact cancel_on_representative U f
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end Operations

theorem avoid_value (h : ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes)) (n : ℕ) :
    {p : Primes | p.1 ≠ n} ∈ (U : Filter Primes) := by
  by_cases hn : n.Prime
  · let q : Primes := ⟨n, hn⟩
    have hc : ({q} : Set Primes)ᶜ ∈ (U : Filter Primes) :=
      (Ultrafilter.compl_mem_iff_notMem (f := U) (s := {q})).mpr (h q)
    refine Filter.mem_of_superset hc ?_
    intro p hp
    change p ≠ q at hp
    change p.1 ≠ n
    exact fun e => hp (Subtype.ext e)
  · refine Filter.univ_mem' ?_
    intro p
    change p.1 ≠ n
    intro e
    exact hn (e ▸ p.2)

theorem above_bound (h : ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes)) (n : ℕ) :
    {p : Primes | n < p.1} ∈ (U : Filter Primes) := by
  induction n with
  | zero => exact Filter.univ_mem' fun p => p.2.pos
  | succ n ih =>
    refine Filter.mem_of_superset (Filter.inter_mem ih (avoid_value U h n.succ)) ?_
    intro p hp
    change n < p.1 ∧ p.1 ≠ n.succ at hp
    exact lt_of_le_of_ne (Nat.succ_le_of_lt hp.1) (Ne.symm hp.2)

theorem residues_injective_iff :
    Function.Injective (fun n : ℕ => mkUltra U (residues n)) ↔
      ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes) := by
  constructor
  · intro hinj p hp
    have he : mkUltra U (residues p.1) = mkUltra U (residues 0) := by
      apply (mk_eq_iff U (residues p.1) (residues 0)).mpr
      refine Filter.mem_of_superset hp ?_
      intro q hq
      change q = p at hq
      subst q
      exact (ZMod.natCast_self p.1).trans (Nat.cast_zero (R := ZMod p.1)).symm
    exact p.2.ne_zero (hinj he)
  · intro h m n he
    have hs := (mk_eq_iff U (residues m) (residues n)).mp he
    obtain ⟨p, hp, hm, hn⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem hs (Filter.inter_mem (above_bound U h m) (above_bound U h n)))
    change (m : ZMod p.1) = (n : ZMod p.1) at hp
    change m < p.1 at hm
    change n < p.1 at hn
    exact (ZMod.val_natCast_of_lt hm).symm.trans
      ((congrArg (fun x : ZMod p.1 => x.val) hp).trans (ZMod.val_natCast_of_lt hn))

theorem main_proof :
    ∀ U : Ultrafilter Primes,
      ∃ (_ : Field (UltraFp U)),
        (∀ f g : ∀ p : Primes, ZMod p.1,
          mkUltra U f + mkUltra U g = mkUltra U (fun p => f p + g p) ∧
          mkUltra U f * mkUltra U g = mkUltra U (fun p => f p * g p)) ∧
        (CharZero (UltraFp U) ↔ ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes)) := by
  intro U
  refine ⟨ultraField U, ?_, ?_⟩
  · intro f g
    exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨hinj⟩
      exact (residues_injective_iff U).mp hinj
    · intro h
      letI : Field (UltraFp U) := ultraField U
      exact ⟨(residues_injective_iff U).mpr h⟩

end PrimeUltraproduct

theorem OMA.solution : type_of% @OMA.S_mo_336155.main := PrimeUltraproduct.main_proof
