import Mathlib

/-!
Exact length-37 witness for the symmetric three-error-correcting qubit code.
The final declaration is LeGenAI.SymmetricThreeErrors.Witness.exists_length37.
It proves existence only. This file depends solely on Mathlib.

Construction provenance: the binary icosahedral symmetry at n=37 was reported
by Giannisis Manes, Subramanian and Jiang, arXiv:2610.00561, Table S1.
We started from the seven-qubit covariant (U,V)=(x^7+7x²y⁵,7x⁵y²−y^7).
For (f,g)_r the rth transvectant, take primitive integer forms
F=(U,V)_1, H=(F,F)_2 and T=(F,H)_1 (up to common signs).
The two degree-37 pairs come from (U,V)T and ((U,F)_1,(V,F)_1)H.
In a primitive rational basis the mixing parameter is
(159820+i√10489791375)/186925. The integer tables below are sufficient
to verify the result independently of the symmetry-based derivation.
-/

namespace LeGenAI.SymmetricThreeErrors

open scoped BigOperators
noncomputable section

inductive Pauli | id | X | Y | Z
  deriving DecidableEq

instance : Fintype Pauli where
  elems := {Pauli.id, Pauli.X, Pauli.Y, Pauli.Z}
  complete := fun x => by cases x <;> simp

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Bits n → ℂ
abbrev Word (n : ℕ) := Fin n → Pauli

def Symmetric {n : ℕ} (u : State n) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) (s : Bits n), u (s ∘ e) = u s

def outBit : Pauli → Bool → Bool
  | .id, b | .Z, b => b
  | .X, b | .Y, b => !b

def phase : Pauli → Bool → ℂ
  | .id, _ | .X, _ => 1
  | .Y, false => Complex.I
  | .Y, true => -Complex.I
  | .Z, false => 1
  | .Z, true => -1

/-- Sum over input strings. The bra is evaluated on the Pauli-flipped output. -/
def entry {n : ℕ} (u v : State n) (p : Word n) : ℂ :=
  ∑ s : Bits n, star (u (fun i => outBit (p i) (s i))) *
    (∏ i, phase (p i) (s i)) * v s

def count {n : ℕ} (p : Word n) (a : Pauli) : ℕ :=
  Fintype.card {i // p i = a}

def weight {n : ℕ} (p : Word n) := count p .X + count p .Y + count p .Z

theorem entry_relabel {n : ℕ} {u v : State n} (hu : Symmetric u) (hv : Symmetric v)
    (p : Word n) (e : Equiv.Perm (Fin n)) : entry u v (p ∘ e) = entry u v p := by
  let relabel : Bits n ≃ Bits n :=
    { toFun := fun s => s ∘ e.symm
      invFun := fun s => s ∘ e
      left_inv := by intro s; funext i; simp [Function.comp]
      right_inv := by intro s; funext i; simp [Function.comp] }
  apply Fintype.sum_equiv relabel
  intro s
  have hbra := hu e (fun i => outBit (p i) (s (e.symm i)))
  have hphase : (∏ i, phase (p (e i)) (s i)) =
      ∏ i, phase (p i) (s (e.symm i)) := by
    apply Fintype.prod_equiv e
    intro i
    simp
  simp only [Function.comp_def, Equiv.symm_apply_apply] at hbra
  change star (u (fun i => outBit (p (e i)) (s i))) * _ * v s =
    star (u (fun i => outBit (p i) (s (e.symm i)))) * _ * v (s ∘ e.symm)
  rw [hbra, hv e.symm]
  exact congrArg (fun z => star (u (fun i => outBit (p i) (s (e.symm i)))) * z * v s) hphase

theorem entry_of_counts {n : ℕ} {u v : State n} (hu : Symmetric u) (hv : Symmetric v)
    {p q : Word n} (h : ∀ a, count p a = count q a) : entry u v p = entry u v q := by
  let bij (a : Pauli) : {i // p i = a} ≃ {j // q j = a} := Fintype.equivOfCardEq (h a)
  let e := Equiv.ofFiberEquiv bij
  have he : p = q ∘ e := funext fun i => (Equiv.ofFiberEquiv_map bij i).symm
  rw [he, entry_relabel hu hv]

def scalarCompression {n : ℕ} (c : Fin 2 → State n) (p : Word n) : Prop :=
  ∃ z : ℂ, ∀ a b, entry (c a) (c b) p = if a = b then z else 0

def blocks (n x y z : ℕ) (h : x+y+z ≤ n) : List.Vector Pauli n :=
  ⟨List.replicate x .X ++ List.replicate y .Y ++ List.replicate z .Z ++
      List.replicate (n-(x+y+z)) .id, by simp; omega⟩

theorem count_blocks (n x y z : ℕ) (h : x+y+z ≤ n) (a : Pauli) :
    count (blocks n x y z h).get a =
    match a with | .id => n-(x+y+z) | .X => x | .Y => y | .Z => z := by
  rw [count, Fintype.card_subtype, Fin.card_filter_univ_eq_vector_get_eq_count]
  cases a <;> simp [blocks, List.count_replicate, List.Vector.toList]

theorem count_sum {n : ℕ} (p : Word n) :
    count p .id + weight p = n := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv p)
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  have hall : (Finset.univ : Finset Pauli) = {.id, .X, .Y, .Z} := by decide
  simpa [count, weight, hall, add_assoc] using h

/-- Full weight-six test, equivalent in both directions for every block length. -/
theorem compressions_iff_blocks {n : ℕ} (c : Fin 2 → State n) (hc : ∀ a, Symmetric (c a)) :
    (∀ p : Word n, weight p ≤ 6 → scalarCompression c p) ↔
    (∀ x y z : ℕ, ∀ h : x+y+z ≤ n, x+y+z ≤ 6 →
      scalarCompression c (blocks n x y z h).get) := by
  constructor
  · intro test x y z h hk
    apply test
    simpa [weight, count_blocks] using hk
  · intro test p hp
    have hs := count_sum p
    have hle : count p .X + count p .Y + count p .Z ≤ n := by
      have h : weight p ≤ n := by omega
      exact h
    let q := (blocks n (count p .X) (count p .Y) (count p .Z) hle).get
    have hcounts (a : Pauli) : count p a = count q a := by
      dsimp [q]
      rw [count_blocks]
      cases a <;> simp [weight] at hs ⊢
      omega
    obtain ⟨value, hvalue⟩ := test _ _ _ hle hp
    exact ⟨value, fun a b => (entry_of_counts (hc a) (hc b) hcounts).trans (hvalue a b)⟩

def profileSet := (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter
  (fun t => t.1.val + t.2.1.val + t.2.2.val ≤ 6)

set_option maxRecDepth 8192 in
theorem number_of_profiles : profileSet.card = 84 := by decide

def orthonormal {n : ℕ} (c : Fin 2 → State n) : Prop :=
  ∀ a b, (∑ s : Bits n, star (c a s) * c b s) = if a = b then 1 else 0

def admissible (n : ℕ) : Prop :=
  ∃ c : Fin 2 → State n, orthonormal c ∧ (∀ a, Symmetric (c a)) ∧
    ∀ p : Word n, weight p ≤ 6 → scalarCompression c p

/-- Matches the non-identity support count in the public statement draft. -/
theorem weight_eq_support {n : ℕ} (p : Word n) :
    weight p = (Finset.univ.filter (fun i => p i ≠ .id)).card := by
  have ht := count_sum p
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => p i = Pauli.id)
  rw [count, Fintype.card_subtype] at ht
  simp only [Finset.card_univ, Fintype.card_fin] at h
  change (Finset.univ.filter (fun i => p i = .id)).card + (Finset.univ.filter (fun i => p i ≠ .id)).card = n at h
  omega

def ones {n : ℕ} (s : Bits n) : Fin (n+1) :=
  ⟨Fintype.card {i // s i = true}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_le_of_injective _ (Subtype.val_injective :
      Function.Injective (@Subtype.val (Fin n) (fun i => s i = true))))⟩

def representative {n : ℕ} (w : Fin (n+1)) : Bits n := fun i => decide (i.val < w.val)

theorem ones_representative {n : ℕ} (w : Fin (n+1)) : ones (representative w) = w := by
  apply Fin.ext
  simp [ones, representative, Fintype.card_subtype, Fin.card_filter_val_lt,
    Nat.min_eq_right (Nat.le_of_lt_succ w.isLt)]

theorem symmetric_same_weight {n : ℕ} {c : State n} (hc : Symmetric c)
    {s t : Bits n} (h : ones s = ones t) : c s = c t := by
  have counts (a : Bool) : Fintype.card {i // s i = a} = Fintype.card {i // t i = a} := by
    have ht := congrArg Fin.val h
    change Fintype.card {i // s i = true} = Fintype.card {i // t i = true} at ht
    cases a
    · have hs := Fintype.card_congr (Equiv.sigmaFiberEquiv s)
      have hu := Fintype.card_congr (Equiv.sigmaFiberEquiv t)
      simp only [Fintype.card_sigma, Fintype.sum_bool, Fintype.card_fin] at hs hu
      omega
    · exact ht
  let bij (b : Bool) := Fintype.equivOfCardEq (counts b)
  let e := Equiv.ofFiberEquiv bij
  have he : s = t ∘ e := funext fun i => (Equiv.ofFiberEquiv_map bij i).symm
  rw [he, hc e]

theorem symmetric_iff_weight_amplitudes {n : ℕ} (c : State n) :
    Symmetric c ↔ ∃ f : Fin (n+1) → ℂ, c = f ∘ ones := by
  constructor
  · intro hc
    refine ⟨fun w => c (representative w), funext fun s => ?_⟩
    exact symmetric_same_weight hc (ones_representative (ones s)).symm
  · rintro ⟨f, rfl⟩ e s
    apply congrArg f
    apply Fin.ext
    change Fintype.card {i // s (e i) = true} = Fintype.card {i // s i = true}
    exact Fintype.card_congr (e.subtypeEquiv (p := fun i => s (e i) = true)
      (q := fun i => s i = true) (fun _ => Iff.rfl))

/-- No restriction on phases or support: exactly n+1 complex numbers per word. -/
theorem admissible_iff_weight_tests (n : ℕ) : admissible n ↔
    ∃ f : Fin 2 → Fin (n+1) → ℂ,
      orthonormal (fun a => f a ∘ ones) ∧
      ∀ x y z : ℕ, ∀ h : x+y+z ≤ n, x+y+z ≤ 6 →
        scalarCompression (fun a => f a ∘ ones) (blocks n x y z h).get := by
  constructor
  · rintro ⟨c, ho, hs, ht⟩
    choose f hf using fun a => (symmetric_iff_weight_amplitudes (c a)).mp (hs a)
    have he : c = fun a => f a ∘ ones := funext hf
    exact ⟨f, he ▸ ho, he ▸ (compressions_iff_blocks c hs).mp ht⟩
  · rintro ⟨f, ho, ht⟩
    have hs (a : Fin 2) : Symmetric (f a ∘ @ones n) :=
      (symmetric_iff_weight_amplitudes _).mpr ⟨f a, rfl⟩
    exact ⟨_, ho, hs, (compressions_iff_blocks _ hs).mpr ht⟩

/-- The open physical claim, as a proposition. -/
def minimumLength37 : Prop := admissible 37 ∧ ∀ n, admissible n → 37 ≤ n

end
end LeGenAI.SymmetricThreeErrors

open scoped BigOperators
namespace LeGenAI.SymmetricThreeErrors.Witness
noncomputable section

def hw {n : ℕ} (s : Bits n) := ∑ i, (s i).toNat

theorem hw_le {n : ℕ} (s : Bits n) : hw s ≤ n := by
  calc hw s = ∑ i : Fin n, (s i).toNat := rfl
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => Bool.toNat_le _)
    _ = n := by simp

def supportEquiv (n : ℕ) : Bits n ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter (fun i => s i = true)
  invFun S := fun i => decide (i ∈ S)
  left_inv s := by funext i; simp
  right_inv S := by ext i; simp

theorem sum_weights {n : ℕ} (f : ℕ → ℂ) :
    (∑ s : Bits n, f (hw s)) = ∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) * f k := by
  have he : (∑ s : Bits n, f (hw s)) = ∑ t : Finset (Fin n), f t.card := by
    apply Fintype.sum_equiv (supportEquiv n)
    intro s
    apply congrArg f
    unfold hw
    change _ = (Finset.univ.filter _).card
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> rfl
  rw [he]
  simpa [nsmul_eq_mul] using Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin n)))

theorem hw_append {m n : ℕ} (s : Bits m) (t : Bits n) :
    hw (Fin.append s t) = hw s + hw t := by simp [hw, Fin.sum_univ_add]

def wtState {n : ℕ} (f : ℕ → ℂ) : State n := fun s => f (hw s)

theorem wtState_symm {n : ℕ} (f : ℕ → ℂ) : Symmetric (@wtState n f) := by
  intro e s
  apply congrArg f
  exact Equiv.sum_comp e (fun i => (s i).toNat)

def pad {m : ℕ} (r : ℕ) (p : Word m) : Word (m+r) := Fin.append p (fun _ => .id)

theorem pad_count {m : ℕ} (r : ℕ) (p : Word m) (a : Pauli) :
    count (pad r p) a = count p a + if Pauli.id = a then r else 0 := by
  simp only [count, Fintype.card_subtype, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [pad, Fin.append_left, Fin.append_right]
  by_cases ha : Pauli.id = a <;> simp [ha]

/-- Partial trace over the r untouched qubits. -/
def gram (r : ℕ) (f g : ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ t ∈ Finset.range (r+1), (r.choose t : ℂ) * (star (f (i+t)) * g (j+t))

theorem entry_pad {m : ℕ} (r : ℕ) (p : Word m) (f g : ℕ → ℂ) :
    entry (wtState f) (wtState g) (pad r p) =
    ∑ s : Bits m, (∏ i, phase (p i) (s i)) *
      gram r f g (hw (fun i => outBit (p i) (s i))) (hw s) := by
  unfold entry
  rw [← (Fin.appendEquiv (α := Bool) m r).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  let u : Bits m := fun i => outBit (p i) (s i)
  have hbits (t : Bits r) :
      (fun i => outBit (pad r p i) (Fin.append s t i)) = Fin.append u t := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pad, u, outBit]
  have hphase (t : Bits r) :
      (∏ i, phase (pad r p i) (Fin.append s t i)) = ∏ i, phase (p i) (s i) := by
    simp [Fin.prod_univ_add, pad, phase]
  simp only [Fin.appendEquiv_apply, wtState, hbits, hw_append, hphase]
  change (∑ t : Bits r, (star (f (hw u + hw t)) * _) * g (hw (Fin.append s t))) = _
  simp only [hw_append]
  -- The inner sum now depends only on the spectator Hamming weight.
  calc
    _ = (∏ i, phase (p i) (s i)) * ∑ t : Bits r, star (f (hw u + hw t)) * g (hw s + hw t) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    _ = _ := by rw [sum_weights (fun k => star (f (hw u + k)) * g (hw s + k))]; rfl

theorem compress_from_gram {f : Fin 2 → ℕ → ℂ}
    (h : ∀ a b (i j : Fin 7), gram 31 (f a) (f b) i j =
      if a = b then gram 31 (f 0) (f 0) i j else 0) :
    ∀ p : Word 37, weight p ≤ 6 → scalarCompression (fun a => wtState (f a)) p := by
  intro p hp
  have hp6 : count p .X + count p .Y + count p .Z ≤ 6 := hp
  let q := (blocks 6 (count p .X) (count p .Y) (count p .Z) hp6).get
  have hcounts (a : Pauli) : count p a = count (pad 31 q) a := by
    rw [pad_count]; dsimp [q]; rw [count_blocks]
    have ht := count_sum p
    cases a <;> simp [weight] at ht hp ⊢
    omega
  refine ⟨entry (wtState (f 0)) (wtState (f 0)) (pad 31 q), ?_⟩
  intro a b
  rw [entry_of_counts (wtState_symm _) (wtState_symm _) hcounts]
  rw [entry_pad 31 q, entry_pad 31 q]
  have hi (s : Bits 6) := h a b
    ⟨hw (fun i => outBit (q i) (s i)), Nat.lt_succ_of_le (hw_le _)⟩
    ⟨hw s, Nat.lt_succ_of_le (hw_le _)⟩
  by_cases hab : a = b
  · rw [if_pos hab]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun z : ℂ => (∏ i, phase (q i) (s i)) * z) ((hi s).trans (if_pos hab))
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro s _
    have he := (hi s).trans (if_neg hab)
    change gram 31 (f a) (f b) _ _ = 0 at he
    rw [he, mul_zero]

end
end LeGenAI.SymmetricThreeErrors.Witness

namespace LeGenAI.SymmetricThreeErrors.Witness
open scoped BigOperators

/-- Common positive radicand in the two complex codewords. -/
def delta : ℤ := 10489791375

/-- Common squared norm before normalization. -/
def normInt : ℤ := 668847517205863658430287520000000000

/-- Integer coordinates (real, coefficient of i√delta), per computational basis string. -/
def coeff (a : Fin 2) (w : ℕ) : ℤ × ℤ :=
  if a = 0 then
    match w with
    | 0 => (50814090225858960, -1874712791952)
    | 5 => (-488945814892080, -468788944)
    | 10 => (9010491898590, 142359282)
    | 15 => (-2096302903695, 3282279)
    | 20 => (-2398701035640, -13629512)
    | 25 => (-4876266405780, 51766836)
    | 30 => (6166004591565, -739835733)
    | 35 => (11331076566689880, 47853029224)
    | _ => (0, 0)
  else
    match w with
    | 2 => (11331076566689880, 47853029224)
    | 7 => (-6166004591565, 739835733)
    | 12 => (-4876266405780, 51766836)
    | 17 => (2398701035640, 13629512)
    | 22 => (-2096302903695, 3282279)
    | 27 => (-9010491898590, -142359282)
    | 32 => (-488945814892080, -468788944)
    | 37 => (-50814090225858960, 1874712791952)
    | _ => (0, 0)

def chooseFast (n k : ℕ) := n.descFactorial k / k.factorial
def intSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => intSum f n + f n

theorem intSum_eq (f : ℕ → ℤ) (n : ℕ) : intSum f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => simp [intSum, ih, Finset.sum_range_succ]

def realTerm (u v : ℤ × ℤ) := u.1 * v.1 + delta * u.2 * v.2
def imagTerm (u v : ℤ × ℤ) := u.1 * v.2 - u.2 * v.1
def component (op : ℤ × ℤ → ℤ × ℤ → ℤ) (r : ℕ) (a b : Fin 2) (i j : ℕ) : ℤ :=
  intSum (fun t => (chooseFast r t : ℤ) * op (coeff a (i+t)) (coeff b (j+t))) (r+1)

def coords (r : ℕ) (a b : Fin 2) (i j : ℕ) :=
  (component realTerm r a b i j, component imagTerm r a b i j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem certificate : ∀ (a b : Fin 2) (i j : Fin 7),
    coords 31 a b i j = if a = b then coords 31 0 0 i j else (0,0) := by decide

set_option maxRecDepth 8192 in
theorem normCertificate : ∀ (a b : Fin 2),
    coords 37 a b 0 0 = if a = b then (normInt, 0) else (0, 0) := by decide

end LeGenAI.SymmetricThreeErrors.Witness

namespace LeGenAI.SymmetricThreeErrors.Witness
open scoped BigOperators
noncomputable section

def eta : ℂ := (Real.sqrt (delta : ℝ) : ℝ) * Complex.I
def value (v : ℤ × ℤ) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * eta
def amp (a : Fin 2) (w : ℕ) := value (coeff a w)

theorem eta_star : star eta = -eta := by simp [eta]

theorem eta_sq : eta ^ 2 = -(delta : ℂ) := by
  have h : 0 ≤ (delta : ℝ) := by norm_num [delta]
  have hs : ((Real.sqrt (delta : ℝ) : ℝ) : ℂ) ^ 2 = (delta : ℂ) := by
    exact_mod_cast Real.sq_sqrt h
  rw [eta, mul_pow, hs, Complex.I_sq, mul_neg_one]

theorem product_value (u v : ℤ × ℤ) :
    star (value u) * value v = (realTerm u v : ℂ) + (imagTerm u v : ℂ) * eta := by
  simp [value, realTerm, imagTerm, eta_star]
  linear_combination - ((u.2 : ℂ) * (v.2 : ℂ)) * eta_sq

theorem cast_component (op : ℤ × ℤ → ℤ × ℤ → ℤ) (r : ℕ) (a b : Fin 2) (i j : ℕ) :
    (component op r a b i j : ℂ) =
    ∑ t ∈ Finset.range (r+1), (r.choose t : ℂ) * (op (coeff a (i+t)) (coeff b (j+t)) : ℂ) := by
  simp [component, intSum_eq, chooseFast, ← Nat.choose_eq_descFactorial_div_factorial]

theorem gram_value (r : ℕ) (a b : Fin 2) (i j : ℕ) :
    gram r (amp a) (amp b) i j = value (coords r a b i j) := by
  simp only [gram, value, coords, cast_component, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold amp
  rw [product_value]
  ring

def factor : ℂ := ((Real.sqrt (normInt : ℝ) : ℝ) : ℂ)⁻¹
def normalized (a : Fin 2) (w : ℕ) := factor * amp a w

theorem scale_norm : star factor * factor * (normInt : ℂ) = 1 := by
  have hn : 0 < (normInt : ℝ) := by norm_num [normInt]
  have h : ((Real.sqrt (normInt : ℝ) : ℝ) : ℂ)^2 = (normInt : ℂ) := by
    exact_mod_cast Real.sq_sqrt hn.le
  have hh : ((Real.sqrt (normInt : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  simp only [factor, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← h]; field_simp

theorem gram_normalized (r : ℕ) (a b : Fin 2) (i j : ℕ) :
    gram r (normalized a) (normalized b) i j =
      (star factor * factor) * value (coords r a b i j) := by
  rw [← gram_value, gram, gram, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [normalized, star_mul']
  ring

theorem exists_length37 : admissible 37 := by
  refine ⟨fun a => wtState (normalized a), ?_, fun a => wtState_symm _, compress_from_gram ?_⟩
  · intro a b
    change (∑ s : Bits 37, star (normalized a (hw s)) * normalized b (hw s)) = _
    rw [sum_weights (fun t => star (normalized a t) * normalized b t)]
    change gram 37 (normalized a) (normalized b) 0 0 = _
    rw [gram_normalized, normCertificate]
    by_cases h : a = b
    · simpa [h, value] using scale_norm
    · simp [h, value]
  · intro a b i j
    rw [gram_normalized, gram_normalized, certificate a b i j]
    by_cases h : a = b <;> simp [h, value]

end
end LeGenAI.SymmetricThreeErrors.Witness
