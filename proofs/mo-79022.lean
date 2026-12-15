import OMAStatements.S_mo_79022

namespace TriangularTraceProof

open OMA.S_mo_79022

variable {k : Type} [CommRing k] {n : ℕ}

def upperUnit (k : Type) [CommRing k] (i j : Fin n) : nPlus k n :=
  ⟨if i < j then Matrix.single i j (1 : k) else 0, by
    intro a b hab
    by_cases h : i < j
    · rw [if_pos h]
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hab) h
    · rw [if_neg h, Matrix.zero_apply]⟩

theorem upperUnit_val (i j : Fin n) :
    (upperUnit k i j : Matrix (Fin n) (Fin n) k) =
      if i < j then Matrix.single i j (1 : k) else 0 := rfl

theorem upperUnit_zero {i j : Fin n} (h : j ≤ i) : upperUnit k i j = 0 := by
  apply Subtype.ext
  rw [upperUnit_val, if_neg (not_lt_of_ge h), Submodule.coe_zero]

theorem weightedUnit (X : nPlus k n) (i j : Fin n) :
    X.val i j • (upperUnit k i j : Matrix (Fin n) (Fin n) k) =
      Matrix.single i j (X.val i j) := by
  by_cases h : i < j
  · rw [upperUnit_val, if_pos h, Matrix.smul_single, smul_eq_mul, mul_one]
  · have hx : X.val i j = 0 := X.property i j (le_of_not_gt h)
    rw [hx, zero_smul, Matrix.single_zero]

theorem expand_upper (X : nPlus k n) :
    X = ∑ i : Fin n, ∑ j : Fin n, X.val i j • upperUnit k i j := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, weightedUnit]
  exact Matrix.matrix_eq_sum_single X.val

def lowerMatrix (φ : Module.Dual k (nPlus k n)) : nMinus k n :=
  ⟨Matrix.of (fun i j => φ (upperUnit k j i)), by
    intro i j hij
    change φ (upperUnit k j i) = 0
    rw [upperUnit_zero hij, LinearMap.map_zero]⟩

theorem represents (φ : Module.Dual k (nPlus k n)) (X : nPlus k n) :
    φ X = (X.val * (lowerMatrix φ).val).trace := by
  calc
    φ X = φ (∑ i : Fin n, ∑ j : Fin n, X.val i j • upperUnit k i j) :=
      congrArg φ (expand_upper X)
    _ = ∑ i : Fin n, ∑ j : Fin n, X.val i j * φ (upperUnit k i j) := by
      simp only [map_sum, LinearMap.map_smul, smul_eq_mul]
    -- Expanding the diagonal of the product gives exactly the preceding double sum.
    _ = (X.val * (lowerMatrix φ).val).trace := rfl

theorem determined (φ : Module.Dual k (nPlus k n)) (Y : nMinus k n)
    (hY : ∀ X : nPlus k n, φ X = (X.val * Y.val).trace) :
    Y = lowerMatrix φ := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  by_cases h : j < i
  · have ht := hY (upperUnit k j i)
    rw [upperUnit_val, if_pos h, Matrix.trace_single_mul, smul_eq_mul, one_mul] at ht
    exact ht.symm
  · have hij : i ≤ j := le_of_not_gt h
    exact (Y.property i j hij).trans ((lowerMatrix φ).property i j hij).symm

theorem main_proof :
    ∀ (k : Type) [CommRing k] (n : ℕ) (φ : Module.Dual k (nPlus k n)),
      ∃! Y : nMinus k n, ∀ X : nPlus k n,
        φ X = ((X : Matrix (Fin n) (Fin n) k) * (Y : Matrix (Fin n) (Fin n) k)).trace := by
  intro k _ n φ
  exact ⟨lowerMatrix φ, represents φ, determined φ⟩

end TriangularTraceProof

theorem OMA.solution : type_of% @OMA.S_mo_79022.main := TriangularTraceProof.main_proof
