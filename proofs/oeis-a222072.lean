import OMAStatements.S_oeis_a222072

namespace OEISA222072Proof

open OMA.S_oeis_a222072 Real

/-- The odd part of `∑ 1/n^p`: removing the even terms removes a fraction `1/2^p`. -/
lemma hasSum_oddPower (p : ℕ) {Z : ℝ}
    (hZ : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p) Z) :
    HasSum (fun k : ℕ => oddPower p k) (Z - Z / 2 ^ p) := by
  set g : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ p with hg
  have he : HasSum (fun k : ℕ => g (2 * k)) (Z / 2 ^ p) := by
    have hfun : (fun k : ℕ => g (2 * k)) = fun k : ℕ => (1 / 2 ^ p) * g k := by
      funext k
      simp only [hg]
      push_cast
      rw [mul_pow, one_div_mul_one_div]
    rw [hfun]
    have h := hZ.mul_left (1 / 2 ^ p)
    rw [show Z / 2 ^ p = 1 / 2 ^ p * Z by ring]
    exact h
  have hs : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hZ.summable.comp_injective (i := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simp only at h; omega)
  have hsum : HasSum g (Z / 2 ^ p + ∑' k : ℕ, g (2 * k + 1)) :=
    HasSum.even_add_odd (f := g) he hs.hasSum
  have huniq : Z = Z / 2 ^ p + ∑' k : ℕ, g (2 * k + 1) := hZ.unique hsum
  have hval : ∑' k : ℕ, g (2 * k + 1) = Z - Z / 2 ^ p := eq_sub_of_add_eq' huniq.symm
  have hodd : (fun k : ℕ => oddPower p k) = fun k : ℕ => g (2 * k + 1) := by
    funext k
    rfl
  rw [hodd, ← hval]
  exact hs.hasSum

lemma oddPower_nonneg (k : ℕ) : 0 ≤ oddPower 2 k := by
  unfold oddPower
  positivity

lemma hasSum_oddPower_two : HasSum (fun k : ℕ => oddPower 2 k) (π ^ 2 / 8) := by
  have h := hasSum_oddPower 2 hasSum_zeta_two
  convert h using 1
  ring

lemma hasSum_oddPower_sq :
    HasSum (fun k : ℕ => oddPower 2 k * oddPower 2 k) (π ^ 4 / 96) := by
  have h := hasSum_oddPower 4 hasSum_zeta_four
  have hfun : (fun k : ℕ => oddPower 2 k * oddPower 2 k) = fun k : ℕ => oddPower 4 k := by
    funext k
    unfold oddPower
    rw [one_div_mul_one_div, ← pow_add]
  rw [hfun]
  convert h using 1
  ring

/-- `ℕ × ℕ` is the diagonal, the pairs `(i, i + j + 1)` and the pairs `(i + j + 1, i)`. -/
def split : ℕ ⊕ (ℕ × ℕ ⊕ ℕ × ℕ) ≃ ℕ × ℕ where
  toFun
    | Sum.inl i => (i, i)
    | Sum.inr (Sum.inl p) => (p.1, p.1 + p.2 + 1)
    | Sum.inr (Sum.inr p) => (p.1 + p.2 + 1, p.1)
  invFun q :=
    if q.1 = q.2 then Sum.inl q.1
    else if q.1 < q.2 then Sum.inr (Sum.inl (q.1, q.2 - q.1 - 1))
    else Sum.inr (Sum.inr (q.2, q.1 - q.2 - 1))
  left_inv := by
    rintro (i | ⟨i, j⟩ | ⟨i, j⟩)
    · simp
    · dsimp only
      rw [if_neg (by omega), if_pos (by omega)]
      have hj : i + j + 1 - i - 1 = j := by omega
      rw [hj]
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      have hj : i + j + 1 - i - 1 = j := by omega
      rw [hj]
  right_inv := by
    rintro ⟨i, k⟩
    dsimp only
    by_cases h1 : i = k
    · subst h1
      simp
    · by_cases h2 : i < k
      · rw [if_neg h1, if_pos h2]
        show ((i, i + (k - i - 1) + 1) : ℕ × ℕ) = (i, k)
        congr 1
        omega
      · rw [if_neg h1, if_neg h2]
        show ((k + (i - k - 1) + 1, k) : ℕ × ℕ) = (i, k)
        congr 1
        omega

theorem main_proof :
    (∀ i : ℕ, Summable (fun j : ℕ => oddPower 2 i * oddPower 2 (i+j+1))) ∧
    HasSum (fun i : ℕ => ∑' j : ℕ, oddPower 2 i * oddPower 2 (i+j+1))
      (Real.pi^4/384) := by
  have hA := hasSum_oddPower_two
  have hB := hasSum_oddPower_sq
  have hprod : Summable (fun x : ℕ × ℕ => oddPower 2 x.1 * oddPower 2 x.2) :=
    hA.summable.mul_of_nonneg hA.summable (fun k => oddPower_nonneg k)
      (fun k => oddPower_nonneg k)
  have hP := hA.mul hA hprod
  -- the part above the diagonal
  have hU : Summable (fun p : ℕ × ℕ => oddPower 2 p.1 * oddPower 2 (p.1 + p.2 + 1)) :=
    hprod.comp_injective (i := fun p : ℕ × ℕ => (p.1, p.1 + p.2 + 1))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (by omega))
  set D := ∑' p : ℕ × ℕ, oddPower 2 p.1 * oddPower 2 (p.1 + p.2 + 1) with hD
  have hUs : HasSum (fun p : ℕ × ℕ => oddPower 2 p.1 * oddPower 2 (p.1 + p.2 + 1)) D :=
    hU.hasSum
  have hLs : HasSum (fun p : ℕ × ℕ => oddPower 2 (p.1 + p.2 + 1) * oddPower 2 p.1) D := by
    convert hUs using 1
    funext p
    ring
  set f : ℕ × ℕ → ℝ := fun x => oddPower 2 x.1 * oddPower 2 x.2 with hf
  have hsplit : HasSum (f ∘ split) (π ^ 4 / 96 + (D + D)) := by
    refine HasSum.sum (f := f ∘ split) hB ?_
    exact HasSum.sum (f := (f ∘ split) ∘ Sum.inr) hUs hLs
  have hall : HasSum (f ∘ split) (π ^ 2 / 8 * (π ^ 2 / 8)) := split.hasSum_iff.mpr hP
  have heq := hall.unique hsplit
  have hDval : D = π ^ 4 / 384 := by linear_combination (-1 / 2 : ℝ) * heq
  refine ⟨fun i => hU.prod_factor i, ?_⟩
  rw [← hDval]
  exact hUs.prod_fiberwise (fun i => (hU.prod_factor i).hasSum)

end OEISA222072Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a222072.main := OEISA222072Proof.main_proof
