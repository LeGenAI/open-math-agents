import OMAStatements.S_mo_377511
import Mathlib

namespace Sol

open OMA.S_mo_377511

noncomputable section

/-- The sign tensor: the determinant of the matrix whose `a`-th row is the basis vector
`e_(f a)`. It is the sign of `f` when `f` is a permutation and `0` otherwise. -/
def eps {N : ℕ} (f : Fin N → Fin N) : ℂ :=
  (Matrix.of fun a => (Pi.single (f a) (1 : ℂ) : Fin N → ℂ)).det

theorem rows_expand {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → Fin N) :
    (fun a => ∑ c, M (p a) c • (Pi.single c (1 : ℂ) : Fin N → ℂ)) = M.submatrix p id := by
  funext a b
  simp [Finset.sum_apply, Pi.single_apply]

/-- Multilinear expansion of the determinant along all rows. -/
theorem det_rows_expand {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → Fin N) :
    (M.submatrix p id).det = ∑ f : Fin N → Fin N, (∏ a, M (p a) (f a)) * eps f := by
  have h1 : (M.submatrix p id).det =
      (Matrix.detRowAlternating (n := Fin N) (R := ℂ)).toMultilinearMap
        (fun a => ∑ c, M (p a) c • (Pi.single c (1 : ℂ) : Fin N → ℂ)) := by
    rw [rows_expand M p]
    rfl
  rw [h1, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem perm_mat_mul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → Fin N) :
    M.submatrix p id = (Matrix.of fun a => (Pi.single (p a) (1 : ℂ) : Fin N → ℂ)) * M := by
  ext a b
  simp [Matrix.mul_apply, Pi.single_apply]

/-- The key identity: contracting one block of indices against the sign tensor. -/
theorem key {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → Fin N) :
    ∑ f : Fin N → Fin N, (∏ a, M (p a) (f a)) * eps f = eps p * M.det := by
  rw [← det_rows_expand, perm_mat_mul, Matrix.det_mul]
  rfl

theorem eps_id {N : ℕ} : eps (fun a : Fin N => a) = 1 := by
  have h : (Matrix.of fun a => (Pi.single a (1 : ℂ) : Fin N → ℂ)) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Pi.single_apply, Matrix.one_apply, hab, Ne.symm hab]
  show (Matrix.of fun a => (Pi.single a (1 : ℂ) : Fin N → ℂ)).det = 1
  rw [h, Matrix.det_one]

/-- The invariant tensor on `c` blocks of `N` indices: a product of sign tensors. -/
def blockVec (c N : ℕ) (i : Fin c × Fin N → Fin N) : ℂ :=
  ∏ b : Fin c, eps (fun a => i (b, a))

theorem block_inv {c N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det = 1)
    (j : Fin c × Fin N → Fin N) :
    ∑ i : Fin c × Fin N → Fin N, (∏ k, g (j k) (i k)) * blockVec c N i = blockVec c N j := by
  have step1 : ∀ i : Fin c × Fin N → Fin N, (∏ k, g (j k) (i k)) * blockVec c N i
      = ∏ b : Fin c, ((∏ a : Fin N, g (j (b, a)) (i (b, a))) * eps (fun a => i (b, a))) := by
    intro i
    rw [Fintype.prod_prod_type, blockVec, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun i _ => step1 i)]
  calc ∑ i : Fin c × Fin N → Fin N,
        ∏ b : Fin c, ((∏ a : Fin N, g (j (b, a)) (i (b, a))) * eps (fun a => i (b, a)))
      = ∑ φ : Fin c → Fin N → Fin N,
          ∏ b : Fin c, ((∏ a : Fin N, g (j (b, a)) (φ b a)) * eps (φ b)) :=
        Fintype.sum_equiv (Equiv.curry (Fin c) (Fin N) (Fin N)) _ _ (fun i => rfl)
    _ = ∏ b : Fin c, ∑ f : Fin N → Fin N, (∏ a : Fin N, g (j (b, a)) (f a)) * eps f :=
        (Fintype.prod_sum (fun (b : Fin c) (f : Fin N → Fin N) =>
          (∏ a : Fin N, g (j (b, a)) (f a)) * eps f)).symm
    _ = ∏ b : Fin c, eps (fun a => j (b, a)) * g.det :=
        Finset.prod_congr rfl (fun b _ => key g (fun a => j (b, a)))
    _ = blockVec c N j := by simp [blockVec, hg]

/-- Reindexing the tensor legs along an equivalence of index types. -/
theorem transport {N : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : Matrix (Fin N) (Fin N) ℂ) (e : ι ≃ κ) (w : (κ → Fin N) → ℂ) (j : ι → Fin N) :
    ∑ i : ι → Fin N, (∏ k, g (j k) (i k)) * w (i ∘ e.symm)
      = ∑ i' : κ → Fin N, (∏ k', g (j (e.symm k')) (i' k')) * w i' :=
  Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin N))) _ _ (fun i => by
    show (∏ k, g (j k) (i k)) * w (i ∘ e.symm)
      = (∏ k', g (j (e.symm k')) (i (e.symm k'))) * w (i ∘ e.symm)
    rw [Equiv.prod_comp e.symm (fun k => g (j k) (i k))])

theorem scalar_mem {N : ℕ} (hN : 0 < N) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N) :
    Matrix.diagonal (fun _ : Fin N => ζ) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · have hu : ζ * star ζ = 1 := by
      have h := Complex.mul_conj' ζ
      rw [starRingEnd_apply, hζ.norm'_eq_one hN.ne'] at h
      rw [h]
      simp
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact hu
  · rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hζ.pow_eq_one

theorem act_diag {N : ℕ} (n : ℕ) (ζ : ℂ) (v : (Fin n → Fin N) → ℂ) (j : Fin n → Fin N) :
    act (Matrix.diagonal (fun _ : Fin N => ζ)) n v j = ζ ^ n * v j := by
  show ∑ i : Fin n → Fin N, (∏ k : Fin n, Matrix.diagonal (fun _ : Fin N => ζ) (j k) (i k)) * v i
    = ζ ^ n * v j
  rw [Finset.sum_eq_single j]
  · simp [Matrix.diagonal_apply_eq, Finset.prod_const]
  · intro i _ hij
    obtain ⟨k, hk⟩ : ∃ k, j k ≠ i k := by
      by_contra h
      push_neg at h
      exact hij (funext fun k => (h k).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.diagonal_apply_ne _ hk]),
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem necessity {N : ℕ} (hN : 0 < N) (n : ℕ) (v : (Fin n → Fin N) → ℂ) (hv : v ≠ 0)
    (hinv : ∀ g ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, act g n v = v) : N ∣ n := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N := ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
  have h := hinv _ (scalar_mem hN ζ hζ)
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv (funext hcon)
  have h2 : ζ ^ n * v j = v j := by
    rw [← act_diag n ζ v j, h]
  have h3 : ζ ^ n = 1 := by
    have h4 : (ζ ^ n - 1) * v j = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact sub_eq_zero.mp h5
    · exact absurd h5 hj
  exact (hζ.pow_eq_one_iff_dvd n).mp h3

theorem sufficiency {N : ℕ} (n c : ℕ) (hn : n = c * N) :
    ∃ v : (Fin n → Fin N) → ℂ, v ≠ 0 ∧
      ∀ g ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, act g n v = v := by
  let e : Fin n ≃ Fin c × Fin N := (finProdFinEquiv.trans (finCongr hn.symm)).symm
  refine ⟨fun i => blockVec c N (i ∘ e.symm), ?_, ?_⟩
  · intro h
    have h1 := congrFun h (fun k => (e k).2)
    have h2 : blockVec c N ((fun k => (e k).2) ∘ e.symm) = 1 := by
      have h3 : ((fun k => (e k).2) ∘ e.symm) = fun p => p.2 := by
        funext p
        simp
      rw [h3]
      unfold blockVec
      exact Finset.prod_eq_one (fun b _ => eps_id)
    exact one_ne_zero (h2.symm.trans h1)
  · intro g hg
    have hdet : g.det = 1 := hg.2
    funext j
    show ∑ i : Fin n → Fin N, (∏ k : Fin n, g (j k) (i k)) * blockVec c N (i ∘ e.symm)
      = blockVec c N (j ∘ e.symm)
    rw [transport g e (blockVec c N) j]
    exact block_inv g hdet (j ∘ e.symm)

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_377511.main := by
  intro N hN n _
  exact ⟨fun ⟨v, hv, hinv⟩ => Sol.necessity hN n v hv hinv,
    fun ⟨c, hc⟩ => Sol.sufficiency n c (hc.trans (Nat.mul_comm N c))⟩
