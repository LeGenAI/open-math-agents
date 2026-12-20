import OMAStatements.S_mo_331914
import Mathlib

namespace Sol

open OMA.S_mo_331914

/-- Iterated product `x * x * ... * x` (k factors) for the law `op b`. -/
def pw (b : ℕ) (x : Γ) : ℕ → Γ
  | 0 => (0, 0)
  | k + 1 => op b (pw b x k) x

theorem fe (F : Γ → Γ) (hF : ∀ x y, F (op 3 x y) = op 9 (F x) (F y)) : F (0, 0) = (0, 0) := by
  have h := hF (0, 0) (0, 0)
  have e : op 3 ((0 : ℤ), (0 : Fin 11)) (0, 0) = (0, 0) := by decide
  rw [e] at h
  generalize F (0, 0) = p at h ⊢
  obtain ⟨m, w⟩ := p
  have h1 : m = m + m := congrArg Prod.fst h
  have hm : m = 0 := by omega
  subst hm
  revert h
  revert w
  decide

theorem F_pw (F : Γ → Γ) (hF : ∀ x y, F (op 3 x y) = op 9 (F x) (F y))
    (he : F (0, 0) = (0, 0)) (x : Γ) : ∀ k : ℕ, F (pw 3 x k) = pw 9 (F x) k
  | 0 => he
  | k + 1 => by
    show F (op 3 (pw 3 x k) x) = op 9 (pw 9 (F x) k) (F x)
    rw [hF, F_pw F hF he x k]

theorem pw_fst (y : Γ) : ∀ k : ℕ, (pw 9 y k).1 = (k : ℤ) * y.1
  | 0 => by
    show (0 : ℤ) = ((0 : ℕ) : ℤ) * y.1
    simp
  | k + 1 => by
    show (pw 9 y k).1 + y.1 = ((k + 1 : ℕ) : ℤ) * y.1
    rw [pw_fst y k]
    push_cast
    ring

theorem pw_tors : ∀ v : Fin 11, pw 3 ((0 : ℤ), v) 11 = (0, 0) := by
  decide

theorem psi_tors (F : Γ → Γ) (hF : ∀ x y, F (op 3 x y) = op 9 (F x) (F y))
    (he : F (0, 0) = (0, 0)) (v : Fin 11) : (F (0, v)).1 = 0 := by
  have h1 := F_pw F hF he (0, v) 11
  rw [pw_tors v, he] at h1
  have h3 := congrArg Prod.fst h1
  rw [pw_fst] at h3
  dsimp only at h3
  omega

theorem opz (b : ℕ) (n m : ℤ) : op b (n, 0) (m, 0) = (n + m, 0) := by
  apply Prod.ext rfl
  apply Fin.ext
  show (0 + b ^ ((n % 5).toNat) * 0) % 11 = 0
  simp

theorem opv (v : Fin 11) (n : ℤ) : op 3 (0, v) (n, 0) = (n, v) := by
  apply Prod.ext
  · show (0 : ℤ) + n = n
    simp
  · apply Fin.ext
    show (v.val + 3 ^ (((0 : ℤ) % 5).toNat) * 0) % 11 = v.val
    simpa using Nat.mod_eq_of_lt v.isLt

theorem psi_lin (F : Γ → Γ) (hF : ∀ x y, F (op 3 x y) = op 9 (F x) (F y))
    (he : F (0, 0) = (0, 0)) (n : ℤ) : (F (n, 0)).1 = n * (F (1, 0)).1 := by
  let φ : ℤ →+ ℤ :=
    { toFun := fun n => (F (n, 0)).1
      map_zero' := by
        show (F (0, 0)).1 = 0
        rw [he]
      map_add' := fun n m => by
        show (F (n + m, 0)).1 = (F (n, 0)).1 + (F (m, 0)).1
        rw [← opz 3 n m, hF]
        rfl }
  have h : φ (n • (1 : ℤ)) = n • φ 1 := map_zsmul φ _ _
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at h
  exact h

theorem key1 : ∀ w a : Fin 11,
    op 9 ((1 : ℤ), w) (0, a) = op 9 (op 9 (op 9 (0, a) (0, a)) (0, a)) (1, w) → a = 0 := by
  decide

theorem key2 : ∀ w a : Fin 11,
    op 9 ((-1 : ℤ), w) (0, a) = op 9 (op 9 (op 9 (0, a) (0, a)) (0, a)) (-1, w) → a = 0 := by
  decide

theorem rel : op 3 ((1 : ℤ), (0 : Fin 11)) (0, 1) = op 3 (op 3 (op 3 (0, 1) (0, 1)) (0, 1)) (1, 0) := by
  decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_331914.main := by
  rintro ⟨F, hinj, hsurj, hF⟩
  have he := Sol.fe F hF
  -- the image of the positive generator has winding number one or minus one
  have hT : (F (1, 0)).1 = 1 ∨ (F (1, 0)).1 = -1 := by
    obtain ⟨x0, hx0⟩ := hsurj (1, 0)
    obtain ⟨n0, v0⟩ := x0
    rw [← Sol.opv v0 n0, hF] at hx0
    have h : (F (0, v0)).1 + (F (n0, 0)).1 = 1 := congrArg Prod.fst hx0
    rw [Sol.psi_tors F hF he v0, Sol.psi_lin F hF he n0, zero_add] at h
    have h' : (F (1, 0)).1 * n0 = 1 := by rw [mul_comm]; exact h
    exact Int.eq_one_or_neg_one_of_mul_eq_one h'
  have hA1 : (F (0, 1)).1 = 0 := Sol.psi_tors F hF he 1
  have hrel := congrArg F Sol.rel
  simp only [hF] at hrel
  generalize hA : F (0, 1) = A at hrel hA1
  generalize F (1, 0) = T at hrel hT
  obtain ⟨m, a⟩ := A
  obtain ⟨n, w⟩ := T
  have hm : m = 0 := hA1
  subst hm
  have ha : a = 0 := by
    rcases hT with h | h
    · have hn : n = 1 := h
      subst hn
      exact Sol.key1 w a hrel
    · have hn : n = -1 := h
      subst hn
      exact Sol.key2 w a hrel
  subst ha
  have h01 : ((0 : ℤ), (1 : Fin 11)) = (0, 0) := hinj _ _ (hA.trans he.symm)
  exact absurd (congrArg Prod.snd h01) (by decide)
