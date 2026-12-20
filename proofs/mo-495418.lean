import OMAStatements.S_mo_495418
import Mathlib

namespace Sol
open OMA.S_mo_495418

theorem intDot_smul (r : ℕ) : ∀ (u v : Fin r → ℤ) (c : ℤ),
    intDot u (fun i => c * v i) = c * intDot u v := by
  induction r with
  | zero => intro u v c; simp [intDot]
  | succ r ih =>
    intro u v c
    simp only [intDot]
    rw [ih]
    ring

theorem intDot_add (r : ℕ) : ∀ (u v w : Fin r → ℤ),
    intDot u (fun i => v i + w i) = intDot u v + intDot u w := by
  induction r with
  | zero => intro u v w; simp [intDot]
  | succ r ih =>
    intro u v w
    simp only [intDot]
    rw [ih]
    ring

theorem intDot_sub (r : ℕ) : ∀ (u v w : Fin r → ℤ),
    intDot u (fun i => v i - w i) = intDot u v - intDot u w := by
  induction r with
  | zero => intro u v w; simp [intDot]
  | succ r ih =>
    intro u v w
    simp only [intDot]
    rw [ih]
    ring

theorem le_finMaxNat (m : ℕ) : ∀ (f : Fin m → ℕ) (i : Fin m), f i ≤ finMaxNat f := by
  induction m with
  | zero => intro f i; exact i.elim0
  | succ m ih =>
    intro f i
    simp only [finMaxNat]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact le_trans (ih (fun i => f i.castSucc) j) (le_max_left _ _)
    · exact le_max_right _ _

theorem finMaxNat_le (m : ℕ) : ∀ (f : Fin m → ℕ) (B : ℕ), (∀ i, f i ≤ B) → finMaxNat f ≤ B := by
  induction m with
  | zero => intro f B _; exact Nat.zero_le _
  | succ m ih =>
    intro f B h
    simp only [finMaxNat]
    exact max_le (ih (fun i => f i.castSucc) B (fun i => h _)) (h _)

theorem max_mul_k (k A B : ℕ) : max (k * A) (k * B) = k * max A B := by
  rcases le_total A B with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul (le_refl k) h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul (le_refl k) h)]

theorem finMaxNat_mul (m : ℕ) : ∀ (k : ℕ) (f : Fin m → ℕ),
    finMaxNat (fun i => k * f i) = k * finMaxNat f := by
  induction m with
  | zero => intro k f; simp [finMaxNat]
  | succ m ih =>
    intro k f
    simp only [finMaxNat]
    rw [ih k (fun i => f i.castSucc), max_mul_k]

theorem tn_smul {m r : ℕ} (L : Fin m → Fin r → ℤ) (c : ℤ) (v : Fin r → ℤ) :
    thurstonNorm L (fun i => c * v i) = c.natAbs * thurstonNorm L v := by
  unfold thurstonNorm
  rw [← finMaxNat_mul]
  congr 1
  funext i
  rw [intDot_smul, Int.natAbs_mul]

theorem tn_add {m r : ℕ} (L : Fin m → Fin r → ℤ) (u v : Fin r → ℤ) :
    thurstonNorm L (fun i => u i + v i) ≤ thurstonNorm L u + thurstonNorm L v := by
  unfold thurstonNorm
  apply finMaxNat_le
  intro i
  simp only [intDot_add]
  exact le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (le_finMaxNat m (fun i => (intDot (L i) u).natAbs) i)
      (le_finMaxNat m (fun i => (intDot (L i) v).natAbs) i))

def dotVec {m r : ℕ} (L : Fin m → Fin r → ℤ) (v : Fin r → ℤ) : Fin m → ℤ :=
  fun i => intDot (L i) v

theorem dotVec_inj {m r : ℕ} (L : Fin m → Fin r → ℤ)
    (hL : ∀ v : Fin r → ℤ, thurstonNorm L v = 0 → v = fun _ => 0) :
    Function.Injective (dotVec L) := by
  intro v w h
  have h0 : thurstonNorm L (fun j => v j - w j) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold thurstonNorm
    apply finMaxNat_le
    intro i
    have hi : intDot (L i) v = intDot (L i) w := congrFun h i
    simp only [intDot_sub, hi, sub_self, Int.natAbs_zero, le_refl]
  have h1 := hL _ h0
  funext j
  exact sub_eq_zero.1 (congrFun h1 j)

theorem tn_finite {m r : ℕ} (L : Fin m → Fin r → ℤ) (C : ℕ)
    (hL : ∀ v : Fin r → ℤ, thurstonNorm L v = 0 → v = fun _ => 0) :
    ¬ ∃ f : ℕ → (Fin r → ℤ),
        (∀ i j : ℕ, f i = f j → i = j) ∧ (∀ k : ℕ, thurstonNorm L (f k) ≤ C) := by
  rintro ⟨f, hinj, hC⟩
  have hinj2 : Function.Injective (dotVec L ∘ f) :=
    (dotVec_inj L hL).comp (fun i j h => hinj i j h)
  have hfin : {x : Fin m → ℤ | ∀ i, x i ∈ Set.Icc (-(C : ℤ)) C}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  have hsub : Set.range (dotVec L ∘ f) ⊆ {x : Fin m → ℤ | ∀ i, x i ∈ Set.Icc (-(C : ℤ)) C} := by
    rintro _ ⟨k, rfl⟩ i
    have h1 := le_finMaxNat m (fun i => (intDot (L i) (f k)).natAbs) i
    have h3 : (intDot (L i) (f k)).natAbs ≤ C := le_trans h1 (hC k)
    show -(C : ℤ) ≤ intDot (L i) (f k) ∧ intDot (L i) (f k) ≤ C
    omega
  exact Set.infinite_range_of_injective hinj2 (hfin.subset hsub)

theorem Q_symm (u v : ℤ × ℤ × ℤ) : Qindef u v = Qindef v u := by
  unfold Qindef
  ring

theorem inv_hyp (v : ℤ × ℤ × ℤ) : hypIsoInv (hypIso v) = v := by
  obtain ⟨x, y, z⟩ := v
  simp only [hypIso, hypIsoInv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem hyp_inv (v : ℤ × ℤ × ℤ) : hypIso (hypIsoInv v) = v := by
  obtain ⟨x, y, z⟩ := v
  simp only [hypIso, hypIsoInv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem Q_iso (u v : ℤ × ℤ × ℤ) : Qindef (hypIso u) (hypIso v) = Qindef u v := by
  obtain ⟨x1, y1, z1⟩ := u
  obtain ⟨x2, y2, z2⟩ := v
  simp only [Qindef, hypIso]
  ring

theorem Q_iter (v0 : ℤ × ℤ × ℤ) :
    ∀ k : ℕ, Qindef (iterHyp k v0) (iterHyp k v0) = Qindef v0 v0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show Qindef (hypIso (iterHyp k v0)) (hypIso (iterHyp k v0)) = Qindef v0 v0
    rw [Q_iso, ih]

theorem hyp_step (v : ℤ × ℤ × ℤ) (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2.1) (h3 : 0 < v.2.2) :
    0 ≤ (hypIso v).1 ∧ 0 ≤ (hypIso v).2.1 ∧ 0 < (hypIso v).2.2 ∧ v.2.2 < (hypIso v).2.2 := by
  show 0 ≤ v.1 + 2 * v.2.1 + 2 * v.2.2 ∧ 0 ≤ 2 * v.1 + v.2.1 + 2 * v.2.2 ∧
    0 < 2 * v.1 + 2 * v.2.1 + 3 * v.2.2 ∧ v.2.2 < 2 * v.1 + 2 * v.2.1 + 3 * v.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem iter_props (v0 : ℤ × ℤ × ℤ) (h1 : 0 ≤ v0.1) (h2 : 0 ≤ v0.2.1) (h3 : 0 < v0.2.2)
    (k : ℕ) : 0 ≤ (iterHyp k v0).1 ∧ 0 ≤ (iterHyp k v0).2.1 ∧ 0 < (iterHyp k v0).2.2 := by
  induction k with
  | zero => exact ⟨h1, h2, h3⟩
  | succ k ih =>
    obtain ⟨a, b, c, _⟩ := hyp_step _ ih.1 ih.2.1 ih.2.2
    exact ⟨a, b, c⟩

theorem iter_inj (v0 : ℤ × ℤ × ℤ) (h1 : 0 ≤ v0.1) (h2 : 0 ≤ v0.2.1) (h3 : 0 < v0.2.2) :
    ∀ i j : ℕ, iterHyp i v0 = iterHyp j v0 → i = j := by
  have hmono : StrictMono (fun k => (iterHyp k v0).2.2) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hk := iter_props v0 h1 h2 h3 k
    exact (hyp_step _ hk.1 hk.2.1 hk.2.2).2.2.2
  intro i j h
  exact hmono.injective (congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) h)

theorem abs_le_of_sq (x C : ℤ) (h : x * x ≤ C) : -C ≤ x ∧ x ≤ C := by
  have h1 : (x.natAbs : ℤ) ≤ x ^ 2 := Int.natAbs_le_self_sq x
  have h2 : x ^ 2 = x * x := sq x
  omega

theorem part3 (C : ℕ) :
    ¬ ∃ f : ℕ → ℤ × ℤ × ℤ,
        (∀ i j : ℕ, f i = f j → i = j) ∧ (∀ k : ℕ, Qpos (f k) (f k) ≤ (C : ℤ)) := by
  rintro ⟨f, hinj, hC⟩
  have hfin : (Set.Icc (-(C : ℤ)) C ×ˢ (Set.Icc (-(C : ℤ)) C ×ˢ Set.Icc (-(C : ℤ)) C)).Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  have hsub : Set.range f ⊆
      Set.Icc (-(C : ℤ)) C ×ˢ (Set.Icc (-(C : ℤ)) C ×ˢ Set.Icc (-(C : ℤ)) C) := by
    rintro _ ⟨k, rfl⟩
    have hk : (f k).1 * (f k).1 + (f k).2.1 * (f k).2.1 + (f k).2.2 * (f k).2.2 ≤ (C : ℤ) :=
      hC k
    have e1 := mul_self_nonneg (f k).1
    have e2 := mul_self_nonneg (f k).2.1
    have e3 := mul_self_nonneg (f k).2.2
    have hx := abs_le_of_sq (f k).1 C (by linarith)
    have hy := abs_le_of_sq (f k).2.1 C (by linarith)
    have hz := abs_le_of_sq (f k).2.2 C (by linarith)
    exact ⟨hx, hy, hz⟩
  exact Set.infinite_range_of_injective (fun i j h => hinj i j h) (hfin.subset hsub)

theorem gPow_add {G : Type} (grp : Grp G) (g : G) (k l : ℤ) :
    gPow grp g (k + l) = grp.mul (gPow grp g k) (gPow grp g l) := by
  letI : Mul G := ⟨grp.mul⟩
  letI : One G := ⟨grp.one⟩
  letI : Inv G := ⟨grp.inv⟩
  letI : Group G := Group.ofLeftAxioms grp.mul_assoc grp.one_mul grp.mul_left_inv
  have hN : ∀ n : ℕ, gPowNat grp g n = g ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ, ← ih]; rfl
  have hZ : ∀ k : ℤ, gPow grp g k = g ^ k := by
    intro k
    cases k with
    | ofNat n =>
      show gPowNat grp g n = g ^ (Int.ofNat n)
      rw [hN, Int.ofNat_eq_coe, zpow_natCast]
    | negSucc n =>
      show grp.inv (gPowNat grp g (n + 1)) = g ^ (Int.negSucc n)
      rw [hN, zpow_negSucc]
      rfl
  have h := zpow_add g k l
  rw [hZ, hZ, hZ]
  exact h

theorem part4 (G : Type) (grp : Grp G) (psi : ℤ × ℤ → G) (g0 : G)
    (hpsi : ∀ a b c d : ℤ, psi (a + c, b + d) = grp.mul (psi (a, b)) (psi (c, d)))
    (hcyc : ∀ x : ℤ × ℤ, ∃ k : ℤ, psi x = gPow grp g0 k)
    (hinj : ∀ k l : ℤ, gPow grp g0 k = gPow grp g0 l → k = l) :
    ∃ w : ℤ × ℤ, w ≠ (0, 0) ∧ psi w = grp.one := by
  choose e he using hcyc
  have hadd : ∀ x y : ℤ × ℤ, e (x + y) = e x + e y := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    apply hinj
    rw [← he, gPow_add, ← he, ← he]
    exact hpsi a b c d
  have hE : ∀ m n : ℤ, e (m, n) = m * e (1, 0) + n * e (0, 1) := by
    intro m n
    have h1 : ((m, n) : ℤ × ℤ) = m • ((1, 0) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ) := by
      ext <;> simp
    have h2 := congrArg (AddMonoidHom.mk' e hadd) h1
    rw [map_add, map_zsmul, map_zsmul] at h2
    simpa using h2
  have h00 : gPow grp g0 0 = grp.one := rfl
  have hone : ∀ x, e x = 0 → psi x = grp.one := by
    intro x hx
    rw [he x, hx, h00]
  by_cases h0 : e (1, 0) = 0 ∧ e (0, 1) = 0
  · exact ⟨(1, 0), by simp, hone _ h0.1⟩
  · refine ⟨(e (0, 1), -e (1, 0)), ?_, hone _ ?_⟩
    · intro h
      apply h0
      simp only [Prod.mk.injEq, neg_eq_zero] at h
      exact ⟨h.2, h.1⟩
    · rw [hE]
      ring

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_495418.main := by
  refine ⟨⟨fun L c v => Sol.tn_smul L c v, fun L u v => Sol.tn_add L u v,
      fun L C hL => Sol.tn_finite L C hL⟩, ⟨Sol.Q_symm, fun v => ⟨Sol.inv_hyp v, Sol.hyp_inv v⟩,
      Sol.Q_iso, fun v0 h1 h2 h3 => ⟨Sol.Q_iter v0, Sol.iter_inj v0 h1 h2 h3⟩⟩,
    Sol.part3, Sol.part4⟩
