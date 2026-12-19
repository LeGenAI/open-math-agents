import OMAStatements.S_mo_236352
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

namespace Sol

open OMA.S_mo_236352

-- Maps preserving the group law

theorem am_sub {α β : Type} [AddCommGroup α] [AddCommGroup β] {f : α → β}
    (h : ∀ x y, f (x + y) = f x + f y) (x y : α) : f (x - y) = f x - f y :=
  map_sub (AddMonoidHom.mk' f h) x y

theorem am_zero {α β : Type} [AddCommGroup α] [AddCommGroup β] {f : α → β}
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f h)

theorem mm_inv {α β : Type} [CommGroup α] [CommGroup β] {f : α → β}
    (h : ∀ x y, f (x * y) = f x * f y) (x : α) : f x⁻¹ = (f x)⁻¹ :=
  map_inv (MonoidHom.mk' f h) x

theorem mm_one {α β : Type} [CommGroup α] [CommGroup β] {f : α → β}
    (h : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 :=
  map_one (MonoidHom.mk' f h)

theorem em_zero {α β : Type} [AddCommGroup α] [CommGroup β] {f : α → β}
    (h : ∀ x y, f (x + y) = f x * f y) : f 0 = 1 := by
  have h0 : f 0 * f 0 = f 0 * 1 := by rw [mul_one, ← h, add_zero]
  exact mul_left_cancel h0

theorem em_neg {α β : Type} [AddCommGroup α] [CommGroup β] {f : α → β}
    (h : ∀ x y, f (x + y) = f x * f y) (x : α) : f (-x) = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h, neg_add_cancel, em_zero h]

theorem em_sub {α β : Type} [AddCommGroup α] [CommGroup β] {f : α → β}
    (h : ∀ x y, f (x + y) = f x * f y) (x y : α) : f (x - y) = f x * (f y)⁻¹ := by
  rw [sub_eq_add_neg, h, em_neg h]

-- Differentials

variable {I : Type}

theorem d1_add (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j + b i j) i j k = deltaAdd1 F a i j k + deltaAdd1 F b i j k := by
  simp only [deltaAdd1, F.res12_0_add, F.res12_1_add, F.res12_2_add]
  abel

theorem d1_sub (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j - b i j) i j k = deltaAdd1 F a i j k - deltaAdd1 F b i j k := by
  simp only [deltaAdd1, am_sub (F.res12_0_add i j k), am_sub (F.res12_1_add i j k),
    am_sub (F.res12_2_add i j k)]
  abel

theorem d1_tau (F : EquivAddCech I) (a : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => F.tau1 i j (a i j)) i j k = F.tau2 i j k (deltaAdd1 F a i j k) := by
  simp only [deltaAdd1, F.tau2_add, am_sub (F.tau2_add i j k), F.tau_res12_0, F.tau_res12_1,
    F.tau_res12_2]

theorem dd1 (F : EquivAddCech I) (f : AddC0 F) (i j k : I) :
    deltaAdd1 F (deltaAdd0 F f) i j k = 0 := by
  simp only [deltaAdd1, deltaAdd0, am_sub (F.res12_0_add i j k), am_sub (F.res12_1_add i j k),
    am_sub (F.res12_2_add i j k), F.compat02_0, F.compat02_1, F.compat02_2]
  abel

theorem d2_add (F : EquivAddCech I) (c d : AddC2 F) (i j k l : I) :
    deltaAdd2 F (fun i j k => c i j k + d i j k) i j k l =
      deltaAdd2 F c i j k l + deltaAdd2 F d i j k l := by
  simp only [deltaAdd2, F.res23_0_add, F.res23_1_add, F.res23_2_add, F.res23_3_add]
  abel

theorem d2_tau (F : EquivAddCech I) (c : AddC2 F) (i j k l : I) :
    deltaAdd2 F (fun i j k => F.tau2 i j k (c i j k)) i j k l =
      F.tau3 i j k l (deltaAdd2 F c i j k l) := by
  simp only [deltaAdd2, F.tau3_add, am_sub (F.tau3_add i j k l), F.tau_res23_0, F.tau_res23_1,
    F.tau_res23_2, F.tau_res23_3]

theorem dm0_mul (G : EquivMulCech I) (h h' : MulC0 G) (i j : I) :
    deltaMul0 G (fun i => h i * h' i) i j = deltaMul0 G h i j * deltaMul0 G h' i j := by
  simp only [deltaMul0, G.res01_0_mul, G.res01_1_mul, mul_inv]
  ac_rfl

theorem dm0_tau (G : EquivMulCech I) (h : MulC0 G) (i j : I) :
    deltaMul0 G (fun i => G.tau0 i (h i)) i j = G.tau1 i j (deltaMul0 G h i j) := by
  simp only [deltaMul0, G.tau1_mul, mm_inv (G.tau1_mul i j), G.tau_res01_0, G.tau_res01_1]

theorem dm1_mul (G : EquivMulCech I) (g g' : MulC1 G) (i j k : I) :
    deltaMul1 G (fun i j => g i j * g' i j) i j k =
      deltaMul1 G g i j k * deltaMul1 G g' i j k := by
  simp only [deltaMul1, G.res12_0_mul, G.res12_1_mul, G.res12_2_mul, mul_inv]
  ac_rfl

theorem dm1_tau (G : EquivMulCech I) (g : MulC1 G) (i j k : I) :
    deltaMul1 G (fun i j => G.tau1 i j (g i j)) i j k = G.tau2 i j k (deltaMul1 G g i j k) := by
  simp only [deltaMul1, G.tau2_mul, mm_inv (G.tau2_mul i j k), G.tau_res12_0, G.tau_res12_1,
    G.tau_res12_2]

theorem exp_d0 (S : EquivExpCechSystem I) (f : AddC0 S.A) (i j : I) :
    S.exp1 i j (deltaAdd0 S.A f i j) = deltaMul0 S.M (fun i => S.exp0 i (f i)) i j := by
  simp only [deltaAdd0, deltaMul0, em_sub (S.exp1_add i j), S.exp_res01_0, S.exp_res01_1]

theorem exp_d1 (S : EquivExpCechSystem I) (a : AddC1 S.A) (i j k : I) :
    S.exp2 i j k (deltaAdd1 S.A a i j k) =
      deltaMul1 S.M (fun i j => S.exp1 i j (a i j)) i j k := by
  simp only [deltaAdd1, deltaMul1, S.exp2_add, em_sub (S.exp2_add i j k), S.exp_res12_0,
    S.exp_res12_1, S.exp_res12_2]

theorem iota_d1 (S : EquivExpCechSystem I) (b : AddC1 S.Z) (i j k : I) :
    S.iota2 i j k (deltaAdd1 S.Z b i j k) =
      deltaAdd1 S.A (fun i j => S.iota1 i j (b i j)) i j k := by
  simp only [deltaAdd1, S.iota2_add, am_sub (S.iota2_add i j k), S.iota_res12_0,
    S.iota_res12_1, S.iota_res12_2]

theorem iota_d2 (S : EquivExpCechSystem I) (c : AddC2 S.Z) (i j k l : I) :
    S.iota3 i j k l (deltaAdd2 S.Z c i j k l) =
      deltaAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) i j k l := by
  simp only [deltaAdd2, S.iota3_add, am_sub (S.iota3_add i j k l), S.iota_res23_0,
    S.iota_res23_1, S.iota_res23_2, S.iota_res23_3]

-- Part 1

theorem norm_inv (S : EquivExpCechSystem I) (g : MulC1 S.M) : IsInvMul1 S.M (norm1 S g) := by
  intro i j
  show S.M.tau1 i j (g i j * S.M.tau1 i j (g i j)) = g i j * S.M.tau1 i j (g i j)
  rw [S.M.tau1_mul, S.M.tau1_invol]
  exact mul_comm _ _

theorem transfer_inv (S : EquivExpCechSystem I) (c : AddC2 S.Z) :
    IsInvAdd2 S.Z (transfer2 S c) := by
  intro i j k
  show S.Z.tau2 i j k (c i j k + S.Z.tau2 i j k (c i j k)) = c i j k + S.Z.tau2 i j k (c i j k)
  rw [S.Z.tau2_add, S.Z.tau2_invol]
  exact add_comm _ _

theorem part1a (S : EquivExpCechSystem I) (g : MulC1 S.M) (hg : IsMulCocycle1 S.M g) :
    IsInvMul1 S.M (norm1 S g) ∧ IsMulCocycle1 S.M (norm1 S g) := by
  refine ⟨norm_inv S g, fun i j k => ?_⟩
  have h1 : deltaMul1 S.M (norm1 S g) i j k = deltaMul1 S.M g i j k *
      deltaMul1 S.M (fun i j => S.M.tau1 i j (g i j)) i j k :=
    dm1_mul S.M g (fun i j => S.M.tau1 i j (g i j)) i j k
  rw [h1, dm1_tau S.M g i j k, hg i j k, mm_one (S.M.tau2_mul i j k), mul_one]

theorem part1b (S : EquivExpCechSystem I) (g₁ g₂ : MulC1 S.M) (hc : MulCohom1 S.M g₁ g₂) :
    MulCohom1Inv S.M (norm1 S g₁) (norm1 S g₂) := by
  obtain ⟨h, hh⟩ := hc
  refine ⟨fun i => h i * S.M.tau0 i (h i), fun i => ?_, fun i j => ?_⟩
  · show S.M.tau0 i (h i * S.M.tau0 i (h i)) = h i * S.M.tau0 i (h i)
    rw [S.M.tau0_mul, S.M.tau0_invol]
    exact mul_comm _ _
  · have e1 : deltaMul0 S.M (fun i => h i * S.M.tau0 i (h i)) i j =
        deltaMul0 S.M h i j * S.M.tau1 i j (deltaMul0 S.M h i j) := by
      rw [dm0_mul S.M h (fun i => S.M.tau0 i (h i)) i j, dm0_tau S.M h i j]
    rw [e1]
    show g₁ i j * S.M.tau1 i j (g₁ i j) =
      g₂ i j * S.M.tau1 i j (g₂ i j) * (deltaMul0 S.M h i j * S.M.tau1 i j (deltaMul0 S.M h i j))
    rw [hh i j, S.M.tau1_mul]
    ac_rfl

theorem part1c (S : EquivExpCechSystem I) (g₁ g₂ : MulC1 S.M) (i j : I) :
    norm1 S (mulC1 g₁ g₂) i j = norm1 S g₁ i j * norm1 S g₂ i j := by
  show g₁ i j * g₂ i j * S.M.tau1 i j (g₁ i j * g₂ i j) =
    g₁ i j * S.M.tau1 i j (g₁ i j) * (g₂ i j * S.M.tau1 i j (g₂ i j))
  rw [S.M.tau1_mul]
  ac_rfl

theorem part1d (S : EquivExpCechSystem I) (c : AddC2 S.Z) (hc : IsAddCocycle2 S.Z c) :
    IsInvAdd2 S.Z (transfer2 S c) ∧ IsAddCocycle2 S.Z (transfer2 S c) := by
  refine ⟨transfer_inv S c, fun i j k l => ?_⟩
  have h1 : deltaAdd2 S.Z (transfer2 S c) i j k l = deltaAdd2 S.Z c i j k l +
      deltaAdd2 S.Z (fun i j k => S.Z.tau2 i j k (c i j k)) i j k l :=
    d2_add S.Z c (fun i j k => S.Z.tau2 i j k (c i j k)) i j k l
  rw [h1, d2_tau S.Z c i j k l, hc i j k l, am_zero (S.Z.tau3_add i j k l), add_zero]

theorem part1e (S : EquivExpCechSystem I) (c₁ c₂ : AddC2 S.Z) (hc : AddCohom2 S.Z c₁ c₂) :
    AddCohom2Inv S.Z (transfer2 S c₁) (transfer2 S c₂) := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨fun i j => b i j + S.Z.tau1 i j (b i j), fun i j => ?_, fun i j k => ?_⟩
  · show S.Z.tau1 i j (b i j + S.Z.tau1 i j (b i j)) = b i j + S.Z.tau1 i j (b i j)
    rw [S.Z.tau1_add, S.Z.tau1_invol]
    exact add_comm _ _
  · have e1 : deltaAdd1 S.Z (fun i j => b i j + S.Z.tau1 i j (b i j)) i j k =
        deltaAdd1 S.Z b i j k + S.Z.tau2 i j k (deltaAdd1 S.Z b i j k) := by
      rw [d1_add S.Z b (fun i j => S.Z.tau1 i j (b i j)) i j k, d1_tau S.Z b i j k]
    rw [e1]
    show c₁ i j k + S.Z.tau2 i j k (c₁ i j k) = c₂ i j k + S.Z.tau2 i j k (c₂ i j k) +
      (deltaAdd1 S.Z b i j k + S.Z.tau2 i j k (deltaAdd1 S.Z b i j k))
    rw [hb i j k, S.Z.tau2_add]
    abel

theorem part1f (S : EquivExpCechSystem I) (c₁ c₂ : AddC2 S.Z) (i j k : I) :
    transfer2 S (addC2 c₁ c₂) i j k = transfer2 S c₁ i j k + transfer2 S c₂ i j k := by
  show c₁ i j k + c₂ i j k + S.Z.tau2 i j k (c₁ i j k + c₂ i j k) =
    c₁ i j k + S.Z.tau2 i j k (c₁ i j k) + (c₂ i j k + S.Z.tau2 i j k (c₂ i j k))
  rw [S.Z.tau2_add]
  abel

theorem part1g (S : EquivExpCechSystem I) (g₁ g₂ : MulC1 S.M) (c₁ c₂ : AddC2 S.Z)
    (hg : MulCohom1 S.M g₁ g₂) (h₁ : IsEulerClass S g₁ c₁) (h₂ : IsEulerClass S g₂ c₂) :
    AddCohom2 S.Z c₁ c₂ := by
  obtain ⟨h, hh⟩ := hg
  obtain ⟨a₁, ha₁, hc₁⟩ := h₁
  obtain ⟨a₂, ha₂, hc₂⟩ := h₂
  obtain ⟨f, hf⟩ : ∃ f : AddC0 S.A, ∀ i, S.exp0 i (f i) = h i :=
    ⟨fun i => Classical.choose (S.exp0_surj i (h i)),
      fun i => Classical.choose_spec (S.exp0_surj i (h i))⟩
  have hfun : h = fun i => S.exp0 i (f i) := funext fun i => (hf i).symm
  subst hfun
  have hd : ∀ i j, S.exp1 i j (a₁ i j - a₂ i j - deltaAdd0 S.A f i j) = 1 := by
    intro i j
    rw [em_sub (S.exp1_add i j), em_sub (S.exp1_add i j), exp_d0 S f i j, ha₁, ha₂, hh i j,
      mul_comm (g₂ i j), mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨z, hz⟩ : ∃ z : AddC1 S.Z, ∀ i j,
      S.iota1 i j (z i j) = a₁ i j - a₂ i j - deltaAdd0 S.A f i j :=
    ⟨fun i j => Classical.choose (S.exact1 i j _ (hd i j)),
      fun i j => Classical.choose_spec (S.exact1 i j _ (hd i j))⟩
  refine ⟨z, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  have hz' : (fun i j => S.iota1 i j (z i j)) =
      fun i j => a₁ i j - a₂ i j - deltaAdd0 S.A f i j :=
    funext fun i => funext fun j => hz i j
  rw [S.iota2_add, hc₁, hc₂, iota_d1 S z i j k, hz', d1_sub, d1_sub, dd1]
  abel

theorem part1h (S : EquivExpCechSystem I) (g₁ g₂ : MulC1 S.M) (c₁ c₂ : AddC2 S.Z)
    (h₁ : IsEulerClass S g₁ c₁) (h₂ : IsEulerClass S g₂ c₂) :
    IsEulerClass S (mulC1 g₁ g₂) (addC2 c₁ c₂) := by
  obtain ⟨a₁, ha₁, hc₁⟩ := h₁
  obtain ⟨a₂, ha₂, hc₂⟩ := h₂
  refine ⟨fun i j => a₁ i j + a₂ i j, fun i j => ?_, fun i j k => ?_⟩
  · show S.exp1 i j (a₁ i j + a₂ i j) = g₁ i j * g₂ i j
    rw [S.exp1_add, ha₁, ha₂]
  · show S.iota2 i j k (c₁ i j k + c₂ i j k) = deltaAdd1 S.A (fun i j => a₁ i j + a₂ i j) i j k
    rw [S.iota2_add, hc₁, hc₂, d1_add]

theorem euler_norm (S : EquivExpCechSystem I) (g : MulC1 S.M) (c : AddC2 S.Z)
    (h : IsEulerClass S g c) : IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨fun i j => a i j + S.A.tau1 i j (a i j), fun i j => ?_, fun i j => ?_,
    fun i j k => ?_⟩
  · show S.A.tau1 i j (a i j + S.A.tau1 i j (a i j)) = a i j + S.A.tau1 i j (a i j)
    rw [S.A.tau1_add, S.A.tau1_invol]
    exact add_comm _ _
  · show S.exp1 i j (a i j + S.A.tau1 i j (a i j)) = g i j * S.M.tau1 i j (g i j)
    rw [S.exp1_add, S.exp1_tau, ha]
  · show S.iota2 i j k (c i j k + S.Z.tau2 i j k (c i j k)) =
      deltaAdd1 S.A (fun i j => a i j + S.A.tau1 i j (a i j)) i j k
    rw [S.iota2_add, S.iota2_tau, hc, d1_add S.A a (fun i j => S.A.tau1 i j (a i j)) i j k,
      d1_tau S.A a i j k]

theorem euler_norm_unique (S : EquivExpCechSystem I) (g : MulC1 S.M) (c c' : AddC2 S.Z)
    (h : IsEulerClass S g c) (h' : IsEulerClassInv S (norm1 S g) c') :
    AddCohom2Inv S.Z c' (transfer2 S c) := by
  obtain ⟨a, ha, hc⟩ := h
  obtain ⟨a', hinv, ha', hc'⟩ := h'
  have hd : ∀ i j, S.exp1 i j (a' i j - (a i j + S.A.tau1 i j (a i j))) = 1 := by
    intro i j
    rw [em_sub (S.exp1_add i j), ha', S.exp1_add, S.exp1_tau, ha]
    exact mul_inv_cancel _
  obtain ⟨z, hz⟩ : ∃ z : AddC1 S.Z, ∀ i j,
      S.iota1 i j (z i j) = a' i j - (a i j + S.A.tau1 i j (a i j)) :=
    ⟨fun i j => Classical.choose (S.exact1 i j _ (hd i j)),
      fun i j => Classical.choose_spec (S.exact1 i j _ (hd i j))⟩
  have hzinv : IsInvAdd1 S.Z z := by
    intro i j
    apply S.iota1_inj
    rw [S.iota1_tau, hz, am_sub (S.A.tau1_add i j), S.A.tau1_add, S.A.tau1_invol, hinv i j]
    abel
  refine ⟨z, hzinv, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  have hz' : (fun i j => S.iota1 i j (z i j)) =
      fun i j => a' i j - (a i j + S.A.tau1 i j (a i j)) :=
    funext fun i => funext fun j => hz i j
  rw [S.iota2_add, hc', iota_d1 S z i j k, hz', d1_sub,
    d1_add S.A a (fun i j => S.A.tau1 i j (a i j)) i j k, d1_tau S.A a i j k]
  show deltaAdd1 S.A a' i j k = S.iota2 i j k (c i j k + S.Z.tau2 i j k (c i j k)) +
    (deltaAdd1 S.A a' i j k - (deltaAdd1 S.A a i j k + S.A.tau2 i j k (deltaAdd1 S.A a i j k)))
  rw [S.iota2_add, S.iota2_tau, hc]
  abel

-- Part 2

theorem part2a (S : EquivExpCechSystem I) (g : MulC1 S.M) (hg : IsInvMul1 S.M g) :
    norm1 S g = mulC1 g g := by
  funext i j
  show g i j * S.M.tau1 i j (g i j) = g i j * g i j
  rw [hg i j]

theorem part2b (S : EquivExpCechSystem I) (c : AddC2 S.Z) (hc : IsInvAdd2 S.Z c) :
    transfer2 S c = addC2 c c := by
  funext i j k
  show c i j k + S.Z.tau2 i j k (c i j k) = c i j k + c i j k
  rw [hc i j k]

-- Part 3

theorem part3a (S : EquivExpCechSystem I) (hA : IsAcyclic12 S.A) (g : MulC1 S.M)
    (c : AddC2 S.Z) (h : IsEulerClass S g c) (hb : IsAddCoboundary2 S.Z c) :
    IsMulCoboundary1 S.M g := by
  obtain ⟨hA1, _⟩ := hA
  obtain ⟨a, ha, hc⟩ := h
  obtain ⟨b, hbc⟩ := hb
  have hcoc : IsAddCocycle1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
    intro i j k
    rw [d1_sub, ← hc, hbc, iota_d1, sub_self]
  obtain ⟨f, hf⟩ := hA1 _ hcoc
  have hf' : ∀ i j, a i j - S.iota1 i j (b i j) = deltaAdd0 S.A f i j := hf
  refine ⟨fun i => S.exp0 i (f i), fun i j => ?_⟩
  rw [← exp_d0 S f i j, ← hf' i j, em_sub (S.exp1_add i j), S.exp1_iota, ha, inv_one, mul_one]

theorem part3b (S : EquivExpCechSystem I) (hA : IsAcyclic12 S.A) (c : AddC2 S.Z)
    (hc : IsAddCocycle2 S.Z c) : ∃ g, IsMulCocycle1 S.M g ∧ IsEulerClass S g c := by
  obtain ⟨_, hA2⟩ := hA
  have hcoc : IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
    intro i j k l
    rw [← iota_d2 S c i j k l, hc i j k l, am_zero (S.iota3_add i j k l)]
  obtain ⟨a, ha⟩ := hA2 _ hcoc
  have ha' : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k := ha
  refine ⟨fun i j => S.exp1 i j (a i j), fun i j k => ?_, a, fun i j => rfl, ha'⟩
  rw [← exp_d1 S a i j k, ← ha' i j k, S.exp2_iota]

theorem part3c (S : EquivExpCechSystem I) (hA : IsAcyclic12Inv S.A) (g : MulC1 S.M)
    (c : AddC2 S.Z) (_hg : IsInvMul1 S.M g) (h : IsEulerClassInv S g c)
    (hb : IsAddCoboundary2Inv S.Z c) : IsMulCoboundary1Inv S.M g := by
  obtain ⟨hA1, _⟩ := hA
  obtain ⟨a, hainv, ha, hc⟩ := h
  obtain ⟨b, hbinv, hbc⟩ := hb
  have hinv : IsInvAdd1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
    intro i j
    show S.A.tau1 i j (a i j - S.iota1 i j (b i j)) = a i j - S.iota1 i j (b i j)
    rw [am_sub (S.A.tau1_add i j), hainv i j, ← S.iota1_tau, hbinv i j]
  have hcoc : IsAddCocycle1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
    intro i j k
    rw [d1_sub, ← hc, hbc, iota_d1, sub_self]
  obtain ⟨f, hfinv, hf⟩ := hA1 _ hinv hcoc
  have hf' : ∀ i j, a i j - S.iota1 i j (b i j) = deltaAdd0 S.A f i j := hf
  refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
  · show S.M.tau0 i (S.exp0 i (f i)) = S.exp0 i (f i)
    rw [← S.exp0_tau, hfinv i]
  · rw [← exp_d0 S f i j, ← hf' i j, em_sub (S.exp1_add i j), S.exp1_iota, ha, inv_one,
      mul_one]

theorem part3d (S : EquivExpCechSystem I) (hA : IsAcyclic12Inv S.A) (c : AddC2 S.Z)
    (hcinv : IsInvAdd2 S.Z c) (hc : IsAddCocycle2 S.Z c) :
    ∃ g, IsInvMul1 S.M g ∧ IsMulCocycle1 S.M g ∧ IsEulerClassInv S g c := by
  obtain ⟨_, hA2⟩ := hA
  have hinv : IsInvAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
    intro i j k
    show S.A.tau2 i j k (S.iota2 i j k (c i j k)) = S.iota2 i j k (c i j k)
    rw [← S.iota2_tau, hcinv i j k]
  have hcoc : IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
    intro i j k l
    rw [← iota_d2 S c i j k l, hc i j k l, am_zero (S.iota3_add i j k l)]
  obtain ⟨a, hainv, ha⟩ := hA2 _ hinv hcoc
  have ha' : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k := ha
  refine ⟨fun i j => S.exp1 i j (a i j), fun i j => ?_, fun i j k => ?_, a, hainv,
    fun i j => rfl, ha'⟩
  · show S.M.tau1 i j (S.exp1 i j (a i j)) = S.exp1 i j (a i j)
    rw [← S.exp1_tau, hainv i j]
  · rw [← exp_d1 S a i j k, ← ha' i j k, S.exp2_iota]

theorem part3e (S : EquivExpCechSystem I) (hA : IsAcyclic12Inv S.A) (g g' : MulC1 S.M)
    (c c' : AddC2 S.Z) (h : IsEulerClass S g c) (_hg' : IsInvMul1 S.M g')
    (h' : IsEulerClassInv S g' c') (hcc : AddCohom2Inv S.Z c' (transfer2 S c)) :
    MulCohom1Inv S.M g' (norm1 S g) := by
  obtain ⟨hA1, _⟩ := hA
  obtain ⟨a, ha, hc⟩ := h
  obtain ⟨a', ha'inv, ha', hc'⟩ := h'
  obtain ⟨b, hbinv, hb⟩ := hcc
  have hinv : IsInvAdd1 S.A
      (fun i j => a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)) := by
    intro i j
    show S.A.tau1 i j (a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)) =
      a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)
    rw [am_sub (S.A.tau1_add i j), am_sub (S.A.tau1_add i j), S.A.tau1_add, S.A.tau1_invol,
      ha'inv i j, ← S.iota1_tau, hbinv i j]
    abel
  have hcoc : IsAddCocycle1 S.A
      (fun i j => a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)) := by
    intro i j k
    rw [d1_sub, d1_sub, d1_add S.A a (fun i j => S.A.tau1 i j (a i j)) i j k, d1_tau S.A a i j k,
      ← hc', hb, ← iota_d1 S b i j k, S.iota2_add]
    show S.iota2 i j k (c i j k + S.Z.tau2 i j k (c i j k)) +
        S.iota2 i j k (deltaAdd1 S.Z b i j k) -
        (deltaAdd1 S.A a i j k + S.A.tau2 i j k (deltaAdd1 S.A a i j k)) -
        S.iota2 i j k (deltaAdd1 S.Z b i j k) = 0
    rw [S.iota2_add, S.iota2_tau, hc]
    abel
  obtain ⟨f, hfinv, hf⟩ := hA1 _ hinv hcoc
  have hf' : ∀ i j, a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j) =
      deltaAdd0 S.A f i j := hf
  refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
  · show S.M.tau0 i (S.exp0 i (f i)) = S.exp0 i (f i)
    rw [← S.exp0_tau, hfinv i]
  · rw [← exp_d0 S f i j, ← hf' i j, em_sub (S.exp1_add i j), em_sub (S.exp1_add i j),
      S.exp1_iota, S.exp1_add, S.exp1_tau, ha, ha', inv_one, mul_one]
    show g' i j = g i j * S.M.tau1 i j (g i j) * (g' i j * (g i j * S.M.tau1 i j (g i j))⁻¹)
    rw [mul_comm (g' i j), mul_inv_cancel_left]

-- Part 4: an explicit acyclic system on `Fin 4`

def wZ : EquivAddCech (Fin 4) where
  F0 _ := Unit
  F1 _ _ := Unit
  F2 _ _ _ := ℤ × ℤ
  F3 _ _ _ _ := ℤ × ℤ
  inst0 _ := (inferInstance : AddCommGroup Unit)
  inst1 _ _ := (inferInstance : AddCommGroup Unit)
  inst2 _ _ _ := (inferInstance : AddCommGroup (ℤ × ℤ))
  inst3 _ _ _ _ := (inferInstance : AddCommGroup (ℤ × ℤ))
  res01_0 _ _ _ := ()
  res01_1 _ _ _ := ()
  res12_0 _ _ _ _ := (0 : ℤ × ℤ)
  res12_1 _ _ _ _ := (0 : ℤ × ℤ)
  res12_2 _ _ _ _ := (0 : ℤ × ℤ)
  res23_0 _ _ _ _ _ := (0 : ℤ × ℤ)
  res23_1 _ _ _ _ _ := (0 : ℤ × ℤ)
  res23_2 _ _ _ _ x := x
  res23_3 _ _ _ _ x := x
  res01_0_add _ _ _ _ := rfl
  res01_1_add _ _ _ _ := rfl
  res12_0_add _ _ _ _ _ := (add_zero _).symm
  res12_1_add _ _ _ _ _ := (add_zero _).symm
  res12_2_add _ _ _ _ _ := (add_zero _).symm
  res23_0_add _ _ _ _ _ _ := (add_zero _).symm
  res23_1_add _ _ _ _ _ _ := (add_zero _).symm
  res23_2_add _ _ _ _ _ _ := rfl
  res23_3_add _ _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  compat13_0 _ _ _ _ _ := rfl
  compat13_1 _ _ _ _ _ := rfl
  compat13_2 _ _ _ _ _ := rfl
  compat13_3 _ _ _ _ _ := rfl
  compat13_4 _ _ _ _ _ := rfl
  compat13_5 _ _ _ _ _ := rfl
  tau0 _ x := x
  tau1 _ _ x := x
  tau2 _ _ _ x := Prod.swap x
  tau3 _ _ _ _ x := Prod.swap x
  tau0_add _ _ _ := rfl
  tau1_add _ _ _ _ := rfl
  tau2_add _ _ _ _ _ := rfl
  tau3_add _ _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ x := Prod.swap_swap x
  tau3_invol _ _ _ _ x := Prod.swap_swap x
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl
  tau_res23_0 _ _ _ _ _ := rfl
  tau_res23_1 _ _ _ _ _ := rfl
  tau_res23_2 _ _ _ _ _ := rfl
  tau_res23_3 _ _ _ _ _ := rfl

def wA : EquivAddCech (Fin 4) where
  F0 _ := Unit
  F1 _ _ := ℤ × ℤ
  F2 _ _ _ := ℤ × ℤ
  F3 _ _ _ _ := ℤ × ℤ
  inst0 _ := (inferInstance : AddCommGroup Unit)
  inst1 _ _ := (inferInstance : AddCommGroup (ℤ × ℤ))
  inst2 _ _ _ := (inferInstance : AddCommGroup (ℤ × ℤ))
  inst3 _ _ _ _ := (inferInstance : AddCommGroup (ℤ × ℤ))
  res01_0 _ _ _ := (0 : ℤ × ℤ)
  res01_1 _ _ _ := (0 : ℤ × ℤ)
  res12_0 _ _ _ _ := (0 : ℤ × ℤ)
  res12_1 _ _ _ _ := (0 : ℤ × ℤ)
  res12_2 _ _ _ x := x
  res23_0 _ _ _ _ _ := (0 : ℤ × ℤ)
  res23_1 _ _ _ _ _ := (0 : ℤ × ℤ)
  res23_2 _ _ _ _ x := x
  res23_3 _ _ _ _ x := x
  res01_0_add _ _ _ _ := (add_zero _).symm
  res01_1_add _ _ _ _ := (add_zero _).symm
  res12_0_add _ _ _ _ _ := (add_zero _).symm
  res12_1_add _ _ _ _ _ := (add_zero _).symm
  res12_2_add _ _ _ _ _ := rfl
  res23_0_add _ _ _ _ _ _ := (add_zero _).symm
  res23_1_add _ _ _ _ _ _ := (add_zero _).symm
  res23_2_add _ _ _ _ _ _ := rfl
  res23_3_add _ _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  compat13_0 _ _ _ _ _ := rfl
  compat13_1 _ _ _ _ _ := rfl
  compat13_2 _ _ _ _ _ := rfl
  compat13_3 _ _ _ _ _ := rfl
  compat13_4 _ _ _ _ _ := rfl
  compat13_5 _ _ _ _ _ := rfl
  tau0 _ x := x
  tau1 _ _ x := Prod.swap x
  tau2 _ _ _ x := Prod.swap x
  tau3 _ _ _ _ x := Prod.swap x
  tau0_add _ _ _ := rfl
  tau1_add _ _ _ _ := rfl
  tau2_add _ _ _ _ _ := rfl
  tau3_add _ _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ x := Prod.swap_swap x
  tau2_invol _ _ _ x := Prod.swap_swap x
  tau3_invol _ _ _ _ x := Prod.swap_swap x
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl
  tau_res23_0 _ _ _ _ _ := rfl
  tau_res23_1 _ _ _ _ _ := rfl
  tau_res23_2 _ _ _ _ _ := rfl
  tau_res23_3 _ _ _ _ _ := rfl

def wM : EquivMulCech (Fin 4) where
  G0 _ := Unit
  G1 _ _ := Multiplicative (ℤ × ℤ)
  G2 _ _ _ := Unit
  inst0 _ := (inferInstance : CommGroup Unit)
  inst1 _ _ := (inferInstance : CommGroup (Multiplicative (ℤ × ℤ)))
  inst2 _ _ _ := (inferInstance : CommGroup Unit)
  res01_0 _ _ _ := (1 : Multiplicative (ℤ × ℤ))
  res01_1 _ _ _ := (1 : Multiplicative (ℤ × ℤ))
  res12_0 _ _ _ _ := ()
  res12_1 _ _ _ _ := ()
  res12_2 _ _ _ _ := ()
  res01_0_mul _ _ _ _ := (mul_one _).symm
  res01_1_mul _ _ _ _ := (mul_one _).symm
  res12_0_mul _ _ _ _ _ := rfl
  res12_1_mul _ _ _ _ _ := rfl
  res12_2_mul _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  tau0 _ x := x
  tau1 _ _ x := Multiplicative.ofAdd (Prod.swap (Multiplicative.toAdd x))
  tau2 _ _ _ x := x
  tau0_mul _ _ _ := rfl
  tau1_mul _ _ _ _ := rfl
  tau2_mul _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ _ := rfl
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl

def wS : EquivExpCechSystem (Fin 4) where
  Z := wZ
  A := wA
  M := wM
  iota0 _ x := x
  iota1 _ _ _ := (0 : ℤ × ℤ)
  iota2 _ _ _ x := x
  iota3 _ _ _ _ x := x
  iota0_add _ _ _ := rfl
  iota1_add _ _ _ _ := rfl
  iota2_add _ _ _ _ _ := rfl
  iota3_add _ _ _ _ _ _ := rfl
  iota1_inj _ _ _ _ _ := rfl
  iota2_inj _ _ _ _ _ h := h
  iota3_inj _ _ _ _ _ _ h := h
  iota_res01_0 _ _ _ := rfl
  iota_res01_1 _ _ _ := rfl
  iota_res12_0 _ _ _ _ := rfl
  iota_res12_1 _ _ _ _ := rfl
  iota_res12_2 _ _ _ _ := rfl
  iota_res23_0 _ _ _ _ _ := rfl
  iota_res23_1 _ _ _ _ _ := rfl
  iota_res23_2 _ _ _ _ _ := rfl
  iota_res23_3 _ _ _ _ _ := rfl
  iota1_tau _ _ _ := rfl
  iota2_tau _ _ _ _ := rfl
  exp0 _ x := x
  exp1 _ _ x := Multiplicative.ofAdd (x : ℤ × ℤ)
  exp2 _ _ _ _ := ()
  exp0_add _ _ _ := rfl
  exp1_add _ _ _ _ := rfl
  exp2_add _ _ _ _ _ := rfl
  exp_res01_0 _ _ _ := rfl
  exp_res01_1 _ _ _ := rfl
  exp_res12_0 _ _ _ _ := rfl
  exp_res12_1 _ _ _ _ := rfl
  exp_res12_2 _ _ _ _ := rfl
  exp0_tau _ _ := rfl
  exp1_tau _ _ _ := rfl
  exp1_iota _ _ _ := rfl
  exp2_iota _ _ _ _ := rfl
  exact1 _ _ _ h := ⟨(), ((ofAdd_eq_one (A := ℤ × ℤ)).mp h).symm⟩
  exact2 _ _ _ a _ := ⟨a, rfl⟩
  exp0_surj _ m := ⟨m, rfl⟩
  exp1_surj _ _ m := ⟨Multiplicative.toAdd m, rfl⟩
  exp0_inv_surj _ m _ := ⟨m, rfl, rfl⟩
  exp1_inv_surj _ _ m h := ⟨Multiplicative.toAdd m, h, rfl⟩

theorem wA_coc1 (a : AddC1 wS.A) (ha : IsAddCocycle1 wS.A a) (i j : Fin 4) :
    (id (a i j) : ℤ × ℤ) = 0 := by
  have h : (0 : ℤ × ℤ) - 0 + (id (a i j) : ℤ × ℤ) = 0 := ha i j 0
  rw [sub_self, zero_add] at h
  exact h

theorem wA_coc2 (c : AddC2 wS.A) (hc : IsAddCocycle2 wS.A c) (i j k : Fin 4) :
    (id (c i j k) : ℤ × ℤ) = (id (c i j 0) : ℤ × ℤ) := by
  have h : (0 : ℤ × ℤ) - 0 + (id (c i j k) : ℤ × ℤ) - (id (c i j 0) : ℤ × ℤ) = 0 := hc i j 0 k
  rw [sub_self, zero_add, sub_eq_zero] at h
  exact h

theorem wS_acyc : IsAcyclic12 wS.A := by
  refine ⟨fun a ha => ⟨fun _ => (), fun i j => ?_⟩,
    fun c hc => ⟨fun i j => c i j 0, fun i j k => ?_⟩⟩
  · show (id (a i j) : ℤ × ℤ) = 0 - 0
    rw [sub_self]
    exact wA_coc1 a ha i j
  · show (id (c i j k) : ℤ × ℤ) = 0 - 0 + (id (c i j 0) : ℤ × ℤ)
    rw [sub_self, zero_add]
    exact wA_coc2 c hc i j k

theorem wS_acycInv : IsAcyclic12Inv wS.A := by
  refine ⟨fun a _ ha => ⟨fun _ => (), fun _ => rfl, fun i j => ?_⟩,
    fun c hcinv hc => ⟨fun i j => c i j 0, fun i j => hcinv i j 0, fun i j k => ?_⟩⟩
  · show (id (a i j) : ℤ × ℤ) = 0 - 0
    rw [sub_self]
    exact wA_coc1 a ha i j
  · show (id (c i j k) : ℤ × ℤ) = 0 - 0 + (id (c i j 0) : ℤ × ℤ)
    rw [sub_self, zero_add]
    exact wA_coc2 c hc i j k

theorem part4 :
    ∃ (S : EquivExpCechSystem (Fin 4)) (g : MulC1 S.M) (c : AddC2 S.Z),
      IsAcyclic12 S.A ∧
      IsAcyclic12Inv S.A ∧
      IsMulCocycle1 S.M g ∧
      IsAddCocycle2 S.Z c ∧
      IsEulerClass S g c ∧
      ¬ IsAddCoboundary2 S.Z c ∧
      ¬ AddCohom2 S.Z c (tauAdd2 S.Z c) ∧
      ¬ IsAddCoboundary2Inv S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  refine ⟨wS, fun _ _ => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), fun _ _ _ => ((1, 0) : ℤ × ℤ),
    wS_acyc, wS_acycInv, fun _ _ _ => rfl, fun i j k l => ?_,
    ⟨fun _ _ => ((1, 0) : ℤ × ℤ), fun _ _ => rfl, fun i j k => ?_⟩, ?_, ?_, ?_,
    ⟨fun _ _ => ((1, 1) : ℤ × ℤ), fun _ _ => rfl, fun i j => ?_, fun i j k => ?_⟩⟩
  · show (0 : ℤ × ℤ) - 0 + ((1, 0) : ℤ × ℤ) - ((1, 0) : ℤ × ℤ) = 0
    decide
  · show ((1, 0) : ℤ × ℤ) = 0 - 0 + ((1, 0) : ℤ × ℤ)
    decide
  · rintro ⟨b, hb⟩
    have h : ((1, 0) : ℤ × ℤ) = 0 - 0 + 0 := hb 0 0 0
    exact absurd h (by decide)
  · rintro ⟨b, hb⟩
    have h : ((1, 0) : ℤ × ℤ) = Prod.swap ((1, 0) : ℤ × ℤ) + (0 - 0 + 0) := hb 0 0 0
    exact absurd h (by decide)
  · rintro ⟨b, _, hb⟩
    have h : ((1, 0) : ℤ × ℤ) + Prod.swap ((1, 0) : ℤ × ℤ) = 0 - 0 + 0 := hb 0 0 0
    exact absurd h (by decide)
  · show Multiplicative.ofAdd ((1, 1) : ℤ × ℤ) =
      Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) * Multiplicative.ofAdd (Prod.swap ((1, 0) : ℤ × ℤ))
    decide
  · show ((1, 0) : ℤ × ℤ) + Prod.swap ((1, 0) : ℤ × ℤ) = 0 - 0 + ((1, 1) : ℤ × ℤ)
    decide

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_236352.main :=
  ⟨fun _ S => ⟨Sol.part1a S, Sol.part1b S, Sol.part1c S, Sol.part1d S, Sol.part1e S,
      Sol.part1f S, Sol.part1g S, Sol.part1h S,
      fun g c h => ⟨Sol.norm_inv S g, Sol.transfer_inv S c, Sol.euler_norm S g c h,
        fun c' h' => Sol.euler_norm_unique S g c c' h h'⟩⟩,
    fun _ S => ⟨Sol.part2a S, Sol.part2b S⟩,
    fun _ S hA hAi => ⟨Sol.part3a S hA, Sol.part3b S hA, Sol.part3c S hAi, Sol.part3d S hAi,
      Sol.part3e S hAi⟩,
    Sol.part4⟩
