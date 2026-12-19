import OMAStatements.S_mo_302702
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

namespace Sol

open OMA.S_mo_302702


theorem normal_part (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    (pathComponentSubgroup G).Normal := by
  constructor
  intro n hn g
  have hn' : Joined (1 : G) n := hn
  obtain ⟨γ⟩ := hn'
  show Joined (1 : G) (g * n * g⁻¹)
  exact ⟨{ toFun := fun t => g * γ t * g⁻¹
           continuous_toFun := (continuous_const.mul γ.continuous).mul continuous_const
           source' := by simp
           target' := by simp }⟩

theorem homotopic_part {G X : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (g h : G) (hgh : Joined g h) :
    ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h) := by
  obtain ⟨γ⟩ := hgh
  exact ⟨{ toFun := fun q : unitInterval × X => γ q.1 • q.2
           continuous_toFun :=
             continuous_smul.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
           map_zero_left := fun x => by
             show γ 0 • x = g • x
             rw [γ.source]
           map_one_left := fun x => by
             show γ 1 • x = h • x
             rw [γ.target] }⟩

theorem rho_part {G X M : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (ρ : C(X, X) → M → M)
    (hρ : ∀ f₁ f₂ : C(X, X), ContinuousMap.Homotopic f₁ f₂ → ρ f₁ = ρ f₂) :
    (∀ g h : G, g⁻¹ * h ∈ pathComponentSubgroup G →
      ρ (leftActionMap (X := X) g) = ρ (leftActionMap (X := X) h)) ∧
    (PathConnectedSpace G → ∀ g : G, ρ (leftActionMap (X := X) g) = ρ (ContinuousMap.id X)) := by
  refine ⟨fun g h hgh => ?_, fun hpc g => ?_⟩
  · have hj : Joined (1 : G) (g⁻¹ * h) := hgh
    obtain ⟨γ⟩ := hj
    apply hρ
    apply homotopic_part
    exact ⟨{ toFun := fun t => g * γ t
             continuous_toFun := continuous_const.mul γ.continuous
             source' := by simp
             target' := by simp }⟩
  · have e : leftActionMap (X := X) (1 : G) = ContinuousMap.id X := by
      ext x
      show (1 : G) • x = x
      exact one_smul G x
    rw [← e]
    exact hρ _ _ (homotopic_part g 1 (@PathConnectedSpace.joined G _ hpc g 1))


theorem mem_sol {x : ℕ → AddCircle (1 : ℝ)} (hx : x ∈ dyadicSolenoid) (n : ℕ) :
    x (n + 1) + x (n + 1) = x n := hx n

theorem sol_closed : IsClosed (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) := by
  have e : (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) =
      ⋂ n : ℕ, {x : ℕ → AddCircle (1 : ℝ) | x (n + 1) + x (n + 1) = x n} := by
    ext x
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  exact isClosed_iInter fun n =>
    isClosed_eq ((continuous_apply (n + 1)).add (continuous_apply (n + 1))) (continuous_apply n)

theorem sol_compact : CompactSpace dyadicSolenoid := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact isCompact_iff_compactSpace.mp sol_closed.isCompact

theorem phi_mem (t : ℝ) :
    (fun n : ℕ => ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ))) ∈ dyadicSolenoid := by
  show ∀ n : ℕ, ((t / 2 ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) +
      ((t / 2 ^ (n + 1) : ℝ) : AddCircle (1 : ℝ)) = ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ))
  intro n
  rw [← AddCircle.coe_add, pow_succ, ← add_div, ← mul_two,
    mul_div_mul_right t ((2 : ℝ) ^ n) (two_ne_zero : (2 : ℝ) ≠ 0)]

noncomputable def phi (t : ℝ) : dyadicSolenoid :=
  ⟨fun n : ℕ => ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ)), phi_mem t⟩

theorem phi_apply (t : ℝ) (n : ℕ) :
    ((phi t : dyadicSolenoid) : ℕ → AddCircle (1 : ℝ)) n = ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

theorem cont_coe : Continuous (fun u : ℝ => ((u : ℝ) : AddCircle (1 : ℝ))) :=
  AddCircle.continuous_mk' 1

theorem phi_cont : Continuous phi :=
  Continuous.subtype_mk (f := fun t : ℝ => fun n : ℕ => ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ)))
    (continuous_pi fun n => cont_coe.comp (continuous_id.div_const _)) phi_mem

theorem agree (x y : dyadicSolenoid) (N : ℕ)
    (h : (x : ℕ → AddCircle (1 : ℝ)) N = (y : ℕ → AddCircle (1 : ℝ)) N) :
    ∀ n, n ≤ N → (x : ℕ → AddCircle (1 : ℝ)) n = (y : ℕ → AddCircle (1 : ℝ)) n := by
  have key : ∀ d n, n + d = N →
      (x : ℕ → AddCircle (1 : ℝ)) n = (y : ℕ → AddCircle (1 : ℝ)) n := by
    intro d
    induction d with
    | zero =>
      intro n hn
      have hnN : n = N := by omega
      rw [hnN]
      exact h
    | succ d ih =>
      intro n hn
      rw [← mem_sol x.2 n, ← mem_sol y.2 n, ih (n + 1) (by omega)]
  intro n hn
  exact key (N - n) n (by omega)

theorem phi_dense : DenseRange phi := by
  intro x
  have hs : ∀ N : ℕ, ∃ r : ℝ, ((r : ℝ) : AddCircle (1 : ℝ)) = (x : ℕ → AddCircle (1 : ℝ)) N :=
    fun N => QuotientAddGroup.mk_surjective _
  choose r hr using hs
  have hu : Filter.Tendsto (fun N : ℕ => phi (2 ^ N * r N)) Filter.atTop (nhds x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro n
    apply tendsto_const_nhds.congr'
    refine Filter.eventually_atTop.2 ⟨n, fun N hN => ?_⟩
    show (x : ℕ → AddCircle (1 : ℝ)) n =
      ((phi (2 ^ N * r N) : dyadicSolenoid) : ℕ → AddCircle (1 : ℝ)) n
    refine (agree (phi (2 ^ N * r N)) x N ?_ n hN).symm
    rw [phi_apply, mul_div_cancel_left₀ _ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))]
    exact hr N
  exact mem_closure_of_tendsto hu (Filter.Eventually.of_forall fun N => Set.mem_range_self _)

theorem sol_connected : ConnectedSpace dyadicSolenoid :=
  { toPreconnectedSpace := phi_dense.preconnectedSpace phi_cont
    toNonempty := ⟨0⟩ }


noncomputable def coordPath {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ) :
    C(unitInterval, AddCircle (1 : ℝ)) :=
  ⟨fun s => ((γ s : dyadicSolenoid) : ℕ → AddCircle (1 : ℝ)) n,
    (continuous_apply n).comp (continuous_subtype_val.comp γ.continuous)⟩

theorem coordPath_apply {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ)
    (s : unitInterval) : coordPath γ n s = ((γ s : dyadicSolenoid) : ℕ → AddCircle (1 : ℝ)) n :=
  rfl

theorem coordPath_zero {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ) :
    coordPath γ n 0 = (((0 : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [coordPath_apply, γ.source]
  rfl

noncomputable def liftC {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ) :
    C(unitInterval, ℝ) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath (coordPath γ n) 0 (coordPath_zero γ n)

theorem liftC_lifts {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ)
    (s : unitInterval) : ((liftC γ n s : ℝ) : AddCircle (1 : ℝ)) = coordPath γ n s :=
  congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts (coordPath γ n) 0
    (coordPath_zero γ n)) s

theorem liftC_zero {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ) :
    liftC γ n 0 = 0 :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_zero (coordPath γ n) 0 (coordPath_zero γ n)

theorem liftC_double {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ)
    (s : unitInterval) : 2 * liftC γ (n + 1) s = liftC γ n s := by
  have key : (fun t : unitInterval => 2 * liftC γ (n + 1) t) = ⇑(liftC γ n) := by
    apply ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_liftPath_iff (coordPath_zero γ n)).mpr
    refine ⟨continuous_const.mul (liftC γ (n + 1)).continuous, ?_, ?_⟩
    · funext t
      show (((2 * liftC γ (n + 1) t : ℝ)) : AddCircle (1 : ℝ)) = coordPath γ n t
      rw [two_mul, AddCircle.coe_add, liftC_lifts]
      exact mem_sol (γ t).2 n
    · show 2 * liftC γ (n + 1) 0 = 0
      rw [liftC_zero, mul_zero]
  exact congr_fun key s

theorem liftC_formula {y : dyadicSolenoid} (γ : Path (0 : dyadicSolenoid) y) (n : ℕ)
    (s : unitInterval) : liftC γ n s = liftC γ 0 s / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← div_div, ← ih, ← liftC_double γ n s]
    ring

theorem joined_zero_form (y : dyadicSolenoid) (h : Joined (0 : dyadicSolenoid) y) :
    ∃ r : ℝ, ∀ n : ℕ, (y : ℕ → AddCircle (1 : ℝ)) n = ((r / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨γ⟩ := h
  refine ⟨liftC γ 0 1, fun n => ?_⟩
  rw [← liftC_formula γ n 1, liftC_lifts, coordPath_apply, γ.target]


noncomputable def uSeq (n : ℕ) : ℝ := if n % 2 = 0 then 1 / 3 else 2 / 3

noncomputable def aSeq (n : ℕ) : AddCircle (1 : ℝ) := ((uSeq n : ℝ) : AddCircle (1 : ℝ))

theorem aSeq_mem : aSeq ∈ dyadicSolenoid := by
  show ∀ n : ℕ, aSeq (n + 1) + aSeq (n + 1) = aSeq n
  intro n
  unfold aSeq uSeq
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_neg (show ¬ ((n + 1) % 2 = 0) by omega), if_pos h, ← AddCircle.coe_add,
      show (2 / 3 : ℝ) + 2 / 3 = 1 / 3 + 1 by norm_num, AddCircle.coe_add_period]
  · rw [if_pos (show (n + 1) % 2 = 0 by omega), if_neg (show ¬ (n % 2 = 0) by omega),
      ← AddCircle.coe_add, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num]

theorem three_smul_aSeq (n : ℕ) : (3 : ℕ) • aSeq n = 0 := by
  unfold aSeq uSeq
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  split_ifs
  · rw [show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num]
    exact AddCircle.coe_period 1
  · rw [show ((3 : ℕ) : ℝ) * (2 / 3) = 1 + 1 by norm_num, AddCircle.coe_add,
      AddCircle.coe_period, add_zero]

theorem a_not_form : ¬ ∃ r : ℝ, ∀ n : ℕ, aSeq n = ((r / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) := by
  rintro ⟨r, hr⟩
  have h3 : ∀ n : ℕ, ∃ m : ℤ, (m : ℝ) = 3 * r / 2 ^ n := by
    intro n
    have e1 : ((3 * r / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have e2 : (3 * r / 2 ^ n : ℝ) = (3 : ℕ) • (r / 2 ^ n) := by
        rw [nsmul_eq_mul]
        push_cast
        ring
      rw [e2, AddCircle.coe_nsmul, ← hr n]
      exact three_smul_aSeq n
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp e1
    exact ⟨m, by rw [← hm, zsmul_eq_mul, mul_one]⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|3 * r|) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m, hm⟩ := h3 N
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  have hm0 : m = 0 := by
    rw [← Int.abs_lt_one_iff]
    have hlt : |(m : ℝ)| < 1 := by
      rw [hm, abs_div, abs_of_pos hpos, div_lt_one hpos]
      exact hN
    exact_mod_cast hlt
  have h3r : 3 * r / 2 ^ N = 0 := by rw [← hm, hm0, Int.cast_zero]
  have hr0 : r = 0 := by
    rcases div_eq_zero_iff.mp h3r with h | h
    · linarith
    · exact absurd h hpos.ne'
  have h0 := hr 0
  rw [hr0, zero_div] at h0
  have h1 : aSeq 0 = (((1 : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) := by
    unfold aSeq uSeq
    rw [if_pos (Nat.zero_mod 2)]
  rw [h1] at h0
  have h2 : (((1 : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) = 0 := h0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h2
  rw [zsmul_eq_mul, mul_one] at hk
  have h3k : ((3 * k : ℤ) : ℝ) = 1 := by
    push_cast
    rw [hk]
    norm_num
  have h3k' : 3 * k = 1 := by exact_mod_cast h3k
  omega

noncomputable def aPt : dyadicSolenoid := ⟨aSeq, aSeq_mem⟩

theorem a_not_joined : ¬ Joined (0 : dyadicSolenoid) aPt := by
  intro h
  obtain ⟨r, hr⟩ := joined_zero_form aPt h
  exact a_not_form ⟨r, hr⟩

theorem not_homotopic (a : dyadicSolenoid) (ha : ¬ Joined (0 : dyadicSolenoid) a) :
    ¬ ContinuousMap.Homotopic
      (⟨fun x : dyadicSolenoid => a + x, continuous_const.add continuous_id⟩ :
        C(dyadicSolenoid, dyadicSolenoid))
      (ContinuousMap.id dyadicSolenoid) := by
  rintro ⟨H⟩
  apply ha
  apply Joined.symm
  exact ⟨{ toFun := fun s => H (s, 0)
           continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
           source' := by
             show H (0, 0) = a
             rw [H.apply_zero]
             show a + 0 = a
             exact add_zero a
           target' := by
             show H (1, 0) = 0
             rw [H.apply_one]
             rfl }⟩

theorem f_part (a : dyadicSolenoid) (ha : ¬ Joined (0 : dyadicSolenoid) a) :
    ∃ f : dyadicSolenoid → ℚ,
      (∀ x y : dyadicSolenoid, Joined x y → f x = f y) ∧ f (a + 0) ≠ f 0 := by
  classical
  refine ⟨fun x => if Joined (0 : dyadicSolenoid) x then 0 else 1, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : Joined (0 : dyadicSolenoid) x
    · have hy : Joined (0 : dyadicSolenoid) y := hx.trans hxy
      simp [hx, hy]
    · have hy : ¬ Joined (0 : dyadicSolenoid) y := fun hy => hx (hy.trans hxy.symm)
      simp [hx, hy]
  · simp [ha, Joined.refl]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_302702.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _
    refine ⟨Sol.normal_part G, ?_⟩
    intro X _ _ _
    exact ⟨fun g h hgh => Sol.homotopic_part g h hgh, fun M ρ hρ => Sol.rho_part ρ hρ⟩
  · refine ⟨Sol.sol_compact, inferInstance, Sol.sol_connected, ?_, ?_⟩
    · intro hpc
      exact Sol.a_not_joined (@PathConnectedSpace.joined _ _ hpc 0 Sol.aPt)
    · exact ⟨Sol.aPt, Sol.a_not_joined, Sol.not_homotopic Sol.aPt Sol.a_not_joined,
        Sol.f_part Sol.aPt Sol.a_not_joined⟩
