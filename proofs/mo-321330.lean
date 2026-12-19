import OMAStatements.S_mo_321330
import Mathlib

namespace Sol

open OMA.S_mo_321330 Filter Topology

noncomputable section

/-! Weights -/

section Weight

variable {n : ℕ} {s : ℝ}

theorem w_nonneg (hs : 0 ≤ s) (α : Fin n → ℤ) : 0 ≤ laurentWeight s α := pow_nonneg hs _

theorem w_pos (hs : 1 ≤ s) (α : Fin n → ℤ) : 0 < laurentWeight s α :=
  pow_pos (by linarith) _

theorem one_le_w (hs : 1 ≤ s) (α : Fin n → ℤ) : 1 ≤ laurentWeight s α := one_le_pow₀ hs

theorem w_add_le (hs : 1 ≤ s) (α β : Fin n → ℤ) :
    laurentWeight s (α + β) ≤ laurentWeight s α * laurentWeight s β := by
  unfold laurentWeight
  rw [← pow_add, ← Finset.sum_add_distrib]
  apply pow_le_pow_right₀ hs
  apply Finset.sum_le_sum
  intro i _
  exact Int.natAbs_add_le (α i) (β i)

theorem w_le_mul_sub (hs : 1 ≤ s) (γ α : Fin n → ℤ) :
    laurentWeight s γ ≤ laurentWeight s α * laurentWeight s (γ - α) := by
  have h := w_add_le hs α (γ - α)
  rwa [show α + (γ - α) = γ by abel] at h

theorem w_mono {s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') (α : Fin n → ℤ) :
    laurentWeight s α ≤ laurentWeight s' α := pow_le_pow_left₀ hs h _

theorem w_nsmul (m : ℕ) (α : Fin n → ℤ) :
    laurentWeight s (m • α) = laurentWeight s α ^ m := by
  unfold laurentWeight
  rw [← pow_mul]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  ring

theorem w_single (i : Fin n) (c : ℤ) : laurentWeight s (Pi.single i c) = s ^ c.natAbs := by
  unfold laurentWeight
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Weight

/-! The additive structure and the Gauss norm -/

section Basic

variable {K : Type*} [NormedField K] {n : ℕ} {s : ℝ}

theorem ext {f g : PolyannulusSeries K n s} (h : ∀ α, f.coeff α = g.coeff α) : f = g := by
  cases f
  cases g
  congr
  exact funext h

variable [hs : Fact (1 ≤ s)]

theorem s_nonneg : 0 ≤ s := le_trans zero_le_one hs.out

theorem mk_tendsto {c : (Fin n → ℤ) → K} {u : (Fin n → ℤ) → ℝ}
    (hu : Tendsto u cofinite (𝓝 0)) (h : ∀ α, ‖c α‖ * laurentWeight s α ≤ u α) :
    Tendsto (fun α => ‖c α‖ * laurentWeight s α) cofinite (𝓝 0) :=
  squeeze_zero (fun α => mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg α)) h hu

omit hs in
theorem finite_tendsto {c : (Fin n → ℤ) → K} (h : {α | c α ≠ 0}.Finite) :
    Tendsto (fun α => ‖c α‖ * laurentWeight s α) cofinite (𝓝 0) := by
  apply tendsto_nhds_of_eventually_eq
  rw [eventually_cofinite]
  refine h.subset fun α hα => ?_
  intro hc
  apply hα
  simp [hc]

instance : Zero (PolyannulusSeries K n s) := ⟨⟨0, finite_tendsto (by simp)⟩⟩

theorem add_tendsto (f g : PolyannulusSeries K n s) :
    Tendsto (fun α => ‖(f.coeff + g.coeff) α‖ * laurentWeight s α) cofinite (𝓝 0) := by
  have hu := f.tendsto_zero.add g.tendsto_zero
  rw [add_zero] at hu
  refine mk_tendsto hu fun α => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (w_nonneg s_nonneg α)

theorem sub_tendsto (f g : PolyannulusSeries K n s) :
    Tendsto (fun α => ‖(f.coeff - g.coeff) α‖ * laurentWeight s α) cofinite (𝓝 0) := by
  have hu := f.tendsto_zero.add g.tendsto_zero
  rw [add_zero] at hu
  refine mk_tendsto hu fun α => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (w_nonneg s_nonneg α)

omit hs in
theorem neg_tendsto (f : PolyannulusSeries K n s) :
    Tendsto (fun α => ‖(-f.coeff) α‖ * laurentWeight s α) cofinite (𝓝 0) := by
  simpa using f.tendsto_zero

omit hs in
theorem smul_tendsto (a : K) (f : PolyannulusSeries K n s) :
    Tendsto (fun α => ‖(a • f.coeff) α‖ * laurentWeight s α) cofinite (𝓝 0) := by
  have h := f.tendsto_zero.const_mul ‖a‖
  rw [mul_zero] at h
  refine h.congr fun α => ?_
  simp [norm_mul, mul_assoc]

instance : Add (PolyannulusSeries K n s) := ⟨fun f g => ⟨f.coeff + g.coeff, add_tendsto f g⟩⟩

instance : Sub (PolyannulusSeries K n s) := ⟨fun f g => ⟨f.coeff - g.coeff, sub_tendsto f g⟩⟩

instance : Neg (PolyannulusSeries K n s) := ⟨fun f => ⟨-f.coeff, neg_tendsto f⟩⟩

instance : SMul K (PolyannulusSeries K n s) := ⟨fun a f => ⟨a • f.coeff, smul_tendsto a f⟩⟩

instance : SMul ℕ (PolyannulusSeries K n s) := ⟨fun m f => (m : K) • f⟩

instance : SMul ℤ (PolyannulusSeries K n s) := ⟨fun m f => (m : K) • f⟩

@[simp] theorem coeff_zero' (α : Fin n → ℤ) : (0 : PolyannulusSeries K n s).coeff α = 0 := rfl

@[simp] theorem coeff_add' (f g : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    (f + g).coeff α = f.coeff α + g.coeff α := rfl

@[simp] theorem coeff_sub' (f g : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    (f - g).coeff α = f.coeff α - g.coeff α := rfl

@[simp] theorem coeff_neg' (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    (-f).coeff α = -f.coeff α := rfl

@[simp] theorem coeff_smul' (a : K) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    (a • f).coeff α = a * f.coeff α := rfl

theorem coeff_injective :
    Function.Injective (PolyannulusSeries.coeff : PolyannulusSeries K n s → _) :=
  fun f g h => ext fun α => congrFun h α

instance addCommGroup : AddCommGroup (PolyannulusSeries K n s) :=
  Function.Injective.addCommGroup PolyannulusSeries.coeff coeff_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun f m => Nat.cast_smul_eq_nsmul K m f.coeff)
    (fun f m => Int.cast_smul_eq_zsmul K m f.coeff)

/-- The coefficient map as an additive homomorphism. -/
def coeffHom : PolyannulusSeries K n s →+ ((Fin n → ℤ) → K) where
  toFun := PolyannulusSeries.coeff
  map_zero' := rfl
  map_add' _ _ := rfl

instance module : Module K (PolyannulusSeries K n s) :=
  Function.Injective.module K coeffHom coeff_injective fun _ _ => rfl

theorem coeff_sum {ι : Type*} (S : Finset ι) (F : ι → PolyannulusSeries K n s)
    (α : Fin n → ℤ) : (∑ i ∈ S, F i).coeff α = ∑ i ∈ S, (F i).coeff α := by
  change coeffHom (∑ i ∈ S, F i) α = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem bdd (f : PolyannulusSeries K n s) :
    BddAbove (Set.range fun α => ‖f.coeff α‖ * laurentWeight s α) :=
  f.tendsto_zero.bddAbove_range_of_cofinite

theorem le_gauss (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ * laurentWeight s α ≤ gaussNorm f :=
  le_ciSup (bdd f) α

theorem gauss_le {f : PolyannulusSeries K n s} {C : ℝ}
    (h : ∀ α, ‖f.coeff α‖ * laurentWeight s α ≤ C) : gaussNorm f ≤ C :=
  ciSup_le h

theorem gauss_nonneg (f : PolyannulusSeries K n s) : 0 ≤ gaussNorm f :=
  le_trans (mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg 0)) (le_gauss f 0)

theorem norm_coeff_le (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ ≤ gaussNorm f :=
  le_trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_w hs.out α)) (le_gauss f α)

theorem gauss_add_le [IsUltrametricDist K] (f g : PolyannulusSeries K n s) :
    gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g) := by
  apply gauss_le
  intro α
  have h1 := le_gauss f α
  have h2 := le_gauss g α
  have hw : 0 ≤ laurentWeight s α := w_nonneg s_nonneg α
  have hu := IsUltrametricDist.norm_add_le_max (f.coeff α) (g.coeff α)
  rw [coeff_add']
  rcases le_total ‖g.coeff α‖ ‖f.coeff α‖ with h | h
  · calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α ≤ ‖f.coeff α‖ * laurentWeight s α :=
          mul_le_mul_of_nonneg_right (hu.trans (max_le le_rfl h)) hw
      _ ≤ _ := h1.trans (le_max_left _ _)
  · calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α ≤ ‖g.coeff α‖ * laurentWeight s α :=
          mul_le_mul_of_nonneg_right (hu.trans (max_le h le_rfl)) hw
      _ ≤ _ := h2.trans (le_max_right _ _)

theorem gauss_add_le' (f g : PolyannulusSeries K n s) :
    gaussNorm (f + g) ≤ gaussNorm f + gaussNorm g := by
  apply gauss_le
  intro α
  rw [coeff_add']
  calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α
      ≤ (‖f.coeff α‖ + ‖g.coeff α‖) * laurentWeight s α :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (w_nonneg s_nonneg α)
    _ = ‖f.coeff α‖ * laurentWeight s α + ‖g.coeff α‖ * laurentWeight s α := add_mul _ _ _
    _ ≤ gaussNorm f + gaussNorm g := add_le_add (le_gauss f α) (le_gauss g α)

theorem gauss_neg (f : PolyannulusSeries K n s) : gaussNorm (-f) = gaussNorm f := by
  unfold gaussNorm
  simp only [coeff_neg', norm_neg]

/-- The Gauss norm as an additive group norm. -/
def gaussAddGroupNorm : AddGroupNorm (PolyannulusSeries K n s) where
  toFun := gaussNorm
  map_zero' := le_antisymm (gauss_le fun α => by simp) (gauss_nonneg 0)
  add_le' := gauss_add_le'
  neg' := gauss_neg
  eq_zero_of_map_eq_zero' f h := ext fun α => by
    have h1 := le_gauss f α
    have h2 := w_pos hs.out α
    have h3 : gaussNorm f = 0 := h
    rw [h3] at h1
    have h4 : ‖f.coeff α‖ ≤ 0 := by nlinarith [norm_nonneg (f.coeff α)]
    simpa using le_antisymm h4 (norm_nonneg _)

instance normedAddCommGroup : NormedAddCommGroup (PolyannulusSeries K n s) :=
  gaussAddGroupNorm.toNormedAddCommGroup

theorem norm_def (f : PolyannulusSeries K n s) : ‖f‖ = gaussNorm f := rfl

end Basic

/-! Multiplication -/

section Mul

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]

theorem coeff_tendsto (f : PolyannulusSeries K n s) : Tendsto f.coeff cofinite (𝓝 0) := by
  refine squeeze_zero_norm (a := fun α => ‖f.coeff α‖ * laurentWeight s α) (fun α => ?_)
    f.tendsto_zero
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_w hs.out α)

theorem summable_conv (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) :
    Summable fun α => f.coeff α * g.coeff (γ - α) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine squeeze_zero_norm (a := fun α => ‖f.coeff α‖ * gaussNorm g) (fun α => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le g _) (norm_nonneg _)
  · have h := (tendsto_zero_iff_norm_tendsto_zero.1 (coeff_tendsto f)).mul_const (gaussNorm g)
    rw [zero_mul] at h
    exact h

/-- The Cauchy convolution of coefficients. -/
def conv (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) : K :=
  ∑' α, f.coeff α * g.coeff (γ - α)

theorem conv_bound (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ α, (‖f.coeff α‖ * laurentWeight s α) *
      (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) ≤ C) :
    ‖conv f g γ‖ * laurentWeight s γ ≤ C := by
  have hw := w_pos hs.out γ
  rw [← le_div_iff₀ hw]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hC hw.le)
  intro α
  rw [le_div_iff₀ hw, norm_mul]
  calc ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * laurentWeight s γ
      ≤ ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * (laurentWeight s α * laurentWeight s (γ - α)) :=
        mul_le_mul_of_nonneg_left (w_le_mul_sub hs.out γ α)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖f.coeff α‖ * laurentWeight s α) *
        (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) := by ring
    _ ≤ C := h α

theorem conv_tendsto (f g : PolyannulusSeries K n s) :
    Tendsto (fun γ => ‖conv f g γ‖ * laurentWeight s γ) cofinite (𝓝 0) := by
  have hab := tendsto_mul_cofinite_nhds_zero f.tendsto_zero g.tendsto_zero
  rw [Metric.tendsto_nhds] at hab ⊢
  intro ε hε
  have hfin := hab (ε / 2) (by positivity)
  rw [eventually_cofinite] at hfin ⊢
  refine (hfin.image fun p => p.1 + p.2).subset ?_
  intro γ hγ
  by_contra hnot
  apply hγ
  have hb : ‖conv f g γ‖ * laurentWeight s γ ≤ ε / 2 := by
    apply conv_bound f g γ (by positivity)
    intro α
    by_contra hlt
    apply hnot
    refine ⟨(α, γ - α), ?_, by simp⟩
    show ¬ _
    intro hd
    apply hlt
    have h0 : 0 ≤ (‖f.coeff α‖ * laurentWeight s α) *
        (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _))
        (mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _))
    have hd' : dist ((‖f.coeff α‖ * laurentWeight s α) *
        (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α))) 0 < ε / 2 := hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hd'
    exact hd'.le
  have h0 : 0 ≤ ‖conv f g γ‖ * laurentWeight s γ :=
    mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

instance : Mul (PolyannulusSeries K n s) := ⟨fun f g => ⟨conv f g, conv_tendsto f g⟩⟩

theorem coeff_mul' (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) :
    (f * g).coeff γ = ∑' α, f.coeff α * g.coeff (γ - α) := rfl

omit [CompleteSpace K] [IsUltrametricDist K] hs in
theorem mono_finite (α : Fin n → ℤ) :
    {β : Fin n → ℤ | (if β = α then (1 : K) else 0) ≠ 0}.Finite :=
  (Set.finite_singleton α).subset fun β hβ => by
    by_contra h
    exact hβ (if_neg h)

/-- The monomial `x^α`. -/
def mono (α : Fin n → ℤ) : PolyannulusSeries K n s :=
  ⟨fun β => if β = α then 1 else 0, finite_tendsto (mono_finite α)⟩

instance : One (PolyannulusSeries K n s) := ⟨mono 0⟩

theorem mono_mul (α β : Fin n → ℤ) :
    (mono α : PolyannulusSeries K n s) * mono β = mono (α + β) := by
  apply ext
  intro γ
  show ∑' δ, (if δ = α then (1 : K) else 0) * (if γ - δ = β then 1 else 0) =
    if γ = α + β then 1 else 0
  rw [tsum_eq_single α (fun δ hδ => by simp [hδ])]
  simp [sub_eq_iff_eq_add']

theorem mul_comm' (f g : PolyannulusSeries K n s) : f * g = g * f := by
  apply ext
  intro γ
  show ∑' α, f.coeff α * g.coeff (γ - α) = ∑' α, g.coeff α * f.coeff (γ - α)
  have h := (Equiv.subLeft γ).tsum_eq (fun α => g.coeff α * f.coeff (γ - α))
  simp only [Equiv.subLeft_apply, sub_sub_cancel] at h
  rw [← h]
  exact tsum_congr fun α => mul_comm _ _

theorem mul_add' (f g h : PolyannulusSeries K n s) : f * (g + h) = f * g + f * h := by
  apply ext
  intro γ
  show ∑' α, f.coeff α * (g.coeff (γ - α) + h.coeff (γ - α)) =
    ∑' α, f.coeff α * g.coeff (γ - α) + ∑' α, f.coeff α * h.coeff (γ - α)
  rw [← (summable_conv f g γ).tsum_add (summable_conv f h γ)]
  exact tsum_congr fun α => mul_add _ _ _

theorem zero_mul' (f : PolyannulusSeries K n s) : 0 * f = 0 := by
  apply ext
  intro γ
  show ∑' α, (0 : K) * f.coeff (γ - α) = 0
  simp

theorem one_mul' (f : PolyannulusSeries K n s) : 1 * f = f := by
  apply ext
  intro γ
  show ∑' α, (if α = 0 then (1 : K) else 0) * f.coeff (γ - α) = f.coeff γ
  rw [tsum_eq_single 0 (fun δ hδ => by simp [hδ])]
  simp

theorem summable_triple (f g h : PolyannulusSeries K n s) (γ : Fin n → ℤ) :
    Summable (Function.uncurry fun α β => f.coeff α * g.coeff (β - α) * h.coeff (γ - β)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have hfg := tendsto_mul_cofinite_nhds_zero (coeff_tendsto f) (coeff_tendsto g)
  have he : Function.Injective
      (fun p : (Fin n → ℤ) × (Fin n → ℤ) => (p.1, p.2 - p.1)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1, sub_left_inj] at h2
    exact Prod.ext h1 h2
  have h2 := hfg.comp he.tendsto_cofinite
  refine squeeze_zero_norm
    (a := fun p => ‖f.coeff p.1 * g.coeff (p.2 - p.1)‖ * gaussNorm h) (fun p => ?_) ?_
  · show ‖f.coeff p.1 * g.coeff (p.2 - p.1) * h.coeff (γ - p.2)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le h _) (norm_nonneg _)
  · have h3 := (tendsto_zero_iff_norm_tendsto_zero.1 h2).mul_const (gaussNorm h)
    rw [zero_mul] at h3
    exact h3

theorem mul_assoc' (f g h : PolyannulusSeries K n s) : f * g * h = f * (g * h) := by
  apply ext
  intro γ
  show ∑' β, (∑' α, f.coeff α * g.coeff (β - α)) * h.coeff (γ - β) =
    ∑' α, f.coeff α * ∑' δ, g.coeff δ * h.coeff (γ - α - δ)
  have hL : ∀ β, (∑' α, f.coeff α * g.coeff (β - α)) * h.coeff (γ - β) =
      ∑' α, f.coeff α * g.coeff (β - α) * h.coeff (γ - β) := fun β => tsum_mul_right.symm
  have hR : ∀ α, f.coeff α * ∑' δ, g.coeff δ * h.coeff (γ - α - δ) =
      ∑' β, f.coeff α * g.coeff (β - α) * h.coeff (γ - β) := by
    intro α
    have e := (Equiv.subRight α).tsum_eq
      (fun δ => f.coeff α * (g.coeff δ * h.coeff (γ - α - δ)))
    simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right] at e
    rw [← tsum_mul_left, ← e]
    exact tsum_congr fun β => (mul_assoc _ _ _).symm
  rw [tsum_congr hL, tsum_congr hR]
  exact (summable_triple f g h γ).tsum_comm

theorem smul_mul' (a : K) (f g : PolyannulusSeries K n s) : a • f * g = a • (f * g) := by
  apply ext
  intro γ
  show ∑' α, a * f.coeff α * g.coeff (γ - α) = a * ∑' α, f.coeff α * g.coeff (γ - α)
  rw [← tsum_mul_left]
  exact tsum_congr fun α => mul_assoc _ _ _

theorem mul_smul' (a : K) (f g : PolyannulusSeries K n s) : f * a • g = a • (f * g) := by
  apply ext
  intro γ
  show ∑' α, f.coeff α * (a * g.coeff (γ - α)) = a * ∑' α, f.coeff α * g.coeff (γ - α)
  rw [← tsum_mul_left]
  exact tsum_congr fun α => mul_left_comm _ _ _

theorem add_mul' (f g h : PolyannulusSeries K n s) : (f + g) * h = f * h + g * h := by
  rw [mul_comm' (f + g), mul_add', mul_comm' h, mul_comm' h]

instance commRing : CommRing (PolyannulusSeries K n s) :=
  { addCommGroup with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := fun f => (mul_comm' f 1).trans (one_mul' f)
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := zero_mul'
    mul_zero := fun f => (mul_comm' f 0).trans (zero_mul' f)
    mul_comm := mul_comm' }

theorem norm_mul_le' (f g : PolyannulusSeries K n s) :
    gaussNorm (f * g) ≤ gaussNorm f * gaussNorm g := by
  apply gauss_le
  intro γ
  apply conv_bound f g γ (mul_nonneg (gauss_nonneg f) (gauss_nonneg g))
  intro α
  exact mul_le_mul (le_gauss f α) (le_gauss g (γ - α))
    (mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _)) (gauss_nonneg f)

instance normedCommRing : NormedCommRing (PolyannulusSeries K n s) :=
  { commRing, normedAddCommGroup with
    norm_mul_le := norm_mul_le' }

instance normedAlgebra : NormedAlgebra K (PolyannulusSeries K n s) :=
  { Algebra.ofModule smul_mul' mul_smul' with
    norm_smul_le := fun a f => by
      show gaussNorm (a • f) ≤ ‖a‖ * gaussNorm f
      apply gauss_le
      intro α
      rw [coeff_smul', norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_gauss f α) (norm_nonneg _) }

instance isUltra : IsUltrametricDist (PolyannulusSeries K n s) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm gauss_add_le

end Mul

/-! Completeness -/

section Complete

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]

theorem coeff_lipschitz (α : Fin n → ℤ) :
    LipschitzWith 1 (fun f : PolyannulusSeries K n s => f.coeff α) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact norm_coeff_le (f - g) α

instance complete : CompleteSpace (PolyannulusSeries K n s) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hcoef : ∀ α, CauchySeq fun m => (u m).coeff α := fun α =>
    (coeff_lipschitz α).uniformContinuous.comp_cauchySeq hu
  choose c hc using fun α => cauchySeq_tendsto_of_complete (hcoef α)
  rw [Metric.cauchySeq_iff] at hu
  have key : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ α,
      ‖(u m).coeff α - c α‖ * laurentWeight s α ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm α => ?_⟩
    have hlim : Tendsto (fun l => ‖(u m).coeff α - (u l).coeff α‖ * laurentWeight s α) atTop
        (𝓝 (‖(u m).coeff α - c α‖ * laurentWeight s α)) :=
      ((tendsto_const_nhds.sub (hc α)).norm).mul_const _
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with l hl
    have h1 := le_gauss (u m - u l) α
    have h2 := hN m hm l hl
    rw [dist_eq_norm] at h2
    rw [coeff_sub'] at h1
    exact (h1.trans (le_of_lt h2))
  have hct : Tendsto (fun α => ‖c α‖ * laurentWeight s α) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
    have hf := Metric.tendsto_nhds.1 (u N).tendsto_zero (ε / 2) (by positivity)
    filter_upwards [hf] with α hα
    have h0 : 0 ≤ ‖(u N).coeff α‖ * laurentWeight s α :=
      mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _)
    have h0' : 0 ≤ ‖c α‖ * laurentWeight s α :=
      mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0']
    have h1 := hN N le_rfl α
    have h2 : ‖c α‖ ≤ ‖(u N).coeff α - c α‖ + ‖(u N).coeff α‖ := by
      have := norm_sub_le ((u N).coeff α) ((u N).coeff α - c α)
      rwa [sub_sub_cancel, add_comm] at this
    have h3 := mul_le_mul_of_nonneg_right h2 (w_nonneg (s := s) s_nonneg α)
    rw [add_mul] at h3
    linarith
  refine ⟨⟨c, hct⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := key (ε / 2) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have : ‖u m - ⟨c, hct⟩‖ ≤ ε / 2 := gauss_le fun α => hN m hm α
  linarith

end Complete

/-! The Laurent polynomial ring inside the polyannulus algebra -/

section Iota

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]

/-- The monomials as a multiplicative homomorphism. -/
def monoHom : Multiplicative (Fin n → ℤ) →* PolyannulusSeries K n s where
  toFun a := mono (Multiplicative.toAdd a)
  map_one' := rfl
  map_mul' a b := (mono_mul _ _).symm

/-- The inclusion of Laurent polynomials. -/
def iota : TorusCoordRing K n →ₐ[K] PolyannulusSeries K n s :=
  AddMonoidAlgebra.lift K (PolyannulusSeries K n s) (Fin n → ℤ) monoHom

theorem iota_single (α : Fin n → ℤ) (a : K) :
    (iota (AddMonoidAlgebra.single α a) : PolyannulusSeries K n s) = a • mono α := by
  simp [iota, monoHom]

theorem iota_single_coeff (α : Fin n → ℤ) (a : K) (β : Fin n → ℤ) :
    (iota (AddMonoidAlgebra.single α a) : PolyannulusSeries K n s).coeff β =
      if β = α then a else 0 := by
  rw [iota_single, coeff_smul']
  show a * (if β = α then (1 : K) else 0) = _
  split_ifs <;> simp

theorem iota_coeff (p : TorusCoordRing K n) (β : Fin n → ℤ) :
    (iota p : PolyannulusSeries K n s).coeff β = p.coeff β := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, coeff_add', hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single α a =>
    rw [iota_single_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : β = α
    · subst h
      simp
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem norm_mono_le (α : Fin n → ℤ) :
    ‖(mono α : PolyannulusSeries K n s)‖ ≤ laurentWeight s α := by
  apply gauss_le
  intro β
  show ‖(if β = α then (1 : K) else 0)‖ * laurentWeight s β ≤ laurentWeight s α
  split_ifs with h
  · subst h
    simp
  · simp only [norm_zero, zero_mul]
    exact w_nonneg s_nonneg α

theorem mono_pow (α : Fin n → ℤ) (m : ℕ) :
    (mono α : PolyannulusSeries K n s) ^ m = mono (m • α) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_smul]
    rfl
  | succ m ih => rw [pow_succ, ih, mono_mul, succ_nsmul]

theorem hasSum_mono (f : PolyannulusSeries K n s) :
    HasSum (fun α => iota (AddMonoidAlgebra.single α (f.coeff α))) f := by
  show Tendsto _ atTop _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin := Metric.tendsto_nhds.1 f.tendsto_zero (ε / 2) (by positivity)
  rw [eventually_cofinite] at hfin
  refine ⟨hfin.toFinset, fun S hS => ?_⟩
  rw [dist_eq_norm]
  have key : ∀ β, ‖(∑ α ∈ S, (iota (AddMonoidAlgebra.single α (f.coeff α)) :
      PolyannulusSeries K n s) - f).coeff β‖ * laurentWeight s β ≤ ε / 2 := by
    intro β
    rw [coeff_sub', coeff_sum]
    simp only [iota_single_coeff, Finset.sum_ite_eq]
    split_ifs with hβ
    · simp only [sub_self, norm_zero, zero_mul]
      positivity
    · have h1 : β ∉ hfin.toFinset := fun h => hβ (hS h)
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at h1
      have h0 : 0 ≤ ‖f.coeff β‖ * laurentWeight s β :=
        mul_nonneg (norm_nonneg _) (w_nonneg s_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at h1
      rw [zero_sub, norm_neg]
      exact h1.le
  have := gauss_le key
  rw [norm_def]
  linarith

theorem dense_iota :
    Dense (Set.range (iota : TorusCoordRing K n →ₐ[K] PolyannulusSeries K n s)) := by
  intro f
  have h : Tendsto (fun S : Finset (Fin n → ℤ) =>
      ∑ α ∈ S, (iota (AddMonoidAlgebra.single α (f.coeff α)) : PolyannulusSeries K n s))
      atTop (𝓝 f) := hasSum_mono f
  apply mem_closure_of_tendsto h
  apply Eventually.of_forall
  intro S
  exact ⟨∑ α ∈ S, AddMonoidAlgebra.single α (f.coeff α), map_sum _ _ _⟩

end Iota

/-! Restriction maps -/

section Res

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {n : ℕ} {s s' : ℝ} [hs : Fact (1 ≤ s)] [hs' : Fact (1 ≤ s')]

theorem res_tendsto (h : s ≤ s') (f : PolyannulusSeries K n s') :
    Tendsto (fun α => ‖f.coeff α‖ * laurentWeight s α) cofinite (𝓝 0) :=
  mk_tendsto f.tendsto_zero fun α =>
    mul_le_mul_of_nonneg_left (w_mono s_nonneg h α) (norm_nonneg _)

/-- The restriction map between polyannulus algebras. -/
def res (h : s ≤ s') : PolyannulusSeries K n s' →ₐ[K] PolyannulusSeries K n s where
  toFun f := ⟨f.coeff, res_tendsto h f⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem res_coeff (h : s ≤ s') (f : PolyannulusSeries K n s') (α : Fin n → ℤ) :
    (res h f).coeff α = f.coeff α := rfl

theorem res_cont (h : s ≤ s') :
    Continuous (res h : PolyannulusSeries K n s' →ₐ[K] PolyannulusSeries K n s) := by
  refine AddMonoidHomClass.continuous_of_bound (res h) 1 fun f => ?_
  rw [one_mul]
  exact gauss_le fun α =>
    (mul_le_mul_of_nonneg_left (w_mono s_nonneg h α) (norm_nonneg _)).trans (le_gauss f α)

theorem res_iota (h : s ≤ s') (p : TorusCoordRing K n) :
    res h (iota p : PolyannulusSeries K n s') = iota p := by
  apply ext
  intro α
  rw [res_coeff, iota_coeff, iota_coeff]

end Res

/-! Norm bounds for images of monomials -/

section Bounds

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ}
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B]

theorem norm_mul_pow_le (x y : B) (k : ℕ) : ‖y * x ^ k‖ ≤ ‖y‖ * ‖x‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖y * x ^ (k + 1)‖ = ‖y * x ^ k * x‖ := by rw [pow_succ, mul_assoc]
      _ ≤ ‖y * x ^ k‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ ‖y‖ * ‖x‖ ^ k * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = ‖y‖ * ‖x‖ ^ (k + 1) := by rw [pow_succ, mul_assoc]

theorem norm_mul_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → B) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hz : ∀ i y, ‖y * z i‖ ≤ ‖y‖ * c i) :
    ∀ y : B, ‖y * ∏ i ∈ S, z i‖ ≤ ‖y‖ * ∏ i ∈ S, c i := by
  refine Finset.induction_on S (fun y => by simp) ?_
  intro a S ha ih y
  rw [Finset.prod_insert ha, Finset.prod_insert ha, ← mul_assoc]
  calc ‖y * z a * ∏ i ∈ S, z i‖ ≤ ‖y * z a‖ * ∏ i ∈ S, c i := ih (y * z a)
    _ ≤ ‖y‖ * c a * ∏ i ∈ S, c i :=
      mul_le_mul_of_nonneg_right (hz a y) (Finset.prod_nonneg fun i _ => hc i)
    _ = ‖y‖ * (c a * ∏ i ∈ S, c i) := by ring

theorem single_pi_pow (i : Fin n) (k : ℕ) (c : ℤ) :
    (AddMonoidAlgebra.single (Pi.single i ((k : ℤ) * c)) (1 : K) : TorusCoordRing K n) =
      (AddMonoidAlgebra.single (Pi.single i c) 1) ^ k := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Pi.single_apply, h]

variable (φ : TorusCoordRing K n →ₐ[K] B)

theorem norm_mul_phi_single_le {M : ℝ}
    (hM1 : ∀ i, ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ≤ M)
    (hM2 : ∀ i, ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ M)
    (i : Fin n) (m : ℤ) (y : B) :
    ‖y * φ (AddMonoidAlgebra.single (Pi.single i m) 1)‖ ≤ ‖y‖ * M ^ m.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have h := single_pi_pow (K := K) i k 1
    rw [mul_one] at h
    rw [h, map_pow, Int.natAbs_natCast]
    calc _ ≤ ‖y‖ * ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ^ k := norm_mul_pow_le _ _ _
      _ ≤ ‖y‖ * M ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hM1 i) k) (norm_nonneg _)
  · have h := single_pi_pow (K := K) i k (-1)
    rw [mul_neg_one] at h
    rw [h, map_pow, Int.natAbs_neg, Int.natAbs_natCast]
    calc _ ≤ ‖y‖ * ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ^ k :=
          norm_mul_pow_le _ _ _
      _ ≤ ‖y‖ * M ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hM2 i) k) (norm_nonneg _)

theorem norm_phi_single_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM1 : ∀ i, ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ≤ M)
    (hM2 : ∀ i, ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ M)
    (α : Fin n → ℤ) :
    ‖φ (AddMonoidAlgebra.single α 1)‖ ≤ ‖(1 : B)‖ * laurentWeight M α := by
  have hα : (AddMonoidAlgebra.single α (1 : K) : TorusCoordRing K n) =
      ∏ i, AddMonoidAlgebra.single (Pi.single i (α i)) 1 := by
    rw [AddMonoidAlgebra.prod_single, Finset.univ_sum_single, Finset.prod_const_one]
  rw [hα, map_prod]
  unfold laurentWeight
  rw [← Finset.prod_pow_eq_pow_sum]
  have h := norm_mul_prod_le Finset.univ
    (fun i => φ (AddMonoidAlgebra.single (Pi.single i (α i)) 1))
    (fun i => M ^ (α i).natAbs) (fun i => pow_nonneg hM0 _)
    (fun i y => norm_mul_phi_single_le φ hM1 hM2 i (α i) y) 1
  simpa using h

end Bounds

/-! The universal property -/

section Universal

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  (φ : TorusCoordRing K n →ₐ[K] B)

/-- Hypotheses on the images of the generators. -/
def GenBound (φ : TorusCoordRing K n →ₐ[K] B) (s : ℝ) : Prop :=
  (∀ i, ‖φ (AddMonoidAlgebra.single (Pi.single i 1) 1)‖ ≤ s) ∧
    (∀ i, ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ s)

theorem term_le (hφ : GenBound φ s) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖φ (AddMonoidAlgebra.single α (f.coeff α))‖ ≤
      ‖(1 : B)‖ * (‖f.coeff α‖ * laurentWeight s α) := by
  have h1 : (AddMonoidAlgebra.single α (f.coeff α) : TorusCoordRing K n) =
      f.coeff α • AddMonoidAlgebra.single α 1 := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
  rw [h1, map_smul]
  calc ‖f.coeff α • φ (AddMonoidAlgebra.single α 1)‖
      ≤ ‖f.coeff α‖ * ‖φ (AddMonoidAlgebra.single α 1)‖ := norm_smul_le _ _
    _ ≤ ‖f.coeff α‖ * (‖(1 : B)‖ * laurentWeight s α) :=
      mul_le_mul_of_nonneg_left (norm_phi_single_le φ s_nonneg hφ.1 hφ.2 α) (norm_nonneg _)
    _ = ‖(1 : B)‖ * (‖f.coeff α‖ * laurentWeight s α) := by ring

theorem summable_term (hφ : GenBound φ s) (f : PolyannulusSeries K n s) :
    Summable fun α => φ (AddMonoidAlgebra.single α (f.coeff α)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine squeeze_zero_norm (term_le φ hφ f) ?_
  have h := f.tendsto_zero.const_mul ‖(1 : B)‖
  rw [mul_zero] at h
  exact h

/-- The extension of `φ` to the polyannulus algebra. -/
def PhiFun (f : PolyannulusSeries K n s) : B := ∑' α, φ (AddMonoidAlgebra.single α (f.coeff α))

theorem PhiFun_bound (hφ : GenBound φ s) (f : PolyannulusSeries K n s) :
    ‖PhiFun φ f‖ ≤ ‖(1 : B)‖ * ‖f‖ := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (gauss_nonneg f))
  intro α
  exact (term_le φ hφ f α).trans
    (mul_le_mul_of_nonneg_left (le_gauss f α) (norm_nonneg _))

/-- The extension of `φ` as a linear map. -/
def PhiLin (hφ : GenBound φ s) : PolyannulusSeries K n s →ₗ[K] B where
  toFun := PhiFun φ
  map_add' f g := by
    unfold PhiFun
    rw [← (summable_term φ hφ f).tsum_add (summable_term φ hφ g)]
    apply tsum_congr
    intro α
    rw [coeff_add', AddMonoidAlgebra.single_add, map_add]
  map_smul' a f := by
    unfold PhiFun
    rw [RingHom.id_apply, ← tsum_const_smul'']
    apply tsum_congr
    intro α
    rw [coeff_smul', ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_smul]

theorem PhiLin_apply (hφ : GenBound φ s) (f : PolyannulusSeries K n s) :
    PhiLin φ hφ f = ∑' α, φ (AddMonoidAlgebra.single α (f.coeff α)) := rfl

theorem PhiLin_cont (hφ : GenBound φ s) : Continuous (PhiLin φ hφ) :=
  AddMonoidHomClass.continuous_of_bound (PhiLin φ hφ) ‖(1 : B)‖ (PhiFun_bound φ hφ)

theorem PhiLin_iota (hφ : GenBound φ s) (p : TorusCoordRing K n) :
    PhiLin φ hφ (iota p) = φ p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single α a =>
    rw [PhiLin_apply, tsum_eq_single α]
    · rw [iota_single_coeff, if_pos rfl]
    · intro β hβ
      rw [iota_single_coeff, if_neg hβ, AddMonoidAlgebra.single_zero, map_zero]

theorem PhiLin_mul (hφ : GenBound φ s) (f g : PolyannulusSeries K n s) :
    PhiLin φ hφ (f * g) = PhiLin φ hφ f * PhiLin φ hφ g := by
  have hc := PhiLin_cont φ hφ
  have h := Continuous.ext_on (dense_iota.prod dense_iota)
    (f := fun x : PolyannulusSeries K n s × PolyannulusSeries K n s => PhiLin φ hφ (x.1 * x.2))
    (g := fun x => PhiLin φ hφ x.1 * PhiLin φ hφ x.2)
    (hc.comp continuous_mul) ((hc.comp continuous_fst).mul (hc.comp continuous_snd)) ?_
  · exact congrFun h (f, g)
  · rintro ⟨_, _⟩ ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩
    show PhiLin φ hφ (iota p * iota q) = PhiLin φ hφ (iota p) * PhiLin φ hφ (iota q)
    rw [← map_mul iota p q, PhiLin_iota, PhiLin_iota, PhiLin_iota, map_mul]

/-- The extension of `φ` as an algebra homomorphism. -/
def Phi (hφ : GenBound φ s) : PolyannulusSeries K n s →ₐ[K] B :=
  AlgHom.ofLinearMap (PhiLin φ hφ)
    (by
      have h1 : (1 : PolyannulusSeries K n s) = iota 1 := (map_one _).symm
      rw [h1, PhiLin_iota, map_one])
    (PhiLin_mul φ hφ)

theorem Phi_cont (hφ : GenBound φ s) : Continuous (Phi φ hφ) := PhiLin_cont φ hφ

theorem Phi_comp (hφ : GenBound φ s) : (Phi φ hφ).comp iota = φ :=
  AlgHom.ext fun p => PhiLin_iota φ hφ p

theorem eq_of_cont (Ψ : PolyannulusSeries K n s →ₐ[K] B) (hΨ : Continuous Ψ)
    (hcomp : Ψ.comp iota = φ) (f : PolyannulusSeries K n s) :
    Ψ f = ∑' α, φ (AddMonoidAlgebra.single α (f.coeff α)) := by
  have h := (hasSum_mono f).map Ψ hΨ
  rw [← h.tsum_eq]
  apply tsum_congr
  intro α
  exact DFunLike.congr_fun hcomp _

end Universal

/-! Points -/

section Points

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {n : ℕ} {s : ℝ} [hs : Fact (1 ≤ s)]

theorem le_of_pow_le {a b C : ℝ} (hb : 0 < b) (h : ∀ m : ℕ, a ^ m ≤ C * b ^ m) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 < a / b := (one_lt_div hb).2 hlt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C h1
  have h2 := h m
  rw [div_pow, lt_div_iff₀ (pow_pos hb m)] at hm
  linarith

theorem norm_Phi_mono_le (Φ : PolyannulusSeries K n s →ₐ[K] K) (hΦ : Continuous Φ)
    (α : Fin n → ℤ) : ‖Φ (mono α)‖ ≤ laurentWeight s α := by
  obtain ⟨C, hC0, hC⟩ :=
    (⟨Φ.toLinearMap, hΦ⟩ : PolyannulusSeries K n s →L[K] K).bound
  apply le_of_pow_le (w_pos hs.out α) (C := C)
  intro m
  rw [← norm_pow, ← map_pow, mono_pow]
  calc ‖Φ (mono (m • α))‖ ≤ C * ‖(mono (m • α) : PolyannulusSeries K n s)‖ := hC _
    _ ≤ C * laurentWeight s (m • α) := mul_le_mul_of_nonneg_left (norm_mono_le _) hC0.le
    _ = C * laurentWeight s α ^ m := by rw [w_nsmul]

theorem torusVar_mul_inv (i : Fin n) :
    torusVar K i * AddMonoidAlgebra.single (Pi.single i (-1)) 1 = 1 := by
  unfold torusVar
  rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
    mul_one, AddMonoidAlgebra.one_def]

end Points

/-! Assembly -/

theorem gen_bound_of_annulus {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {n : ℕ} {r : ℝ}
    (hr : 1 < r) (k : ℕ) (φ : TorusCoordRing K n →ₐ[K] K)
    (h : ∀ i : Fin n, r ^ (-(k : ℤ)) ≤ ‖φ (torusVar K i)‖ ∧ ‖φ (torusVar K i)‖ ≤ r ^ k) :
    GenBound φ (r ^ k) := by
  refine ⟨fun i => (h i).2, fun i => ?_⟩
  have hinv := congrArg φ (torusVar_mul_inv (K := K) i)
  rw [map_mul, map_one] at hinv
  have heq : φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1) = (φ (torusVar K i))⁻¹ :=
    eq_inv_of_mul_eq_one_right hinv
  have hpos : 0 < r ^ (-(k : ℤ)) := zpow_pos (by linarith) _
  rw [heq, norm_inv]
  have h2 := inv_anti₀ hpos (h i).1
  rwa [zpow_neg, zpow_natCast, inv_inv] at h2

theorem annulus_of_cont {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {n : ℕ} {r : ℝ} (hr : 1 < r) (k : ℕ) [Fact (1 ≤ r ^ k)]
    (φ : TorusCoordRing K n →ₐ[K] K) (Φ : PolyannulusSeries K n (r ^ k) →ₐ[K] K)
    (hΦc : Continuous Φ) (hΦ : Φ.comp iota = φ) (i : Fin n) :
    r ^ (-(k : ℤ)) ≤ ‖φ (torusVar K i)‖ ∧ ‖φ (torusVar K i)‖ ≤ r ^ k := by
  have h1 : φ (torusVar K i) = Φ (mono (Pi.single i 1)) := by
    rw [← hΦ, AlgHom.comp_apply]
    show Φ (iota (AddMonoidAlgebra.single (Pi.single i 1) 1)) = _
    rw [iota_single, one_smul]
  have h2 : φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1) =
      Φ (mono (Pi.single i (-1))) := by
    rw [← hΦ, AlgHom.comp_apply, iota_single, one_smul]
  have b1 := norm_Phi_mono_le Φ hΦc (Pi.single i 1)
  have b2 := norm_Phi_mono_le Φ hΦc (Pi.single i (-1))
  rw [w_single] at b1 b2
  simp only [Int.natAbs_one, Int.natAbs_neg, pow_one] at b1 b2
  rw [← h1] at b1
  rw [← h2] at b2
  have hinv := congrArg φ (torusVar_mul_inv (K := K) i)
  rw [map_mul, map_one] at hinv
  have hne : φ (torusVar K i) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hpos : 0 < ‖φ (torusVar K i)‖ := norm_pos_iff.2 hne
  have heq : φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1) = (φ (torusVar K i))⁻¹ :=
    eq_inv_of_mul_eq_one_right hinv
  rw [heq, norm_inv] at b2
  refine ⟨?_, b1⟩
  rw [zpow_neg, zpow_natCast]
  exact (inv_le_comm₀ hpos (pow_pos (by linarith) k)).1 b2

theorem cover {K : Type*} [NontriviallyNormedField K] {n : ℕ} {r : ℝ} (hr : 1 < r) :
    (⋃ k : ℕ, polyannulusPoints K n r k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [Set.mem_iUnion]
  have h1 : ∀ i, ∀ᶠ k : ℕ in atTop,
      r ^ (-(k : ℤ)) ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r ^ k := by
    intro i
    have hpos : 0 < ‖(x i : K)‖ := norm_pos_iff.2 (x i).ne_zero
    have t1 := tendsto_pow_atTop_atTop_of_one_lt hr
    have t2 : Tendsto (fun k : ℕ => r ^ (-(k : ℤ))) atTop (𝓝 0) := by
      simp only [zpow_neg, zpow_natCast]
      exact tendsto_inv_atTop_zero.comp t1
    filter_upwards [t2.eventually (gt_mem_nhds hpos), t1.eventually (eventually_ge_atTop _)]
      with k hk1 hk2
    exact ⟨hk1.le, hk2⟩
  obtain ⟨k, hk⟩ := (eventually_all.2 h1).exists
  exact ⟨k, hk⟩

theorem sphere_disjoint {K : Type*} [NontriviallyNormedField K] {n : ℕ} {r : ℝ} (hr : 1 < r)
    (hn : 1 ≤ n) (k₁ k₂ : ℕ) (hne : k₁ ≠ k₂) :
    Disjoint (spherePoints K n r k₁) (spherePoints K n r k₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  simp only [spherePoints, Set.mem_setOf_eq] at h1 h2
  obtain ⟨a1, b1⟩ := h1 ⟨0, hn⟩
  obtain ⟨a2, b2⟩ := h2 ⟨0, hn⟩
  have hpos : 0 < ‖((x ⟨0, hn⟩ : Kˣ) : K)‖ := norm_pos_iff.2 (x ⟨0, hn⟩).ne_zero
  rw [norm_inv, zpow_neg, zpow_natCast] at b1 b2
  have c1 := (inv_le_inv₀ hpos (pow_pos (by linarith) _)).1 b1
  have c2 := (inv_le_inv₀ hpos (pow_pos (by linarith) _)).1 b2
  apply hne
  apply pow_right_injective₀ (by linarith : (0 : ℝ) < r) (ne_of_gt hr)
  show r ^ k₁ = r ^ k₂
  linarith

theorem sphere_not_cover {K : Type*} [NontriviallyNormedField K] {n : ℕ} {r : ℝ} (hr : 1 < r)
    (hn : 1 ≤ n) : (⋃ k : ℕ, spherePoints K n r k) ≠ Set.univ := by
  intro hcov
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hx : (fun _ => Units.mk0 c hc : Fin n → Kˣ) ∈ ⋃ k : ℕ, spherePoints K n r k := by
    rw [hcov]
    exact Set.mem_univ _
  rw [Set.mem_iUnion] at hx
  obtain ⟨k, hk⟩ := hx
  simp only [spherePoints, Set.mem_setOf_eq] at hk
  obtain ⟨_, h2⟩ := hk ⟨0, hn⟩
  rw [Units.val_mk0, norm_inv, zpow_neg, zpow_natCast] at h2
  have h3 := (inv_le_inv₀ hc0 (pow_pos (by linarith) _)).1 h2
  have h4 : 1 ≤ r ^ k := one_le_pow₀ hr.le
  linarith

instance fact_pow {r : ℝ} [hr : Fact (1 < r)] {k : ℕ} : Fact (1 ≤ r ^ k) :=
  ⟨one_le_pow₀ hr.out.le⟩

end

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_321330.main := by
  intro K _ _ _ n r hr
  haveI : Fact (1 < r) := ⟨hr⟩
  have hmono : ∀ {k m : ℕ}, k ≤ m → r ^ k ≤ r ^ m := fun h => pow_le_pow_right₀ hr.le h
  refine ⟨fun k => Sol.normedCommRing, fun k => Sol.normedAlgebra, fun k => Sol.isUltra,
    fun k => Sol.complete, fun k => Sol.iota, fun {k m} h => Sol.res (hmono h),
    fun k f => rfl, fun k f g γ => rfl, fun k α a β => Sol.iota_single_coeff α a β,
    fun {k m} h => ⟨Sol.res_cont _, fun f α => rfl, fun p => Sol.res_iota _ p⟩,
    ?_, ?_, Sol.cover hr, fun hn => ⟨Sol.sphere_disjoint hr hn, Sol.sphere_not_cover hr hn⟩⟩
  · intro B _ _ _ _ φ
    obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt
      (∑ i, (‖φ (OMA.S_mo_321330.torusVar K i)‖ + ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖)) hr
    refine ⟨k₀, fun k hk => ?_, fun {k m} hkm Φk Φm hk hkc hm hmc => ?_⟩
    · have hle : ∀ i, ‖φ (OMA.S_mo_321330.torusVar K i)‖ +
          ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖ ≤ r ^ k := fun i =>
        ((Finset.single_le_sum (f := fun i => ‖φ (OMA.S_mo_321330.torusVar K i)‖ +
          ‖φ (AddMonoidAlgebra.single (Pi.single i (-1)) 1)‖)
          (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ i)).trans hk₀.le).trans (hmono hk)
      have hφ : Sol.GenBound φ (r ^ k) :=
        ⟨fun i => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hle i),
          fun i => le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hle i)⟩
      refine ⟨Sol.Phi φ hφ, ⟨Sol.Phi_cont φ hφ, Sol.Phi_comp φ hφ⟩, ?_⟩
      rintro Ψ ⟨hΨc, hΨ⟩
      exact AlgHom.ext fun f => (Sol.eq_of_cont φ Ψ hΨc hΨ f).trans
        (Sol.eq_of_cont φ _ (Sol.Phi_cont φ hφ) (Sol.Phi_comp φ hφ) f).symm
    · exact AlgHom.ext fun f => (Sol.eq_of_cont φ Φk hk hkc (Sol.res (hmono hkm) f)).trans
        (Sol.eq_of_cont φ Φm hm hmc f).symm
  · intro k φ
    constructor
    · rintro ⟨Φ, hΦc, hΦ⟩ i
      exact Sol.annulus_of_cont hr k φ Φ hΦc hΦ i
    · intro h
      have hφ := Sol.gen_bound_of_annulus hr k φ h
      exact ⟨Sol.Phi φ hφ, Sol.Phi_cont φ hφ, Sol.Phi_comp φ hφ⟩
