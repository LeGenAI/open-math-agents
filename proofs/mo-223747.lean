import OMAStatements.S_mo_223747

open OMA.S_mo_223747
open scoped Classical InnerProduct

namespace Sol
noncomputable section

section Groups
variable {A B C G : Type*} [Group A] [Group B] [Group C] [Group G]

def gen (l : A →* G) (r : B →* G) : Prop :=
  ∀ p : G → Prop, (∀ a, p (l a)) → (∀ b, p (r b)) →
    (∀ g h, p g → p h → p (g * h)) → ∀ g, p g

def extendsTo (f : C →* A) (k : C →* B) (l : A →* G) (r : B →* G)
    (Y : Type*) [Group Y] : Prop :=
  ∀ (u : A →* Y) (v : B →* Y), (∀ z, u (f z) = v (k z)) →
    ∃ w : G →* Y, (∀ a, w (l a) = u a) ∧ ∀ b, w (r b) = v b

def many (l : A →* G) (n : ℕ) : Prop :=
  ∃ s : Fin n → A, Function.Injective (fun i => l (s i))

variable (f : C →* A) (k : C →* B)

def quotMap : Monoid.Coprod A B →* amalgamatedFreeProduct f k :=
  QuotientGroup.mk' (Subgroup.normalClosure (amalgamationRelations f k))

def leftMap : A →* amalgamatedFreeProduct f k := (quotMap f k).comp Monoid.Coprod.inl
def rightMap : B →* amalgamatedFreeProduct f k := (quotMap f k).comp Monoid.Coprod.inr

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem agree (z : C) : leftMap f k (f z) = rightMap f k (k z) := by
  change quotMap f k (Monoid.Coprod.inl (f z)) = quotMap f k (Monoid.Coprod.inr (k z))
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff (N := Subgroup.normalClosure (amalgamationRelations f k))
    (Monoid.Coprod.inl (f z) * (Monoid.Coprod.inr (k z))⁻¹)).2
    (Subgroup.subset_normalClosure ⟨z, rfl⟩)
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem extendAmalgam (Y : Type*) [Group Y] :
    extendsTo f k (leftMap f k) (rightMap f k) Y := by
  intro u v huv
  have h : Subgroup.normalClosure (amalgamationRelations f k) ≤
      (Monoid.Coprod.lift u v).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨z, rfl⟩
    change Monoid.Coprod.lift u v (Monoid.Coprod.inl (f z) * (Monoid.Coprod.inr (k z))⁻¹) = 1
    rw [map_mul, map_inv, Monoid.Coprod.lift_apply_inl,
      Monoid.Coprod.lift_apply_inr, mul_inv_eq_one]
    exact huv z
  exact ⟨QuotientGroup.lift _ (Monoid.Coprod.lift u v) h, fun _ => rfl, fun _ => rfl⟩
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem generated : gen (leftMap f k) (rightMap f k) := by
  intro p hl hr hm g
  have hq : Function.Surjective (quotMap f k) :=
    QuotientGroup.mk'_surjective (Subgroup.normalClosure (amalgamationRelations f k))
  obtain ⟨w, rfl⟩ := hq g
  refine Monoid.Coprod.induction_on (motive := fun x => p (quotMap f k x)) w hl hr ?_
  intro x y hx hy
  rw [map_mul]
  exact hm _ _ hx hy
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem fgOfGen [Group.FG A] [Group.FG B] (l : A →* G) (r : B →* G)
    (h : gen l r) : Group.FG G := by
  have hl : l.range.FG := (Group.fg_iff_subgroup_fg _).mp (Group.fg_range l)
  have hr : r.range.FG := (Group.fg_iff_subgroup_fg _).mp (Group.fg_range r)
  have htop : l.range ⊔ r.range = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    exact h (fun x => x ∈ l.range ⊔ r.range)
      (fun a => Subgroup.mem_sup_left ⟨a, rfl⟩)
      (fun b => Subgroup.mem_sup_right ⟨b, rfl⟩)
      (fun _ _ hx hy => (l.range ⊔ r.range).mul_mem hx hy)
  rw [Group.fg_def, ← htop]
  exact hl.sup hr
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem cosetChart (hf : Function.Injective f) :
    ∃ e : (C × (A ⧸ f.range)) ≃ A, ∀ z w i, e (z * w, i) = f z * e (w, i) := by
  let g : C × (A ⧸ f.range) → A := fun p => f p.1 * p.2.out⁻¹
  -- Taking the left coset of the inverse recovers the second coordinate.
  have recover (z : C) (i : A ⧸ f.range) : QuotientGroup.mk (g (z, i))⁻¹ = i := by
    have hz : f z ∈ f.range := ⟨z, rfl⟩
    dsimp only [g]
    rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (f.range.inv_mem hz),
      QuotientGroup.out_eq']
  have inj : Function.Injective g := by
    rintro ⟨z, i⟩ ⟨w, j⟩ h
    have hij : i = j := by rw [← recover z i, h, recover]
    subst j
    dsimp only [g] at h
    exact Prod.ext (hf (mul_right_cancel h)) rfl
  have surj : Function.Surjective g := by
    intro x
    let i : A ⧸ f.range := QuotientGroup.mk x⁻¹
    have hi : (QuotientGroup.mk x⁻¹ : A ⧸ f.range) = QuotientGroup.mk i.out :=
      (QuotientGroup.out_eq' i).symm
    have hm := QuotientGroup.eq.mp hi
    rw [inv_inv] at hm
    obtain ⟨z, hz⟩ := hm
    refine ⟨(z, i), ?_⟩
    dsimp only [g]
    rw [hz, mul_inv_cancel_right]
  refine ⟨Equiv.ofBijective g ⟨inj, surj⟩, ?_⟩
  intro z w i
  change f (z * w) * i.out⁻¹ = f z * (f w * i.out⁻¹)
  rw [map_mul, mul_assoc]
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


-- Transport left multiplication on the first coordinate through a chart.
theorem commonActions_transport {X T : Type*} (e : X ≃ A × T) (t : T) :
    ∃ u : A →* Equiv.Perm X, Function.Injective u ∧
      ∀ a x, e (u a x) = (a * (e x).1, (e x).2) := by
  let act (a : A) : Equiv.Perm X :=
    (e.trans ((Equiv.mulLeft a).prodCongr (Equiv.refl T))).trans e.symm
  have hact (a : A) (x : X) : e (act a x) = (a * (e x).1, (e x).2) :=
    e.apply_symm_apply (a * (e x).1, (e x).2)
  have hinj : Function.Injective act := by
    intro a b h
    have hab := congrArg (fun p : Equiv.Perm X => e (p (e.symm (1, t)))) h
    simpa only [hact, Equiv.apply_symm_apply, mul_one] using congrArg Prod.fst hab
  refine ⟨{ toFun := act, map_one' := ?_, map_mul' := ?_ }, hinj, hact⟩
  · apply Equiv.ext
    intro x
    apply e.injective
    change e (act 1 x) = e x
    rw [hact, one_mul]
  · intro a b
    apply Equiv.ext
    intro x
    apply e.injective
    change e (act (a * b) x) = e (act a (act b x))
    simp only [hact, mul_assoc]

theorem commonActions (hf : Function.Injective f) (hk : Function.Injective k) :
    ∃ (u : A →* Equiv.Perm (C × (A ⧸ f.range) × (B ⧸ k.range)))
      (v : B →* Equiv.Perm (C × (A ⧸ f.range) × (B ⧸ k.range))),
      Function.Injective u ∧ Function.Injective v ∧ ∀ z, u (f z) = v (k z) := by
  obtain ⟨eA, heA⟩ := cosetChart f hf
  obtain ⟨eB, heB⟩ := cosetChart k hk
  let X := C × (A ⧸ f.range) × (B ⧸ k.range)
  let EA : X ≃ A × (B ⧸ k.range) :=
    (Equiv.prodAssoc _ _ _).symm.trans (eA.prodCongr (Equiv.refl _))
  let EB : X ≃ B × (A ⧸ f.range) :=
    ((Equiv.refl C).prodCongr (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (eB.prodCongr (Equiv.refl _)))
  obtain ⟨u, hu, hu_apply⟩ := commonActions_transport EA default
  obtain ⟨v, hv, hv_apply⟩ := commonActions_transport EB default
  refine ⟨u, v, hu, hv, ?_⟩
  intro z
  apply Equiv.ext
  rintro ⟨w, i, j⟩
  calc
    u (f z) (w, i, j) = (z * w, i, j) := by
      apply EA.injective
      rw [hu_apply]
      change (f z * eA (w, i), j) = (eA (z * w, i), j)
      rw [heA]
    _ = v (k z) (w, i, j) := by
      apply EB.injective
      rw [hv_apply]
      change (eB (z * w, j), i) = (k z * eB (w, j), i)
      rw [heB]
end

theorem embeddings (hf : Function.Injective f) (hk : Function.Injective k) :
    Function.Injective (leftMap f k) ∧ Function.Injective (rightMap f k) := by
  obtain ⟨u, v, hu, hv, huv⟩ := commonActions f k hf hk
  obtain ⟨w, hw, hw'⟩ := extendAmalgam f k _ u v huv
  constructor
  · intro a b h
    apply hu
    rw [← hw, ← hw, h]
  · intro a b h
    apply hv
    rw [← hw', ← hw', h]

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem sampleFactor [Finite C] (hf : Function.Injective f)
    (l : A →* G) (hl : Function.Injective l) (n : ℕ)
    (hn : f.range.index = 0 ∨ n ≤ f.range.index) :
    many l (n * Nat.card C) := by
  have hs : Nonempty (Fin (n * Nat.card C) ↪ A) := by
    rcases finite_or_infinite A with hA | hA
    · letI := Fintype.ofFinite A
      have hi : n ≤ f.range.index := hn.resolve_left Subgroup.index_ne_zero_of_finite
      have hc : Nat.card C = Nat.card f.range := Nat.card_congr (Equiv.ofInjective f hf)
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← f.range.index_mul_card, hc]
      exact Nat.mul_le_mul_right _ hi
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding A)⟩
  obtain ⟨s⟩ := hs
  exact ⟨s, hl.comp s.injective⟩
end

end Groups

abbrev Wave (G : Type*) := lp (fun _ : G => ℂ) 2
abbrev V (G I : Type*) := PiLp 2 (fun _ : I => Wave G)

section Coordinates
variable {G I J : Type*} [Fintype I] [Fintype J]

def atom (i : I) (g : G) : V G I := PiLp.single 2 i (lp.single 2 g (1 : ℂ))

theorem atomVal (i : I) (g : G) (j : I) (h : G) :
    atom i g j h = if j = i ∧ h = g then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    simp [atom, lp.single_apply, Pi.single_apply]
  · simp [atom, hj]

theorem atomInner (i : I) (g : G) (x : V G I) :
    inner ℂ (atom i g) x = x i g := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [atom, PiLp.single_eq_same, lp.inner_single_left, RCLike.inner_apply]
    simp
  · intro j _ hj
    simp [atom, hj]
  · simp

theorem atomNorm (i : I) (g : G) : ‖atom i g‖ = 1 := by
  simp [atom, PiLp.norm_single, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

theorem normRows (x : V G I) : ‖x‖ ^ 2 = ∑ i, ∑' g, ‖x i g‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (x i)

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem permuteRows (e : Equiv.Perm I) (d : Equiv.Perm G) :
    ∃ U : V G I ≃ₗᵢ[ℂ] V G I, ∀ x i g, U x i g = x (e i) (d g) := by
  let row (p : Equiv.Perm G) (v : Wave G) : Wave G :=
    ⟨fun g => v (p g), by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      apply (memℓp_gen_iff hp).2
      exact p.summable_iff.mpr ((lp.memℓp v).summable hp)⟩
  let reindex (a : Equiv.Perm I) (p : Equiv.Perm G) (x : V G I) : V G I :=
    WithLp.toLp 2 (fun i => row p (x (a i)))
  let U : V G I ≃ₗᵢ[ℂ] V G I :=
    { toFun := reindex e d
      invFun := reindex e.symm d.symm
      left_inv := by
        intro x
        ext i g
        change x (e (e.symm i)) (d (d.symm g)) = x i g
        rw [e.apply_symm_apply, d.apply_symm_apply]
      right_inv := by
        intro x
        ext i g
        change x (e.symm (e i)) (d.symm (d g)) = x i g
        rw [e.symm_apply_apply, d.symm_apply_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [normRows, normRows]
        refine Fintype.sum_equiv e _ _ fun i => ?_
        exact d.tsum_eq (fun g => ‖x (e i) g‖ ^ 2) }
  exact ⟨U, fun _ _ _ => rfl⟩
end

def permute (e : Equiv.Perm I) (d : Equiv.Perm G) : V G I ≃ₗᵢ[ℂ] V G I :=
  (permuteRows e d).choose

theorem permuteVal (e : Equiv.Perm I) (d : Equiv.Perm G) (x : V G I) (i : I) (g : G) :
    permute e d x i g = x (e i) (d g) :=
  (permuteRows e d).choose_spec x i g

variable [Group G]

def shift (I : Type*) [Fintype I] (a : G) : V G I ≃ₗᵢ[ℂ] V G I :=
  permute (Equiv.refl I) (Equiv.mulRight a)

theorem shiftVal (a : G) (x : V G I) (i : I) (g : G) :
    shift I a x i g = x i (g * a) := permuteVal _ _ _ _ _

def cov (T : V G I →L[ℂ] V G J) : Prop :=
  ∀ a x, T (shift I a x) = shift J a (T x)

theorem shiftAtom (i : I) (a : G) : shift I a (atom i 1) = atom i a⁻¹ := by
  ext j g
  rw [shiftVal, atomVal, atomVal, mul_eq_one_iff_eq_inv]

variable {D : Type*} [Fintype D] [MulAction G D]

def diag (D : Type*) [Fintype D] [MulAction G D] (g : G) : V G D ≃ₗᵢ[ℂ] V G D :=
  permute (MulAction.toPerm g⁻¹) (Equiv.mulLeft g⁻¹)

theorem diagVal (g : G) (x : V G D) (i : D) (h : G) :
    diag D g x i h = x (g⁻¹ • i) (g⁻¹ * h) := permuteVal _ _ _ _ _

theorem diagOne (x : V G D) : diag D (1 : G) x = x := by
  ext i h
  simp [diagVal]

theorem diagMul (g h : G) (x : V G D) :
    diag D (g * h) x = diag D g (diag D h x) := by
  ext i t
  simp [diagVal, mul_smul, mul_assoc]

theorem diagShift (g a : G) (x : V G D) :
    diag D g (shift D a x) = shift D a (diag D g x) := by
  ext i t
  simp [diagVal, shiftVal, mul_assoc]

end Coordinates

section Polar
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem rootCommutes (T : E →L[ℂ] F) (R : E ≃ₗᵢ[ℂ] E) (S : F ≃ₗᵢ[ℂ] F)
    (h : ∀ x, T (R x) = S (T x)) (x : E) :
    CFC.sqrt (T† ∘L T) (R x) = R (CFC.sqrt (T† ∘L T) x) := by
  let B : E →L[ℂ] E := T† ∘L T
  let A : E →L[ℂ] E := R.toLinearIsometry.toContinuousLinearMap
  have hBA : Commute B A := by
    show B * A = A * B
    apply ContinuousLinearMap.ext
    intro z
    change (T†) (T (R z)) = R ((T†) (T z))
    apply ext_inner_right ℂ
    intro w
    obtain ⟨y, rfl⟩ := R.surjective w
    rw [ContinuousLinearMap.adjoint_inner_left, h z, h y,
      S.inner_map_map, R.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
  have hs : Commute (CFC.sqrt B) A := hBA.cfcₙ_nnreal NNReal.sqrt
  exact DFunLike.congr_fun hs.eq x
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem rootDense (T : E →L[ℂ] F) (ht : Function.Injective T) :
    DenseRange (CFC.sqrt (T† ∘L T) : E →L[ℂ] E) ∧
    ∀ x, ‖CFC.sqrt (T† ∘L T) x‖ = ‖T x‖ := by
  let L := CFC.sqrt (T† ∘L T)
  have hpos : 0 ≤ (T† ∘L T) :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr T.isPositive_adjoint_comp_self
  have hL : L.IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive L).mp (CFC.sqrt_nonneg _)
  have hself : L† = L := hL.isSymmetric.clm_adjoint_eq
  have hLL : L† ∘L L = T† ∘L T := by
    rw [hself]
    exact CFC.sqrt_mul_sqrt_self _ hpos
  have hn : ∀ x, ‖L x‖ = ‖T x‖ := by
    intro x
    rw [L.apply_norm_eq_sqrt_inner_adjoint_left, T.apply_norm_eq_sqrt_inner_adjoint_left, hLL]
  refine ⟨?_, hn⟩
  have hcl : L.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, L.orthogonal_range, hself,
      LinearMap.ker_eq_bot']
    intro x hx
    change L x = 0 at hx
    apply ht
    rw [map_zero, ← norm_eq_zero, ← hn, hx, norm_zero]
  intro x
  change x ∈ L.range.topologicalClosure
  rw [hcl]
  exact Submodule.mem_top
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem extendIsometry (T : E →L[ℂ] F) (L : E →L[ℂ] E) (hd : DenseRange L)
    (hn : ∀ x, ‖L x‖ = ‖T x‖) :
    ∃ U : E →L[ℂ] F, (∀ x, U (L x) = T x) ∧ (∀ x, ‖U x‖ = ‖x‖) ∧
      ∀ (R : E ≃ₗᵢ[ℂ] E) (S : F ≃ₗᵢ[ℂ] F), (∀ x, T (R x) = S (T x)) →
        (∀ x, L (R x) = R (L x)) → ∀ x, U (R x) = S (U x) := by
  let U : E →L[ℂ] F := T.toLinearMap.extendOfNorm L.toLinearMap
  have he : ∀ x, U (L x) = T x := by
    intro x
    refine LinearMap.extendOfNorm_eq (f := T.toLinearMap) (e := L.toLinearMap)
      hd ⟨1, fun y => ?_⟩ x
    rw [one_mul]
    exact (hn y).ge
  refine ⟨U, he, ?_, ?_⟩
  · intro x
    refine hd.induction_on x (isClosed_eq U.continuous.norm continuous_norm) ?_
    intro y
    rw [he, hn]
  · intro R S hT hL x
    refine hd.induction_on x
      (isClosed_eq (U.continuous.comp R.continuous) (S.continuous.comp U.continuous)) ?_
    intro y
    rw [← hL, he, he, hT]
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem dualBound (U : E →L[ℂ] F) (L : E →L[ℂ] E) (hd : DenseRange L)
    (hn : ∀ x, ‖U x‖ = ‖x‖) (v : F) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ x, ‖inner ℂ v (U (L x))‖ ^ 2 ≤ b * ‖U (L x)‖ ^ 2) :
    ‖(U†) v‖ ^ 2 ≤ b := by
  have h : ∀ z : E, ‖inner ℂ v (U z)‖ ^ 2 ≤ b * ‖U z‖ ^ 2 := by
    intro z
    exact hd.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) hb
  specialize h ((U†) v)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_self_re_eq_norm,
    inner_self_eq_norm_sq, hn, pow_two (‖(U†) v‖ ^ 2)] at h
  rcases lt_or_ge 0 (‖(U†) v‖ ^ 2) with hpos | hnonpos
  · exact le_of_mul_le_mul_right h hpos
  · exact hnonpos.trans hb0
end

end Polar

section Comparison
variable {G I J : Type*} [Group G] [Fintype I] [Fintype J]

def cost (T : V G I →L[ℂ] V G J) (c : ℝ) : Prop :=
  ∃ b : J → ℝ, (∀ j, 0 ≤ b j) ∧ (∑ j, b j) ≤ c ∧
    ∀ j x, ‖T x j 1‖ ^ 2 ≤ b j * ‖T x‖ ^ 2

theorem entryFlip (U : V G I →L[ℂ] V G J) (hu : cov U) (i : I) (j : J) (g : G) :
    ‖U (atom i 1) j g‖ = ‖(U†) (atom j 1) i g⁻¹‖ := by
  have h : U (atom i 1) j g = U (atom i g⁻¹) j 1 := by
    rw [← shiftAtom i g, hu, shiftVal, one_mul]
  rw [h, ← atomInner, ← ContinuousLinearMap.adjoint_inner_left,
    norm_inner_symm, atomInner]

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem mass (U : V G I →L[ℂ] V G J) (hu : cov U) (hn : ∀ x, ‖U x‖ = ‖x‖) :
    (Fintype.card I : ℝ) = ∑ j, ‖(U†) (atom j 1)‖ ^ 2 := by
  calc
    (Fintype.card I : ℝ) = ∑ i : I, ‖U (atom i 1)‖ ^ 2 := by
      simp [hn, atomNorm]
    _ = ∑ i : I, ∑ j : J, ∑' g : G, ‖U (atom i 1) j g‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => normRows (U (atom i 1))
    _ = ∑ j : J, ∑ i : I, ∑' g : G, ‖U (atom i 1) j g‖ ^ 2 :=
      Finset.sum_comm
    _ = ∑ j : J, ‖(U†) (atom j 1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [normRows ((U†) (atom j 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [entryFlip U hu i j]
      exact (Equiv.inv G).tsum_eq (fun g => ‖(U†) (atom j 1) i g‖ ^ 2)
end

theorem comparison (T : V G I →L[ℂ] V G J) (hc : cov T) (ht : Function.Injective T)
    (c : ℝ) (hb : cost T c) : (Fintype.card I : ℝ) ≤ c := by
  obtain ⟨b, hb0, hs, h⟩ := hb
  obtain ⟨hd, hn⟩ := rootDense T ht
  obtain ⟨U, he, hi, hcov⟩ := extendIsometry T _ hd hn
  have hu : cov U := fun a =>
    hcov (shift I a) (shift J a) (hc a) (rootCommutes T _ _ (hc a))
  rw [mass U hu hi]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hs
  apply dualBound U _ hd hi _ _ (hb0 j)
  intro x
  rw [he, atomInner]
  exact h j x

end Comparison

section Projections
variable {G D A C : Type*} [Group G] [Fintype D] [MulAction G D] [Group A] [Group C]

def fixedBy (k : A →* G) (x : V G D) : Prop := ∀ a, diag D (k a) x = x

structure IsProj (k : A →* G) (P : V G D →L[ℂ] V G D) : Prop where
  comm : cov P
  fixed : ∀ x, fixedBy k (P x)
  keeps : ∀ x, fixedBy k x → P x = x
  orth : ∀ x w, fixedBy k w → inner ℂ (x - P x) w = 0

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem fixedProjection (D : Type*) [Fintype D] [MulAction G D] (k : A →* G) :
    ∃ P : V G D →L[ℂ] V G D, IsProj k P := by
  let K : Submodule ℂ (V G D) :=
    { carrier := {x | fixedBy k x}
      zero_mem' := fun a => map_zero (diag D (k a))
      add_mem' := fun hx hy a => by rw [map_add, hx a, hy a]
      smul_mem' := fun c _ hx a => by rw [map_smul, hx a] }
  have hclosed : IsClosed (K : Set (V G D)) := by
    change IsClosed {x : V G D | ∀ a, diag D (k a) x = x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (diag D (k a)).continuous continuous_id
  letI : CompleteSpace K := hclosed.completeSpace_coe
  refine ⟨K.starProjection, ?_, K.starProjection_apply_mem,
    fun _ hx => K.starProjection_eq_self_iff.mpr hx,
    fun x w hw => K.starProjection_inner_eq_zero x w hw⟩
  intro b x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · have hx : fixedBy k (K.starProjection x) := K.starProjection_apply_mem x
    intro a
    rw [diagShift, hx a]
  · intro w hw
    change fixedBy k w at hw
    rw [← map_sub, LinearIsometryEquiv.inner_map_eq_flip]
    apply Submodule.starProjection_inner_eq_zero
    intro a
    apply (shift D b).injective
    rw [← diagShift, LinearIsometryEquiv.apply_symm_apply, hw a]
end

def orbitSum {M : Type*} [Fintype M] (u : M → G) (i : D) : V G D :=
  ∑ m, diag D (u m) (atom i 1)

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem orbitInner {M : Type*} [Fintype M] (u : M → G) (i : D) (x : V G D) :
    inner ℂ (orbitSum u i) x = ∑ m, x (u m • i) (u m) := by
  rw [orbitSum, sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (diag D (u m)).symm x = diag D (u m)⁻¹ x := by
    apply (diag D (u m)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← diagMul, mul_inv_cancel, diagOne]
  rw [LinearIsometryEquiv.inner_map_eq_flip, h, atomInner, diagVal, inv_inv, mul_one]
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem orbitNorm {M : Type*} [Fintype M] (u : M → G) (hu : Function.Injective u) (i : D) :
    ‖orbitSum u i‖ ^ 2 = (Fintype.card M : ℝ) := by
  have h (n : M) : inner ℂ (orbitSum u i) (diag D (u n) (atom i 1)) = 1 := by
    rw [orbitInner, Finset.sum_eq_single n]
    · simp [diagVal, atomVal]
    · intro m _ hmn
      simp [diagVal, atomVal, inv_mul_eq_one, hu.eq_iff, Ne.symm hmn]
    · simp
  have hw : inner ℂ (orbitSum u i) (orbitSum u i) = (Fintype.card M : ℂ) := by
    change inner ℂ (orbitSum u i) (∑ n, diag D (u n) (atom i 1)) = _
    rw [inner_sum]
    simp [h]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hw, RCLike.natCast_re]
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem fixedEstimate (k : A →* G) {n : ℕ} (hn : 0 < n) (hs : many k n)
    (x : V G D) (hx : fixedBy k x) (i : D) :
    ‖x i 1‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖x‖ ^ 2 := by
  obtain ⟨s, hs⟩ := hs
  let u : Fin n → G := fun m => k (s m)
  have hcoord (m : Fin n) : x (u m • i) (u m) = x i 1 := by
    have h := congrArg (fun y : V G D => y (u m • i) (u m)) (hx (s m))
    simpa only [u, diagVal, inv_smul_smul, inv_mul_cancel] using h.symm
  have hinner : inner ℂ (orbitSum u i) x = (n : ℂ) * x i 1 := by
    rw [orbitInner]
    simp [hcoord, nsmul_eq_mul]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (orbitSum u i) x) 2
  rw [hinner, norm_mul, Complex.norm_natCast, mul_pow, mul_pow, orbitNorm u hs,
    Fintype.card_fin] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [one_div, le_inv_mul_iff₀ hn']
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [← mul_assoc, ← sq]
  exact h
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem orbitFixed [Fintype C] (k : C →* G) (i : D) :
    fixedBy k (orbitSum k i) := by
  intro z
  simp only [orbitSum, map_sum, ← diagMul, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft z) (fun y => diag D (k y) (atom i 1))
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem residualEstimate [Fintype C] (k : C →* G) (hk : Function.Injective k)
    (v : V G D) (hv : ∀ w, fixedBy k w → inner ℂ v w = 0) (i : D) :
    ‖v i 1‖ ^ 2 ≤ (1 - 1 / (Fintype.card C : ℝ)) * ‖v‖ ^ 2 := by
  have he : inner ℂ (atom i 1) (orbitSum k i) = 1 := by
    rw [← inner_conj_symm, orbitInner, Finset.sum_eq_single (1 : C)]
    · simp [atomVal]
    · intro z _ hz
      have hz' : k z ≠ 1 := by simpa only [map_one] using hk.ne hz
      simp [atomVal, hz']
    · simp
  have hw : inner ℂ (orbitSum k i) v = 0 :=
    inner_eq_zero_symm.mp (hv _ (orbitFixed k i))
  let c : ℝ := Fintype.card C
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let p := atom i (1 : G) - ((1 / c : ℝ) : ℂ) • orbitSum k i
  have hp : ‖p‖ ^ 2 = 1 - 1 / c := by
    unfold p
    rw [norm_sub_sq (𝕜 := ℂ), atomNorm, inner_smul_right, he, mul_one,
      norm_smul, Complex.norm_of_nonneg (by positivity : 0 ≤ 1 / c), mul_pow, orbitNorm k hk]
    change 1 ^ 2 - 2 * (1 / c) + (1 / c) ^ 2 * c = 1 - 1 / c
    field_simp <;> ring
  have hpv : inner ℂ p v = v i 1 := by
    unfold p
    rw [inner_sub_left, inner_smul_left, hw, mul_zero, sub_zero, atomInner]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) p v) 2
  rw [hpv, mul_pow, hp] at h
  exact h
end

end Projections

section Blocks
variable {G I J K D S : Type*} [Group G] [Fintype I] [Fintype J] [Fintype K]
    [Fintype D] [Fintype S]

def row (G : Type*) {I : Type*} [Fintype I] (i : I) : V G I →L[ℂ] Wave G :=
  PiLp.proj 2 (fun _ : I => Wave G) i

def pack (f : J → V G I →L[ℂ] Wave G) : V G I →L[ℂ] V G J :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => Wave G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

theorem packVal (f : J → V G I →L[ℂ] Wave G) (x : V G I) (j : J) :
    pack f x j = f j x := rfl

def block (G : Type*) {I J : Type*} [Fintype I] [Fintype J] (e : J → I) :
    V G I →L[ℂ] V G J := pack fun j => row G (e j)

theorem blockCov (G : Type*) [Group G] (e : J → I) : cov (block G e) := by
  intro a x
  ext j h
  rw [shiftVal]
  exact shiftVal a x (e j) h

def join (T : V G I →L[ℂ] V G J) (U : V G I →L[ℂ] V G K) :
    V G I →L[ℂ] V G (J ⊕ K) :=
  pack (Sum.elim (fun j => (row G j).comp T) (fun k => (row G k).comp U))

theorem joinZero (T : V G I →L[ℂ] V G J) (U : V G I →L[ℂ] V G K) (x : V G I) :
    join T U x = 0 ↔ T x = 0 ∧ U x = 0 := by
  constructor
  · intro h
    exact ⟨PiLp.ext fun j => congrArg (fun v : V G (J ⊕ K) => v (.inl j)) h,
      PiLp.ext fun k => congrArg (fun v : V G (J ⊕ K) => v (.inr k)) h⟩
  · rintro ⟨ht, hu⟩
    apply PiLp.ext
    rintro (j | k)
    · exact congrArg (fun v : V G J => v j) ht
    · exact congrArg (fun v : V G K => v k) hu

theorem joinCov (T : V G I →L[ℂ] V G J) (U : V G I →L[ℂ] V G K)
    (ht : cov T) (hu : cov U) : cov (join T U) := by
  intro a x
  ext i g
  rw [shiftVal]
  cases i with
  | inl j => change T (shift I a x) j g = T x j (g * a)
             rw [ht, shiftVal]
  | inr k => change U (shift I a x) k g = U x k (g * a)
             rw [hu, shiftVal]

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem joinCost (T : V G I →L[ℂ] V G J) (U : V G I →L[ℂ] V G K)
    {c d : ℝ} (ht : cost T c) (hu : cost U d) : cost (join T U) (c + d) := by
  obtain ⟨b, hb0, hbs, hb⟩ := ht
  obtain ⟨b', hb'0, hb's, hb'⟩ := hu
  have hnorm (x : V G I) : ‖join T U x‖ ^ 2 = ‖T x‖ ^ 2 + ‖U x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 _ (join T U x), Fintype.sum_sum_type,
      PiLp.norm_sq_eq_of_L2 _ (T x), PiLp.norm_sq_eq_of_L2 _ (U x)] <;> rfl
  refine ⟨Sum.elim b b', ?_, ?_, ?_⟩
  · rintro (j | k)
    · exact hb0 j
    · exact hb'0 k
  · rw [Fintype.sum_sum_type]
    exact add_le_add hbs hb's
  · rintro (j | k) x
    · rw [hnorm]
      exact (hb j x).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg _)) (hb0 j))
    · rw [hnorm]
      exact (hb' k x).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg _)) (hb'0 k))
end

def probe (b : G → V G I →L[ℂ] V G D) (s : S → G) (i : S → D) :
    V G I →L[ℂ] V G S := pack fun t => (row G (i t)).comp (b (s t))

theorem probeCov (b : G → V G I →L[ℂ] V G D) (hb : ∀ g, cov (b g)) (s : S → G)
    (i : S → D) : cov (probe b s i) := by
  intro a x
  ext t g
  rw [shiftVal]
  change b (s t) (shift I a x) (i t) g = b (s t) x (i t) (g * a)
  rw [hb, shiftVal]

theorem fullCost (T : V G I →L[ℂ] V G J) : cost T (Fintype.card J) := by
  refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun j x => ?_⟩
  rw [one_mul, ← atomInner]
  have h := norm_inner_le_norm (𝕜 := ℂ) (atom j 1) (T x)
  rw [atomNorm, one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem omitCost (T : V G I →L[ℂ] V G J) (o : J) (h : ∀ x, T x o = 0) :
    cost T ((Fintype.card J : ℝ) - 1) := by
  refine ⟨fun j => 1 - (if j = o then 1 else 0), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = o <;> simp [hj]
  · simp [Finset.sum_sub_distrib]
  · intro j x
    by_cases hj : j = o
    · subst j
      simp [h x]
    · simp only [if_neg hj, sub_zero, one_mul]
      rw [← atomInner]
      have bound := norm_inner_le_norm (𝕜 := ℂ) (atom j 1) (T x)
      rw [atomNorm, one_mul] at bound
      exact pow_le_pow_left₀ (norm_nonneg _) bound 2
end

end Blocks

section Cocycle
variable {G D I A B C : Type*} [Group G] [Fintype D] [MulAction G D] [Fintype I]
    [Group A] [Group B] [Group C]

abbrev Op (G I D : Type*) [Fintype I] [Fintype D] := V G I →L[ℂ] V G D

def law (c : G → V G D) : Prop :=
  ∀ g h, c (g * h) = c g + diag D g (c h)

def centered (w : G →* Equiv.Perm (Op G I D)) (l : A →* G) (X : Op G I D) : Prop :=
  ∀ a Z x, w (l a) Z x = X x + diag D (l a) (Z x - X x)

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem centeredAction (l : A →* G) (X : Op G I D) :
    ∃ u : A →* Equiv.Perm (Op G I D),
      ∀ a Z x, u a Z x = X x + diag D (l a) (Z x - X x) := by
  let F (a : A) (Z : Op G I D) : Op G I D :=
    X + (diag D (l a)).toLinearIsometry.toContinuousLinearMap.comp (Z - X)
  have hF (a : A) (Z : Op G I D) (x : V G I) :
      F a Z x = X x + diag D (l a) (Z x - X x) := rfl
  have hone (Z : Op G I D) : F 1 Z = Z := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hF, map_one, diagOne, add_comm, sub_add_cancel]
  have hmul (a b : A) (Z : Op G I D) : F (a * b) Z = F a (F b Z) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hF, hF, hF, add_sub_cancel_left, map_mul, diagMul]
  let u (a : A) : Equiv.Perm (Op G I D) :=
    { toFun := F a
      invFun := F a⁻¹
      left_inv := fun Z => by rw [← hmul, inv_mul_cancel, hone]
      right_inv := fun Z => by rw [← hmul, mul_inv_cancel, hone] }
  refine ⟨{ toFun := u
            map_one' := ?_
            map_mul' := ?_ }, hF⟩
  · apply Equiv.ext
    exact hone
  · intro a b
    apply Equiv.ext
    exact hmul a b
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem glueActions (f : C →* A) (k : C →* B) (l : A →* G) (r : B →* G)
    (ha : ∀ z, l (f z) = r (k z)) (he : extendsTo f k l r (Equiv.Perm (Op G I D)))
    (X Y : Op G I D) (hc : ∀ x, fixedBy (l.comp f) (X x - Y x)) :
    ∃ w : G →* Equiv.Perm (Op G I D), centered w l X ∧ centered w r Y := by
  obtain ⟨u, hu⟩ := centeredAction l X
  obtain ⟨v, hv⟩ := centeredAction r Y
  have huv (z : C) : u (f z) = v (k z) := by
    apply Equiv.ext
    intro Z
    apply ContinuousLinearMap.ext
    intro x
    have h : diag D (l (f z)) (X x - Y x) = X x - Y x := hc x z
    rw [hu, hv, ← ha z, ← sub_add_sub_cancel (Z x) (X x) (Y x), map_add, h]
    abel
  obtain ⟨w, hw₁, hw₂⟩ := he u v huv
  refine ⟨w, ?_, ?_⟩
  · intro a Z x
    rw [hw₁, hu]
  · intro b Z x
    rw [hw₂, hv]
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct


theorem affineInduction (l : A →* G) (r : B →* G) (hg : gen l r)
    (X Y : Op G I D) (hx : cov X) (hy : cov Y) (w : G →* Equiv.Perm (Op G I D))
    (hl : centered w l X) (hr : centered w r Y) (g : G) :
    cov (w g 0) ∧ ∀ Z x, w g Z x = w g 0 x + diag D g (Z x) := by
  let P (t : G) : Prop :=
    cov (w t 0) ∧ ∀ Z x, w t Z x = w t 0 x + diag D t (Z x)
  have base (t : G) (K : Op G I D) (hK : cov K)
      (ht : ∀ Z x, w t Z x = K x + diag D t (Z x - K x)) : P t := by
    constructor
    · intro a x
      simp only [ht, ContinuousLinearMap.zero_apply, zero_sub, map_neg, hK a, diagShift,
        map_add]
    · intro Z x
      rw [ht, ht, ContinuousLinearMap.zero_apply, zero_sub, map_neg, map_sub]
      abel
  refine hg P (fun a => base (l a) X hx (hl a)) (fun b => base (r b) Y hy (hr b)) ?_ g
  intro s t hs ht
  obtain ⟨cs, fs⟩ := hs
  obtain ⟨ct, ft⟩ := ht
  have hzero (x : V G I) :
      w (s * t) 0 x = w s 0 x + diag D s (w t 0 x) := by
    rw [map_mul]
    exact fs (w t 0) x
  constructor
  · intro a x
    rw [hzero, hzero, cs a, ct a, diagShift, map_add]
  · intro Z x
    rw [hzero, map_mul, Equiv.Perm.mul_apply, fs, ft, map_add, diagMul, add_assoc]
end

theorem cocycle (f : C →* A) (k : C →* B) (l : A →* G) (r : B →* G)
    (ha : ∀ z, l (f z) = r (k z)) (hg : gen l r)
    (he : extendsTo f k l r (Equiv.Perm (Op G I D)))
    (X Y : Op G I D) (hx : cov X) (hy : cov Y)
    (hc : ∀ x, fixedBy (l.comp f) (X x - Y x)) :
    ∃ b : G → Op G I D, (∀ g, cov (b g)) ∧ (∀ x, law (fun g => b g x)) ∧
      (∀ a x, b (l a) x = X x - diag D (l a) (X x)) ∧
      (∀ a x, b (r a) x = Y x - diag D (r a) (Y x)) := by
  obtain ⟨w, hl, hr⟩ := glueActions f k l r ha he X Y hc
  have h := affineInduction l r hg X Y hx hy w hl hr
  refine ⟨fun g => w g 0, fun g => (h g).1, ?_, ?_, ?_⟩
  · intro x g t
    change w (g * t) 0 x = _
    rw [map_mul]
    exact (h g).2 (w t 0) x
  · intro a x
    simp [hl a 0 x, sub_eq_add_neg]
  · intro a x
    simp [hr a 0 x, sub_eq_add_neg]

theorem lawOne (c : G → V G D) (hc : law c) : c 1 = 0 := by
  have h := hc 1 1
  simpa [diagOne] using h.symm

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem subgroupZero (H : Subgroup G) (o : D) (ho : ∀ g : G, g • o = o ↔ g ∈ H)
    (S : Finset H) (hs : Subgroup.closure (S : Set H) = ⊤)
    (c : G → V G D) (hc : law c) (hz : ∀ s : ↥S, c s.val.val o = 0) :
    ∀ h ∈ H, c h o = 0 := by
  have hmul (u : G) (hu : u ∈ H) (v g : G) :
      c (u * v) o g = c u o g + c v o (u⁻¹ * g) := by
    rw [hc]
    change c u o g + diag D u (c v) o g = _
    rw [diagVal, (ho _).2 (H.inv_mem hu)]
  intro h hh
  have hm : (⟨h, hh⟩ : H) ∈ Subgroup.closure (S : Set H) := by
    rw [hs]
    exact Subgroup.mem_top _
  refine Subgroup.closure_induction (p := fun u _ => c u.val o = 0) ?_ ?_ ?_ ?_ hm
  · intro s hs'
    exact hz ⟨s, hs'⟩
  · change c 1 o = 0
    rw [lawOne c hc, PiLp.zero_apply]
  · intro u v _ _ hu hv
    change c (u.val * v.val) o = 0
    ext g
    rw [hmul u.val u.property, hu, hv]
    simp
  · intro u _ hu
    change c (u.val⁻¹) o = 0
    ext g
    have e := hmul u.val u.property u.val⁻¹ (u.val * g)
    rw [mul_inv_cancel, lawOne c hc, hu, inv_mul_cancel_left] at e
    simpa using e.symm
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem allZero (H : Subgroup G) (o : D) (ho : ∀ g : G, g • o = o ↔ g ∈ H)
    (t : D → G) (ht : ∀ i, t i • o = i) (c : G → V G D) (hc : law c)
    (hh : ∀ h ∈ H, c h o = 0) (hz : ∀ i, c (t i) i = 0) : ∀ g, c g = 0 := by
  intro g
  ext i h
  let j := g⁻¹ • i
  let z := (t i)⁻¹ * (g * t j)
  have hi : (t i)⁻¹ • i = o := inv_smul_eq_iff.mpr (ht i).symm
  have hzH : z ∈ H := by
    apply (ho z).mp
    unfold z
    rw [mul_smul, mul_smul, ht, show g • j = i from smul_inv_smul g i, hi]
  have he : g * t j = t i * z := (mul_inv_cancel_left (t i) (g * t j)).symm
  have e : c (g * t j) i h = c (t i * z) i h := by rw [he]
  rw [hc g, hc (t i)] at e
  change c g i h + diag D g (c (t j)) i h =
    c (t i) i h + diag D (t i) (c z) i h at e
  rw [diagVal, diagVal, hi, hz i, hh z hzH] at e
  change c g i h + c (t j) j (g⁻¹ * h) = _ at e
  rw [hz j] at e
  simpa using e
end

section
open OMA.S_mo_223747
open scoped Classical InnerProduct

theorem transversal (H : Subgroup G) :
    ∃ (o : G ⧸ H) (t : (G ⧸ H) → G), (∀ g : G, g • o = o ↔ g ∈ H) ∧
      t o = 1 ∧ ∀ i, t i • o = i := by
  let o : G ⧸ H := QuotientGroup.mk (1 : G)
  have hgo (g : G) : g • o = (g : G ⧸ H) := by
    unfold o
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  refine ⟨o, fun i => if i = o then 1 else i.out, ?_, if_pos rfl, ?_⟩
  · intro g
    rw [hgo]
    unfold o
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
  · intro i
    change (if i = o then (1 : G) else i.out) • o = i
    by_cases hi : i = o
    · rw [if_pos hi, one_smul, hi]
    · rw [if_neg hi, hgo]
      exact QuotientGroup.out_eq' i
end

end Cocycle

section Estimates
variable {G D I J K L M N A C : Type*} [Group G] [Fintype D] [MulAction G D]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
    [Group A] [Group C]

theorem fiveBounds (T : Op G I J) (U : Op G I K) (W : Op G I L)
    (Y : Op G I M) (Z : Op G I N)
    (ht : cov T) (hu : cov U) (hw : cov W) (hy : cov Y) (hz : cov Z)
    {a b c d e : ℝ} (t : cost T a) (u : cost U b) (w : cost W c)
    (y : cost Y d) (z : cost Z e)
    (h : ∀ x, T x = 0 → U x = 0 → W x = 0 → Y x = 0 → Z x = 0 → x = 0) :
    (Fintype.card I : ℝ) ≤ a + b + c + d + e := by
  apply comparison (join (join (join (join T U) W) Y) Z)
  · exact joinCov _ _ (joinCov _ _ (joinCov _ _ (joinCov _ _ ht hu) hw) hy) hz
  · intro x x' he
    have h0 := sub_eq_zero.mpr he
    rw [← map_sub, joinZero, joinZero, joinZero, joinZero] at h0
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h0
    exact sub_eq_zero.mp (h _ h₁ h₂ h₃ h₄ h₅)
  · exact joinCost _ _ (joinCost _ _ (joinCost _ _ (joinCost _ _ t u) w) y) z

theorem fixedCost (k : A →* G) {n : ℕ} (hn : 0 < n) (hs : many k n)
    (P : Op G D D) (hp : IsProj k P) (X : Op G I D) :
    cost (P.comp X) ((Fintype.card D : ℝ) / n) := by
  refine ⟨fun _ => 1 / (n : ℝ), fun _ => by positivity, ?_, ?_⟩
  · simp [div_eq_mul_inv]
  · exact fun i x => fixedEstimate k hn hs _ (hp.fixed (X x)) i

def gap (P : Op G D D) (X Y : Op G I D) : Op G I D :=
  (X - Y) - P.comp (X - Y)

theorem gapCost [Fintype C] (k : C →* G) (hk : Function.Injective k)
    (P : Op G D D) (hp : IsProj k P) (X Y : Op G I D) :
    cost (gap P X Y) ((Fintype.card D : ℝ) * (1 - 1 / (Fintype.card C : ℝ))) := by
  have h1 : (1 : ℝ) ≤ Fintype.card C := by
    exact_mod_cast (Fintype.card_pos (α := C))
  refine ⟨fun _ => 1 - 1 / (Fintype.card C : ℝ),
    fun _ => sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h1 |>.trans (by simp)),
    by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl], ?_⟩
  exact fun i x => residualEstimate k hk _ (hp.orth (X x - Y x)) i

theorem gapCov (P : Op G D D) (X Y : Op G I D) (hp : cov P) (hx : cov X) (hy : cov Y) :
    cov (gap P X Y) := by
  intro a x
  simp only [gap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    hx a, hy a, ← map_sub, hp a]

theorem repair (k : C →* G) (P : Op G D D) (hp : IsProj k P) (X Y : Op G I D)
    (x : V G I) : fixedBy k (X x - (Y + gap P X Y) x) := by
  have e : X x - (Y + gap P X Y) x = P (X x - Y x) := by
    simp only [gap, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
    abel
  rw [e]
  exact hp.fixed _

end Estimates

section Assemble
variable {G A B C D I : Type*} [Group G] [Group A] [Group B] [Group C]
    [Fintype D] [MulAction G D] [Fintype I]

theorem kernelTest (l : A →* G) (r : B →* G) (P Q : Op G D D)
    (hp : IsProj l P) (hq : IsProj r Q) (X Y W : Op G I D)
    (hxy : ∀ x, X x = 0 → Y x = 0 → x = 0)
    (H : Subgroup G) (S : Finset H) (hs : Subgroup.closure (S : Set H) = ⊤)
    (o : D) (ho : ∀ g : G, g • o = o ↔ g ∈ H) (t : D → G) (ht : ∀ i, t i • o = i)
    (b : G → Op G I D) (hc : ∀ x, law (fun g => b g x))
    (hl : ∀ a x, b (l a) x = X x - diag D (l a) (X x))
    (hr : ∀ a x, b (r a) x = (Y + W) x - diag D (r a) ((Y + W) x)) :
    ∀ x, P.comp X x = 0 → Q.comp Y x = 0 → W x = 0 →
      probe b (fun s : ↥S => s.val.val) (fun _ => o) x = 0 →
      probe b t id x = 0 → x = 0 := by
  intro x hP hQ hw hs0 ht0
  have hh := subgroupZero H o ho S hs _ (hc x) (fun s =>
    congrArg (fun v : V G ↥S => v s) hs0)
  have hz := allZero H o ho t ht _ (hc x) hh (fun i =>
    congrArg (fun v : V G D => v i) ht0)
  have hx : fixedBy l (X x) := by
    intro a
    exact (sub_eq_zero.mp ((hl a x).symm.trans (hz (l a)))).symm
  have hy : fixedBy r (Y x) := by
    intro a
    have h := (sub_eq_zero.mp ((hr a x).symm.trans (hz (r a)))).symm
    simpa only [ContinuousLinearMap.add_apply, hw, add_zero] using h
  exact hxy x ((hp.keeps _ hx).symm.trans hP) ((hq.keeps _ hy).symm.trans hQ)

theorem splitZero (x : V G (D ⊕ D))
    (hl : block G (Sum.inl : D → D ⊕ D) x = 0)
    (hr : block G (Sum.inr : D → D ⊕ D) x = 0) : x = 0 := by
  apply PiLp.ext
  rintro (i | i)
  · exact congrArg (fun v : V G D => v i) hl
  · exact congrArg (fun v : V G D => v i) hr

theorem dimEstimate [Fintype C] (f : C →* A) (k : C →* B) (l : A →* G) (r : B →* G)
    (ha : ∀ z, l (f z) = r (k z)) (hg : gen l r)
    (he : extendsTo f k l r (Equiv.Perm (Op G (D ⊕ D) D)))
    (hin : Function.Injective (l.comp f))
    (hl : many l (3 * Fintype.card C)) (hr : many r (2 * Fintype.card C))
    (H : Subgroup G) (S : Finset H) (hs : Subgroup.closure (S : Set H) = ⊤)
    (o : D) (ho : ∀ g : G, g • o = o ↔ g ∈ H)
    (t : D → G) (ht0 : t o = 1) (ht : ∀ i, t i • o = i) :
    2 * (Fintype.card D : ℝ) ≤
      (Fintype.card D : ℝ) / (3 * (Fintype.card C : ℝ)) +
      (Fintype.card D : ℝ) / (2 * (Fintype.card C : ℝ)) +
      (Fintype.card D : ℝ) * (1 - 1 / (Fintype.card C : ℝ)) +
      (S.card : ℝ) + ((Fintype.card D : ℝ) - 1) := by
  obtain ⟨P, hp⟩ := fixedProjection D l
  obtain ⟨Q, hq⟩ := fixedProjection D r
  obtain ⟨R, hR⟩ := fixedProjection D (l.comp f)
  let X := block G (Sum.inl : D → D ⊕ D)
  let Y := block G (Sum.inr : D → D ⊕ D)
  let W := gap R X Y
  have hx : cov X := blockCov G _
  have hy : cov Y := blockCov G _
  have hw : cov W := gapCov R X Y hR.comm hx hy
  have hyv : cov (Y + W) := by
    intro a x
    rw [ContinuousLinearMap.add_apply, hy, hw, ContinuousLinearMap.add_apply, map_add]
  obtain ⟨b, hb, hc, hL, hB⟩ := cocycle f k l r ha hg he X (Y + W) hx hyv
    (repair (l.comp f) R hR X Y)
  have h1 : cov (P.comp X) := fun a x => by
    rw [ContinuousLinearMap.comp_apply, hx, hp.comm]; rfl
  have h2 : cov (Q.comp Y) := fun a x => by
    rw [ContinuousLinearMap.comp_apply, hy, hq.comm]; rfl
  let s : ↥S → G := fun u => u.val.val
  have hz : ∀ x, probe b t id x o = 0 := by
    intro x
    change b (t o) x o = 0
    have h0 : b 1 x = 0 := lawOne _ (hc x)
    rw [ht0, h0]
    rfl
  have h := fiveBounds (P.comp X) (Q.comp Y) W (probe b s (fun _ => o)) (probe b t id)
    h1 h2 hw (probeCov b hb _ _) (probeCov b hb _ _)
    (fixedCost l (by positivity) hl P hp X) (fixedCost r (by positivity) hr Q hq Y)
    (gapCost (l.comp f) hin R hR X Y) (fullCost _) (omitCost _ o hz)
    (kernelTest l r P Q hp hq X Y W splitZero H S hs o ho t ht b hc hL hB)
  simpa only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, two_mul] using h

end Assemble

theorem rearrange (c d r : ℝ) (hc : 0 < c) (hd : 0 < d)
    (h : 2 * d ≤ d / (3 * c) + d / (2 * c) + d * (1 - 1 / c) + r + (d - 1)) :
    1 / (6 * c) ≤ (r - 1) / d := by
  rw [le_div_iff₀ hd]
  have he : d / (3 * c) + d / (2 * c) + d * (1 - 1 / c) =
      d - 1 / (6 * c) * d := by
    field_simp
    <;> ring
  rw [he] at h
  linarith

theorem rankBound {A B C : Type*} [Group A] [Group B] [Group C] [Finite C]
    (f : C →* A) (k : C →* B) (hf : Function.Injective f) (hk : Function.Injective k)
    (ha : f.range.index = 0 ∨ 2 < f.range.index)
    (hb : k.range.index = 0 ∨ 1 < k.range.index)
    (H : Subgroup (amalgamatedFreeProduct f k)) [H.FiniteIndex] [Group.FG H] :
    1 / (6 * (Nat.card C : ℝ)) ≤ ((Group.rank H : ℝ) - 1) / (H.index : ℝ) := by
  letI := Fintype.ofFinite C
  letI := H.fintypeQuotientOfFiniteIndex
  obtain ⟨hl, hr⟩ := embeddings f k hf hk
  have hA := sampleFactor f hf (leftMap f k) hl 3 ha
  have hB := sampleFactor k hk (rightMap f k) hr 2 hb
  rw [Nat.card_eq_fintype_card] at hA hB ⊢
  obtain ⟨S, hn, hs⟩ := Group.rank_spec H
  obtain ⟨o, t, ho, ht0, ht⟩ := transversal H
  have h := dimEstimate f k (leftMap f k) (rightMap f k) (agree f k)
    (generated f k) (extendAmalgam f k _) (hl.comp hf) hA hB H S hs o ho t ht0 ht
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← hn]
  exact rearrange _ _ _ (by positivity) (by positivity) h

theorem gradientLower {G : Type*} [Group G] [Group.FG G] (c : ℝ)
    (h : ∀ (H : Subgroup G) [H.FiniteIndex] [Group.FG H],
      c ≤ ((Group.rank H : ℝ) - 1) / (H.index : ℝ)) : c ≤ rankGradient G := by
  unfold rankGradient
  have ht : Group.FG (⊤ : Subgroup G) := (Group.fg_iff_subgroup_fg _).2 Group.FG.out
  apply le_csInf
  · exact ⟨_, ⟨⟨⊤, inferInstance, ht⟩, rfl⟩⟩
  · rintro _ ⟨⟨H, hi, hf⟩, rfl⟩
    exact @h H hi hf

end
end Sol

theorem OMA.solution : type_of% @OMA.S_mo_223747.main := by
  unfold PositiveRankGradientAmalgamatedFreeProducts
  intro A B C _ _ _ _ _ _ f k hf hk ha hb
  letI := Sol.fgOfGen (Sol.leftMap f k) (Sol.rightMap f k) (Sol.generated f k)
  have hc : 0 < (Nat.card C : ℝ) := by exact_mod_cast Nat.card_pos
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (6 * (Nat.card C : ℝ)))
    (Sol.gradientLower _ (Sol.rankBound f k hf hk ha hb))
