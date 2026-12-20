import OMAStatements.S_mo_445269

namespace Sol

open BoxIntegral MeasureTheory Filter Topology

/-- The unit box `[0, 1]^ι`. -/
def unitBox (ι : Type) : Box ι where
  lower := fun _ => 0
  upper := fun _ => 1
  lower_lt_upper := fun _ => zero_lt_one

theorem Icc_unitBox (ι : Type) :
    Box.Icc (unitBox ι) = Set.pi Set.univ fun _ : ι => Set.Icc (0 : ℝ) 1 := by
  rw [Box.Icc_def, ← Set.pi_univ_Icc]
  rfl

theorem prod_unitBox (ι : Type) [Fintype ι] :
    ∏ j, ((unitBox ι).upper j - (unitBox ι).lower j) = 1 :=
  Finset.prod_eq_one fun j _ => by
    show (1 : ℝ) - 0 = 1
    exact sub_zero 1

theorem prod_face_unitBox {n : ℕ} (i : Fin (n + 1)) :
    ∏ j, (((unitBox (Fin (n + 1))).face i).upper j -
      ((unitBox (Fin (n + 1))).face i).lower j) = 1 :=
  Finset.prod_eq_one fun j _ => by
    show (1 : ℝ) - 0 = 1
    exact sub_zero 1

/-- Riemann sums over partitions of a box of volume one are convex combinations,
so a box integral of a `C`-valued function lies in the closed convex set `C`. -/
theorem mem_of_hasIntegral {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (hcl : IsClosed C)
    {I : Box ι} {l : IntegrationParams} {g : (ι → ℝ) → E} {y : E}
    (h : HasIntegral I l g BoxAdditiveMap.volume y)
    (hI : ∏ j, (I.upper j - I.lower j) = 1)
    (hg : ∀ x ∈ Box.Icc I, g x ∈ C) : y ∈ C := by
  refine hcl.mem_of_tendsto h ?_
  filter_upwards [l.eventually_isPartition I] with π hπ
  have hsum := (volume : Measure (ι → ℝ)).toBoxAdditive.sum_partition_boxes le_top
    (π := π.toPrepartition) hπ
  simp only [Box.volume_apply] at hsum
  rw [hI] at hsum
  unfold integralSum
  simp only [BoxAdditiveMap.volume_apply]
  exact hC.sum_mem (fun J _ => Finset.prod_nonneg fun j _ => sub_nonneg.2 (J.lower_le_upper j))
    hsum (fun J _ => hg _ (π.tag_mem_Icc J))

/-- Difference of two face integrals whose integrands differ by a constant on the face. -/
theorem face_diff {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J : Box (Fin m)) (hJ : ∏ j, (J.upper j - J.lower j) = 1)
    (F1 F0 : (Fin m → ℝ) → E) (h1 : ContinuousOn F1 (Box.Icc J))
    (h0 : ContinuousOn F0 (Box.Icc J))
    (d : E) (hd : ∀ x ∈ Box.Icc J, F1 x - F0 x = d) :
    integral J IntegrationParams.GP F1 BoxAdditiveMap.volume -
      integral J IntegrationParams.GP F0 BoxAdditiveMap.volume = d := by
  have i1 : Integrable J IntegrationParams.GP F1 BoxAdditiveMap.volume :=
    integrable_of_continuousOn (l := IntegrationParams.GP) (μ := volume) h1
  have i0 : Integrable J IntegrationParams.GP F0 BoxAdditiveMap.volume :=
    integrable_of_continuousOn (l := IntegrationParams.GP) (μ := volume) h0
  have hsub := i1.hasIntegral.sub i0.hasIntegral
  have hc0 := hasIntegral_const (I := J) (l := IntegrationParams.GP)
    (vol := (BoxAdditiveMap.volume : BoxAdditiveMap (Fin m) (E →L[ℝ] E) ⊤)) d
  rw [BoxAdditiveMap.volume_apply, hJ, one_smul] at hc0
  have hc : HasIntegral J IntegrationParams.GP (F1 - F0) BoxAdditiveMap.volume d :=
    (hasIntegral_congr J IntegrationParams.GP (f₁ := F1 - F0) (f₂ := fun _ => d)
      (vol₁ := BoxAdditiveMap.volume) (vol₂ := BoxAdditiveMap.volume)
      (fun x hx => by simp only [Pi.sub_apply]; exact hd x hx) (fun _ _ => rfl) d).2 hc0
  exact hsub.unique hc

theorem insertNth_mem {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x : Fin n → ℝ) (hx : x ∈ Box.Icc ((unitBox (Fin (n + 1))).face i)) :
    (i.insertNth t x : Fin (n + 1) → ℝ) ∈ Box.Icc (unitBox (Fin (n + 1))) := by
  rw [Box.Icc_def] at hx ⊢
  exact Fin.insertNth_mem_Icc.2 ⟨⟨ht0, ht1⟩, hx⟩

theorem cont_face {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin (n + 1) → ℝ) → Fin (n + 1) → E)
    (hf : ContinuousOn f (Box.Icc (unitBox (Fin (n + 1)))))
    (i : Fin (n + 1)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ContinuousOn (fun x => f (i.insertNth t x) i)
      (Box.Icc ((unitBox (Fin (n + 1))).face i)) := by
  have hc : Continuous fun x : Fin n → ℝ => (i.insertNth t x : Fin (n + 1) → ℝ) :=
    Continuous.finInsertNth i continuous_const continuous_id
  exact (continuous_apply i).comp_continuousOn
    (hf.comp hc.continuousOn fun x hx => insertNth_mem i t ht0 ht1 x hx)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  intro n E _ _ _ f Df S C Δ hC hcl hne hS hcont hderiv hdiv hjump
  obtain ⟨c₀, hc₀⟩ := hne
  rw [← Sol.Icc_unitBox (Fin (n + 1))] at hcont hderiv hdiv hjump
  have hdivthm := BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt
    (Sol.unitBox (Fin (n + 1))) f Df (S ∩ BoxIntegral.Box.Icc (Sol.unitBox (Fin (n + 1))))
    (hS.mono Set.inter_subset_left) (fun x hx => hcont x hx.2)
    (fun x hx => hderiv x ⟨hx.1, fun hxS => hx.2 ⟨hxS, hx.1⟩⟩)
  classical
  let G' : (Fin (n + 1) → ℝ) → E := fun x =>
    if x ∈ S then c₀ else ∑ i, Df x (Pi.single i 1) i
  have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin (n + 1) → ℝ)),
      (∑ i, Df x (Pi.single i 1) i) = G' x :=
    (hS.ae_notMem _).mono fun x hx => by simp [G', hx]
  have hG' := hdivthm.congr_ae (μ := MeasureTheory.volume) (g := G')
    (MeasureTheory.ae_restrict_of_ae hae) (by first | rfl | decide)
  have hG'C : ∀ x ∈ BoxIntegral.Box.Icc (Sol.unitBox (Fin (n + 1))), G' x ∈ C := by
    intro x hx
    by_cases hxS : x ∈ S
    · simp only [G', if_pos hxS]
      exact hc₀
    · simp only [G', if_neg hxS]
      have h := hdiv x ⟨hx, hxS⟩
      simpa only [Pi.basisFun_apply] using h
  have hmem := Sol.mem_of_hasIntegral hC hcl hG' (Sol.prod_unitBox _) hG'C
  convert hmem using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  refine Sol.face_diff _ (Sol.prod_face_unitBox i) _ _ ?_ ?_ _ ?_
  · exact Sol.cont_face f hcont i _ zero_le_one le_rfl
  · exact Sol.cont_face f hcont i _ le_rfl zero_le_one
  · intro x hx
    have h := hjump i (i.insertNth 0 x) (Sol.insertNth_mem i 0 le_rfl zero_le_one x hx)
    rw [Fin.update_insertNth, Fin.update_insertNth] at h
    exact h
