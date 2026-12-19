import OMAStatements.S_mo_93177

namespace Sol

open OMA.S_mo_93177

theorem hom_sub {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (hf : ∀ x y : A, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  have h := hf (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (hf : ∀ x y : A, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hom_sub f hf 0 0
  rw [sub_self, sub_self] at h
  exact h

theorem tf_cancel {W M : Type} [CommRing W] [AddCommGroup M] [Module W M] (p : W)
    (htf : ∀ x : M, p • x = 0 → x = 0) (x y : M) (h : p • x = p • y) : x = y := by
  have h2 : p • (x - y) = 0 := by rw [smul_sub, h, sub_self]
  exact sub_eq_zero.mp (htf _ h2)

theorem solution_aux : type_of% @OMA.S_mo_93177.main := by
  intro W M instR instG instMod p σ σInv F V L hFrob hH
  obtain ⟨hσadd, hσmul, hτadd, hτmul, hστ, hτσ, hσp⟩ := hFrob
  obtain ⟨⟨hFadd, hFsmul, hVadd, hVsmul, hFV, hVF, htf⟩, ⟨hL0, hLadd, hLsmul⟩, hgen, hint⟩ := hH
  have hσ0 : σ 0 = 0 := hom_zero σ hσadd
  have hτp : σInv p = p := by
    have h := hτσ p
    rw [hσp] at h
    exact h
  -- the dual operators are linear and satisfy F V = V F = p
  have dF_lin : ∀ φ : M → W, IsWLinear W φ → IsWLinear W (dualF σ V φ) := by
    intro φ hφ
    obtain ⟨hφa, hφs⟩ := hφ
    have hφm : ∀ (a : W) (x : M), φ (a • x) = a * φ x := hφs
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · show σ (φ (V (x + y))) = σ (φ (V x)) + σ (φ (V y))
      rw [hVadd, hφa, hσadd]
    · show σ (φ (V (a • x))) = a * σ (φ (V x))
      rw [hVsmul, hφm, hσmul, hστ]
  have dV_lin : ∀ φ : M → W, IsWLinear W φ → IsWLinear W (dualV σInv F φ) := by
    intro φ hφ
    obtain ⟨hφa, hφs⟩ := hφ
    have hφm : ∀ (a : W) (x : M), φ (a • x) = a * φ x := hφs
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · show σInv (φ (F (x + y))) = σInv (φ (F x)) + σInv (φ (F y))
      rw [hFadd, hφa, hτadd]
    · show σInv (φ (F (a • x))) = a * σInv (φ (F x))
      rw [hFsmul, hφm, hτmul, hτσ]
  have dFV : ∀ φ : M → W, IsWLinear W φ →
      ∀ x : M, dualF σ V (dualV σInv F φ) x = p * φ x := by
    intro φ hφ x
    obtain ⟨_, hφs⟩ := hφ
    have hφm : ∀ (a : W) (x : M), φ (a • x) = a * φ x := hφs
    show σ (σInv (φ (F (V x)))) = p * φ x
    rw [hστ, hFV, hφm]
  have dVF : ∀ φ : M → W, IsWLinear W φ →
      ∀ x : M, dualV σInv F (dualF σ V φ) x = p * φ x := by
    intro φ hφ x
    obtain ⟨_, hφs⟩ := hφ
    have hφm : ∀ (a : W) (x : M), φ (a • x) = a * φ x := hφs
    show σInv (σ (φ (V (F x)))) = p * φ x
    rw [hτσ, hVF, hφm]
  -- injectivity of F and V, and p-saturation of V(L)
  have hFinj : ∀ x y : M, F x = F y → x = y := by
    intro x y h
    have h2 := congrArg V h
    rw [hVF, hVF] at h2
    exact tf_cancel p htf x y h2
  have hVinj : ∀ x y : M, V x = V y → x = y := by
    intro x y h
    have h2 := congrArg F h
    rw [hFV, hFV] at h2
    exact tf_cancel p htf x y h2
  have hsat : ∀ l m : M, L l → V l = p • m → ∃ l' : M, L l' ∧ V l = p • V l' := by
    intro l m hl hVl
    have h1 : p • l = p • F m := by
      rw [← hFV l, hVl, hFsmul, hσp]
    obtain ⟨l', hl', hll'⟩ := hint l m hl (tf_cancel p htf l (F m) h1)
    refine ⟨l', hl', ?_⟩
    rw [hll', hVsmul, hτp]
  refine ⟨⟨fun φ hφ => ⟨dF_lin φ hφ, dV_lin φ hφ, fun a x => hσmul a (φ (V x)),
      fun a x => hτmul a (φ (F x)), dFV φ hφ, dVF φ hφ⟩,
      fun φ ψ x => ⟨hσadd (φ (V x)) (ψ (V x)), hτadd (φ (F x)) (ψ (F x))⟩⟩,
    ⟨hFinj, hVinj, hsat⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  -- (3a) p L^perp lies in F^vee(M^vee)
  · intro φ hφ
    obtain ⟨hφlin, _⟩ := hφ
    exact ⟨dualV σInv F φ, dV_lin φ hφlin, fun x => (dFV φ hφlin x).symm⟩
  -- (3b) L^perp meets F^vee(M^vee) inside p L^perp
  · intro ψ φ hψ hφ hψφ
    obtain ⟨⟨hψa, _⟩, hψL⟩ := hψ
    obtain ⟨hφa, hφs⟩ := hφ
    have hφm : ∀ (a : W) (x : M), φ (a • x) = a * φ x := hφs
    have wd : ∀ l y l' y' : M, L l → L l' → l + F y = l' + F y' → σ (φ y) = σ (φ y') := by
      intro l y l' y' hl hl' heq
      have hdiff : l - l' = F (y' - y) := by
        rw [hom_sub F hFadd, sub_eq_sub_iff_add_eq_add]
        exact heq.trans (add_comm _ _)
      have hLdiff : L (l - l') := by
        rw [sub_eq_add_neg, ← neg_one_smul W l']
        exact hLadd _ _ hl (hLsmul _ _ hl')
      obtain ⟨l'', hl'', hpl⟩ := hint (l - l') (y' - y) hLdiff hdiff
      have h3 : y' - y = V l'' := by
        apply tf_cancel p htf
        rw [← hVF (y' - y), ← hdiff, hpl, hVsmul, hτp]
      have h4 : σ (φ (V l'')) = 0 := by
        have h5 := hψφ l''
        rw [hψL l'' hl''] at h5
        exact h5.symm
      have h6 : y' = y + V l'' := (sub_eq_iff_eq_add').mp h3
      rw [h6, hφa, hσadd, h4, add_zero]
    obtain ⟨lx, hlx'⟩ : ∃ lx : M → M, ∀ x : M, ∃ y : M, L (lx x) ∧ x = lx x + F y :=
      ⟨fun x => Classical.choose (hgen x), fun x => Classical.choose_spec (hgen x)⟩
    obtain ⟨yx, hyx⟩ : ∃ yx : M → M, ∀ x : M, L (lx x) ∧ x = lx x + F (yx x) :=
      ⟨fun x => Classical.choose (hlx' x), fun x => Classical.choose_spec (hlx' x)⟩
    have hlx : ∀ x : M, L (lx x) := fun x => (hyx x).1
    have hxy : ∀ x : M, x = lx x + F (yx x) := fun x => (hyx x).2
    have hη : ∀ x l y : M, L l → x = l + F y → σ (φ (yx x)) = σ (φ y) := by
      intro x l y hl h
      exact wd (lx x) (yx x) l y (hlx x) hl ((hxy x).symm.trans h)
    refine ⟨fun x => σ (φ (yx x)), ⟨⟨fun x x' => ?_, fun a x => ?_⟩, fun l hl => ?_⟩, fun x => ?_⟩
    · show σ (φ (yx (x + x'))) = σ (φ (yx x)) + σ (φ (yx x'))
      have hsum : x + x' = (lx x + lx x') + F (yx x + yx x') := by
        rw [hFadd, add_add_add_comm, ← hxy x, ← hxy x']
      rw [hη (x + x') (lx x + lx x') (yx x + yx x') (hLadd _ _ (hlx x) (hlx x')) hsum,
        hφa, hσadd]
    · show σ (φ (yx (a • x))) = a * σ (φ (yx x))
      have hsm : a • x = a • lx x + F (σInv a • yx x) := by
        rw [hFsmul, hστ, ← smul_add, ← hxy x]
      rw [hη (a • x) (a • lx x) (σInv a • yx x) (hLsmul _ _ (hlx x)) hsm, hφm, hσmul, hστ]
    · show σ (φ (yx l)) = 0
      rw [hη l l 0 hl (by rw [hom_zero F hFadd, add_zero]), hom_zero φ hφa, hσ0]
    · show ψ x = p * σ (φ (yx x))
      calc ψ x = ψ (lx x + F (yx x)) := by rw [← hxy x]
        _ = ψ (lx x) + ψ (F (yx x)) := hψa _ _
        _ = σ (φ (V (F (yx x)))) := by
          rw [hψL _ (hlx x), zero_add]
          exact hψφ _
        _ = p * σ (φ (yx x)) := by rw [hVF, hφm, hσmul, hσp]
  -- (4) generation when V(L) is a direct summand
  · intro π hπ hπL hπV χ hχ
    obtain ⟨hπa, hπs⟩ := hπ
    obtain ⟨hχa, hχs⟩ := hχ
    have hχm : ∀ (a : W) (x : M), χ (a • x) = a * χ x := hχs
    obtain ⟨lπ, hlπ'⟩ : ∃ lπ : M → M, ∀ x : M, L (lπ x) ∧ π x = V (lπ x) :=
      ⟨fun x => Classical.choose (hπL x), fun x => Classical.choose_spec (hπL x)⟩
    have hlπ : ∀ x : M, π x = V (lπ x) := fun x => (hlπ' x).2
    have hl_add : ∀ x y : M, lπ (x + y) = lπ x + lπ y := by
      intro x y
      apply hVinj
      rw [← hlπ, hπa, hlπ, hlπ, hVadd]
    have hl_smul : ∀ (a : W) (x : M), lπ (a • x) = σ a • lπ x := by
      intro a x
      apply hVinj
      rw [← hlπ, hπs, hlπ, hVsmul, hτσ]
    have hl_L : ∀ l : M, L l → lπ (V l) = l := by
      intro l hl
      apply hVinj
      rw [← hlπ, hπV l hl]
    obtain ⟨φ, hφ⟩ : ∃ φ : M → W, ∀ x : M, φ x = σInv (χ (lπ x)) :=
      ⟨fun x => σInv (χ (lπ x)), fun x => rfl⟩
    have hφlin : IsWLinear W φ := by
      refine ⟨fun x y => ?_, fun a x => ?_⟩
      · simp only [hφ]
        rw [hl_add, hχa, hτadd]
      · show φ (a • x) = a * φ x
        simp only [hφ]
        rw [hl_smul, hχm, hτmul, hτσ]
    obtain ⟨hdFa, hdFs⟩ := dF_lin φ hφlin
    have hdFm : ∀ (a : W) (x : M), dualF σ V φ (a • x) = a * dualF σ V φ x := hdFs
    have hαL : ∀ l : M, L l → χ l - dualF σ V φ l = 0 := by
      intro l hl
      show χ l - σ (φ (V l)) = 0
      rw [hφ, hl_L l hl, hστ, sub_self]
    refine ⟨fun x => χ x - dualF σ V φ x, φ, ⟨⟨fun x y => ?_, fun a x => ?_⟩, hαL⟩, hφlin,
      fun x => ?_⟩
    · show χ (x + y) - dualF σ V φ (x + y) = (χ x - dualF σ V φ x) + (χ y - dualF σ V φ y)
      rw [hχa, hdFa, sub_add_sub_comm]
    · show χ (a • x) - dualF σ V φ (a • x) = a * (χ x - dualF σ V φ x)
      rw [hχm, hdFm, mul_sub]
    · show χ x = (χ x - dualF σ V φ x) + dualF σ V φ x
      rw [sub_add_cancel]
  -- (5) contravariant functoriality
  · intro M₂ instG2 instM2 F₂ V₂ L₂ f hf
    obtain ⟨⟨hfa, hfs⟩, hfF, hfV, hfL⟩ := hf
    have hlin : ∀ φ : M₂ → W, IsWLinear W φ → IsWLinear W (dualMap f φ) := by
      intro φ hφ
      obtain ⟨hφa, hφs⟩ := hφ
      refine ⟨fun x y => ?_, fun a x => ?_⟩
      · show φ (f (x + y)) = φ (f x) + φ (f y)
        rw [hfa, hφa]
      · show φ (f (a • x)) = a • φ (f x)
        rw [hfs, hφs]
    refine ⟨fun φ hφ => ⟨hlin φ hφ, fun x => ?_, fun x => ?_⟩, fun φ hφ => ?_⟩
    · show σ (φ (V₂ (f x))) = σ (φ (f (V x)))
      rw [hfV]
    · show σInv (φ (F₂ (f x))) = σInv (φ (f (F x)))
      rw [hfF]
    · obtain ⟨hφlin, hφL⟩ := hφ
      exact ⟨hlin φ hφlin, fun l hl => hφL (f l) (hfL l hl)⟩
  -- (6) bidual evaluation
  · refine ⟨fun x φ => ⟨?_, ?_⟩, fun l hl φ hφ => ?_⟩
    · show φ (F x) = σ (σInv (φ (F x)))
      rw [hστ]
    · show φ (V x) = σInv (σ (φ (V x)))
      rw [hτσ]
    · obtain ⟨_, hφL⟩ := hφ
      exact hφL l hl

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_93177.main := Sol.solution_aux
