import OMAStatements.S_mo_515535

namespace Sol
open OMA.S_mo_515535

theorem part1 {X Y : Type} (a : X → X) (b : Y → Y) (f : Y → X)
    (hb : Function.Involutive b) (hf : ∀ y, f (b y) = a (f y)) :
    ((∀ y, a (f y) = f y → b y = y) ↔
        ∀ {Z : Type} (d : Z → Z) (g : Z → X), Function.Involutive d →
          (∀ z, g (d z) = a (g z)) → covers a b d f g ∧ separates b d f g) := by
  constructor
  · intro H Z d g _ hg
    refine ⟨?_, ?_⟩
    · intro y z hs
      rcases hs with h | h
      · exact ⟨y, z, Or.inl rfl, Or.inl rfl, h.symm⟩
      · exact ⟨b y, z, Or.inr rfl, Or.inl rfl, by rw [hf, h]⟩
    · intro y z y' z' h1 h2 h3 h4
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
      · exact Or.inl ⟨h3, h4⟩
      · rw [h3, h4] at h2
        have hfix : a (f y) = f y :=
          calc a (f y) = a (g z) := by rw [h1]
            _ = g (d z) := (hg z).symm
            _ = f y := h2.symm
        exact Or.inr ⟨h3.trans (H y hfix).symm, h4⟩
      · rw [h3, h4] at h2
        have hfix : a (f y) = f y :=
          calc a (f y) = f (b y) := (hf y).symm
            _ = g z := h2
            _ = f y := h1.symm
        exact Or.inl ⟨h3.trans (H y hfix), h4⟩
      · exact Or.inr ⟨h3, h4⟩
  · intro H y hy
    have key := ((H b f hb hf).2 y y (b y) y rfl (by rw [hf, hy]) (Or.inr rfl) (Or.inl rfl))
    rcases key with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · exact h.symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_515535.main := by
  refine ⟨fun a b f _ hb hf => Sol.part1 a b f hb hf, ?_, ?_, ?_⟩
  · intro u
    apply AlgHom.ext
    intro x
    simp [OMA.S_mo_515535.bar]
  · intro u
    apply AlgHom.ext
    intro x
    first
      | rfl
      | simp [OMA.S_mo_515535.bar, OMA.S_mo_515535.restrictReal]
  · intro hsep
    have hres : OMA.S_mo_515535.restrictReal (AlgHom.id ℝ ℂ) =
        OMA.S_mo_515535.restrictReal (OMA.S_mo_515535.bar (AlgHom.id ℝ ℂ)) :=
      Subsingleton.elim _ _
    have key := hsep (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
      (OMA.S_mo_515535.bar (AlgHom.id ℝ ℂ)) rfl hres (Or.inl rfl) (Or.inr rfl)
    have hbar : OMA.S_mo_515535.bar (AlgHom.id ℝ ℂ) = AlgHom.id ℝ ℂ := by
      rcases key with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact h.symm
    have h1 : (OMA.S_mo_515535.bar (AlgHom.id ℝ ℂ)) Complex.I = -Complex.I := by
      simp [OMA.S_mo_515535.bar, Complex.conj_I]
    have h2 : -Complex.I = Complex.I :=
      h1.symm.trans (congrArg (fun φ : ℂ →ₐ[ℝ] ℂ => φ Complex.I) hbar)
    have h3 := congrArg Complex.im h2
    norm_num at h3
