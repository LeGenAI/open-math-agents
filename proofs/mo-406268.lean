import OMAStatements.S_mo_406268

namespace Sol

theorem lift_iter {T M : Type} (q : T → M) (a : T → T) (g : M → M)
    (hg : ∀ x, g (q x) = q (a x)) (k : Nat) (x : T) :
    g^[k] (q x) = q (a^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    show g^[k] (g (q x)) = q (a^[k] (a x))
    rw [hg, ih]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_406268.main := by
  intro T M F K _ _ q hq a ha n hn han flag hflag i j hij haij pl iso null realizes trivial
    hpl hgeom hnull hmostow hreal htriv
  classical
  let s : M → T := Function.surjInv hq.surjective
  have hs : ∀ y, q (s y) = y := Function.surjInv_eq hq.surjective
  let f : M → M := fun y => q (a (s y))
  let f' : M → M := fun y => q (a.symm (s y))
  have hf : ∀ x, f (q x) = q (a x) := by
    intro x
    show q (a (s (q x))) = q (a x)
    exact (ha (s (q x)) x).1 (hs (q x))
  have hf' : ∀ x, f' (q x) = q (a.symm x) := by
    intro x
    show q (a.symm (s (q x))) = q (a.symm x)
    apply (ha (a.symm (s (q x))) (a.symm x)).2
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact hs (q x)
  have hleft : ∀ y, f' (f y) = y := by
    intro y
    show f' (q (a (s y))) = y
    rw [hf', Homeomorph.symm_apply_apply]
    exact hs y
  have hright : ∀ y, f (f' y) = y := by
    intro y
    show f (q (a.symm (s y))) = y
    rw [hf, Homeomorph.apply_symm_apply]
    exact hs y
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have hfun : f ∘ q = q ∘ (⇑a) := funext hf
    rw [hfun]
    exact hq.continuous.comp a.continuous
  have hfc' : Continuous f' := by
    rw [hq.continuous_iff]
    have hfun : f' ∘ q = q ∘ (⇑a.symm) := funext hf'
    rw [hfun]
    exact hq.continuous.comp a.symm.continuous
  let g : M ≃ₜ M :=
    { toFun := f
      invFun := f'
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfc
      continuous_invFun := hfc' }
  have hgf : ∀ y, g y = f y := fun y => rfl
  have hg : ∀ x, g (q x) = q (a x) := by
    intro x
    rw [hgf]
    exact hf x
  have hgn : ∀ y, (⇑g)^[n] y = y := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [Sol.lift_iter q (⇑a) (⇑g) hg n x, han x]
  have hng : ¬ null g := by
    intro hnullg
    obtain ⟨b, h, hiso, hbh⟩ := hgeom g (hpl g hg) ⟨n, hn, hgn⟩
    have hnh : null h := hnull g b h hnullg hbh
    have hid : ∀ y, h y = y := hmostow h hiso hnh
    have hfix : g (q (flag i)) = q (flag i) := by
      apply b.injective
      rw [hbh, hid]
    rw [hg, haij] at hfix
    have hji : j = i := hflag hfix
    exact hij hji.symm
  obtain ⟨k, hk⟩ := hreal g
  exact ⟨g, k, hg, hgn, hng, hk, fun ht => hng (htriv k g hk ht)⟩
