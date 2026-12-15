import OMAStatements.S_mo_355788

namespace RelationModuleProof

open OMA.S_mo_355788

def onAbelianization (G : Type) [Group G] :
    MulAut G →* MulAut (Abelianization G) where
  toFun e := e.abelianizationCongr
  map_one' := abelianizationCongr_refl (G := G)
  map_mul' a b := (abelianizationCongr_trans b a).symm

theorem aut_ext_of {G : Type} [Group G] {a b : MulAut (Abelianization G)}
    (h : ∀ k : G, a (Abelianization.of k) = b (Abelianization.of k)) :
    a = b := by
  apply MulEquiv.toMonoidHom_injective
  apply Abelianization.hom_ext
  exact MonoidHom.ext (fun k => h k)

section NormalSubgroup

variable {F : Type} [Group F] (H : Subgroup F) [hH : H.Normal]

def intoNormalizer : F →* Subgroup.normalizer (H : Set F) where
  toFun x := ⟨x, by
    rw [Subgroup.normalizer_eq_top H]
    exact Subgroup.mem_top x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def normalAction : F →* MulAut (Abelianization H) :=
  (onAbelianization H).comp (H.normalizerMonoidHom.comp (intoNormalizer H))

theorem normalAction_of (x : F) (k : H) :
    normalAction H x (Abelianization.of k) =
      Abelianization.of (⟨x * k.1 * x⁻¹, hH.conj_mem k.1 k.2 x⟩ : H) :=
  rfl

theorem le_ker_normalAction : H ≤ (normalAction H).ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply aut_ext_of
  intro k
  refine (normalAction_of H x k).trans ?_
  let u : H := ⟨x, hx⟩
  change Abelianization.of (u * k * u⁻¹) = Abelianization.of k
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

end NormalSubgroup

theorem main_proof :
    ∀ {F π : Type} [Group F] [Group π] (φ : F →* π),
      Function.Surjective φ →
      ∃! ρ : π →* MulAut (Abelianization φ.ker),
        ∀ (x : F) (k : φ.ker),
          ρ (φ x) (Abelianization.of k) =
            Abelianization.of
              ⟨x * k.1 * x⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩ := by
  intro F π _ _ φ hφ
  let s : π → F := Function.surjInv hφ
  have hs : Function.RightInverse s φ := Function.rightInverse_surjInv hφ
  let a : {g : F →* MulAut (Abelianization φ.ker) // φ.ker ≤ g.ker} :=
    ⟨normalAction φ.ker, le_ker_normalAction φ.ker⟩
  refine ⟨φ.liftOfRightInverse s hs a, ?_, ?_⟩
  · intro x k
    have he : φ.liftOfRightInverse s hs a (φ x) = normalAction φ.ker x :=
      φ.liftOfRightInverse_comp_apply s hs a x
    exact (congrArg (fun e : MulAut (Abelianization φ.ker) => e (Abelianization.of k))
      he).trans (normalAction_of φ.ker x k)
  · intro ρ hρ
    refine φ.eq_liftOfRightInverse s hs (normalAction φ.ker)
      (le_ker_normalAction φ.ker) ρ ?_
    apply MonoidHom.ext
    intro x
    apply aut_ext_of
    intro k
    exact (hρ x k).trans (normalAction_of φ.ker x k).symm

end RelationModuleProof

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := RelationModuleProof.main_proof
