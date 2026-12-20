import OMAStatements.S_mo_419050

open Module

namespace Sol

theorem cuts_q {R D E I J S : Type} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [CommRing S] [Algebra R S]
    (a : Basis J R D) (b : Basis I R E) (d : D →ₗ[R] E)
    (q : (E ⧸ LinearMap.range d) →ₗ[R] S) :
    OMA.S_mo_419050.cuts a b d (OMA.S_mo_419050.coords b (LinearMap.range d) q) := by
  intro k
  have hmem : d (a k) ∈ LinearMap.range d := LinearMap.mem_range_self d (a k)
  have h0 : q ((LinearMap.range d).mkQ (d (a k))) = 0 := by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mpr hmem,
      map_zero]
  show ∑ i, algebraMap R S (b.equivFun (d (a k)) i) * q ((LinearMap.range d).mkQ (b i)) = 0
  calc ∑ i, algebraMap R S (b.equivFun (d (a k)) i) * q ((LinearMap.range d).mkQ (b i))
      = q ((LinearMap.range d).mkQ (∑ i, b.equivFun (d (a k)) i • b i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, map_smul, Algebra.smul_def]
    _ = q ((LinearMap.range d).mkQ (d (a k))) := by rw [b.sum_equivFun]
    _ = 0 := h0

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j u hj
    constructor
    · intro hcuts
      let φ : E →ₗ[R] S := b.constr ℕ u
      have hφb : ∀ i, φ (b i) = u i := by
        intro i
        first
          | exact b.constr_basis ℕ u i
          | simp [φ]
      have hφ : ∀ e, φ e = ∑ i, algebraMap R S (b.equivFun e i) * u i := by
        intro e
        conv_lhs => rw [← b.sum_equivFun e]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, hφb, Algebra.smul_def]
      have hcomp : φ.comp d = 0 := by
        apply a.ext
        intro k
        rw [LinearMap.comp_apply, LinearMap.zero_apply, hφ]
        exact hcuts k
      have hle : LinearMap.range d ≤ LinearMap.ker φ := LinearMap.range_le_ker_iff.mpr hcomp
      let q0 : (E ⧸ LinearMap.range d) →ₗ[R] S := (LinearMap.range d).liftQ φ hle
      have hq0 : OMA.S_mo_419050.coords b (LinearMap.range d) q0 = u := by
        funext i
        show (LinearMap.range d).liftQ φ hle ((LinearMap.range d).mkQ (b i)) = u i
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφb]
      refine ⟨q0, ⟨?_, hq0⟩, ?_⟩
      · rw [hq0]
        exact hj
      · rintro q' ⟨_, hq'⟩
        apply Submodule.linearMap_qext
        apply b.ext
        intro i
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        have e1 := congrFun hq' i
        have e2 := congrFun hq0 i
        exact e1.trans e2.symm
    · rintro ⟨q, ⟨_, hq⟩, _⟩
      rw [← hq]
      exact Sol.cuts_q a b d q
  · intro T _ _ f q
    have hc : OMA.S_mo_419050.coords b (LinearMap.range d) (f.toLinearMap.comp q) =
        f ∘ OMA.S_mo_419050.coords b (LinearMap.range d) q := by
      funext i
      rfl
    refine ⟨hc, ?_⟩
    first
      | exact Sol.cuts_q a b d (f.toLinearMap.comp q)
      | (rw [← hc]; exact Sol.cuts_q a b d (f.toLinearMap.comp q))
  · intro q k v hv
    have hc : OMA.S_mo_419050.coords b (LinearMap.range d) (v • q) =
        (fun i => v * OMA.S_mo_419050.coords b (LinearMap.range d) q i) := by
      funext i
      rfl
    refine ⟨?_, hc, ?_⟩
    · rw [hc]
      exact hv
    · first
        | exact Sol.cuts_q a b d (v • q)
        | (rw [← hc]; exact Sol.cuts_q a b d (v • q))
