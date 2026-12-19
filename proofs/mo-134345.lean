import OMAStatements.S_mo_134345

namespace Sol

open OMA.S_mo_134345 Topology

/-- The straight-line contraction `(t, [x]) ↦ [(1 - t) • x]` on the symmetric product. -/
noncomputable def scaleFun (m n : ℕ) (p : unitInterval × SymProd m n) : SymProd m n :=
  Quotient.lift
    (fun x : Fin m → Fin n → ℂ => Quotient.mk (symSetoid m n) ((1 - (p.1 : ℝ)) • x))
    (by
      rintro x y ⟨σ, hσ⟩
      apply Quotient.sound
      exact ⟨σ, fun i => by simp only [Pi.smul_apply, hσ i]⟩)
    p.2

theorem scaleFun_mk (m n : ℕ) (t : unitInterval) (x : Fin m → Fin n → ℂ) :
    scaleFun m n (t, Quotient.mk (symSetoid m n) x) =
      Quotient.mk (symSetoid m n) ((1 - (t : ℝ)) • x) :=
  rfl

theorem continuous_scaleFun (m n : ℕ) : Continuous (scaleFun m n) := by
  have hq : IsQuotientMap (@Quotient.mk' (Fin m → Fin n → ℂ) (symSetoid m n)) :=
    isQuotientMap_quotient_mk'
  apply hq.continuous_lift_prod_right
  have hs : Continuous fun p : unitInterval × (Fin m → Fin n → ℂ) =>
      (1 - (p.1 : ℝ)) • p.2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
  exact (@continuous_quotient_mk' (Fin m → Fin n → ℂ) _ (symSetoid m n)).comp hs

/-- The homotopy from the identity to the constant map at `[0]`. -/
noncomputable def homot (m n : ℕ) :
    ContinuousMap.Homotopy (ContinuousMap.id (SymProd m n))
      (ContinuousMap.const (SymProd m n) (Quotient.mk (symSetoid m n) 0)) where
  toFun := scaleFun m n
  continuous_toFun := continuous_scaleFun m n
  map_zero_left := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      show scaleFun m n (0, Quotient.mk (symSetoid m n) x) = Quotient.mk (symSetoid m n) x
      rw [scaleFun_mk]
      simp
  map_one_left := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      show scaleFun m n (1, Quotient.mk (symSetoid m n) x) = Quotient.mk (symSetoid m n) 0
      rw [scaleFun_mk]
      simp

theorem contractible (m n : ℕ) : ContractibleSpace (SymProd m n) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨Quotient.mk (symSetoid m n) 0, ⟨homot m n⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_134345.main := by
  intro m n
  haveI := Sol.contractible m n
  exact SimplyConnectedSpace.ofContractible _
