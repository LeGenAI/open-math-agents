import OMAStatements.S_mo_226380

open OMA.S_mo_226380

namespace Sol

variable (X : Type) [TopologicalSpace X] (p : ℕ)

/-- The augmentation: sum of all coefficients of a zero-chain. -/
noncomputable def aug : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) (fun _ => (1 : ZMod p))

theorem aug_single (x : X) (a : ZMod p) : aug X p (Finsupp.single x a) = a := by
  simp [aug, Finsupp.linearCombination_single]

theorem boundary_faces (s : C(Triangle, X)) : boundary X p (faces X p s) = 0 := by
  have h1 : (s.comp edge12) 1 = (s.comp edge02) 1 := rfl
  have h2 : (s.comp edge12) 0 = (s.comp edge01) 1 := rfl
  have h3 : (s.comp edge02) 0 = (s.comp edge01) 0 := rfl
  simp only [faces, boundary, map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  rw [h1, h2, h3]
  abel

theorem boundaries_le_ker : boundaries X p ≤ LinearMap.ker (boundary X p) := by
  rw [boundaries, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  exact boundary_faces X p s

theorem aug_boundary (γ : Chains X p) : aug X p (boundary X p γ) = 0 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single γ a =>
    simp only [boundary, Finsupp.linearCombination_single, map_smul, map_sub, aug_single,
      sub_self, smul_zero]

theorem aug_euler {ι : Type} [Fintype ι] (dim : ι → ℕ) (point : ι → X) :
    aug X p (eulerCycle X p dim point) = ∑ i, (-1 : ZMod p) ^ dim i := by
  simp only [eulerCycle, map_sum, map_smul, aug_single, smul_eq_mul, mul_one]

theorem boundary_mapDomain (x0 : X) (P : X → C(unitInterval, X)) (h0 : ∀ x, P x 0 = x0)
    (h1 : ∀ x, P x 1 = x) (z : X →₀ ZMod p) :
    boundary X p (Finsupp.mapDomain P z) = z - aug X p z • Finsupp.single x0 1 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, hf, hg, map_add, add_smul]
    abel
  | single x a =>
    rw [Finsupp.mapDomain_single, aug_single]
    simp only [boundary, Finsupp.linearCombination_single, h0, h1, smul_sub,
      Finsupp.smul_single_one]

/-- A chosen path from `x0` to `x`, as a continuous map on the unit interval. -/
noncomputable def pathTo [PathConnectedSpace X] (x0 x : X) : C(unitInterval, X) :=
  (PathConnectedSpace.somePath x0 x).toContinuousMap

theorem pathTo_zero [PathConnectedSpace X] (x0 x : X) : pathTo X x0 x 0 = x0 :=
  (PathConnectedSpace.somePath x0 x).source

theorem pathTo_one [PathConnectedSpace X] (x0 x : X) : pathTo X x0 x 1 = x :=
  (PathConnectedSpace.somePath x0 x).target

theorem exists_boundary_eq [PathConnectedSpace X] (z : X →₀ ZMod p) (hz : aug X p z = 0) :
    ∃ γ : Chains X p, boundary X p γ = z := by
  obtain ⟨x0⟩ := (PathConnectedSpace.nonempty : Nonempty X)
  refine ⟨Finsupp.mapDomain (pathTo X x0) z, ?_⟩
  rw [boundary_mapDomain X p x0 (pathTo X x0) (pathTo_zero X x0) (pathTo_one X x0) z, hz,
    zero_smul, sub_zero]

theorem represents_iff (z : X →₀ ZMod p) (c : Classes X p) :
    represents X p z c ↔ ∃ γ : Chains X p, (boundaries X p).mkQ γ = c ∧ boundary X p γ = z :=
  Iff.rfl

theorem torsor (z : X →₀ ZMod p) (c : Classes X p) (hc : represents X p z c)
    (d : Classes X p) :
    represents X p z d ↔ ∃! h, represents X p 0 h ∧ h + c = d := by
  obtain ⟨γc, hγc, hbc⟩ := (represents_iff X p _ _).1 hc
  constructor
  · intro hd
    obtain ⟨γd, hγd, hbd⟩ := (represents_iff X p _ _).1 hd
    refine ExistsUnique.intro (d - c)
      ⟨(represents_iff X p _ _).2 ⟨γd - γc, ?_, ?_⟩, sub_add_cancel d c⟩ ?_
    · rw [map_sub, hγd, hγc]
    · rw [map_sub, hbd, hbc, sub_self]
    · rintro y ⟨-, hy⟩
      exact eq_sub_of_add_eq hy
  · intro hex
    obtain ⟨h, hh, hhc⟩ := hex.exists
    obtain ⟨γh, hγh, hbh⟩ := (represents_iff X p _ _).1 hh
    refine (represents_iff X p _ _).2 ⟨γh + γc, ?_, ?_⟩
    · rw [map_add, hγh, hγc, hhc]
    · rw [map_add, hbh, hbc, zero_add]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  intro X _ _ p ι _ dim point
  refine ⟨Sol.boundaries_le_ker X p, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨γ, -, hγ⟩ := (Sol.represents_iff X p _ _).1 hc
    have h := Sol.aug_boundary X p γ
    rw [hγ, Sol.aug_euler] at h
    exact h
  · intro hsum
    obtain ⟨γ, hγ⟩ := Sol.exists_boundary_eq X p (eulerCycle X p dim point)
      (by rw [Sol.aug_euler]; exact hsum)
    exact ⟨_, (Sol.represents_iff X p _ _).2 ⟨γ, rfl, hγ⟩⟩
  · intro c hc d
    exact Sol.torsor X p _ c hc d
