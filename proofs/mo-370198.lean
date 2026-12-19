import OMAStatements.S_mo_370198

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace Sol

/-- A section of a sheaf of modules over an open set on which every stalk vanishes is zero. -/
theorem sec_eq_zero {Y : Scheme.{u}} (M : Y.Modules) (W : Y.Opens)
    (hW : ∀ p ∈ W, Subsingleton (M.presheaf.stalk p)) (x : Γ(M, W)) : x = 0 :=
  TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} Y) W x 0
    (fun p hp => @Subsingleton.elim _ (hW p hp) _ _)

/-- Restriction commutes with a morphism of sheaves of modules, elementwise. -/
theorem nat_apply {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) {V W : Y.Opens} (i : V ⟶ W)
    (x : Γ(M, W)) :
    N.presheaf.map i.op (φ.app W x) = φ.app V (M.presheaf.map i.op x) := by
  first
  | exact (NatTrans.naturality_apply φ.mapPresheaf i.op x).symm
  | exact (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x).symm
  | (have h := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x
     simp only [ConcreteCategory.comp_apply, AlgebraicGeometry.Scheme.Modules.mapPresheaf_app,
       Opposite.unop_op] at h
     exact h.symm)

/-- The complement of a closed point, as an open set. -/
def compl_pt {Y : Scheme.{u}} (y : Y) (hc : IsClosed ({y} : Set Y)) : Y.Opens :=
  ⟨({y} : Set Y)ᶜ, hc.isOpen_compl⟩

theorem mem_compl_pt {Y : Scheme.{u}} (y : Y) (hc : IsClosed ({y} : Set Y)) (p : Y) :
    p ∈ compl_pt y hc ↔ p ≠ y := by
  first
  | exact Iff.rfl
  | simp [compl_pt]

/-- The two-set cover `V`, `W` indexed by `Bool`. -/
def cover2 {Y : Scheme.{u}} (V W : Y.Opens) : Bool → Y.Opens := fun b => cond b V W

/-- The family `t` on `V`, zero on `W`. -/
noncomputable def glueData {Y : Scheme.{u}} (M : Y.Modules) (V W : Y.Opens) (t : Γ(M, V)) :
    (b : Bool) → Γ(M, cover2 V W b)
  | true => t
  | false => 0

theorem glue_compat {Y : Scheme.{u}} (M : Y.Modules) (y : Y) (hc : IsClosed ({y} : Set Y))
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (M.presheaf.stalk p)) (V : Y.Opens) (t : Γ(M, V)) :
    TopCat.Presheaf.IsCompatible M.presheaf (cover2 V (compl_pt y hc))
      (glueData M V (compl_pt y hc) t) := by
  intro i k
  by_cases hik : y ∈ cover2 V (compl_pt y hc) i ⊓ cover2 V (compl_pt y hc) k
  · rw [TopologicalSpace.Opens.mem_inf] at hik
    cases i
    · exact absurd rfl ((mem_compl_pt y hc y).mp hik.1)
    · cases k
      · exact absurd rfl ((mem_compl_pt y hc y).mp hik.2)
      · rfl
  · have hz : ∀ p ∈ cover2 V (compl_pt y hc) i ⊓ cover2 V (compl_pt y hc) k,
        Subsingleton (M.presheaf.stalk p) :=
      fun p hp => hoff p (fun h => hik (h ▸ hp))
    exact (sec_eq_zero M _ hz _).trans (sec_eq_zero M _ hz _).symm

theorem cover2_top {Y : Scheme.{u}} (y : Y) (hc : IsClosed ({y} : Set Y)) (V : Y.Opens)
    (hyV : y ∈ V) : (⊤ : Y.Opens) ≤ iSup (cover2 V (compl_pt y hc)) := by
  refine SetLike.le_def.mpr (fun p _ => ?_)
  by_cases hp : p = y
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, by rw [hp]; exact hyV⟩
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, (mem_compl_pt y hc p).mpr hp⟩

/-- A sheaf supported at a closed point `y`: every section near `y` extends to a global one. -/
theorem extend {Y : Scheme.{u}} (M : Y.Modules) (y : Y) (hc : IsClosed ({y} : Set Y))
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (M.presheaf.stalk p))
    (V : Y.Opens) (hyV : y ∈ V) (t : Γ(M, V)) :
    ∃ τ : Γ(M, ⊤), M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op τ = t := by
  obtain ⟨τ, hτ, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} Y) (cover2 V (compl_pt y hc)) ⊤
    (fun b => homOfLE le_top) (cover2_top y hc V hyV)
    (glueData M V (compl_pt y hc) t) (glue_compat M y hc hoff V t)
  exact ⟨τ, hτ true⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_370198.main := by
  intro Y E F G a d y hc U hu hy s hs ha frame hd hq T j hj ht hoff
  -- a section of `T` with nonzero germ at `y`, extended to a global section
  obtain ⟨g, hg⟩ := @exists_ne _ ht 0
  obtain ⟨V, hyV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq T.presheaf g
  obtain ⟨τ1, hτ1⟩ := Sol.extend T y hc hoff V hyV t
  have htU0 : T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op τ1 ≠ 0 := by
    intro h0
    apply hg
    have e : T.presheaf.germ V y hyV t =
        T.presheaf.germ U y hy (T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op τ1) := by
      rw [← hτ1, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    rw [e, h0, map_zero]
  obtain ⟨tU, htU⟩ : ∃ tU : Γ(T, U), tU ≠ 0 := ⟨_, htU0⟩
  -- its image in `F` over `U` is nonzero
  have hf0 : a.app U (j.app U tU) ≠ 0 := by
    intro h0
    apply htU
    apply hj
    rw [map_zero]
    apply ha
    rw [map_zero]
    exact h0
  -- it vanishes on the basic open of `s`, which misses `y`
  have hz : T.presheaf.map (homOfLE (Y.basicOpen_le s)).op tU = 0 :=
    Sol.sec_eq_zero T _ (fun p hp => hoff p (fun hpy => hs (hpy ▸ hp))) _
  have hfD : F.presheaf.map (homOfLE (Y.basicOpen_le s)).op (a.app U (j.app U tU)) = 0 := by
    rw [Sol.nat_apply a, Sol.nat_apply j, hz, map_zero, map_zero]
  obtain ⟨e, he⟩ := hq s
  have hmk : LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U)
      (a.app U (j.app U tU)) = 0 := by
    rw [← he, hfD, map_zero]
  obtain ⟨⟨c, hcmem⟩, hc0⟩ := (IsLocalizedModule.eq_zero_iff (S := Submonoid.powers s)
    (f := LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U))).mp hmk
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff c s).mp hcmem
  have hn : s ^ n • a.app U (j.app U tU) = 0 := by
    first
    | exact hc0
    | simpa [Submonoid.smul_def] using hc0
  -- the last nonzero power
  have key : ∀ k : ℕ, s ^ k • a.app U (j.app U tU) = 0 →
      ∃ m : ℕ, s ^ m • a.app U (j.app U tU) ≠ 0 ∧ s ^ (m + 1) • a.app U (j.app U tU) = 0 := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [pow_zero, one_smul] at h
      exact absurd h hf0
    | succ k ih =>
      intro h
      by_cases hk : s ^ k • a.app U (j.app U tU) = 0
      · exact ih hk
      · exact ⟨k, hk, h⟩
  obtain ⟨m, hm1, hm2⟩ := key n hn
  -- extend `s ^ m • tU` to a global section of `T` and push it to `F`
  obtain ⟨τ2, hτ2⟩ := Sol.extend T y hc hoff U hy (s ^ m • tU)
  have hzU : F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (a.app ⊤ (j.app ⊤ τ2)) =
      s ^ m • a.app U (j.app U tU) := by
    rw [Sol.nat_apply a, Sol.nat_apply j, hτ2, AlgebraicGeometry.Scheme.Modules.Hom.app_smul,
      AlgebraicGeometry.Scheme.Modules.Hom.app_smul]
  have hz0 : a.app ⊤ (j.app ⊤ τ2) ≠ 0 := by
    intro h0
    apply hm1
    rw [← hzU, h0, map_zero]
  have hcov : (⊤ : Y.Opens) ≤ U ⊔ Sol.compl_pt y hc := by
    refine SetLike.le_def.mpr (fun p _ => ?_)
    by_cases hp : p = y
    · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inl (by rw [hp]; exact hy))
    · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inr ((Sol.mem_compl_pt y hc p).mpr hp))
  -- `d` kills this global section: check on `U` and on the complement of `y`
  have hdz : d.app ⊤ (a.app ⊤ (j.app ⊤ τ2)) = 0 := by
    have h₁ : G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (d.app ⊤ (a.app ⊤ (j.app ⊤ τ2))) =
        G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op 0 := by
      rw [map_zero, Sol.nat_apply d, hzU]
      have h3 := hd (s ^ m • a.app U (j.app U tU))
      rw [smul_smul, ← pow_succ', hm2] at h3
      apply frame.injective
      rw [map_zero]
      exact h3
    have hW0 : T.presheaf.map (homOfLE (le_top : Sol.compl_pt y hc ≤ ⊤)).op τ2 = 0 :=
      Sol.sec_eq_zero T _ (fun q hq => hoff q ((Sol.mem_compl_pt y hc q).mp hq)) _
    have h₂ : G.presheaf.map (homOfLE (le_top : Sol.compl_pt y hc ≤ ⊤)).op
        (d.app ⊤ (a.app ⊤ (j.app ⊤ τ2))) =
        G.presheaf.map (homOfLE (le_top : Sol.compl_pt y hc ≤ ⊤)).op 0 := by
      rw [map_zero, Sol.nat_apply d, Sol.nat_apply a, Sol.nat_apply j, hW0, map_zero, map_zero,
        map_zero]
    exact TopCat.Sheaf.eq_of_locally_eq₂ (⟨G.presheaf, G.isSheaf⟩ : TopCat.Sheaf Ab Y)
      (homOfLE (le_top : U ≤ ⊤)) (homOfLE (le_top : Sol.compl_pt y hc ≤ ⊤)) hcov _ _ h₁ h₂
  intro hinj
  apply hz0
  apply hinj
  first
  | (rw [map_zero]; exact hdz)
  | exact hdz.trans (map_zero _).symm
