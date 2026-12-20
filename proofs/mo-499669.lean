import OMAStatements.S_mo_499669

namespace Sol

open OMA.S_mo_499669 CategoryTheory Abelian

theorem smooth : ∀ x y z : ℂ, cubic x y z = 0 →
    -3*x^2 + z^2 = 0 → 2*y*z = 0 → y^2 + 2*x*z = 0 →
    x = 0 ∧ y = 0 ∧ z = 0 := by
  intro x y z _ h1 h2 h3
  have hyz : y * z = 0 := by linear_combination h2 / 2
  rcases mul_eq_zero.mp hyz with hy | hz
  · subst hy
    have hxz : x * z = 0 := by linear_combination h3 / 2
    rcases mul_eq_zero.mp hxz with hx | hz
    · subst hx
      have hz2 : z ^ 2 = 0 := by linear_combination h1
      exact ⟨rfl, rfl, (pow_eq_zero_iff two_ne_zero).mp hz2⟩
    · subst hz
      have hx2 : x ^ 2 = 0 := by linear_combination -h1 / 3
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp hx2, rfl, rfl⟩
  · subst hz
    have hx2 : x ^ 2 = 0 := by linear_combination -h1 / 3
    have hx : x = 0 := (pow_eq_zero_iff two_ne_zero).mp hx2
    subst hx
    have hy2 : y ^ 2 = 0 := by linear_combination h3
    exact ⟨rfl, (pow_eq_zero_iff two_ne_zero).mp hy2, rfl⟩

theorem secant_set : intersections secant = {some (0 : ℂ), some 1, some (-1)} := by
  ext p
  rcases p with _ | t
  · simp [intersections, linePoint, secant, cubic]
  · simp only [intersections, linePoint, secant, cubic, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Option.some.injEq]
    constructor
    · intro h
      have h' : t * (t - 1) * (t + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h'' | h''
      · rcases mul_eq_zero.mp h'' with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl (by linear_combination h3))
      · exact Or.inr (Or.inr (by linear_combination h''))
    · rintro (rfl | rfl | rfl) <;> ring

theorem flex_set : intersections flex = {some (0 : ℂ)} := by
  ext p
  rcases p with _ | t
  · simp [intersections, linePoint, flex, cubic]
  · simp only [intersections, linePoint, flex, cubic, Set.mem_setOf_eq, Set.mem_singleton_iff,
      Option.some.injEq]
    constructor
    · intro h
      have h' : t ^ 3 = 0 := by linear_combination -h
      exact (pow_eq_zero_iff (by norm_num)).mp h'
    · rintro rfl
      ring

theorem coverEuler_eq (s : Set (Option ℂ)) : coverEuler s = 4 + (s.ncard : ℤ) := by
  simp only [coverEuler]
  ring

theorem ncard3 : ({some (0 : ℂ), some 1, some (-1)} : Set (Option ℂ)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
  all_goals norm_num

theorem picard (s : Set (Option ℂ)) (r : ℕ) (hr : coverEuler s = (r : ℤ) + 2) :
    PicardRank s r := by
  unfold PicardRank
  intro C _ J _ _ O units i exp z hS hsurj h1 h2 b hb0 hb4 hb3 he
  have hA : ∀ x : Sheaf.H (Zsheaf J) 1, x = 0 := by
    intro x
    have hx : x.comp (Ext.mk₀ (ShortComplex.mk i exp z).f) (add_zero 1) = 0 :=
      Subsingleton.elim (h := h1) _ _
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x hx (n₀ := 0) rfl
    obtain ⟨x₂, rfl⟩ := hsurj x₃
    rw [← hx₃]
    change (x₂.comp (Ext.mk₀ (ShortComplex.mk i exp z).g) (add_zero 0)).comp hS.extClass
      (zero_add 1) = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  have hinj : Function.Injective (hS.extClass.postcomp (Zsheaf J) (a := 1) (b := 2) rfl) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS x (n₁ := 2) rfl hx
    rw [Subsingleton.elim (h := h1) x₂ 0, Ext.zero_comp]
  have hsur : Function.Surjective (hS.extClass.postcomp (Zsheaf J) (a := 1) (b := 2) rfl) := by
    intro y
    have hy : y.comp (Ext.mk₀ (ShortComplex.mk i exp z).f) (add_zero 2) = 0 :=
      Subsingleton.elim (h := h2) _ _
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS y hy (n₀ := 1) rfl
    exact ⟨x₃, hx₃⟩
  have hfin : Module.finrank ℤ (Sheaf.H units 1) = Module.finrank ℤ (Sheaf.H (Zsheaf J) 2) :=
    LinearEquiv.finrank_eq
      (AddEquiv.ofBijective (hS.extClass.postcomp (Zsheaf J) (a := 1) (b := 2) rfl)
        ⟨hinj, hsur⟩).toIntLinearEquiv
  haveI : Subsingleton (Sheaf.H (Zsheaf J) 1) := ⟨fun a c => (hA a).trans (hA c).symm⟩
  have hb1 : b 1 = 0 := by
    show (Module.finrank ℤ (Sheaf.H (Zsheaf J) 1) : ℤ) = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hb2 : b 2 = (Module.finrank ℤ (Sheaf.H units 1) : ℤ) := by
    show (Module.finrank ℤ (Sheaf.H (Zsheaf J) 2) : ℤ) = _
    rw [hfin]
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_499669.main := by
  refine ⟨Sol.smooth, Sol.secant_set, Sol.flex_set, ?_, ?_⟩
  · rw [Sol.secant_set]
    exact Sol.picard _ 5 (by rw [Sol.coverEuler_eq, Sol.ncard3]; norm_num)
  · rw [Sol.flex_set]
    exact Sol.picard _ 3 (by rw [Sol.coverEuler_eq, Set.ncard_singleton]; norm_num)
