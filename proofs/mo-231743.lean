import OMAStatements.S_mo_231743

namespace Sol

section
variable {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V] [Group G]

/-- A vector supported off coordinate `i` is sent by `T` to a `G`-fixed `i`-th coordinate,
hence to `0`. -/
theorem offDiag (ρ : G → (V →ₗ[k] V)) (h1 : ∀ v : V, ρ 1 v = v)
    (hfix : ∀ v : V, (∀ g : G, ρ g v = v) → v = 0)
    {m : ℕ} (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hG : ∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
      T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i))
    (i : Fin m) (z : Fin m → V) (hz : z i = 0) : T z i = 0 := by
  apply hfix
  intro h
  have hz' : (fun j => ρ (Function.update (1 : Fin m → G) i h j) (z j)) = z := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hz, map_zero]
    · rw [Function.update_of_ne hj, Pi.one_apply, h1]
  calc ρ h (T z i) = ρ (Function.update (1 : Fin m → G) i h i) (T z i) := by
        rw [Function.update_self]
    _ = T (fun j => ρ (Function.update (1 : Fin m → G) i h j) (z j)) i :=
        (hG (Function.update (1 : Fin m → G) i h) z i).symm
    _ = T z i := congrArg (fun y => T y i) hz'

/-- The `i`-th coordinate of `T x` only depends on `x i`. -/
theorem reduce (ρ : G → (V →ₗ[k] V)) (h1 : ∀ v : V, ρ 1 v = v)
    (hfix : ∀ v : V, (∀ g : G, ρ g v = v) → v = 0)
    {m : ℕ} (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hG : ∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
      T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i))
    (x : Fin m → V) (i : Fin m) : T x i = T (Pi.single i (x i)) i := by
  have h0 : T (x - Pi.single i (x i)) i = 0 :=
    offDiag ρ h1 hfix T hG i _ (by simp)
  have hsplit : x = Pi.single i (x i) + (x - Pi.single i (x i)) :=
    (add_sub_cancel (Pi.single i (x i)) x).symm
  calc T x i = T (Pi.single i (x i) + (x - Pi.single i (x i))) i :=
        congrArg (fun y => T y i) hsplit
    _ = T (Pi.single i (x i)) i := by rw [map_add, Pi.add_apply, h0, add_zero]

/-- The diagonal block commutes with `ρ`. -/
theorem diag_comm (ρ : G → (V →ₗ[k] V))
    {m : ℕ} (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hG : ∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
      T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i))
    (i0 : Fin m) (h : G) (v : V) :
    T (Pi.single i0 (ρ h v)) i0 = ρ h (T (Pi.single i0 v) i0) := by
  have e : (fun j => ρ h ((Pi.single i0 v : Fin m → V) j)) = Pi.single i0 (ρ h v) := by
    funext j
    by_cases hj : j = i0
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  calc T (Pi.single i0 (ρ h v)) i0 = T (fun j => ρ h ((Pi.single i0 v : Fin m → V) j)) i0 :=
        congrArg (fun y => T y i0) e.symm
    _ = ρ h (T (Pi.single i0 v) i0) := hG (fun _ => h) (Pi.single i0 v) i0

/-- All diagonal blocks coincide. -/
theorem perm_step {m : ℕ} (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hP : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V) (i : Fin m),
      T (fun j => x (σ j)) i = T x (σ i))
    (i i0 : Fin m) (v : V) :
    T (Pi.single i v) i = T (Pi.single i0 v) i0 := by
  have e : (fun j => (Pi.single i0 v : Fin m → V) (Equiv.swap i i0 j)) = Pi.single i v := by
    have := Pi.single_comp_equiv (Equiv.swap i i0) i0 v
    rw [Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact this
  calc T (Pi.single i v) i
        = T (fun j => (Pi.single i0 v : Fin m → V) (Equiv.swap i i0 j)) i :=
        congrArg (fun y => T y i) e.symm
    _ = T (Pi.single i0 v) (Equiv.swap i i0 i) := hP (Equiv.swap i i0) (Pi.single i0 v) i
    _ = T (Pi.single i0 v) i0 := by rw [Equiv.swap_apply_left]

/-- `Pi.single` is additive (proved by hand to keep the imports minimal). -/
theorem single_add' {m : ℕ} (i0 : Fin m) (a b : V) :
    (Pi.single i0 (a + b) : Fin m → V) = Pi.single i0 a + Pi.single i0 b := by
  funext j
  by_cases hj : j = i0
  · subst hj
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.add_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj,
      add_zero]

/-- `Pi.single` commutes with scalars. -/
theorem single_smul' {m : ℕ} (i0 : Fin m) (r : k) (a : V) :
    (Pi.single i0 (r • a) : Fin m → V) = r • Pi.single i0 a := by
  funext j
  by_cases hj : j = i0
  · subst hj
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]

/-- The diagonal block `v ↦ (T (single i0 v)) i0`. -/
def diagBlock {m : ℕ} (T : (Fin m → V) →ₗ[k] (Fin m → V)) (i0 : Fin m) : V →ₗ[k] V where
  toFun v := T (Pi.single i0 v) i0
  map_add' a b := by
    simp only [single_add', map_add, Pi.add_apply]
  map_smul' r a := by
    simp only [single_smul', map_smul, Pi.smul_apply, RingHom.id_apply]

theorem diagBlock_apply {m : ℕ} (T : (Fin m → V) →ₗ[k] (Fin m → V)) (i0 : Fin m) (v : V) :
    diagBlock T i0 v = T (Pi.single i0 v) i0 := rfl

end

theorem main' (k V G : Type) [CommRing k] [AddCommGroup V] [Module k V] [Group G]
    (ρ : G → (V →ₗ[k] V)) (h1 : ∀ v : V, ρ 1 v = v)
    (hS : ∀ (S : V →ₗ[k] V), (∀ g : G, S.comp (ρ g) = (ρ g).comp S) →
      ∃ c : k, S = c • LinearMap.id)
    (hfix : ∀ v : V, (∀ g : G, ρ g v = v) → v = 0)
    (m : ℕ) (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hG : ∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
      T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i))
    (hP : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V) (i : Fin m),
      T (fun j => x (σ j)) i = T x (σ i)) :
    ∃ c : k, T = c • LinearMap.id := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨0, LinearMap.ext fun x => funext fun i => i.elim0⟩
  · let i0 : Fin m := ⟨0, hm⟩
    obtain ⟨c, hc⟩ := hS (diagBlock T i0) (fun g => LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, diagBlock_apply, diagBlock_apply]
      exact diag_comm ρ T hG i0 g v)
    have hSv : ∀ v : V, T (Pi.single i0 v) i0 = c • v := by
      intro v
      have := LinearMap.congr_fun hc v
      rw [diagBlock_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
      exact this
    refine ⟨c, LinearMap.ext fun x => funext fun i => ?_⟩
    rw [reduce ρ h1 hfix T hG x i, perm_step T hP i i0 (x i), hSv,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ h1 hS hfix m T hG hP
  exact Sol.main' k V G ρ h1 hS hfix m T hG hP
