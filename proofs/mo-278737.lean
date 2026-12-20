import OMAStatements.S_mo_278737

namespace Sol

open OMA.S_mo_278737
open scoped ContDiff

section Linear

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem lin_add {I : Type} [Fintype I] (v : I → E) (s t : V I) :
    lin v (s + t) = lin v s + lin v t := by
  simp only [lin, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem lin_smul {I : Type} [Fintype I] (v : I → E) (c : ℝ) (t : V I) :
    lin v (c • t) = c • lin v t := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem lin_zero {I : Type} [Fintype I] (v : I → E) : lin v 0 = 0 := by
  simp only [lin, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

theorem lin_single {I : Type} [Fintype I] [DecidableEq I] (v : I → E) (i : I) :
    lin v (Pi.single i 1) = v i := by
  unfold lin
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem lin_basis {k : ℕ} (v : K k → E) (j : K k) : lin v (basis j) = v j :=
  lin_single v j

/-- `lin v` as a linear map. -/
def linL {I : Type} [Fintype I] (v : I → E) : V I →ₗ[ℝ] E where
  toFun := lin v
  map_add' := lin_add v
  map_smul' c t := by
    rw [RingHom.id_apply]
    exact lin_smul v c t

theorem lin_lin {I J : Type} [Fintype I] [Fintype J] (v : I → E) (u : J → V I) (t : V J) :
    lin v (lin u t) = lin (fun j => lin v (u j)) t := by
  have h := map_sum (linL v) (fun j => t j • u j) Finset.univ
  simp only [map_smul] at h
  exact h

theorem aff_comp_aff {I J : Type} [Fintype I] [Fintype J] (x : E) (v : I → E) (a : V I)
    (u : J → V I) : aff x v ∘ aff a u = aff (aff x v a) (fun j => lin v (u j)) := by
  funext t
  simp only [Function.comp_apply, aff, lin_add, lin_lin, add_assoc]

theorem aff_zero {I : Type} [Fintype I] (x : E) (v : I → E) : aff x v 0 = x := by
  simp only [aff, lin_zero, add_zero]

/-- The standard embedding `t ↦ (t, 0)`. -/
def emb {I : Type} (k : ℕ) (t : V I) : V (I ⊕ K k) := Sum.elim t 0

/-- The basis vectors of the second block. -/
def ins {I : Type} {k : ℕ} (i : K k) : V (I ⊕ K k) := Sum.elim 0 (Pi.single i 1)

theorem aff_emb_ins {I : Type} [Fintype I] {k : ℕ} (t : V I) (s : V (K k)) :
    aff (emb k t) (fun i => ins i) s = Sum.elim t s := by
  funext c
  cases c with
  | inl j => simp [aff, lin, emb, ins, Finset.sum_apply, Pi.single_apply]
  | inr j => simp [aff, lin, emb, ins, Finset.sum_apply, Pi.single_apply]

theorem contDiff_emb {I : Type} [Fintype I] (k : ℕ) : ContDiff ℝ ∞ (emb (I := I) k) := by
  rw [contDiff_pi]
  intro c
  cases c with
  | inl j => exact contDiff_apply ℝ ℝ j
  | inr j => exact contDiff_const

/-- Two-block coefficient family used for additivity. -/
def vadd {k : ℕ} (m : K k → E) (a b : E) : K k ⊕ Bool → E := Sum.elim m (fun c => cond c b a)

/-- One-extra-vector family used for homogeneity. -/
def vone {k : ℕ} (m : K k → E) (a : E) : K k ⊕ Unit → E := Sum.elim m (fun _ => a)

end Linear

section Form

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {k : ℕ}
  {C : Calculus E k} (w : PlotForm C)

/-- The candidate form: evaluate `w` on the affine plot `t ↦ x + ∑ tᵢ vᵢ`. -/
def phi (x : E) (v : K k → E) : ℝ := w.val (aff x v) 0 basis

theorem val_aff_zero {I : Type} [Fintype I] (x : E) (v : I → E) (u : K k → V I) :
    w.val (aff x v) 0 u = phi w x (fun j => lin v (u j)) := by
  show _ = w.val (aff x (fun j => lin v (u j))) 0 basis
  rw [w.slice (aff x v) (C.affine x v) 0 u, aff_comp_aff, aff_zero]

theorem phi_update_lin {I : Type} [Fintype I] [DecidableEq (K k)] (x : E) (v : I → E)
    (U : K k → V I) (m : K k → E) (hU : ∀ j, lin v (U j) = m j) (i : K k) (T : V I) :
    w.val (aff x v) 0 (Function.update U i T) = phi w x (Function.update m i (lin v T)) := by
  rw [val_aff_zero]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, hU]

theorem phi_update_add [DecidableEq (K k)] (x : E) (m : K k → E) (i : K k) (a b : E) :
    phi w x (Function.update m i (a + b)) =
      phi w x (Function.update m i a) + phi w x (Function.update m i b) := by
  have hU : ∀ j, lin (vadd m a b) (Pi.single (Sum.inl j) 1) = m j :=
    fun j => lin_single (vadd m a b) (Sum.inl j)
  have hA : lin (vadd m a b) (Pi.single (Sum.inr false) 1) = a :=
    lin_single (vadd m a b) (Sum.inr false)
  have hB : lin (vadd m a b) (Pi.single (Sum.inr true) 1) = b :=
    lin_single (vadd m a b) (Sum.inr true)
  have key := (w.val (aff x (vadd m a b)) 0).map_update_add
    (fun j => (Pi.single (Sum.inl j) 1 : V (K k ⊕ Bool))) i
    (Pi.single (Sum.inr false) 1) (Pi.single (Sum.inr true) 1)
  rw [phi_update_lin w x (vadd m a b) _ m hU, phi_update_lin w x (vadd m a b) _ m hU,
    phi_update_lin w x (vadd m a b) _ m hU, lin_add, hA, hB] at key
  exact key

theorem phi_update_smul [DecidableEq (K k)] (x : E) (m : K k → E) (i : K k) (c : ℝ) (a : E) :
    phi w x (Function.update m i (c • a)) = c • phi w x (Function.update m i a) := by
  have hU : ∀ j, lin (vone m a) (Pi.single (Sum.inl j) 1) = m j :=
    fun j => lin_single (vone m a) (Sum.inl j)
  have hA : lin (vone m a) (Pi.single (Sum.inr ()) 1) = a :=
    lin_single (vone m a) (Sum.inr ())
  have key := (w.val (aff x (vone m a)) 0).map_update_smul
    (fun j => (Pi.single (Sum.inl j) 1 : V (K k ⊕ Unit))) i c (Pi.single (Sum.inr ()) 1)
  rw [phi_update_lin w x (vone m a) _ m hU, phi_update_lin w x (vone m a) _ m hU,
    lin_smul, hA] at key
  exact key

theorem phi_eq_zero (x : E) (v : K k → E) (i j : K k) (h : v i = v j) (hij : i ≠ j) :
    phi w x v = 0 := by
  have hEq : Function.update (fun l => basis l) j (basis i) i =
      Function.update (fun l => basis l) j (basis i) j := by
    rw [Function.update_of_ne hij, Function.update_self]
  have key := (w.val (aff x v) 0).map_eq_zero_of_eq
    (Function.update (fun l => basis l) j (basis i)) hEq hij
  rw [phi_update_lin w x v (fun l => basis l) v (fun l => lin_basis v l), lin_basis, h,
    Function.update_eq_self] at key
  exact key

/-- The represented form. -/
def theta (x : E) : AlternatingMap ℝ E ℝ (K k) where
  toFun := phi w x
  map_update_add' m i a b := phi_update_add w x m i a b
  map_update_smul' m i c a := phi_update_smul w x m i c a
  map_eq_zero_of_eq' v i j h hij := phi_eq_zero w x v i j h hij

theorem theta_apply (x : E) (v : K k → E) : theta w x v = phi w x v := rfl

theorem rep_val {I : Type} [Fintype I] (p : V I → E) (hp : C.plot p) (a : V I)
    (u : K k → V I) : w.val p a u = phi w (p a) (C.D p a ∘ u) := by
  obtain ⟨r, hr, ht⟩ := C.taylor p hp a u
  have hP := C.extendPlot (p a) (C.D p a ∘ u) r hr
  have h1 : p ∘ aff a u = extend (p a) (C.D p a ∘ u) r ∘ graph true := by
    funext t
    rw [Function.comp_apply, ht]
    simp [extend, graph]
  have h2 : aff (p a) (C.D p a ∘ u) = extend (p a) (C.D p a ∘ u) r ∘ graph false := by
    funext t
    simp [extend, graph]
  show _ = w.val (aff (p a) (C.D p a ∘ u)) 0 basis
  rw [w.slice p hp a u, h1, w.graphs _ hP true, ← w.graphs _ hP false, ← h2]

theorem rep_smooth {I : Type} [Fintype I] (x : V I → E) (v : K k → V I → E) (hx : C.plot x)
    (hv : ∀ i, C.plot (v i)) : ContDiff ℝ ∞ (fun t => phi w (x t) (fun i => v i t)) := by
  have hP := C.families x v hx hv
  have key : ∀ t, phi w (x t) (fun i => v i t) =
      w.val (family x v) (emb k t) (fun i => ins i) := by
    intro t
    have hfun : family x v ∘ aff (emb k t) (fun i => ins i) = aff (x t) (fun i => v i t) := by
      funext s
      rw [Function.comp_apply, aff_emb_ins]
      simp only [family, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [w.slice (family x v) hP (emb k t) (fun i => ins i), hfun]
    rfl
  have hfn : (fun t => phi w (x t) (fun i => v i t)) =
      (fun b => w.val (family x v) b (fun i => ins i)) ∘ emb k := by
    funext t
    exact key t
  rw [hfn]
  exact (w.smooth (family x v) hP (fun i => ins i)).comp (contDiff_emb k)

theorem rep_cont (x : E) : Continuous (fun v => theta w x v) := by
  apply C.detect
  intro I _ v hv
  have h := rep_smooth w (fun _ => x) v (C.constant x) hv
  simpa only [theta_apply] using h

theorem rep_theta : Represents w (theta w) := by
  unfold Represents
  refine ⟨fun x => rep_cont w x, ?_, ?_⟩
  · intro I _ x v hx hv
    simp only [theta_apply]
    exact rep_smooth w x v hx hv
  · intro I _ p hp a u
    rw [theta_apply]
    exact rep_val w p hp a u

theorem rep_unique (θ : E → AlternatingMap ℝ E ℝ (K k)) (h : Represents w θ) :
    θ = theta w := by
  funext x
  apply AlternatingMap.ext
  intro v
  have h3 := h.2.2 (aff x v) (C.affine x v) 0 basis
  have hD : C.D (aff x v) 0 ∘ basis = v := by
    funext i
    rw [Function.comp_apply, C.daff, lin_basis]
  rw [hD, aff_zero] at h3
  rw [theta_apply]
  exact h3.symm

end Form

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_278737.main := by
  intro E _ _ _ k C w
  exact ⟨Sol.theta w, Sol.rep_theta w, fun θ h => Sol.rep_unique w θ h⟩
