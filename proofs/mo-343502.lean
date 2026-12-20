import OMAStatements.S_mo_343502
import Mathlib.Tactic

namespace Sol

open OMA.S_mo_343502

section
variable {Z D G : Type*} [CommGroup Z] [Group D] [Group G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem smul_cancel {c c' : ℂ} {v : V} (hv : v ≠ 0) (h : c • v = c' • v) : c = c' := by
  by_contra hne
  apply hv
  have h2 : (c - c') • v = 0 := by rw [sub_smul, h, sub_self]
  have h3 : (c - c')⁻¹ • ((c - c') • v) = v := inv_smul_smul₀ (sub_ne_zero.mpr hne) v
  rw [h2, smul_zero] at h3
  exact h3.symm

theorem schur [FiniteDimensional ℂ V] (ρ : G →* Module.End ℂ V) (hirr : IsIrrep ρ)
    (T : Module.End ℂ V) (hT : ∀ g, T * ρ g = ρ g * T) : ∃ c : ℂ, ∀ v, T v = c • v := by
  haveI : Nontrivial V := hirr.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hmem : ∀ w, w ∈ LinearMap.ker (T - c • (1 : Module.End ℂ V)) ↔ T w = c • w := by
    intro w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero]
  have hinv : ∀ g : G, ∀ w ∈ LinearMap.ker (T - c • (1 : Module.End ℂ V)),
      ρ g w ∈ LinearMap.ker (T - c • (1 : Module.End ℂ V)) := by
    intro g w hw
    rw [hmem] at hw ⊢
    rw [← Module.End.mul_apply T (ρ g) w, hT g, Module.End.mul_apply, hw, map_smul]
  refine ⟨c, ?_⟩
  rcases hirr.2 (LinearMap.ker (T - c • (1 : Module.End ℂ V))) hinv with h | h
  · exfalso
    have hv1 : v ∈ LinearMap.ker (T - c • (1 : Module.End ℂ V)) :=
      (hmem v).mpr hv.apply_eq_smul
    rw [h, Submodule.mem_bot] at hv1
    exact (Module.End.hasEigenvector_iff.mp hv).2 hv1
  · intro w
    have hw : w ∈ LinearMap.ker (T - c • (1 : Module.End ℂ V)) := by
      rw [h]
      exact Submodule.mem_top
    exact (hmem w).mp hw

theorem wd (P : Presentation Z D G) (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V)
    (hker : ∀ z d, P.π (z, d) = 1 → ∀ v, (χ z : ℂ) • σ d v = v)
    (z z' : Z) (d d' : D) (h : P.π (z, d) = P.π (z', d')) (v : V) :
    (χ z : ℂ) • σ d v = (χ z' : ℂ) • σ d' v := by
  have hk : P.π (z'⁻¹ * z, d'⁻¹ * d) = 1 := by
    have e : ((z'⁻¹ * z, d'⁻¹ * d) : Z × D) = (z', d')⁻¹ * (z, d) := rfl
    rw [e, map_mul, map_inv, h, inv_mul_cancel]
  have e := hker _ _ hk v
  calc (χ z : ℂ) • σ d v
      = (χ (z' * (z'⁻¹ * z)) : ℂ) • σ (d' * (d'⁻¹ * d)) v := by
        rw [mul_inv_cancel_left, mul_inv_cancel_left]
    _ = (χ z' : ℂ) • σ d' ((χ (z'⁻¹ * z) : ℂ) • σ (d'⁻¹ * d) v) := by
        rw [map_mul χ, map_mul σ, Units.val_mul, Module.End.mul_apply, map_smul, smul_smul]
    _ = (χ z' : ℂ) • σ d' v := by rw [e]

noncomputable def liftRep (P : Presentation Z D G) (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V)
    (g : G) : Module.End ℂ V :=
  (χ (Classical.choose (P.onto g)).1 : ℂ) • σ (Classical.choose (P.onto g)).2

theorem lift_spec (P : Presentation Z D G) (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V)
    (hker : ∀ z d, P.π (z, d) = 1 → ∀ v, (χ z : ℂ) • σ d v = v) (z : Z) (d : D) :
    liftRep P χ σ (P.π (z, d)) = (χ z : ℂ) • σ d := by
  apply LinearMap.ext
  intro v
  have hp : P.π ((Classical.choose (P.onto (P.π (z, d)))).1,
      (Classical.choose (P.onto (P.π (z, d)))).2) = P.π (z, d) :=
    Classical.choose_spec (P.onto (P.π (z, d)))
  unfold liftRep
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  exact wd P χ σ hker _ z _ d hp v

noncomputable def rho (P : Presentation Z D G) (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V)
    (hker : ∀ z d, P.π (z, d) = 1 → ∀ v, (χ z : ℂ) • σ d v = v) : G →* Module.End ℂ V where
  toFun := liftRep P χ σ
  map_one' := by
    show liftRep P χ σ 1 = 1
    have h1 : P.π (1, 1) = 1 := map_one P.π
    rw [← h1, lift_spec P χ σ hker]
    simp
  map_mul' := by
    intro x y
    show liftRep P χ σ (x * y) = liftRep P χ σ x * liftRep P χ σ y
    obtain ⟨⟨z, d⟩, rfl⟩ := P.onto x
    obtain ⟨⟨z', d'⟩, rfl⟩ := P.onto y
    rw [← map_mul P.π (z, d) (z', d'), Prod.mk_mul_mk, lift_spec P χ σ hker,
      lift_spec P χ σ hker, lift_spec P χ σ hker]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul, map_mul,
      Units.val_mul]
    rw [mul_comm]

end

end Sol

open OMA.S_mo_343502 in
theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  intro Z D G _ _ _ V _ _ P _
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hQ hirr
    haveI : Nontrivial V := hirr.1
    have hcen : ∀ z : Z, ∀ g : G, ρ (P.π (z, 1)) * ρ g = ρ g * ρ (P.π (z, 1)) := by
      intro z g
      obtain ⟨⟨z', d⟩, rfl⟩ := P.onto g
      rw [← map_mul ρ, ← map_mul P.π, ← map_mul ρ, ← map_mul P.π, Prod.mk_mul_mk,
        Prod.mk_mul_mk, mul_comm z z', one_mul, mul_one]
    have hsc := fun z => Sol.schur ρ hirr (ρ (P.π (z, 1))) (hcen z)
    choose c hc using hsc
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have h1 : c 1 = 1 := by
      have h := hc 1 v₀
      have h11 : P.π (1, 1) = 1 := map_one P.π
      rw [h11, map_one, Module.End.one_apply] at h
      exact Sol.smul_cancel hv₀ (by rw [one_smul]; exact h.symm)
    have hmul : ∀ x y : Z, c (x * y) = c x * c y := by
      intro x y
      have e1 := hc (x * y) v₀
      have e : ((x * y, 1) : Z × D) = (x, 1) * (y, 1) := Prod.ext rfl (mul_one 1).symm
      rw [e, map_mul P.π, map_mul ρ, Module.End.mul_apply, hc, hc, smul_smul] at e1
      exact Sol.smul_cancel hv₀ e1.symm
    obtain ⟨χ, hχ⟩ : ∃ χ : Z →* ℂˣ, ∀ z, (χ z : ℂ) = c z :=
      ⟨MonoidHom.toHomUnits ⟨⟨c, h1⟩, hmul⟩, fun z => rfl⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : D →* Module.End ℂ V, ∀ d, σ d = ρ (P.π (1, d)) :=
      ⟨ρ.comp (P.π.comp (MonoidHom.inr Z D)), fun d => rfl⟩
    have hreal : ∀ z d v, ρ (P.π (z, d)) v = (χ z : ℂ) • σ d v := by
      intro z d v
      have e : ((z, d) : Z × D) = (z, 1) * (1, d) :=
        Prod.ext (mul_one z).symm (one_mul d).symm
      rw [e, map_mul P.π, map_mul ρ, Module.End.mul_apply, hc, hχ, hσ]
    obtain ⟨l₀, hl₀⟩ := Module.Projective.exists_dual_eq_one ℂ hv₀
    have hmemz : (fun z => (χ z : ℂ)) ∈ P.rz := by
      obtain ⟨n, a, b, hab⟩ := hQ v₀ l₀
      have heq : (fun z => (χ z : ℂ)) = ∑ i, (b i).val 1 • (a i).val := by
        funext z
        show (χ z : ℂ) = _
        rw [Finset.sum_apply, hχ]
        have h := hab z 1
        rw [hc, map_smul, hl₀, smul_eq_mul, mul_one] at h
        rw [h]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact Subalgebra.sum_mem P.rz (fun i _ => Subalgebra.smul_mem P.rz (a i).2 _)
    have hrat : RationalAction P.rd σ := by
      intro v l
      obtain ⟨n, a, b, hab⟩ := hQ v l
      have heq : (fun d => l (σ d v)) = ∑ i, (a i).val 1 • (b i).val := by
        funext d
        show l (σ d v) = _
        rw [Finset.sum_apply, hσ, hab 1 d]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact Subalgebra.sum_mem P.rd (fun i _ => Subalgebra.smul_mem P.rd (b i).2 _)
    refine ⟨χ, σ, ⟨hmemz, hrat, ?_, ?_⟩, hreal⟩
    · refine ⟨hirr.1, fun W hW => hirr.2 W (fun g w hw => ?_)⟩
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hreal]
      exact W.smul_mem _ (hW d w hw)
    · intro z d hzd v
      rw [← hreal, hzd, map_one, Module.End.one_apply]
  · intro χ σ hcomp
    obtain ⟨hχmem, hrat, hirr, hker⟩ := hcomp
    have hR : Realizes P (Sol.rho P χ σ hker) χ σ := by
      intro z d v
      show Sol.liftRep P χ σ (P.π (z, d)) v = _
      rw [Sol.lift_spec P χ σ hker, LinearMap.smul_apply]
    refine ⟨Sol.rho P χ σ hker, ⟨?_, ?_, hR⟩, ?_⟩
    · intro v l
      refine ⟨1, fun _ => ⟨fun z => (χ z : ℂ), hχmem⟩, fun _ => ⟨fun d => l (σ d v), hrat v l⟩, ?_⟩
      intro z d
      rw [hR z d v, map_smul, smul_eq_mul]
      exact Eq.symm (Fin.sum_univ_one _)
    · refine ⟨hirr.1, fun W hW => hirr.2 W (fun d w hw => ?_)⟩
      have h := hW (P.π (1, d)) w hw
      rw [hR 1 d w] at h
      simp only [map_one, Units.val_one, one_smul] at h
      exact h
    · rintro ρ' ⟨_, _, hR'⟩
      apply MonoidHom.ext
      intro g
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      apply LinearMap.ext
      intro v
      rw [hR' z d v, hR z d v]
  · intro U _ _ _ ρ τ χ ψ σ δ hirr hRρ hRτ e
    haveI : Nontrivial V := hirr.1
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    constructor
    · intro hint
      refine ⟨?_, ?_⟩
      · apply MonoidHom.ext
        intro z
        apply Units.ext
        have h := hint (P.π (z, 1)) v₀
        rw [hRρ z 1 v₀, hRτ z 1 (e v₀)] at h
        simp only [map_one, Module.End.one_apply, map_smul] at h
        exact Sol.smul_cancel (e.map_ne_zero_iff.mpr hv₀) h
      · intro d v
        have h := hint (P.π (1, d)) v
        rw [hRρ 1 d v, hRτ 1 d (e v)] at h
        simp only [map_one, Units.val_one, one_smul] at h
        exact h
    · rintro ⟨rfl, hσδ⟩ g v
      obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
      rw [hRρ z d v, hRτ z d (e v), map_smul, hσδ d v]
