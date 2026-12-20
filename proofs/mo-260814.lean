import OMAStatements.S_mo_260814

namespace Sol

theorem prim_root (k : Type) [Field k] [IsAlgClosed k] [NeZero (5 : k)] :
    ∃ ζ : k, IsPrimitiveRoot ζ 5 := by
  haveI : NeZero ((5 : ℕ) : k) := ⟨by exact_mod_cast (NeZero.ne (5 : k))⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k 5

theorem fermat_check (k : Type) [Field k] [NeZero (5 : k)] (ζ : k)
    (hζ : IsPrimitiveRoot ζ 5) (x : Fin 5 → k) (hx : OMA.S_mo_260814.onY x) :
    (∃ i, (5:k) * x i ^ 4 ≠ 0) ∧
      ∀ a : ℕ, 0 < a → a < 5 →
        (∑ i : Fin 5, ((ζ^a)^i.val * x i)^5) = 0 ∧
        ¬ ∃ c : k, ∀ i : Fin 5, (ζ^a)^i.val * x i = c * x i := by
  obtain ⟨hx0, hsum⟩ := hx
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  refine ⟨⟨i0, mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hi0)⟩, fun a ha0 ha5 => ⟨?_, ?_⟩⟩
  · have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
    calc (∑ i : Fin 5, ((ζ^a)^i.val * x i)^5) = ∑ i : Fin 5, x i ^ 5 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, pow_right_comm (ζ ^ a) i.val 5, pow_right_comm ζ a 5, h5, one_pow,
            one_pow, one_mul]
      _ = 0 := hsum
  · rintro ⟨c, hc⟩
    have hcop : Nat.Coprime a 5 := by
      interval_cases a <;> decide
    have hprim : IsPrimitiveRoot (ζ ^ a) 5 := hζ.pow_of_coprime a hcop
    have hc0 : c = (ζ^a)^i0.val := (mul_right_cancel₀ hi0 (hc i0)).symm
    have hsupp : ∀ i, i ≠ i0 → x i = 0 := by
      intro i hi
      by_contra hxi
      have h1 := hc i
      rw [hc0] at h1
      have heq := mul_right_cancel₀ hxi h1
      exact hi (Fin.ext (hprim.pow_inj i.isLt i0.isLt heq))
    apply hi0
    have hs : ∑ i : Fin 5, x i ^ 5 = x i0 ^ 5 := by
      rw [Finset.sum_eq_single i0]
      · intro b _ hb
        rw [hsupp b hb]
        norm_num
      · intro h
        exact absurd (Finset.mem_univ i0) h
    rw [hs] at hsum
    exact pow_eq_zero_iff (by norm_num) |>.mp hsum

theorem U_zero (k : Type) [Field k] [NeZero (5 : k)] (U V : Type) [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] [Subsingleton V] (pull : U →ₗ[k] V)
    (tr : V →ₗ[k] U) (htr : ∀ u, tr (pull u) = (5:k) • u) (u : U) : u = 0 := by
  have h := htr u
  have hpu : pull u = 0 := Subsingleton.elim _ _
  rw [hpu, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (NeZero.ne _)

theorem witt_torsion_free (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (C : Type) [AddCommGroup C] [Module (WittVector p k) C]
    (hp : ∀ x : C, (p : WittVector p k) • x = 0 → x = 0) :
    ∀ r : WittVector p k, r ≠ 0 → ∀ x : C, r • x = 0 → x = 0 := by
  intro r hr x hx
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul r hr
  have hu : IsUnit b := WittVector.isUnit_of_coeff_zero_ne_zero b hb
  have hpow : ∀ n : ℕ, ∀ y : C, ((p : WittVector p k) ^ n) • y = 0 → y = 0 := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa using hy
    | succ n ih =>
      intro y hy
      apply ih
      apply hp
      rw [← mul_smul, ← pow_succ']
      exact hy
  have h1 : b • x = 0 := hpow m _ (by rw [← mul_smul]; exact hx)
  obtain ⟨u, rfl⟩ := hu
  have h2 := congrArg (fun y => ((u⁻¹ : (WittVector p k)ˣ) : WittVector p k) • y) h1
  simpa [smul_smul] using h2

theorem zmod5_nsmul (z : ZMod 5) : (5:ℕ) • z = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem padic5_tf (y : @PadicInt 5 ⟨by decide⟩) (hy : (5:ℕ) • y = 0) : y = 0 := by
  rw [nsmul_eq_mul] at hy
  rcases mul_eq_zero.mp hy with h | h
  · exact absurd h (Nat.cast_ne_zero.mpr (by norm_num))
  · exact h

theorem hom_zero (f : ZMod 5 →+ (@PadicInt 5 ⟨by decide⟩)) : f = 0 := by
  refine AddMonoidHom.ext fun z => ?_
  rw [AddMonoidHom.zero_apply]
  apply padic5_tf
  rw [← map_nsmul, zmod5_nsmul, map_zero]

theorem ext_part (E : Type) [AddCommGroup E]
    (red : (ZMod 5 →+ (@PadicInt 5 ⟨by decide⟩)) →+ (ZMod 5 →+ ZMod 5))
    (β : (ZMod 5 →+ ZMod 5) →+ E) (hred : Function.Exact red β) :
    ∃ e : E, e ≠ 0 ∧ (5:ℕ) • e = 0 := by
  have hinj : ∀ g, β g = 0 → g = 0 := by
    intro g hg
    obtain ⟨f, rfl⟩ := (hred g).mp hg
    rw [hom_zero f, map_zero]
  have h5 : (5:ℕ) • AddMonoidHom.id (ZMod 5) = 0 := by
    refine AddMonoidHom.ext fun z => ?_
    rw [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
    exact zmod5_nsmul z
  refine ⟨β (AddMonoidHom.id (ZMod 5)), ?_, ?_⟩
  · intro h
    have h1 := DFunLike.congr_fun (hinj _ h) 1
    rw [AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at h1
    exact absurd h1 (by decide)
  · rw [← map_nsmul, h5, map_zero]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p _ k _ _ _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨ζ, hζ⟩ := Sol.prim_root k
    exact ⟨ζ, hζ, fun x hx => Sol.fermat_check k ζ hζ x hx⟩
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β htr hδ hred _
    refine ⟨Sol.witt_torsion_free p k C ?_, Sol.ext_part E red β hred⟩
    intro x hx
    obtain ⟨u, rfl⟩ := (hδ x).mp hx
    rw [Sol.U_zero k U V pull tr htr u, map_zero]
