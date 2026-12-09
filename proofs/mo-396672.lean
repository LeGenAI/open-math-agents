import OMAStatements.S_mo_396672

namespace JohnsonFiltrationProof

open OMA.S_mo_396672
open scoped commutatorElement

private abbrev γ (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

private theorem commutator_rotate_le {G : Type*} [Group G]
    {A B C N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₂ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have map_eq_bot_iff (H : Subgroup G) : H.map q = ⊥ ↔ H ≤ N := by
    change H.map (QuotientGroup.mk' N) = ⊥ ↔ H ≤ N
    rw [← le_bot_iff, Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have h₁' := (map_eq_bot_iff _).mpr h₁
  have h₂' := (map_eq_bot_iff _).mpr h₂
  simp only [Subgroup.map_commutator] at h₁' h₂'
  apply (map_eq_bot_iff _).mp
  simp only [Subgroup.map_commutator]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁' h₂'

private theorem series_commutator_le {G : Type*} [Group G] (i j : ℕ) :
    ⁅γ G i, γ G j⁆ ≤ γ G (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
      calc
        ⁅γ G i, γ G (j + 1)⁆ = ⁅⁅γ G j, (⊤ : Subgroup G)⁆, γ G i⁆ :=
          Subgroup.commutator_comm _ _
        _ ≤ γ G (i + j + 1 + 1) := by
          apply commutator_rotate_le
          · calc
              ⁅⁅(⊤ : Subgroup G), γ G i⁆, γ G j⁆ =
                  ⁅⁅γ G i, (⊤ : Subgroup G)⁆, γ G j⁆ := by
                rw [Subgroup.commutator_comm (⊤ : Subgroup G) (γ G i)]
              _ ≤ γ G ((i + 1) + j + 1) := ih (i + 1)
              _ = γ G (i + j + 1 + 1) := congrArg (γ G) (by omega)
          · change ⁅⁅γ G i, γ G j⁆, (⊤ : Subgroup G)⁆ ≤
                ⁅γ G (i + j + 1), (⊤ : Subgroup G)⁆
            exact Subgroup.commutator_mono (ih i) le_rfl
        _ = γ G (i + (j + 1) + 1) := congrArg (γ G) (by omega)

private theorem commute_mod {G : Type*} [Group G] {A B N : Subgroup G} [N.Normal]
    (h : ⁅A, B⁆ ≤ N) {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    Commute (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_commutatorElement (QuotientGroup.mk' N)]
  exact (QuotientGroup.eq_one_iff _).mpr (h (Subgroup.commutator_mem_commutator hx hy))

private theorem deviation {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {x y : G} (h : QuotientGroup.mk' N y = QuotientGroup.mk' N x) :
    ∃ d ∈ N, y = x * d := by
  obtain ⟨d, hd, hxd⟩ := (QuotientGroup.mk'_eq_mk' N).mp h.symm
  exact ⟨d, hd, hxd.symm⟩

private theorem agree_on_commutator {G : Type*} [Group G] {A B U V N : Subgroup G} [N.Normal]
    (e : MulAut G) (hA : ∀ x ∈ A, ∃ u ∈ U, e x = x * u)
    (hB : ∀ y ∈ B, ∃ v ∈ V, e y = y * v)
    (hU : ⁅U, (⊤ : Subgroup G)⁆ ≤ N) (hV : ⁅A, V⁆ ≤ N) :
    ∀ z ∈ ⁅A, B⁆, QuotientGroup.mk' N (e z) = QuotientGroup.mk' N z := by
  let q := QuotientGroup.mk' N
  let f := q.comp e.toMonoidHom
  have h : ⁅A, B⁆ ≤ f.eqLocus q := by
    refine Subgroup.commutator_le.mpr ?_
    intro x hx y hy
    obtain ⟨u, hu, hxu⟩ := hA x hx
    obtain ⟨v, hv, hyv⟩ := hB y hy
    have hu' : Commute (q u) (q y * q v) := by
      simpa only [map_mul] using commute_mod hU hu (Subgroup.mem_top (y * v))
    have hv' : Commute (q x) (q v) := commute_mod hV hx hv
    change q (e ⁅x, y⁆) = q ⁅x, y⁆
    simp only [map_commutatorElement, hxu, hyv, map_mul]
    rw [commutatorElement_mul_left_eq_conj_mul, hu'.commutator_eq, mul_one,
      mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
      hv'.commutator_eq, mul_one, mul_inv_cancel_right]
  intro z hz
  exact h hz

private theorem agrees_on_series {G M : Type*} [Group G] [Group M] (ρ : M →* MulAut G)
    {a : M} {k : ℕ} (ha : a ∈ J ρ k) (j : ℕ) :
    ∀ x ∈ γ G j, QuotientGroup.mk' (γ G (k + j)) (ρ a x) =
      QuotientGroup.mk' (γ G (k + j)) x := by
  have ha' : ∀ x : G, QuotientGroup.mk' (γ G k) (ρ a x) =
      QuotientGroup.mk' (γ G k) x := ha
  induction j with
  | zero => exact fun x _ => ha' x
  | succ j ih =>
      change ∀ x ∈ ⁅γ G j, (⊤ : Subgroup G)⁆,
        QuotientGroup.mk' (γ G (k + j + 1)) (ρ a x) =
          QuotientGroup.mk' (γ G (k + j + 1)) x
      have hjk : ⁅γ G j, γ G k⁆ ≤ γ G (k + j + 1) := by
        rw [Nat.add_comm k j]
        exact series_commutator_le j k
      exact agree_on_commutator (A := γ G j) (B := ⊤) (U := γ G (k + j))
        (V := γ G k) (N := γ G (k + j + 1)) (ρ a)
        (fun x hx => deviation (ih x hx)) (fun y _ => deviation (ha' y)) le_rfl hjk

private theorem johnson_commutator_le {G M : Type*} [Group G] [Group M] (ρ : M →* MulAut G)
    (k : ℕ) : ⁅J ρ k, J ρ 1⁆ ≤ J ρ (k + 1) := by
  refine Subgroup.commutator_le.mpr ?_
  intro a ha b hb
  let q := QuotientGroup.mk' (γ G (k + 1))
  have ha' : ∀ x : G, QuotientGroup.mk' (γ G k) (ρ a x) =
      QuotientGroup.mk' (γ G k) x := ha
  have hb' : ∀ x : G, QuotientGroup.mk' (γ G 1) (ρ b x) =
      QuotientGroup.mk' (γ G 1) x := hb
  have hab : ∀ x : G, q (ρ a (ρ b x)) = q (ρ b (ρ a x)) := by
    intro x
    obtain ⟨d, hd, had⟩ := deviation (ha' x)
    obtain ⟨c, hc, hbc⟩ := deviation (hb' x)
    have hca : q (ρ a c) = q c := agrees_on_series ρ ha 1 c hc
    have hdb : q (ρ b d) = q d := by
      have h (l : ℕ) (hl : 1 + k = l) :
          QuotientGroup.mk' (γ G l) (ρ b d) = QuotientGroup.mk' (γ G l) d := by
        subst l
        exact agrees_on_series ρ hb k d hd
      exact h (k + 1) (Nat.add_comm 1 k)
    have hdc : Commute (q d) (q c) :=
      commute_mod (A := γ G k) (B := ⊤) (N := γ G (k + 1))
        le_rfl hd (Subgroup.mem_top c)
    calc
      q (ρ a (ρ b x)) = q x * (q d * q c) := by
        rw [hbc, map_mul (ρ a), had, map_mul q, map_mul q, hca, mul_assoc]
      _ = q x * (q c * q d) := congrArg (fun y => q x * y) hdc.eq
      _ = q (ρ b (ρ a x)) := by
        rw [had, map_mul (ρ b), hbc, map_mul q, map_mul q, hdb, mul_assoc]
  have hab' (y : G) : q (ρ (a * b) y) = q (ρ (b * a) y) := by
    simpa only [map_mul ρ, MulAut.mul_apply] using hab y
  have hcomm : ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by
    simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
  change ∀ x : G, q (ρ ⁅a, b⁆ x) = q x
  intro x
  calc
    q (ρ ⁅a, b⁆ x) = q (ρ (a * b) (ρ ((b * a)⁻¹) x)) := by
      simp only [hcomm, map_mul ρ, MulAut.mul_apply]
    _ = q (ρ (b * a) (ρ ((b * a)⁻¹) x)) := hab' _
    _ = q x := by rw [map_inv ρ, MulAut.apply_inv_self]

theorem main_proof : ∀ (π M : Type) [Group π] [Group M] (ρ : M →* MulAut π) (n : ℕ),
    (J ρ 1).lowerCentralSeries n ≤ J ρ (n + 1) := by
  intro π M hπ hM ρ n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      change ⁅(J ρ 1).lowerCentralSeries n, J ρ 1⁆ ≤ J ρ ((n + 1) + 1)
      exact (Subgroup.commutator_mono ih le_rfl).trans (johnson_commutator_le ρ (n + 1))

end JohnsonFiltrationProof

theorem OMA.solution : type_of% @OMA.S_mo_396672.main := JohnsonFiltrationProof.main_proof
