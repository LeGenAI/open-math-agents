import OMAStatements.S_mo_164065

namespace NoetherianAwayGlueProof

open OMA.S_mo_164065

private lemma mem_map_away_exists_pow_mul {A : Type*} [CommRing A] (f : A) (J : Ideal A)
    {z : Localization.Away f}
    (hz : z ∈ Ideal.map (algebraMap A (Localization.Away f)) J) :
    ∃ (n : ℕ) (a : A), a ∈ J ∧
      z * algebraMap A (Localization.Away f) f ^ n = algebraMap A (Localization.Away f) a := by
  let K : Ideal (Localization.Away f) :=
    { carrier := {w | ∃ (n : ℕ) (a : A), a ∈ J ∧
        w * algebraMap A (Localization.Away f) f ^ n = algebraMap A (Localization.Away f) a}
      zero_mem' := ⟨0, 0, Ideal.zero_mem J, by simp only [zero_mul, map_zero]⟩
      add_mem' := fun {w₁ w₂} hw₁ hw₂ => by
        obtain ⟨n₁, a₁, ha₁, hw₁⟩ := hw₁
        obtain ⟨n₂, a₂, ha₂, hw₂⟩ := hw₂
        refine ⟨n₁ + n₂, f ^ n₂ * a₁ + f ^ n₁ * a₂,
          Ideal.add_mem J (Ideal.mul_mem_left J (f ^ n₂) ha₁) (Ideal.mul_mem_left J (f ^ n₁) ha₂),
          ?_⟩
        have h₁ :
            w₁ * (algebraMap A (Localization.Away f) f ^ n₁ *
              algebraMap A (Localization.Away f) f ^ n₂) =
            algebraMap A (Localization.Away f) f ^ n₂ *
              algebraMap A (Localization.Away f) a₁ := by
          rw [← mul_assoc, hw₁, mul_comm]
        have h₂ :
            w₂ * (algebraMap A (Localization.Away f) f ^ n₁ *
              algebraMap A (Localization.Away f) f ^ n₂) =
            algebraMap A (Localization.Away f) f ^ n₁ *
              algebraMap A (Localization.Away f) a₂ := by
          rw [mul_comm (algebraMap A (Localization.Away f) f ^ n₁)
            (algebraMap A (Localization.Away f) f ^ n₂), ← mul_assoc, hw₂, mul_comm]
        rw [pow_add, add_mul, map_add, map_mul, map_mul, map_pow, map_pow, h₁, h₂]
      smul_mem' := fun r {w} hw => by
        obtain ⟨n, a, ha, hw⟩ := hw
        obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj f r
        refine ⟨k + n, b * a, Ideal.mul_mem_left J b ha, ?_⟩
        rw [smul_eq_mul, pow_add, map_mul, mul_mul_mul_comm, hb, hw] }
  have hle : Ideal.map (algebraMap A (Localization.Away f)) J ≤ K := by
    rw [Ideal.map, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨0, a, SetLike.mem_coe.mp ha, ?_⟩
    simp only [pow_zero, mul_one]
  exact hle hz

private lemma exists_pow_mul_mem_of_algebraMap_mem_map_away {A : Type*} [CommRing A] (f : A)
    (J : Ideal A) {x : A}
    (hx : algebraMap A (Localization.Away f) x ∈
      Ideal.map (algebraMap A (Localization.Away f)) J) :
    ∃ m : ℕ, f ^ m * x ∈ J := by
  obtain ⟨n, a, ha, h⟩ := mem_map_away_exists_pow_mul f J hx
  rw [← map_pow, ← map_mul] at h
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq f h
  refine ⟨k + n, ?_⟩
  have hmul : f ^ (k + n) * x = f ^ k * a := by
    calc
      f ^ (k + n) * x = f ^ k * (x * f ^ n) := by
        rw [pow_add, mul_assoc, mul_comm (f ^ n) x]
      _ = f ^ k * a := hk
  rw [hmul]
  exact Ideal.mul_mem_left J (f ^ k) ha

private lemma ideal_le_of_map_away_le {A : Type*} [CommRing A] {s : Finset A}
    (hs : Ideal.span (s : Set A) = ⊤) {I J : Ideal A}
    (h : ∀ f ∈ s,
      Ideal.map (algebraMap A (Localization.Away f)) I ≤
      Ideal.map (algebraMap A (Localization.Away f)) J) :
    I ≤ J := by
  intro x hx
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem J (s : Set A) hs x ?_
  rintro ⟨f, hf⟩
  have hmap : algebraMap A (Localization.Away f) x ∈
      Ideal.map (algebraMap A (Localization.Away f)) J :=
    h f (Finset.mem_coe.mp hf) (Ideal.mem_map_of_mem (algebraMap A (Localization.Away f)) hx)
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_algebraMap_mem_map_away f J hmap
  refine ⟨m, ?_⟩
  rw [smul_eq_mul]
  exact hm

theorem main_proof :
    ∀ (A : Type) [CommRing A] (s : Finset A),
      Ideal.span (s : Set A) = ⊤ →
      (∀ f ∈ s, IsNoetherianRing (Localization.Away f)) →
      IsNoetherianRing A := by
  intro A _ s hs hNoeth
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro I
  have hstab : ∀ f : { x : A // x ∈ s },
      ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
        Ideal.map (algebraMap A (Localization.Away f.1)) (I n) =
        Ideal.map (algebraMap A (Localization.Away f.1)) (I m) := by
    intro f
    let chain : ℕ →o Submodule (Localization.Away f.1) (Localization.Away f.1) :=
      ⟨fun n => Ideal.map (algebraMap A (Localization.Away f.1)) (I n),
        fun _ _ h => Ideal.map_mono (I.monotone h)⟩
    have hf : IsNoetherianRing (Localization.Away f.1) := hNoeth f.1 f.2
    exact monotone_stabilizes_iff_noetherian.mpr (isNoetherianRing_iff.mp hf) chain
  let N : { x : A // x ∈ s } → ℕ := fun f => Classical.choose (hstab f)
  have hN : ∀ (f : { x : A // x ∈ s }) (m : ℕ), N f ≤ m →
      Ideal.map (algebraMap A (Localization.Away f.1)) (I (N f)) =
      Ideal.map (algebraMap A (Localization.Away f.1)) (I m) :=
    fun f => Classical.choose_spec (hstab f)
  refine ⟨s.attach.sup N, fun m hm => le_antisymm (I.monotone hm) ?_⟩
  refine ideal_le_of_map_away_le hs fun f hf => ?_
  have hle : N ⟨f, hf⟩ ≤ s.attach.sup N :=
    Finset.le_sup (f := N) (s.mem_attach ⟨f, hf⟩)
  have h1 := hN ⟨f, hf⟩ (s.attach.sup N) hle
  have h2 := hN ⟨f, hf⟩ m (le_trans hle hm)
  exact le_of_eq (h2.symm.trans h1)

end NoetherianAwayGlueProof

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := NoetherianAwayGlueProof.main_proof
