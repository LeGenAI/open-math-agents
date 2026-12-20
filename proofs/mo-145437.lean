import OMAStatements.S_mo_145437

open IsLocalRing Filter Topology

namespace Sol

open OMA.S_mo_145437

/-- An exact cover by finitely many left translates gives a cover at every level. -/
theorem eb_of_cover {A G J : Type} [CommRing A] [IsLocalRing A] [Group G]
    (x : G → J → A) (H : Subgroup G) (I : Type)
    (hr : ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val) :
    EventuallyBounded x H I := by
  unfold EventuallyBounded Covers
  intro N
  refine ⟨N, le_rfl, ?_⟩
  obtain ⟨r, hr⟩ := hr
  refine ⟨r, fun g => ?_⟩
  obtain ⟨i, h, hg⟩ := hr g
  refine ⟨i, h, fun j => ?_⟩
  rw [← hg, sub_self]
  exact Submodule.zero_mem _

/-- Covers at a cofinal set of levels give an exact cover (ultrafilter limit argument). -/
theorem cover_of_eb {A G J : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (x : G → J → A) (hx : Function.Injective x) (hc : ∀ j, Continuous (fun g => x g j))
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (I : Type) [Finite I]
    (heb : EventuallyBounded x H I) :
    ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val := by
  classical
  unfold EventuallyBounded at heb
  have hI : Nonempty I := by
    obtain ⟨n, -, hn⟩ := heb 0
    unfold Covers at hn
    obtain ⟨r, hr⟩ := hn
    obtain ⟨i, -⟩ := hr 1
    exact ⟨i⟩
  have hfreq : ∃ᶠ n in atTop, Covers x H I n := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hcov⟩ := heb N
    exact ⟨n, hn, hcov⟩
  haveI : NeBot (atTop ⊓ 𝓟 {n | Covers x H I n}) := Filter.frequently_iff_neBot.mp hfreq
  let F : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n | Covers x H I n})
  have hFle : (F : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | Covers x H I n} := Ultrafilter.of_le _
  have hFtop : (F : Filter ℕ) ≤ atTop := hFle.trans inf_le_left
  have hFS : {n | Covers x H I n} ∈ (F : Filter ℕ) :=
    hFle (mem_inf_of_right (mem_principal_self _))
  have hRex : ∀ n : ℕ, ∃ r : I → G, Covers x H I n →
      ∀ g, ∃ i : I, ∃ h : H, ∀ j, x g j - x (r i * h.val) j ∈ (maximalIdeal A) ^ n := by
    intro n
    by_cases hn : Covers x H I n
    · have hn' := hn
      unfold Covers at hn'
      obtain ⟨r, hr⟩ := hn'
      exact ⟨r, fun _ => hr⟩
    · exact ⟨fun _ => 1, fun h => absurd h hn⟩
  choose R hR using hRex
  obtain ⟨r0, -, hr0⟩ := (isCompact_univ (X := I → G)).ultrafilter_le_nhds (F.map R)
    (by rw [principal_univ]; exact le_top)
  have hR0 : Tendsto R (F : Filter ℕ) (𝓝 r0) := hr0
  refine ⟨r0, fun g => ?_⟩
  have hgex : ∀ n : ℕ, ∃ i : I, ∃ h : H, Covers x H I n →
      ∀ j, x g j - x (R n i * h.val) j ∈ (maximalIdeal A) ^ n := by
    intro n
    by_cases hn : Covers x H I n
    · obtain ⟨i, h, hih⟩ := hR n hn g
      exact ⟨i, h, fun _ => hih⟩
    · exact ⟨Classical.arbitrary I, 1, fun h => absurd h hn⟩
  choose ii hh hih using hgex
  obtain ⟨i0, hi0⟩ := Ultrafilter.eq_pure_of_finite (F.map ii)
  have hiF : {n | ii n = i0} ∈ (F : Filter ℕ) := by
    have h1 : ({i0} : Set I) ∈ F.map ii := by
      rw [hi0]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 h1
  obtain ⟨h0, hh0mem, hh0⟩ := hH.isCompact.ultrafilter_le_nhds
    (F.map (fun n => (hh n : G)))
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (Filter.univ_mem' fun n => (hh n).2)))
  have hH0 : Tendsto (fun n => (hh n : G)) (F : Filter ℕ) (𝓝 h0) := hh0
  refine ⟨i0, ⟨h0, hh0mem⟩, ?_⟩
  apply hx
  funext j
  have T : Tendsto (fun n => R n i0 * (hh n : G)) (F : Filter ℕ) (𝓝 (r0 i0 * h0)) :=
    (((continuous_apply i0).tendsto r0).comp hR0).mul hH0
  have T2 : Tendsto (fun n => x g j - x (R n i0 * (hh n : G)) j) (F : Filter ℕ)
      (𝓝 (x g j - x (r0 i0 * h0) j)) :=
    tendsto_const_nhds.sub (((hc j).tendsto _).comp T)
  have hall : ∀ N : ℕ, x g j - x (r0 i0 * h0) j ∈ (maximalIdeal A) ^ N := by
    intro N
    have hclosed : IsClosed (((maximalIdeal A) ^ N : Ideal A) : Set A) :=
      IsNoetherianRing.isClosed_ideal _
    refine hclosed.mem_of_tendsto T2 ?_
    have hN : {n : ℕ | N ≤ n} ∈ (F : Filter ℕ) := hFtop (mem_atTop N)
    filter_upwards [hN, hiF, hFS] with n hn hin hcov
    have := hih n hcov j
    rw [hin] at this
    exact Ideal.pow_le_pow_right hn this
  have hmem : x g j - x (r0 i0 * h0) j ∈ (⨅ N : ℕ, (maximalIdeal A) ^ N) :=
    Submodule.mem_iInf _ |>.2 hall
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    (maximalIdeal.isMaximal A).ne_top] at hmem
  rw [Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- A closed subgroup with finitely many left cosets covering the group is open. -/
theorem isOpen_of_cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (I : Type) [Finite I]
    (hr : ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val) :
    IsOpen (H : Set G) := by
  obtain ⟨r, hr⟩ := hr
  haveI : Finite (G ⧸ H) := by
    refine Finite.of_surjective (fun i => (r i : G ⧸ H)) (fun q => ?_)
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨i, h, hg⟩ := hr g
      refine ⟨i, ?_⟩
      show (QuotientGroup.mk (r i) : G ⧸ H) = QuotientGroup.mk g
      rw [QuotientGroup.eq, hg]
      simp
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient (H := H)
  exact H.isOpen_of_isClosed_of_finiteIndex hH

/-- An open subgroup of a compact group has a finite system of left coset representatives. -/
theorem cover_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ I : Type, Finite I ∧ ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val := by
  haveI : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  refine ⟨G ⧸ H, inferInstance, fun q => q.out, fun g => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨QuotientGroup.mk g, h⁻¹, ?_⟩
  show g = (QuotientGroup.mk g : G ⧸ H).out * (h⁻¹ : H).val
  rw [hh]
  simp

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_145437.main := by
  intro A G J _ _ _ _ _ _ _ _ _ _ _ x hx hc H hH
  refine ⟨fun I _ => ⟨fun heb => Sol.cover_of_eb x hx hc H hH I heb,
    Sol.eb_of_cover x H I⟩, ⟨fun hopen => ?_, fun hex => ?_⟩⟩
  · obtain ⟨I, hI, hr⟩ := Sol.cover_of_isOpen H hopen
    exact ⟨I, hI, Sol.eb_of_cover x H I hr⟩
  · obtain ⟨I, hI, heb⟩ := hex
    haveI := hI
    exact Sol.isOpen_of_cover H hH I (Sol.cover_of_eb x hx hc H hH I heb)
