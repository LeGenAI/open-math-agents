import OMAStatements.S_mo_500513

namespace Sol

open Topology OMA.S_mo_500513

theorem nu_zero_eq_nu_one : nu 0 = nu 1 := by
  simp [nu]

theorem exists_shift_iff (t : Y) (p : Ambient) :
    (∃ a, shift a (graph t) = p) ↔ nu (t : ℂ) = p.1 := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha]
    rfl
  · intro h
    refine ⟨p.2 - (t : ℂ), ?_⟩
    have h2 : (t : ℂ) + (p.2 - (t : ℂ)) = p.2 := by ring
    exact Prod.ext h h2

theorem nu_inj (t t' : Y) (h : nu (t : ℂ) = nu (t' : ℂ)) : t = t' := by
  have h1 : (t : ℂ) * ((t : ℂ) - 1) = (t' : ℂ) * ((t' : ℂ) - 1) := congrArg Prod.fst h
  have h2 : (t : ℂ) * ((t : ℂ) * ((t : ℂ) - 1)) = (t' : ℂ) * ((t' : ℂ) * ((t' : ℂ) - 1)) :=
    congrArg Prod.snd h
  have ht : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.2 t.2
  have ht' : (t' : ℂ) - 1 ≠ 0 := sub_ne_zero.2 t'.2
  apply Subtype.ext
  by_cases hx : (t : ℂ) * ((t : ℂ) - 1) = 0
  · have h0 : (t : ℂ) = 0 := by
      rcases mul_eq_zero.1 hx with h | h
      · exact h
      · exact absurd h ht
    have hx' : (t' : ℂ) * ((t' : ℂ) - 1) = 0 := by rw [← h1]; exact hx
    have h0' : (t' : ℂ) = 0 := by
      rcases mul_eq_zero.1 hx' with h | h
      · exact h
      · exact absurd h ht'
    rw [h0, h0']
  · rw [← h1] at h2
    exact mul_right_cancel₀ hx h2

theorem conj2 (p : Ambient) (hp : p.1 ∈ Set.range nu) :
    ∃! t : Y, ∃ a, shift a (graph t) = p := by
  obtain ⟨t0, ht0⟩ := hp
  have hex : ∃ t : Y, nu (t : ℂ) = p.1 := by
    by_cases h1 : t0 = 1
    · refine ⟨⟨0, zero_ne_one⟩, ?_⟩
      rw [← ht0, h1]
      exact nu_zero_eq_nu_one
    · exact ⟨⟨t0, h1⟩, ht0⟩
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, (exists_shift_iff t p).2 ht, ?_⟩
  intro t' ht'
  exact nu_inj t' t (((exists_shift_iff t' p).1 ht').trans ht.symm)

theorem saturation_eq (Z : Set Y) :
    saturation Z = {p | p.1 ∈ (fun t : Y => nu (t : ℂ)) '' Z} := by
  ext p
  constructor
  · rintro ⟨t, htZ, hta⟩
    exact ⟨t, htZ, (exists_shift_iff t p).1 hta⟩
  · rintro ⟨t, htZ, ht⟩
    exact ⟨t, htZ, (exists_shift_iff t p).2 ht⟩

theorem image_univ_eq_range : (fun t : Y => nu (t : ℂ)) '' Set.univ = Set.range nu := by
  ext x
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨(t : ℂ), rfl⟩
  · rintro ⟨t0, rfl⟩
    by_cases h1 : t0 = 1
    · refine ⟨⟨0, zero_ne_one⟩, Set.mem_univ _, ?_⟩
      rw [h1]
      exact nu_zero_eq_nu_one
    · exact ⟨⟨t0, h1⟩, Set.mem_univ _, rfl⟩

theorem conj3 (Z : Set Y) (hZ : Z.Finite ∨ Z = Set.univ) :
    (∃ T : Set (ℂ × ℂ), T.Finite ∧ saturation Z = {p | p.1 ∈ T}) ∨
      saturation Z = {p | p.1 ∈ Set.range nu} := by
  rw [saturation_eq]
  rcases hZ with hZ | hZ
  · exact Or.inl ⟨(fun t : Y => nu (t : ℂ)) '' Z, hZ.image _, rfl⟩
  · right
    rw [hZ, image_univ_eq_range]

theorem conj4 : ∃ g, sections 1 Set.univ g ∧ g ≠ 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · unfold sections
    refine ⟨fun t _ => Filter.Eventually.of_forall (fun s => rfl), fun _ => ?_⟩
    simp
  · intro h
    have := congrFun h 0
    simp at this

theorem conj5 (g : ℂ → ℂ) (hg : sections (-1) Set.univ g) : g = 0 := by
  unfold sections at hg
  obtain ⟨h1, h2⟩ := hg
  have hlc : IsLocallyConstant g :=
    (IsLocallyConstant.iff_eventually_eq g).2 (fun x => h1 x (Set.mem_univ x))
  have hc : ∀ x, g x = g 0 := fun x => hlc.apply_eq_of_preconnectedSpace x 0
  have h10 := h2 (Set.mem_univ 0)
  rw [hc 1] at h10
  have h00 : g 0 = 0 := by linear_combination h10 / 2
  funext x
  rw [hc x, h00]
  rfl

theorem along_iff (ε : ℂ) (W : Set Y) (f : Y → ℂ) :
    along ε W f ↔ ∀ t ∈ W, ∃ c : ℂ, ∀ᶠ s in 𝓝 t, f s = c := by
  unfold along sections
  constructor
  · intro h t ht
    obtain ⟨U, -, -, htU, g, ⟨hg1, -⟩, hfg⟩ := h t ht
    refine ⟨g (t : ℂ), ?_⟩
    have h3 : ∀ᶠ s : Y in 𝓝 t, g (s : ℂ) = g (t : ℂ) :=
      (continuous_subtype_val.tendsto t).eventually (hg1 (t : ℂ) htU)
    filter_upwards [hfg, h3] with s hs1 hs2
    rw [hs1, hs2]
  · intro h t ht
    obtain ⟨c, hc⟩ := h t ht
    have ht1 : (t : ℂ) ≠ 1 := t.2
    by_cases h0 : (t : ℂ) = 0
    · have hU : IsOpen {s : ℂ | s.re ≠ 1 / 2} :=
        isOpen_ne_fun Complex.continuous_re continuous_const
      have hm0 : (0 : ℂ) ∈ {s : ℂ | s.re ≠ 1 / 2} := by
        show (0 : ℂ).re ≠ 1 / 2
        norm_num
      have hm1 : (1 : ℂ) ∈ {s : ℂ | s.re ≠ 1 / 2} := by
        show (1 : ℂ).re ≠ 1 / 2
        norm_num
      refine ⟨{s : ℂ | s.re ≠ 1 / 2}, hU, iff_of_true hm0 hm1, ?_,
        fun s => if s.re < 1 / 2 then c else ε * c, ⟨?_, ?_⟩, ?_⟩
      · rw [h0]
        exact hm0
      · intro t' ht'
        have ht'' : t'.re ≠ 1 / 2 := ht'
        by_cases hlt : t'.re < 1 / 2
        · have hev : ∀ᶠ s in 𝓝 t', s.re < 1 / 2 :=
            (Complex.continuous_re.tendsto t').eventually (gt_mem_nhds hlt)
          filter_upwards [hev] with s hs
          show (if s.re < 1 / 2 then c else ε * c) = (if t'.re < 1 / 2 then c else ε * c)
          rw [if_pos hs, if_pos hlt]
        · have hgt : 1 / 2 < t'.re := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm ht'')
          have hev : ∀ᶠ s in 𝓝 t', 1 / 2 < s.re :=
            (Complex.continuous_re.tendsto t').eventually (lt_mem_nhds hgt)
          filter_upwards [hev] with s hs
          have hs' : ¬ s.re < 1 / 2 := not_lt.2 hs.le
          show (if s.re < 1 / 2 then c else ε * c) = (if t'.re < 1 / 2 then c else ε * c)
          rw [if_neg hs', if_neg hlt]
      · intro _
        norm_num
      · have hlt0 : (t : ℂ).re < 1 / 2 := by
          rw [h0]
          norm_num
        have hev : ∀ᶠ s : Y in 𝓝 t, (s : ℂ).re < 1 / 2 :=
          ((Complex.continuous_re.comp continuous_subtype_val).tendsto t).eventually
            (gt_mem_nhds hlt0)
        filter_upwards [hc, hev] with s hs1 hs2
        rw [hs1]
        show c = (if (s : ℂ).re < 1 / 2 then c else ε * c)
        rw [if_pos hs2]
    · have hU : IsOpen ({0, 1} : Set ℂ)ᶜ :=
        ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
      have hn0 : (0 : ℂ) ∉ ({0, 1} : Set ℂ)ᶜ := by simp
      have hn1 : (1 : ℂ) ∉ ({0, 1} : Set ℂ)ᶜ := by simp
      refine ⟨({0, 1} : Set ℂ)ᶜ, hU, iff_of_false hn0 hn1, ?_, fun _ => c, ⟨?_, ?_⟩, hc⟩
      · simp [h0, ht1]
      · intro t' _
        exact Filter.Eventually.of_forall (fun s => rfl)
      · intro h
        exact absurd h hn0

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  refine ⟨?_, Sol.conj2, Sol.conj3, Sol.conj4, Sol.conj5, ?_⟩
  · intro p a h
    have h2 : p.2 + a = p.2 := congrArg Prod.snd h
    linear_combination h2
  · intro W _ f
    rw [Sol.along_iff, Sol.along_iff]
