import OMAStatements.S_mo_48221
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt

namespace Sol

open OMA.S_mo_48221

/-! Part 1: the inclusion-exclusion stalk complex -/

/-- The sign `(-1)^(number of elements of J below j)`. -/
def sgnF {m : ℕ} (J : Finset (Fin m)) (j : Fin m) : ℤ := (-1 : ℤ) ^ (J.filter (· < j)).card

/-- The alternating coboundary on all functions `Finset (Fin m) → A`. -/
def Dco {m : ℕ} {A : Type} [AddCommGroup A] (F : Finset (Fin m) → A) (J : Finset (Fin m)) : A :=
  ∑ j ∈ J, sgnF J j • F (J.erase j)

/-- The cone contraction with apex `i0`. -/
def Hco {m : ℕ} {A : Type} [AddCommGroup A] (i0 : Fin m) (F : Finset (Fin m) → A)
    (I : Finset (Fin m)) : A :=
  if i0 ∈ I then 0 else F (insert i0 I)

theorem sgn_erase_lt {m : ℕ} (J : Finset (Fin m)) (j k : Fin m) (hk : k ∈ J) (hkj : k < j) :
    sgnF (J.erase j) k = sgnF J k ∧ sgnF (J.erase k) j = -sgnF J j := by
  constructor
  · unfold sgnF
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    intro h
    exact absurd (Finset.mem_filter.1 h).2 (not_lt.2 hkj.le)
  · unfold sgnF
    have hmem : k ∈ J.filter (· < j) := Finset.mem_filter.2 ⟨hk, hkj⟩
    rw [Finset.filter_erase, ← Finset.card_erase_add_one hmem, pow_succ]
    ring

theorem sgn_pair {m : ℕ} (J : Finset (Fin m)) (j k : Fin m) (hj : j ∈ J) (hk : k ∈ J)
    (hne : j ≠ k) :
    sgnF J j * sgnF (J.erase j) k + sgnF J k * sgnF (J.erase k) j = 0 := by
  rcases hne.lt_or_gt with h | h
  · obtain ⟨h1, h2⟩ := sgn_erase_lt J k j hj h
    rw [h1, h2]
    ring
  · obtain ⟨h1, h2⟩ := sgn_erase_lt J j k hk h
    rw [h1, h2]
    ring

theorem D_D {m : ℕ} {A : Type} [AddCommGroup A] (F : Finset (Fin m) → A) (J : Finset (Fin m)) :
    Dco (Dco F) J = 0 := by
  simp only [Dco]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution
    (fun (a : (_ : Fin m) × Fin m) _ => (⟨a.2, a.1⟩ : (_ : Fin m) × Fin m)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma] at h
    obtain ⟨hj, hk⟩ := h
    have hk' : k ∈ J := Finset.mem_of_mem_erase hk
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    show (sgnF J j * sgnF (J.erase j) k) • F ((J.erase j).erase k) +
      (sgnF J k * sgnF (J.erase k) j) • F ((J.erase k).erase j) = 0
    rw [Finset.erase_right_comm (s := J) (a := k) (b := j), ← add_smul,
      sgn_pair J j k hj hk' hne.symm, zero_smul]
  · rintro ⟨j, k⟩ h _ heq
    simp only [Finset.mem_sigma] at h
    exact Finset.ne_of_mem_erase h.2 (congrArg Sigma.fst heq)
  · rintro ⟨j, k⟩ h
    simp only [Finset.mem_sigma] at h ⊢
    exact ⟨Finset.mem_of_mem_erase h.2,
      Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase h.2).symm, h.1⟩⟩
  · rintro ⟨j, k⟩ _
    rfl

theorem sgn_eq_one_of_min {m : ℕ} (I : Finset (Fin m)) (i0 : Fin m)
    (hmin : ∀ i ∈ I, i0 ≤ i) : sgnF I i0 = 1 := by
  unfold sgnF
  have h : I.filter (· < i0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    exact not_lt.2 (hmin i hi)
  rw [h, Finset.card_empty, pow_zero]

theorem sgn_insert_min {m : ℕ} (I : Finset (Fin m)) (i0 j : Fin m) (hi0 : i0 ∉ I)
    (hlt : i0 < j) : sgnF (insert i0 I) j = -sgnF I j := by
  unfold sgnF
  have hnot : i0 ∉ I.filter (· < j) := fun h => hi0 (Finset.mem_filter.1 h).1
  rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

theorem D_H {m : ℕ} {A : Type} [AddCommGroup A] (i0 : Fin m) (F : Finset (Fin m) → A)
    (I : Finset (Fin m)) (hmin : ∀ i ∈ I, i0 ≤ i) :
    Dco (Hco i0 F) I + Hco i0 (Dco F) I = F I := by
  by_cases hi0 : i0 ∈ I
  · have h2 : Hco i0 (Dco F) I = 0 := if_pos hi0
    rw [h2, add_zero]
    unfold Dco
    rw [Finset.sum_eq_single i0]
    · rw [sgn_eq_one_of_min I i0 hmin, one_smul]
      have h3 : Hco i0 F (I.erase i0) = F (insert i0 (I.erase i0)) :=
        if_neg (Finset.notMem_erase i0 I)
      rw [h3, Finset.insert_erase hi0]
    · intro j _ hne
      have h3 : Hco i0 F (I.erase j) = 0 := if_pos (Finset.mem_erase.2 ⟨hne.symm, hi0⟩)
      rw [h3, smul_zero]
    · intro h
      exact absurd hi0 h
  · have h2 : Hco i0 (Dco F) I = Dco F (insert i0 I) := if_neg hi0
    rw [h2]
    unfold Dco
    rw [Finset.sum_insert hi0, Finset.erase_insert hi0]
    have hs : sgnF (insert i0 I) i0 = 1 := by
      apply sgn_eq_one_of_min
      intro i hi
      rcases Finset.mem_insert.1 hi with h | h
      · exact le_of_eq h.symm
      · exact hmin i h
    rw [hs, one_smul]
    have hterm : ∀ j ∈ I, sgnF (insert i0 I) j • F ((insert i0 I).erase j) =
        -(sgnF I j • Hco i0 F (I.erase j)) := by
      intro j hj
      have hne : i0 ≠ j := fun h => hi0 (by rw [h]; exact hj)
      have hlt : i0 < j := lt_of_le_of_ne (hmin j hj) hne
      have h3 : Hco i0 F (I.erase j) = F (insert i0 (I.erase j)) :=
        if_neg (fun h => hi0 (Finset.mem_of_mem_erase h))
      rw [sgn_insert_min I i0 j hi0 hlt, Finset.erase_insert_of_ne hne, neg_smul, h3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    abel

theorem stalkDiff_apply {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A]
    (x : X) (p : ℕ) (f : StalkIE S A x p) (F : Finset (Fin m) → A)
    (hF : ∀ (I : Finset (Fin m)) (h : I.card = p ∧ ∀ i ∈ I, x ∈ S i), f ⟨I, h⟩ = F I)
    (J : {I : Finset (Fin m) // I.card = p + 1 ∧ ∀ i ∈ I, x ∈ S i}) :
    stalkDiff S A x p f J = Dco F J.1 := by
  calc stalkDiff S A x p f J = ∑ j ∈ J.1.attach, sgnF J.1 j.1 • F (J.1.erase j.1) := by
        simp only [stalkDiff, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hF]
        rfl
    _ = Dco F J.1 := Finset.sum_attach J.1 (fun j => sgnF J.1 j • F (J.1.erase j))

/-- Extension by zero of a stalk cochain to all finsets. -/
noncomputable def extF {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A]
    (x : X) (p : ℕ) (f : StalkIE S A x p) (I : Finset (Fin m)) : A := by
  classical
  exact if h : I.card = p ∧ ∀ i ∈ I, x ∈ S i then f ⟨I, h⟩ else 0

theorem extF_spec {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A]
    (x : X) (p : ℕ) (f : StalkIE S A x p) (I : Finset (Fin m))
    (h : I.card = p ∧ ∀ i ∈ I, x ∈ S i) : f ⟨I, h⟩ = extF S x p f I := by
  unfold extF
  rw [dif_pos h]

theorem stalk_dd {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X)
    (p : ℕ) : (stalkDiff S A x (p + 1)).comp (stalkDiff S A x p) = 0 := by
  refine AddMonoidHom.ext (fun f => funext (fun J => ?_))
  show stalkDiff S A x (p + 1) (stalkDiff S A x p f) J = 0
  have hDF : ∀ (I : Finset (Fin m)) (h : I.card = p + 1 ∧ ∀ i ∈ I, x ∈ S i),
      stalkDiff S A x p f ⟨I, h⟩ = Dco (extF S x p f) I :=
    fun I h => stalkDiff_apply S x p f (extF S x p f)
      (fun I' h' => extF_spec S x p f I' h') ⟨I, h⟩
  rw [stalkDiff_apply S x (p + 1) (stalkDiff S A x p f) (Dco (extF S x p f)) hDF J, D_D]

theorem stalk_top {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X)
    (hx : x ∈ openComplement S) : (stalkDiff S A x 0).ker = ⊤ := by
  have hx' : ∀ i, x ∉ S i := hx
  rw [eq_top_iff]
  intro f _
  show stalkDiff S A x 0 f = 0
  funext J
  exfalso
  have hpos : 0 < J.1.card := by rw [J.2.1]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  exact hx' i (J.2.2 i hi)

theorem stalk_bot {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X)
    (hx : x ∉ openComplement S) : (stalkDiff S A x 0).ker = ⊥ := by
  obtain ⟨i, hi⟩ : ∃ i, x ∈ S i := by
    by_contra h
    push_neg at h
    exact hx h
  rw [eq_bot_iff]
  intro f hf
  have hf' : stalkDiff S A x 0 f = 0 := hf
  rw [AddSubgroup.mem_bot]
  have hsing : ({i} : Finset (Fin m)).card = 0 + 1 ∧ ∀ j ∈ ({i} : Finset (Fin m)), x ∈ S j :=
    ⟨by simp, by simp [hi]⟩
  have e := stalkDiff_apply S x 0 f (extF S x 0 f) (fun I h => extF_spec S x 0 f I h)
    ⟨{i}, hsing⟩
  rw [hf'] at e
  have e' : Dco (extF S x 0 f) {i} = 0 := e.symm
  unfold Dco at e'
  rw [Finset.sum_singleton, Finset.erase_singleton,
    sgn_eq_one_of_min {i} i (by simp), one_smul] at e'
  have hempty : (∅ : Finset (Fin m)).card = 0 ∧ ∀ j ∈ (∅ : Finset (Fin m)), x ∈ S j :=
    ⟨Finset.card_empty, by simp⟩
  rw [← extF_spec S x 0 f ∅ hempty] at e'
  funext I
  have hI : I = ⟨∅, hempty⟩ := Subtype.ext (Finset.card_eq_zero.1 I.2.1)
  rw [hI]
  exact e'

theorem stalk_exact {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X)
    (p : ℕ) : (stalkDiff S A x (p + 1)).ker = (stalkDiff S A x p).range := by
  apply le_antisymm
  · intro f hf
    have hf' : stalkDiff S A x (p + 1) f = 0 := hf
    by_cases hT : ∃ i, x ∈ S i
    · obtain ⟨i0, hi0, hmin⟩ : ∃ i0, x ∈ S i0 ∧ ∀ i, x ∈ S i → i0 ≤ i := by
        classical
        obtain ⟨i, hi⟩ := hT
        have hne : (Finset.univ.filter (fun i => x ∈ S i)).Nonempty :=
          ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
        exact ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2,
          fun j hj => Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
      refine AddMonoidHom.mem_range.2 ⟨fun I => Hco i0 (extF S x (p + 1) f) I.1, ?_⟩
      funext J
      rw [stalkDiff_apply S x p (fun I => Hco i0 (extF S x (p + 1) f) I.1)
        (Hco i0 (extF S x (p + 1) f)) (fun I h => rfl) J]
      have key := D_H i0 (extF S x (p + 1) f) J.1 (fun i hi => hmin i (J.2.2 i hi))
      have h2 : Hco i0 (Dco (extF S x (p + 1) f)) J.1 = 0 := by
        by_cases hJ : i0 ∈ J.1
        · exact if_pos hJ
        · have hcard : (insert i0 J.1).card = p + 1 + 1 := by
            rw [Finset.card_insert_of_notMem hJ, J.2.1]
          have hpts : ∀ i ∈ insert i0 J.1, x ∈ S i := by
            intro i hi
            rcases Finset.mem_insert.1 hi with h | h
            · rw [h]; exact hi0
            · exact J.2.2 i h
          have e := stalkDiff_apply S x (p + 1) f (extF S x (p + 1) f)
            (fun I h => extF_spec S x (p + 1) f I h) ⟨insert i0 J.1, hcard, hpts⟩
          rw [hf'] at e
          exact (if_neg hJ).trans e.symm
      rw [h2, add_zero, ← extF_spec S x (p + 1) f J.1 J.2] at key
      exact key
    · refine AddMonoidHom.mem_range.2 ⟨0, ?_⟩
      funext J
      exfalso
      have hpos : 0 < J.1.card := by rw [J.2.1]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
      exact hT ⟨i, J.2.2 i hi⟩
  · rintro f ⟨g, rfl⟩
    exact DFunLike.congr_fun (stalk_dd S x p) g

theorem part1 {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X) :
    (x ∈ openComplement S → (stalkDiff S A x 0).ker = ⊤) ∧
      (x ∉ openComplement S → (stalkDiff S A x 0).ker = ⊥) ∧
      (∀ p : ℕ, (stalkDiff S A x (p + 1)).comp (stalkDiff S A x p) = 0) ∧
      (∀ p : ℕ, (stalkDiff S A x (p + 1)).ker = (stalkDiff S A x p).range) :=
  ⟨stalk_top S x, stalk_bot S x, stalk_dd S x, stalk_exact S x⟩

/-! Part 2: the differential `d_2^{0,1}` -/

theorem d1_succ_mk (K : DoubleComplex) (p q : ℕ) (x : (K.dv p (q + 1)).ker) :
    d1 K p (q + 1) (QuotientAddGroup.mk x) =
      (QuotientAddGroup.mk (⟨K.dh p (q + 1) x.1,
        by rw [AddMonoidHom.mem_ker, K.comm, x.2, map_zero]⟩ : (K.dv (p + 1) (q + 1)).ker) :
        E1 K (p + 1) (q + 1)) := rfl

theorem rel_exists (K : DoubleComplex) (α : E2 K 0 1) : ∃ β, IsD2Image K α β := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective α.1
  have hα : d1 K 0 1 (QuotientAddGroup.mk x) = 0 := by
    rw [hx]
    exact α.2
  have hα' := (d1_succ_mk K 0 0 x).symm.trans hα
  obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1
    (AddSubgroup.mem_comap.1 ((QuotientAddGroup.eq_zero_iff _).1 hα'))
  exact ⟨_, x, y, hy, hx, rfl⟩

theorem rel_unique (K : DoubleComplex) (α : E2 K 0 1) (β β' : E2 K 2 0)
    (h : IsD2Image K α β) (h' : IsD2Image K α β') : β = β' := by
  obtain ⟨x, y, hy, hx, rfl⟩ := h
  obtain ⟨x', y', hy', hx', rfl⟩ := h'
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1
    (AddSubgroup.mem_comap.1 (QuotientAddGroup.eq.1 (hx.trans hx'.symm)))
  have hz' : K.dv 0 0 z = -x.1 + x'.1 := hz
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_comap.2 (AddMonoidHom.mem_range.2
    ⟨⟨y' - y - K.dh 0 0 z, ?_⟩, ?_⟩))
  · show K.dv 1 0 (y' - y - K.dh 0 0 z) = 0
    have hc : K.dv 1 0 (K.dh 0 0 z) = K.dh 0 1 (K.dv 0 0 z) := K.comm 0 0 z
    rw [map_sub, map_sub, hy, hy', hc, hz', map_add, map_neg]
    abel
  · apply Subtype.ext
    show K.dh 1 0 (y' - y - K.dh 0 0 z) = -K.dh 1 0 y + K.dh 1 0 y'
    have hc : K.dh 1 0 (K.dh 0 0 z) = 0 := K.dh_comp 0 0 z
    rw [map_sub, map_sub, hc]
    abel

theorem rel_add (K : DoubleComplex) (α α' : E2 K 0 1) (β β' : E2 K 2 0)
    (h : IsD2Image K α β) (h' : IsD2Image K α' β') : IsD2Image K (α + α') (β + β') := by
  obtain ⟨x, y, hy, hx, rfl⟩ := h
  obtain ⟨x', y', hy', hx', rfl⟩ := h'
  refine ⟨x + x', y + y', ?_, ?_, ?_⟩
  · show K.dv 1 0 (y + y') = K.dh 0 1 (x.1 + x'.1)
    rw [map_add, map_add, hy, hy']
  · show (QuotientAddGroup.mk (x + x') : E1 K 0 1) = α.1 + α'.1
    rw [← hx, ← hx']
    all_goals exact QuotientAddGroup.mk_add _ x x'
  · refine (QuotientAddGroup.mk_add _ _ _).symm.trans (congrArg QuotientAddGroup.mk ?_)
    apply Subtype.ext
    apply Subtype.ext
    exact (map_add (K.dh 1 0) y y').symm

/-- The differential `d_2^{0,1}`, defined through the zigzag relation. -/
noncomputable def dTwo (K : DoubleComplex) : E2 K 0 1 →+ E2 K 2 0 :=
  AddMonoidHom.mk' (fun α => Classical.choose (rel_exists K α)) (fun α α' =>
    rel_unique K (α + α') _ _ (Classical.choose_spec (rel_exists K (α + α')))
      (rel_add K α α' _ _ (Classical.choose_spec (rel_exists K α))
        (Classical.choose_spec (rel_exists K α'))))

theorem dTwo_spec (K : DoubleComplex) (α : E2 K 0 1) : IsD2Image K α (dTwo K α) :=
  Classical.choose_spec (rel_exists K α)

theorem part2 (K : DoubleComplex) :
    ∃! d2 : E2 K 0 1 →+ E2 K 2 0, ∀ α : E2 K 0 1, IsD2Image K α (d2 α) :=
  ⟨dTwo K, dTwo_spec K, fun d hd =>
    AddMonoidHom.ext (fun α => rel_unique K α _ _ (hd α) (dTwo_spec K α))⟩

/-! Part 3: the torus -/

abbrev PP := (Fin 4 → ℤ) × (Fin 4 → ℤ)

theorem v_ext {F G : Fin 4 → ℤ} (h0 : F 0 = G 0) (h1 : F 1 = G 1) (h2 : F 2 = G 2)
    (h3 : F 3 = G 3) : F = G := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem fin0_eq (z : Fin 0 → ℤ) : z = 0 := funext (fun i => Fin.elim0 i)

theorem subsing_of {G : Type} [Zero G] (h : ∀ e : G, e = 0) : Subsingleton G :=
  ⟨fun a b => (h a).trans (h b).symm⟩

theorem ne_bij {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (h1 : Function.Injective φ) (h2 : Function.Surjective φ) : Nonempty (G ≃+ H) :=
  ⟨AddEquiv.ofBijective φ ⟨h1, h2⟩⟩

theorem E1_succ_zero (K : DoubleComplex) (p q : ℕ) (h : ∀ z : K.obj p (q + 1), z = 0)
    (e : E1 K p (q + 1)) : e = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective e
  have ht : t = 0 := Subtype.ext (h t.1)
  subst ht
  rfl

theorem E1_zero_zero (K : DoubleComplex) (p : ℕ) (h : ∀ z : K.obj p 0, z = 0)
    (e : E1 K p 0) : e = 0 :=
  Subtype.ext (h e.1)

theorem E2_succ_zero (K : DoubleComplex) (p q : ℕ) (h : ∀ e : E1 K (p + 1) q, e = 0)
    (e : E2 K (p + 1) q) : e = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective e
  have ht : t = 0 := Subtype.ext (h t.1)
  subst ht
  rfl

theorem dv01_c0 (c : PP) : torusDv01 c 0 = c.1 1 - c.2 1 := rfl
theorem dv01_c1 (c : PP) : torusDv01 c 1 = c.2 3 - c.1 3 := rfl
theorem dv01_c2 (c : PP) :
    torusDv01 c 2 = c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0 := rfl
theorem dv01_c3 (c : PP) :
    torusDv01 c 3 = c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2 := rfl

theorem dv10_a0 (y : PP) : (torusDv10 y).1 0 = y.1 1 - y.1 0 := rfl
theorem dv10_a1 (y : PP) : (torusDv10 y).1 1 = y.1 2 - y.1 1 := rfl
theorem dv10_a2 (y : PP) : (torusDv10 y).1 2 = y.1 3 - y.1 2 := rfl
theorem dv10_a3 (y : PP) : (torusDv10 y).1 3 = y.1 0 - y.1 3 := rfl
theorem dv10_b0 (y : PP) : (torusDv10 y).2 0 = y.2 1 - y.2 0 := rfl
theorem dv10_b1 (y : PP) : (torusDv10 y).2 1 = y.2 2 - y.2 1 := rfl
theorem dv10_b2 (y : PP) : (torusDv10 y).2 2 = y.2 3 - y.2 2 := rfl
theorem dv10_b3 (y : PP) : (torusDv10 y).2 3 = y.2 0 - y.2 3 := rfl

theorem dh10_apply (y : PP) (i : Fin 4) : torusDh10 y i = y.2 i - y.1 i := rfl

theorem dv01_zero (c : PP) (h : torusDv01 c = 0) :
    c.1 1 - c.2 1 = 0 ∧ c.2 3 - c.1 3 = 0 ∧
      c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0 = 0 ∧
      c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2 = 0 :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

theorem dv10_zero (y : PP) (h : torusDv10 y = 0) :
    y.1 1 - y.1 0 = 0 ∧ y.1 2 - y.1 1 = 0 ∧ y.1 3 - y.1 2 = 0 ∧ y.1 0 - y.1 3 = 0 ∧
      y.2 1 - y.2 0 = 0 ∧ y.2 2 - y.2 1 = 0 ∧ y.2 3 - y.2 2 = 0 ∧ y.2 0 - y.2 3 = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨congrFun h1 0, congrFun h1 1, congrFun h1 2, congrFun h1 3,
    congrFun h2 0, congrFun h2 1, congrFun h2 2, congrFun h2 3⟩

theorem dv10_const (s t : ℤ) : torusDv10 ((fun _ => s, fun _ => t) : PP) = 0 :=
  Prod.ext (funext fun _ => sub_self s) (funext fun _ => sub_self t)

theorem orient (c : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : ∑ k : Fin 4, torusDv01 c k = 0 := by
  rw [Fin.sum_univ_four, dv01_c0, dv01_c1, dv01_c2, dv01_c3]
  ring

/-- Sum of the four entries. -/
def sumv (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

/-- A vector supported at `0`. -/
def e0v (s : ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => s
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

theorem e0v_0 (s : ℤ) : e0v s 0 = s := rfl
theorem e0v_1 (s : ℤ) : e0v s 1 = 0 := rfl
theorem e0v_2 (s : ℤ) : e0v s 2 = 0 := rfl
theorem e0v_3 (s : ℤ) : e0v s 3 = 0 := rfl

/-- A primitive of a sum-zero cochain on the circle. -/
def prim (h : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => h 0
  | ⟨2, _⟩ => h 0 + h 1
  | ⟨3, _⟩ => h 0 + h 1 + h 2

theorem prim_0 (h : Fin 4 → ℤ) : prim h 0 = 0 := rfl
theorem prim_1 (h : Fin 4 → ℤ) : prim h 1 = h 0 := rfl
theorem prim_2 (h : Fin 4 → ℤ) : prim h 2 = h 0 + h 1 := rfl
theorem prim_3 (h : Fin 4 → ℤ) : prim h 3 = h 0 + h 1 + h 2 := rfl

def g1 (n : ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => n
  | ⟨2, _⟩ => n
  | ⟨3, _⟩ => n

def g2 (n : ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => n

theorem g1_0 (n : ℤ) : g1 n 0 = 0 := rfl
theorem g1_1 (n : ℤ) : g1 n 1 = n := rfl
theorem g1_2 (n : ℤ) : g1 n 2 = n := rfl
theorem g1_3 (n : ℤ) : g1 n 3 = n := rfl
theorem g2_0 (n : ℤ) : g2 n 0 = 0 := rfl
theorem g2_1 (n : ℤ) : g2 n 1 = 0 := rfl
theorem g2_2 (n : ℤ) : g2 n 2 = 0 := rfl
theorem g2_3 (n : ℤ) : g2 n 3 = n := rfl

def cA (F : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => F 0 + F 2
  | ⟨1, _⟩ => F 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

def cB (F : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => F 1

theorem cA_0 (F : Fin 4 → ℤ) : cA F 0 = F 0 + F 2 := rfl
theorem cA_1 (F : Fin 4 → ℤ) : cA F 1 = F 0 := rfl
theorem cA_2 (F : Fin 4 → ℤ) : cA F 2 = 0 := rfl
theorem cA_3 (F : Fin 4 → ℤ) : cA F 3 = 0 := rfl
theorem cB_0 (F : Fin 4 → ℤ) : cB F 0 = 0 := rfl
theorem cB_1 (F : Fin 4 → ℤ) : cB F 1 = 0 := rfl
theorem cB_2 (F : Fin 4 → ℤ) : cB F 2 = 0 := rfl
theorem cB_3 (F : Fin 4 → ℤ) : cB F 3 = F 1 := rfl

theorem cn_cocycle (n : ℤ) : torusDv01 (torusDv10 ((g1 n, g2 n) : PP)) = 0 := by
  apply v_ext <;>
    simp only [dv01_c0, dv01_c1, dv01_c2, dv01_c3, dv10_a0, dv10_a1, dv10_a2, dv10_a3,
      dv10_b0, dv10_b1, dv10_b2, dv10_b3, g1_0, g1_1, g1_2, g1_3, g2_0, g2_1, g2_2, g2_3,
      Pi.zero_apply] <;> omega

theorem es_cocycle (s : ℤ) : torusDv01 ((e0v s, e0v s) : PP) = 0 := by
  apply v_ext <;>
    simp only [dv01_c0, dv01_c1, dv01_c2, dv01_c3, e0v_0, e0v_1, e0v_2, e0v_3,
      Pi.zero_apply] <;> omega

theorem dv01_cAB (F : Fin 4 → ℤ) (hs : sumv F = 0) : torusDv01 ((cA F, cB F) : PP) = F := by
  unfold sumv at hs
  apply v_ext <;>
    simp only [dv01_c0, dv01_c1, dv01_c2, dv01_c3, cA_0, cA_1, cA_2, cA_3, cB_0, cB_1, cB_2,
      cB_3] <;> omega

theorem w_key (c : PP) (hw : sumv c.1 - sumv c.2 = 0) :
    torusDv10 ((prim (c.1 - e0v (sumv c.1)), prim (c.2 - e0v (sumv c.1))) : PP) =
      -((e0v (sumv c.1), e0v (sumv c.1)) : PP) + c := by
  unfold sumv at hw ⊢
  refine Prod.ext (v_ext ?_ ?_ ?_ ?_) (v_ext ?_ ?_ ?_ ?_) <;>
    simp only [dv10_a0, dv10_a1, dv10_a2, dv10_a3, dv10_b0, dv10_b1, dv10_b2, dv10_b3,
      prim_0, prim_1, prim_2, prim_3, e0v_0, e0v_1, e0v_2, e0v_3, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega

/-! `E_2^{0,0}` and `E_2^{1,0}` -/

theorem sub00 : Subsingleton (E2 torusDC 0 0) := by
  refine subsing_of (fun a => ?_)
  have h0 : d1 torusDC 0 0 a.1 = 0 := a.2
  have h1 : (((a.1.1 : Fin 4 → ℤ), (a.1.1 : Fin 4 → ℤ)) : PP) = 0 := congrArg Subtype.val h0
  have h2 : (a.1.1 : Fin 4 → ℤ) = 0 := congrArg Prod.fst h1
  apply Subtype.ext
  apply Subtype.ext
  exact h2

theorem sub10 : Subsingleton (E2 torusDC 1 0) := by
  refine subsing_of (fun q => ?_)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hv : torusDv10 (a.1.1 : PP) = 0 := a.1.2
  have ha2 : d1 torusDC 1 0 a.1 = 0 := a.2
  have hh : (a.1.1 : PP).2 - (a.1.1 : PP).1 = 0 := congrArg Subtype.val ha2
  have hc : (a.1.1 : PP).2 = (a.1.1 : PP).1 := sub_eq_zero.1 hh
  refine (QuotientAddGroup.eq_zero_iff a).2 (AddSubgroup.mem_comap.2 (AddMonoidHom.mem_range.2
    ⟨⟨(a.1.1 : PP).1, ?_⟩, ?_⟩))
  · show torusDv00 (a.1.1 : PP).1 = 0
    exact congrArg (fun z : PP => (z.1, z.1)) hv
  · apply Subtype.ext
    show ((a.1.1 : PP).1, (a.1.1 : PP).1) = (a.1.1 : PP)
    exact Prod.ext rfl hc.symm

/-! `E_2^{2,0}` -/

noncomputable def L3 : (Fin 4 → ℤ) →+ (Fin 3 → ℤ) :=
  AddMonoidHom.mk' (fun f i => f i.succ - f 0) (fun a b => by
    funext i
    simp only [Pi.add_apply]
    ring)

theorem L3_apply (f : Fin 4 → ℤ) (i : Fin 3) : L3 f i = f i.succ - f 0 := rfl
theorem L3_0 (f : Fin 4 → ℤ) : L3 f 0 = f 1 - f 0 := rfl
theorem L3_1 (f : Fin 4 → ℤ) : L3 f 1 = f 2 - f 0 := rfl
theorem L3_2 (f : Fin 4 → ℤ) : L3 f 2 = f 3 - f 0 := rfl

theorem v3_ext {F G : Fin 3 → ℤ} (h0 : F 0 = G 0) (h1 : F 1 = G 1) (h2 : F 2 = G 2) :
    F = G := by
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

theorem L3_dh10_zero (y : PP) (hv : torusDv10 y = 0) : L3 (torusDh10 y) = 0 := by
  obtain ⟨e0, e1, e2, e3, f0, f1, f2, f3⟩ := dv10_zero _ hv
  apply v3_ext <;> simp only [L3_0, L3_1, L3_2, dh10_apply, Pi.zero_apply] <;> omega

noncomputable def psi20 : (d1 torusDC 2 0).ker →+ (Fin 3 → ℤ) :=
  AddMonoidHom.mk' (fun a => L3 (a.1.1 : Fin 4 → ℤ)) (fun a b => map_add L3 a.1.1 b.1.1)

noncomputable def phi20 : E2 torusDC 2 0 →+ (Fin 3 → ℤ) :=
  QuotientAddGroup.lift ((d1 torusDC 1 0).range.comap (d1 torusDC 2 0).ker.subtype) psi20 (by
    intro a ha
    obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_comap.1 ha)
    have hb' : torusDh10 (b.1 : PP) = (a.1.1 : Fin 4 → ℤ) := congrArg Subtype.val hb
    have hv : torusDv10 (b.1 : PP) = 0 := b.2
    show L3 (a.1.1 : Fin 4 → ℤ) = 0
    rw [← hb']
    exact L3_dh10_zero b.1 hv)

theorem phi20_inj : Function.Injective phi20 := by
  refine (injective_iff_map_eq_zero phi20).2 (fun q hq => ?_)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  have ha : L3 (a.1.1 : Fin 4 → ℤ) = 0 := hq
  have h0 : (a.1.1 : Fin 4 → ℤ) 1 - (a.1.1 : Fin 4 → ℤ) 0 = 0 := congrFun ha 0
  have h1 : (a.1.1 : Fin 4 → ℤ) 2 - (a.1.1 : Fin 4 → ℤ) 0 = 0 := congrFun ha 1
  have h2 : (a.1.1 : Fin 4 → ℤ) 3 - (a.1.1 : Fin 4 → ℤ) 0 = 0 := congrFun ha 2
  refine (QuotientAddGroup.eq_zero_iff a).2 (AddSubgroup.mem_comap.2 (AddMonoidHom.mem_range.2
    ⟨⟨((fun _ => 0, fun _ => (a.1.1 : Fin 4 → ℤ) 0) : PP), dv10_const _ _⟩, ?_⟩))
  apply Subtype.ext
  show torusDh10 ((fun _ => 0, fun _ => (a.1.1 : Fin 4 → ℤ) 0) : PP) = (a.1.1 : Fin 4 → ℤ)
  apply v_ext <;> simp only [dh10_apply] <;> omega

theorem phi20_surj : Function.Surjective phi20 := by
  intro v
  refine ⟨QuotientAddGroup.mk ⟨⟨(Fin.cons (0 : ℤ) v : Fin 4 → ℤ), fin0_eq _⟩,
    E1_zero_zero torusDC 3 (fun z => fin0_eq z) _⟩, ?_⟩
  funext i
  show (Fin.cons (0 : ℤ) v : Fin 4 → ℤ) i.succ - (Fin.cons (0 : ℤ) v : Fin 4 → ℤ) 0 = v i
  rw [Fin.cons_succ, Fin.cons_zero, sub_zero]

/-! `E_2^{0,1}` -/

noncomputable def uP : PP →+ ℤ :=
  AddMonoidHom.mk' (fun c : PP => c.1 0 - c.2 0) (fun a b => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring)

noncomputable def u1 : (torusDC.dv 0 1).ker →+ ℤ :=
  AddMonoidHom.mk' (fun x => uP (x.1 : PP)) (fun a b => map_add uP a.1 b.1)

noncomputable def uE1 : E1 torusDC 0 1 →+ ℤ :=
  QuotientAddGroup.lift ((torusDC.dv 0 0).range.comap (torusDC.dv 0 1).ker.subtype) u1 (by
    intro x hx
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_comap.1 hx)
    have hz' : torusDv00 (z : Fin 4 → ℤ) = (x.1 : PP) := hz
    show (x.1 : PP).1 0 - (x.1 : PP).2 0 = 0
    rw [← hz']
    exact sub_self _)

noncomputable def u2 : E2 torusDC 0 1 →+ ℤ := uE1.comp (d1 torusDC 0 1).ker.subtype

theorem u2_inj : Function.Injective u2 := by
  refine (injective_iff_map_eq_zero u2).2 (fun α hα => ?_)
  obtain ⟨α1, hα1⟩ := α
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective α1
  have hu : (x.1 : PP).1 0 - (x.1 : PP).2 0 = 0 := hα
  have hd : d1 torusDC 0 1 (QuotientAddGroup.mk x) = 0 := hα1
  have hd' := (d1_succ_mk torusDC 0 0 x).symm.trans hd
  obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1
    (AddSubgroup.mem_comap.1 ((QuotientAddGroup.eq_zero_iff _).1 hd'))
  have hy' : torusDv10 (y : PP) = (x.1 : PP) := hy
  have hc : torusDv01 (x.1 : PP) = 0 := x.2
  obtain ⟨F0, F1, F2, -⟩ := dv01_zero _ hc
  have hab : (x.1 : PP).2 = (x.1 : PP).1 := v_ext (by omega) (by omega) (by omega) (by omega)
  apply Subtype.ext
  show (QuotientAddGroup.mk x : E1 torusDC 0 1) = 0
  refine (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.mem_comap.2
    (AddMonoidHom.mem_range.2 ⟨(y : PP).1, ?_⟩))
  have e1 : (torusDv10 (y : PP)).1 = (x.1 : PP).1 := congrArg Prod.fst hy'
  have e2 : (torusDv10 (y : PP)).1 = (x.1 : PP).2 := e1.trans hab.symm
  exact Prod.ext e1 e2

theorem u2_surj : Function.Surjective u2 := by
  intro n
  refine ⟨⟨QuotientAddGroup.mk
    (⟨torusDv10 ((g1 n, g2 n) : PP), cn_cocycle n⟩ : (torusDC.dv 0 1).ker), ?_⟩, ?_⟩
  · exact (d1_succ_mk torusDC 0 0 ⟨torusDv10 ((g1 n, g2 n) : PP), cn_cocycle n⟩).trans
      ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_comap.2
        (AddMonoidHom.mem_range.2 ⟨((g1 n, g2 n) : PP), rfl⟩)))
  · show (torusDv10 ((g1 n, g2 n) : PP)).1 0 - (torusDv10 ((g1 n, g2 n) : PP)).2 0 = n
    simp only [dv10_a0, dv10_b0, g1_0, g1_1, g2_0, g2_1]
    omega

/-! `E_2^{1,1}` -/

noncomputable def wP : PP →+ ℤ :=
  AddMonoidHom.mk' (fun c : PP => sumv c.1 - sumv c.2) (fun a b => by
    simp only [sumv, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring)

theorem wP_apply (c : PP) : wP c = sumv c.1 - sumv c.2 := rfl

theorem wP_dv10 (y : PP) : wP (torusDv10 y) = 0 := by
  rw [wP_apply]
  unfold sumv
  simp only [dv10_a0, dv10_a1, dv10_a2, dv10_a3, dv10_b0, dv10_b1, dv10_b2, dv10_b3]
  ring

theorem wP_cocycle (c : PP) (hc : torusDv01 c = 0) : wP c = 0 := by
  obtain ⟨F0, F1, F2, -⟩ := dv01_zero _ hc
  rw [wP_apply]
  unfold sumv
  omega

noncomputable def w1 : (torusDC.dv 1 1).ker →+ ℤ :=
  AddMonoidHom.mk' (fun x => wP (x.1 : PP)) (fun a b => map_add wP a.1 b.1)

noncomputable def wE1 : E1 torusDC 1 1 →+ ℤ :=
  QuotientAddGroup.lift ((torusDC.dv 1 0).range.comap (torusDC.dv 1 1).ker.subtype) w1 (by
    intro x hx
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_comap.1 hx)
    have hy' : torusDv10 (y : PP) = (x.1 : PP) := hy
    show wP (x.1 : PP) = 0
    rw [← hy']
    exact wP_dv10 y)

noncomputable def w2 : E2 torusDC 1 1 →+ ℤ :=
  QuotientAddGroup.lift ((d1 torusDC 0 1).range.comap (d1 torusDC 1 1).ker.subtype)
    (wE1.comp (d1 torusDC 1 1).ker.subtype) (by
    intro a ha
    obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_comap.1 ha)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
    have hb' : d1 torusDC 0 1 (QuotientAddGroup.mk x) = a.1 := hb
    have hc : torusDv01 (x.1 : PP) = 0 := x.2
    show wE1 a.1 = 0
    rw [← hb']
    exact wP_cocycle x.1 hc)

theorem w2_inj : Function.Injective w2 := by
  refine (injective_iff_map_eq_zero w2).2 (fun q hq => ?_)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨a1, ha1⟩ := a
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a1
  have hw : wP (c.1 : PP) = 0 := hq
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_comap.2 (AddMonoidHom.mem_range.2
    ⟨QuotientAddGroup.mk ⟨((e0v (sumv (c.1 : PP).1), e0v (sumv (c.1 : PP).1)) : PP),
      es_cocycle _⟩, ?_⟩))
  refine (d1_succ_mk torusDC 0 0 _).trans ?_
  show _ = (QuotientAddGroup.mk c : E1 torusDC 1 1)
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_comap.2 (AddMonoidHom.mem_range.2
    ⟨((prim ((c.1 : PP).1 - e0v (sumv (c.1 : PP).1)),
      prim ((c.1 : PP).2 - e0v (sumv (c.1 : PP).1))) : PP), ?_⟩))
  exact w_key (c.1 : PP) hw

theorem w2_surj : Function.Surjective w2 := by
  intro n
  refine ⟨QuotientAddGroup.mk ⟨QuotientAddGroup.mk ⟨((e0v n, 0) : PP), fin0_eq _⟩,
    E1_succ_zero torusDC 2 0 (fun z => fin0_eq z) _⟩, ?_⟩
  show wP ((e0v n, 0) : PP) = n
  rw [wP_apply]
  unfold sumv
  simp only [e0v_0, e0v_1, e0v_2, e0v_3, Pi.zero_apply]
  omega

/-! `E_2^{0,2}` -/

noncomputable def sigP : (Fin 4 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' sumv (fun a b => by
    simp only [sumv, Pi.add_apply]
    ring)

theorem sigP_apply (F : Fin 4 → ℤ) : sigP F = F 0 + F 1 + F 2 + F 3 := rfl

theorem sigP_dv01 (c : PP) : sigP (torusDv01 c) = 0 := by
  rw [sigP_apply, dv01_c0, dv01_c1, dv01_c2, dv01_c3]
  ring

noncomputable def sig1 : (torusDC.dv 0 2).ker →+ ℤ :=
  AddMonoidHom.mk' (fun z => sigP (z.1 : Fin 4 → ℤ)) (fun a b => map_add sigP a.1 b.1)

noncomputable def sigE1 : E1 torusDC 0 2 →+ ℤ :=
  QuotientAddGroup.lift ((torusDC.dv 0 1).range.comap (torusDC.dv 0 2).ker.subtype) sig1 (by
    intro z hz
    obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_comap.1 hz)
    have hc' : torusDv01 (c : PP) = (z.1 : Fin 4 → ℤ) := hc
    show sigP (z.1 : Fin 4 → ℤ) = 0
    rw [← hc']
    exact sigP_dv01 c)

noncomputable def sig2 : E2 torusDC 0 2 →+ ℤ := sigE1.comp (d1 torusDC 0 2).ker.subtype

theorem sig2_inj : Function.Injective sig2 := by
  refine (injective_iff_map_eq_zero sig2).2 (fun α hα => ?_)
  obtain ⟨α1, hα1⟩ := α
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective α1
  have hs : sumv (z.1 : Fin 4 → ℤ) = 0 := hα
  apply Subtype.ext
  show (QuotientAddGroup.mk z : E1 torusDC 0 2) = 0
  exact (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_comap.2
    (AddMonoidHom.mem_range.2 ⟨((cA (z.1 : Fin 4 → ℤ), cB (z.1 : Fin 4 → ℤ)) : PP),
      dv01_cAB _ hs⟩))

theorem sig2_surj : Function.Surjective sig2 := by
  intro n
  refine ⟨⟨QuotientAddGroup.mk ⟨(e0v n : Fin 4 → ℤ), fin0_eq _⟩,
    E1_succ_zero torusDC 1 1 (fun z => fin0_eq z) _⟩, ?_⟩
  show sigP (e0v n) = n
  rw [sigP_apply, e0v_0, e0v_1, e0v_2, e0v_3]
  omega

/-! The trivial entries -/

theorem sub21 : Subsingleton (E2 torusDC 2 1) :=
  subsing_of (E2_succ_zero torusDC 1 1 (E1_succ_zero torusDC 2 0 (fun z => fin0_eq z)))

theorem sub12 : Subsingleton (E2 torusDC 1 2) :=
  subsing_of (E2_succ_zero torusDC 0 2 (E1_succ_zero torusDC 1 1 (fun z => fin0_eq z)))

theorem sub22 : Subsingleton (E2 torusDC 2 2) :=
  subsing_of (E2_succ_zero torusDC 1 2 (E1_succ_zero torusDC 2 1 (fun z => fin0_eq z)))

/-! The differential on the torus -/

theorem d2_phi (α : E2 torusDC 0 1) (β : E2 torusDC 2 0) (h : IsD2Image torusDC α β) :
    phi20 β 0 = -(u2 α) := by
  obtain ⟨x, y, hy, hx, rfl⟩ := h
  have hu : u2 α = (x.1 : PP).1 0 - (x.1 : PP).2 0 := (congrArg uE1 hx).symm
  have hy' : torusDv10 (y : PP) = (x.1 : PP) := hy
  have e0 : (y : PP).1 1 - (y : PP).1 0 = (x.1 : PP).1 0 :=
    congrFun (congrArg Prod.fst hy') 0
  have f0 : (y : PP).2 1 - (y : PP).2 0 = (x.1 : PP).2 0 :=
    congrFun (congrArg Prod.snd hy') 0
  rw [hu]
  show ((y : PP).2 1 - (y : PP).1 1) - ((y : PP).2 0 - (y : PP).1 0) =
    -((x.1 : PP).1 0 - (x.1 : PP).2 0)
  omega

theorem dTwo_inj : Function.Injective (dTwo torusDC) := by
  intro a b hab
  have ha := d2_phi a _ (dTwo_spec torusDC a)
  have hb := d2_phi b _ (dTwo_spec torusDC b)
  rw [hab] at ha
  apply u2_inj
  exact neg_inj.1 (ha.symm.trans hb)

theorem dTwo_ne : ∃ α : E2 torusDC 0 1, dTwo torusDC α ≠ 0 := by
  obtain ⟨α, hα⟩ := u2_surj 1
  refine ⟨α, fun h => ?_⟩
  have key := d2_phi α _ (dTwo_spec torusDC α)
  rw [h, hα, map_zero] at key
  simp at key

theorem part3 :
    (∀ c : (Fin 4 → ℤ) × (Fin 4 → ℤ), ∑ k : Fin 4, torusDv01 c k = 0) ∧
      Subsingleton (E2 torusDC 0 0) ∧
      Subsingleton (E2 torusDC 1 0) ∧
      Nonempty (E2 torusDC 2 0 ≃+ (Fin 3 → ℤ)) ∧
      Nonempty (E2 torusDC 0 1 ≃+ ℤ) ∧
      Nonempty (E2 torusDC 1 1 ≃+ ℤ) ∧
      Subsingleton (E2 torusDC 2 1) ∧
      Nonempty (E2 torusDC 0 2 ≃+ ℤ) ∧
      Subsingleton (E2 torusDC 1 2) ∧
      Subsingleton (E2 torusDC 2 2) ∧
      (∃ d2 : E2 torusDC 0 1 →+ E2 torusDC 2 0,
        (∀ α : E2 torusDC 0 1, IsD2Image torusDC α (d2 α)) ∧
        Function.Injective d2 ∧
        ∃ α : E2 torusDC 0 1, d2 α ≠ 0) :=
  ⟨orient, sub00, sub10, ne_bij phi20 phi20_inj phi20_surj, ne_bij u2 u2_inj u2_surj,
    ne_bij w2 w2_inj w2_surj, sub21, ne_bij sig2 sig2_inj sig2_surj, sub12, sub22,
    ⟨dTwo torusDC, dTwo_spec torusDC, dTwo_inj, dTwo_ne⟩⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_48221.main := by
  refine ⟨?_, fun K => Sol.part2 K, Sol.part3⟩
  intro X m S A inst x
  exact Sol.part1 S x
