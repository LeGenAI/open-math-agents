import OMAStatements.S_mo_247486

namespace CosetPoset

open OMA.S_mo_247486
open scoped Pointwise

/-! ### Chains in a ranked poset -/

section Ranked

variable {P : Type*} [PartialOrder P]

theorem mem_of_comparable {s : Set P} (hs : IsMaxChain (· ≤ ·) s) {z : P}
    (h : ∀ w ∈ s, w ≤ z ∨ z ≤ w) : z ∈ s := by
  have h1 : IsChain (· ≤ ·) (insert z s) := hs.1.insert fun w hw _ => (h w hw).symm
  have h2 := hs.2 h1 (Set.subset_insert z s)
  rw [h2]
  exact Set.mem_insert z s

theorem card_maxChain [Finite P] {ρ : P → ℕ} (hρ : StrictMono ρ) {lo hi : P} (hlo : ∀ x, lo ≤ x)
    (hhi : ∀ x, x ≤ hi) (h0 : ρ lo = 0) (h3 : ρ hi = 3)
    (hgap : ∀ x y, x < y → ρ x + 1 < ρ y → ∃ z, x < z ∧ z < y)
    {s : Set P} (hs : IsMaxChain (· ≤ ·) s) : Nat.card s = 4 := by
  have hle : ∀ x, ρ x ≤ 3 := fun x => h3 ▸ hρ.monotone (hhi x)
  have hlos : lo ∈ s := mem_of_comparable hs fun w _ => Or.inr (hlo w)
  have hhis : hi ∈ s := mem_of_comparable hs fun w _ => Or.inl (hhi w)
  have hcmp : ∀ x ∈ s, ∀ y ∈ s, ρ x ≤ ρ y → x ≤ y := fun x hx y hy hxy => by
    rcases hs.1.total hx hy with h | h
    · exact h
    · rcases h.lt_or_eq with h' | h'
      · exact absurd (hρ h') (not_lt.2 hxy)
      · exact h'.symm.le
  have hsurj : ∀ k ≤ 3, ∃ x ∈ s, ρ x = k := by
    intro k hk
    by_contra hcon
    push Not at hcon
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hcon lo hlos (by rw [h0, h])
    have hk3 : k < 3 := lt_of_le_of_ne hk fun h => hcon hi hhis (by rw [h3, h])
    obtain ⟨x, ⟨hxs, hxk⟩, hxm⟩ := Set.exists_max_image {x | x ∈ s ∧ ρ x < k} ρ (Set.toFinite _)
      ⟨lo, hlos, by rw [h0]; exact hk0⟩
    obtain ⟨y, ⟨hys, hyk⟩, hym⟩ := Set.exists_min_image {x | x ∈ s ∧ k < ρ x} ρ (Set.toFinite _)
      ⟨hi, hhis, by rw [h3]; exact hk3⟩
    have hxy : x < y := lt_of_le_of_ne (hcmp x hxs y hys (by omega)) fun h => by
      rw [h] at hxk; omega
    obtain ⟨z, hxz, hzy⟩ := hgap x y hxy (by omega)
    have hzs : z ∈ s := mem_of_comparable hs fun w hw => by
      rcases lt_or_gt_of_ne (hcon w hw) with h | h
      · exact Or.inl ((hcmp w hw x hxs (hxm w ⟨hw, h⟩)).trans hxz.le)
      · exact Or.inr (hzy.le.trans (hcmp y hys w hw (hym w ⟨hw, h⟩)))
    have h1 := hρ hxz
    have h2 := hρ hzy
    rcases lt_or_gt_of_ne (hcon z hzs) with h | h
    · exact absurd (hxm z ⟨hzs, h⟩) (not_le.2 h1)
    · exact absurd (hym z ⟨hzs, h⟩) (not_le.2 h2)
  let f : s → Fin 4 := fun x => ⟨ρ x, Nat.lt_succ_of_le (hle x)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h : ρ x = ρ y := congrArg Fin.val hxy
      exact Subtype.ext (le_antisymm (hcmp x x.2 y y.2 h.le) (hcmp y y.2 x x.2 h.ge))
    · intro k
      obtain ⟨x, hx, hxk⟩ := hsurj k (by omega)
      exact ⟨⟨x, hx⟩, Fin.ext hxk⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

end Ranked

/-! ### Low-degree homology of an order complex -/

section Homology

variable {Q : Type*} [PartialOrder Q]

/-- A vertex as a chain. -/
def pt (u : Q) : Fin 1 ↪o Q :=
  OrderEmbedding.ofStrictMono (fun _ => u) fun i j h => absurd h (by omega)

theorem eq_pt (c : Fin 1 ↪o Q) : c = pt (c 0) := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

/-- An edge as a chain. -/
def edge {u v : Q} (h : u < v) : Fin 2 ↪o Q :=
  OrderEmbedding.ofStrictMono ![u, v] (by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    exact h)

theorem exists_bounding_zero (u : Q) (z : OrderChains Q 0) :
    ∃ w : OrderChains Q 1, orderBoundary Q 0 w = z := by
  have hsub : ∀ c d : Fin 0 ↪o Q, c = d := fun c d => by
    ext i
    exact i.elim0
  let e : Fin 0 ↪o Q := (Fin.succAboveOrderEmb 0).trans (pt u)
  refine ⟨Finsupp.single (pt u) (z e), ?_⟩
  unfold orderBoundary
  rw [Finsupp.linearCombination_single, Fin.sum_univ_one]
  ext c
  rw [hsub c e]
  simp [e]

/-- Two vertices whose difference is a boundary. -/
def Conn (u v : Q) : Prop :=
  (Finsupp.single (pt u) 1 - Finsupp.single (pt v) 1 : OrderChains Q 1) ∈
    LinearMap.range (orderBoundary Q 1)

theorem Conn.refl (u : Q) : Conn u u := by
  unfold Conn
  rw [sub_self]
  exact zero_mem _

theorem Conn.symm {u v : Q} (h : Conn u v) : Conn v u := by
  unfold Conn at h ⊢
  rw [← neg_sub]
  exact neg_mem h

theorem Conn.trans {u v w : Q} (h : Conn u v) (h' : Conn v w) : Conn u w := by
  unfold Conn at h h' ⊢
  rw [← sub_add_sub_cancel _ (Finsupp.single (pt v) 1 : OrderChains Q 1)]
  exact add_mem h h'

theorem conn_of_le {u v : Q} (h : u ≤ v) : Conn v u := by
  rcases h.lt_or_eq with h | h
  · refine ⟨Finsupp.single (edge h) 1, ?_⟩
    unfold orderBoundary
    rw [Finsupp.linearCombination_single, Fin.sum_univ_two, one_smul]
    have h1 : (Fin.succAboveOrderEmb (0 : Fin 2)).trans (edge h) = pt v := by
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    have h2 : (Fin.succAboveOrderEmb (1 : Fin 2)).trans (edge h) = pt u := by
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [h1, h2]
    simp [sub_eq_add_neg]
  · rw [h]
    exact Conn.refl v

theorem exists_bounding_one (u : Q) (hconn : ∀ v : Q, Conn v u) (z : OrderChains Q 1)
    (hz : orderBoundary Q 0 z = 0) : ∃ w : OrderChains Q 2, orderBoundary Q 1 w = z := by
  have hsub : ∀ c d : Fin 0 ↪o Q, c = d := fun c d => by
    ext i
    exact i.elim0
  let e : Fin 0 ↪o Q := (Fin.succAboveOrderEmb 0).trans (pt u)
  have hsum : z.sum (fun _ a => a) = 0 := by
    have h1 := congrArg (fun w : OrderChains Q 0 => w e) hz
    unfold orderBoundary at h1
    rw [Finsupp.linearCombination_apply] at h1
    simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.smul_apply] at h1
    rw [Finsupp.sum, ← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h2 : (Finsupp.single ((Fin.succAboveOrderEmb (0 : Fin (0 + 1))).trans c)
        ((-1 : ℂ) ^ (0 : Fin (0 + 1)).val) : OrderChains Q 0) e = 1 := by
      rw [hsub ((Fin.succAboveOrderEmb (0 : Fin (0 + 1))).trans c) e, Finsupp.single_eq_same]
      simp
    rw [Fin.sum_univ_one]
    exact (mul_one (z c)).symm.trans (congrArg (z c * ·) h2.symm)
  have hz2 : z = z.sum fun c a =>
      a • (Finsupp.single c 1 - Finsupp.single (pt u) 1 : OrderChains Q 1) := by
    have h1 : (z.sum fun c a =>
        a • (Finsupp.single c 1 - Finsupp.single (pt u) 1 : OrderChains Q 1)) =
        (z.sum fun c a => Finsupp.single c a) -
          (z.sum fun _ a => a) • (Finsupp.single (pt u) 1 : OrderChains Q 1) := by
      simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [h1, hsum, zero_smul, sub_zero, Finsupp.sum_single]
  have hmem : z ∈ LinearMap.range (orderBoundary Q 1) := by
    rw [hz2]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    rw [eq_pt c]
    exact hconn (c 0)
  exact hmem

end Homology

/-! ### The Cohen–Macaulay property from a rank function -/

theorem cohenMacaulay_of_rank {P : Type*} [PartialOrder P] [Finite P] {ρ : P → ℕ}
    (hρ : StrictMono ρ) {lo hi : P} (hlo : ∀ x, lo ≤ x) (hhi : ∀ x, x ≤ hi) (h0 : ρ lo = 0)
    (h3 : ρ hi = 3) (hgap : ∀ x y, x < y → ρ x + 1 < ρ y → ∃ z, x < z ∧ z < y)
    (hconn : ∀ u v : Set.Ioo lo hi, Conn u v) : IsCohenMacaulay P := by
  refine ⟨⟨lo, hi, fun x => ⟨hlo x, hhi x⟩⟩,
    ⟨4, fun s hs => card_maxChain hρ hlo hhi h0 h3 hgap hs⟩, ?_⟩
  rintro x y hxy n ⟨c⟩ z hz
  have hy3 : ρ y ≤ 3 := h3 ▸ hρ.monotone (hhi y)
  match n, c, z, hz with
  | 0, c, z, _ => exact exists_bounding_zero (c 0) z
  | 1, c, z, hz =>
    have h1 : ρ x < ρ (c 0 : P) := hρ (c 0).2.1
    have h2 : ρ (c 0 : P) < ρ (c 1 : P) := hρ (c.strictMono (by decide : (0 : Fin 2) < 1))
    have h4 : ρ (c 1 : P) < ρ y := hρ (c 1).2.2
    have hx : x = lo := by
      rcases (hlo x).lt_or_eq with h | h
      · have := hρ h
        omega
      · exact h.symm
    have hy : y = hi := by
      rcases (hhi y).lt_or_eq with h | h
      · have := hρ h
        omega
      · exact h
    subst hx hy
    exact exists_bounding_one (c 0) (fun v => hconn v (c 0)) z hz
  | n + 2, c, z, _ =>
    exfalso
    have h1 : ρ x < ρ (c ⟨0, by omega⟩ : P) := hρ (c _).2.1
    have h2 : ρ (c ⟨0, by omega⟩ : P) < ρ (c ⟨1, by omega⟩ : P) :=
      hρ (c.strictMono (Fin.mk_lt_mk.2 (by omega)))
    have h4 : ρ (c ⟨1, by omega⟩ : P) < ρ (c ⟨2, by omega⟩ : P) :=
      hρ (c.strictMono (Fin.mk_lt_mk.2 (by omega)))
    have h5 : ρ (c ⟨2, by omega⟩ : P) < ρ y := hρ (c _).2.2
    omega

/-! ### Right cosets -/

section Cosets

variable {G : Type*} [Group G]

/-- The right coset `K g`. -/
def rc (K : Subgroup G) (g : G) : Set G := MulOpposite.op g • (K : Set G)

theorem mem_rc {K : Subgroup G} {g x : G} : x ∈ rc K g ↔ x * g⁻¹ ∈ K := mem_rightCoset_iff g

theorem self_mem_rc (K : Subgroup G) (g : G) : g ∈ rc K g := by
  rw [mem_rc, mul_inv_cancel]
  exact one_mem K

theorem rc_eq {K : Subgroup G} {g x : G} (h : x ∈ rc K g) : rc K g = rc K x := by
  rw [mem_rc] at h
  ext y
  rw [mem_rc, mem_rc]
  have h1 : y * x⁻¹ = y * g⁻¹ * (x * g⁻¹)⁻¹ := by group
  rw [h1]
  exact ⟨fun h2 => mul_mem h2 (inv_mem h), fun h2 => by
    have := mul_mem h2 h
    rwa [inv_mul_cancel_right] at this⟩

theorem rc_subset_iff {K L : Subgroup G} {g : G} : rc K g ⊆ rc L g ↔ K ≤ L := by
  constructor
  · intro h k hk
    have h1 : k * g ∈ rc K g := by rw [mem_rc, mul_inv_cancel_right]; exact hk
    have h2 := h h1
    rwa [mem_rc, mul_inv_cancel_right] at h2
  · intro h x hx
    rw [mem_rc] at hx ⊢
    exact h hx

theorem rc_injective {K L : Subgroup G} {g g' : G} (h : rc K g = rc L g') : K = L := by
  have h1 : rc L g' = rc L g := rc_eq (h ▸ self_mem_rc K g)
  rw [h1] at h
  exact le_antisymm (rc_subset_iff.1 h.subset) (rc_subset_iff.1 h.symm.subset)

variable {H : Subgroup G}

/-- The empty bottom element. -/
def lo : BoundedCosetPoset H := ⟨∅, Or.inl rfl⟩

/-- A coset as an element of the poset. -/
def co (K : Subgroup G) (hK : H ≤ K) (g : G) : BoundedCosetPoset H := ⟨rc K g, Or.inr ⟨K, hK, g, rfl⟩⟩

theorem cases_coset (x : BoundedCosetPoset H) : x = lo ∨ ∃ K hK g, x = co K hK g := by
  obtain ⟨s, rfl | ⟨K, hK, g, rfl⟩⟩ := x
  · exact Or.inl rfl
  · exact Or.inr ⟨K, hK, g, rfl⟩

theorem lo_le (x : BoundedCosetPoset H) : lo ≤ x := Set.empty_subset x.1

theorem co_ne_lo {K : Subgroup G} {hK : H ≤ K} {g : G} : (co K hK g) ≠ lo := fun h => by
  have h1 : rc K g = ∅ := congrArg Subtype.val h
  exact (h1 ▸ self_mem_rc K g : g ∈ (∅ : Set G))

theorem lo_lt_co {K : Subgroup G} {hK : H ≤ K} {g : G} : lo < co K hK g :=
  lt_of_le_of_ne (lo_le _) co_ne_lo.symm

theorem co_le_co {K L : Subgroup G} {hK : H ≤ K} {hL : H ≤ L} {g : G} :
    co K hK g ≤ co L hL g ↔ K ≤ L := rc_subset_iff

theorem co_lt_co {K L : Subgroup G} {hK : H ≤ K} {hL : H ≤ L} {g : G} :
    co K hK g < co L hL g ↔ K < L := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, co_le_co, co_le_co]

theorem co_eq {K : Subgroup G} {hK : H ≤ K} {g x : G} (h : x ∈ rc K g) :
    co K hK g = co K hK x := Subtype.ext (rc_eq h)

theorem co_le_rep {K L : Subgroup G} {hK : H ≤ K} {hL : H ≤ L} {g g' : G}
    (h : co K hK g ≤ co L hL g') : co L hL g' = co L hL g := co_eq (h (self_mem_rc K g))

variable (e : Set.Icc H (⊤ : Subgroup G) ≃o Finset (Fin 2))

/-- The type of a subgroup above `H`. -/
noncomputable def ty (K : Subgroup G) (hK : H ≤ K) : Finset (Fin 2) := e ⟨K, hK, le_top⟩

theorem ty_le {K L : Subgroup G} {hK : H ≤ K} {hL : H ≤ L} : ty e K hK ⊆ ty e L hL ↔ K ≤ L :=
  e.le_iff_le

theorem ty_lt {K L : Subgroup G} {hK : H ≤ K} {hL : H ≤ L} : ty e K hK ⊂ ty e L hL ↔ K < L :=
  e.lt_iff_lt

theorem exists_ty (t : Finset (Fin 2)) : ∃ K hK, ty e K hK = t :=
  ⟨(e.symm t).1, (e.symm t).2.1, e.apply_symm_apply t⟩

theorem ty_top : ty e ⊤ le_top = Finset.univ := by
  obtain ⟨K, hK, h⟩ := exists_ty e Finset.univ
  refine Finset.univ_subset_iff.1 ?_
  rw [← h, ty_le]
  exact le_top

theorem ty_bot : ty e H le_rfl = ∅ := by
  obtain ⟨K, hK, h⟩ := exists_ty e ∅
  refine Finset.subset_empty.1 ?_
  rw [← h, ty_le]
  exact hK

open Classical in
/-- The rank function. -/
noncomputable def rk (x : BoundedCosetPoset H) : ℕ :=
  if h : ∃ K hK g, x = co K hK g then (ty e h.choose h.choose_spec.choose).card + 1 else 0

theorem rk_lo : rk e (lo : BoundedCosetPoset H) = 0 := by
  unfold rk
  rw [dif_neg]
  rintro ⟨K, hK, g, h⟩
  exact co_ne_lo h.symm

theorem rk_co (K : Subgroup G) (hK : H ≤ K) (g : G) : rk e (co K hK g) = (ty e K hK).card + 1 := by
  have h : ∃ K' hK' g', co K hK g = co K' hK' g' := ⟨K, hK, g, rfl⟩
  unfold rk
  rw [dif_pos h]
  obtain ⟨g', hg'⟩ := h.choose_spec.choose_spec
  have h1 : K = h.choose := rc_injective (congrArg Subtype.val hg')
  congr 2
  unfold ty
  congr 1
  exact Subtype.ext h1.symm

theorem rk_strictMono : StrictMono (rk e) := by
  intro x y hxy
  rcases cases_coset y with rfl | ⟨L, hL, g', rfl⟩
  · exact absurd hxy (lo_le x).not_gt
  rcases cases_coset x with rfl | ⟨K, hK, g, rfl⟩
  · rw [rk_lo, rk_co]
    omega
  · have hrep := co_le_rep hxy.le
    rw [hrep] at hxy ⊢
    rw [rk_co, rk_co]
    have := Finset.card_lt_card ((ty_lt e (hK := hK) (hL := hL)).2 (co_lt_co.1 hxy))
    omega

theorem finset_gap : ∀ a b : Finset (Fin 2), a ⊆ b → a.card + 1 < b.card → ∃ t, a ⊂ t ∧ t ⊂ b := by
  decide

theorem rk_gap (x y : BoundedCosetPoset H) (hxy : x < y) (h : rk e x + 1 < rk e y) :
    ∃ z, x < z ∧ z < y := by
  rcases cases_coset y with rfl | ⟨L, hL, g', rfl⟩
  · exact absurd hxy (lo_le x).not_gt
  rcases cases_coset x with rfl | ⟨K, hK, g, rfl⟩
  · rw [rk_lo, rk_co] at h
    refine ⟨co H le_rfl g', lo_lt_co, co_lt_co.2 (lt_of_le_of_ne hL ?_)⟩
    rintro rfl
    rw [ty_bot, Finset.card_empty] at h
    omega
  · have hrep := co_le_rep hxy.le
    rw [hrep] at hxy h ⊢
    rw [rk_co, rk_co] at h
    obtain ⟨t, ht1, ht2⟩ := finset_gap (ty e K hK) (ty e L hL)
      ((ty_le e).2 (co_lt_co.1 hxy).le) (by omega)
    obtain ⟨M, hM, rfl⟩ := exists_ty e t
    exact ⟨co M hM g, co_lt_co.2 ((ty_lt e).1 ht1), co_lt_co.2 ((ty_lt e).1 ht2)⟩

/-- The top element. -/
def hi : BoundedCosetPoset H := co ⊤ le_top 1

theorem co_top (g : G) : (co ⊤ le_top g : BoundedCosetPoset H) = hi :=
  (co_eq (by rw [mem_rc]; exact Subgroup.mem_top _)).symm

theorem le_hi (x : BoundedCosetPoset H) : x ≤ hi := by
  intro y _
  change y ∈ rc ⊤ 1
  rw [mem_rc]
  exact Subgroup.mem_top _

theorem rk_hi : rk e (hi : BoundedCosetPoset H) = 3 := by
  unfold hi
  rw [rk_co, ty_top]
  rfl

theorem co_lt_hi {K : Subgroup G} {hK : H ≤ K} {g : G} (h : K ≠ ⊤) : co K hK g < hi := by
  rw [← co_top g, co_lt_co]
  exact lt_top_iff_ne_top.2 h

/-- A proper coset as a vertex of the proper part. -/
def vx (K : Subgroup G) (hK : H ≤ K) (h : K ≠ ⊤) (g : G) :
    Set.Ioo (lo : BoundedCosetPoset H) hi := ⟨co K hK g, lo_lt_co, co_lt_hi h⟩

include e in
theorem connected (u v : Set.Ioo (lo : BoundedCosetPoset H) hi) : Conn u v := by
  have hcard : ∀ {K : Subgroup G} {hK : H ≤ K}, ty e K hK ≠ Finset.univ → K ≠ ⊤ := by
    rintro K hK h rfl
    exact h (ty_top e)
  have hHt : H ≠ ⊤ := hcard (hK := le_rfl) (by rw [ty_bot]; decide)
  obtain ⟨A, hA, hAt⟩ := exists_ty e {0}
  obtain ⟨B, hB, hBt⟩ := exists_ty e {1}
  have hAT : A ≠ ⊤ := hcard (hK := hA) (by rw [hAt]; decide)
  have hBT : B ≠ ⊤ := hcard (hK := hB) (by rw [hBt]; decide)
  have hstep : ∀ (K : Subgroup G) (hK : H ≤ K) (h : K ≠ ⊤) (g : G),
      Conn (vx K hK h g) (vx H le_rfl hHt g) := fun K hK h g =>
    conn_of_le (show co H le_rfl g ≤ co K hK g from co_le_co.2 hK)
  have hmove : ∀ (K : Subgroup G) (_ : H ≤ K) (_ : K ≠ ⊤), ∀ k ∈ K, ∀ g : G,
      Conn (vx H le_rfl hHt (k * g)) (vx H le_rfl hHt g) := fun K hK h k hk g => by
    have h1 : vx K hK h g = vx K hK h (k * g) :=
      Subtype.ext (co_eq (hK := hK) (by rw [mem_rc, mul_inv_cancel_right]; exact hk))
    have h2 := hstep K hK h (k * g)
    rw [← h1] at h2
    exact h2.symm.trans (hstep K hK h g)
  let N : Subgroup G :=
    { carrier := {k | ∀ g : G, Conn (vx H le_rfl hHt (k * g)) (vx H le_rfl hHt g)}
      one_mem' := fun g => by
        rw [one_mul]
        exact Conn.refl _
      mul_mem' := fun {a b} ha hb g => by
        rw [mul_assoc]
        exact (ha (b * g)).trans (hb g)
      inv_mem' := fun {a} ha g => by
        have := ha (a⁻¹ * g)
        rw [mul_inv_cancel_left] at this
        exact this.symm }
  have hAN : A ≤ N := fun k hk => hmove A hA hAT k hk
  have hBN : B ≤ N := fun k hk => hmove B hB hBT k hk
  have hN : N = ⊤ := by
    have h1 : ty e N (hA.trans hAN) = Finset.univ := by
      have h2 := (ty_le e (hK := hA) (hL := hA.trans hAN)).2 hAN
      have h3 := (ty_le e (hK := hB) (hL := hA.trans hAN)).2 hBN
      rw [hAt, Finset.singleton_subset_iff] at h2
      rw [hBt, Finset.singleton_subset_iff] at h3
      ext i
      fin_cases i
      · simpa using h2
      · simpa using h3
    refine top_le_iff.1 ((ty_le e (hK := le_top) (hL := hA.trans hAN)).1 ?_)
    rw [h1]
    exact Finset.subset_univ _
  have hall : ∀ g : G, Conn (vx H le_rfl hHt g) (vx H le_rfl hHt 1) := fun g => by
    have h1 : g ∈ N := hN ▸ Subgroup.mem_top g
    have := h1 1
    rwa [mul_one] at this
  have hbase : ∀ u : Set.Ioo (lo : BoundedCosetPoset H) hi, Conn u (vx H le_rfl hHt 1) := by
    rintro ⟨x, hx1, hx2⟩
    rcases cases_coset x with rfl | ⟨K, hK, g, rfl⟩
    · exact absurd hx1 (lt_irrefl _)
    · have hKT : K ≠ ⊤ := by
        rintro rfl
        rw [co_top] at hx2
        exact lt_irrefl _ hx2
      exact (hstep K hK hKT g).trans (hall g)
  exact (hbase u).trans (hbase v).symm

end Cosets

theorem main_proof : type_of% @OMA.S_mo_247486.main := by
  rintro G _ _ H ⟨e⟩
  exact cohenMacaulay_of_rank (rk_strictMono e) lo_le le_hi (rk_lo e) (rk_hi e) (rk_gap e)
    (connected e)

end CosetPoset

theorem OMA.solution : type_of% @OMA.S_mo_247486.main := CosetPoset.main_proof
