import OMAStatements.S_mo_220169_c2

namespace OMA.S_mo_220169_c2

open scoped commutatorElement

noncomputable section

/- A retraction of a free group, with an enumeration of the pairs
   (fixed word, moved letter). The enumeration can have empty domain. -/
structure Deletion (G I J : Type) [Group G] where
  B : FreeGroupBasis I G
  r : G →* G
  idem : ∀ x, r (r x) = r x
  moved : I → Prop
  fixed : ∀ i, ¬ moved i → r (B i) = B i
  projects : ∀ i, r (B i) = 1 ∨ ∃ k, ¬ moved k ∧ r (B i) = B k
  pos : J → G × I
  inj : Function.Injective pos
  pos_ok : ∀ j, r (pos j).1 = (pos j).1 ∧ moved (pos j).2
  covers : ∀ a i, r a = a → moved i → ∃ j, pos j = (a, i)

namespace Deletion

variable {G I J : Type} [Group G]

lemma basisInduction (B : FreeGroupBasis I G) (P : G → Prop)
    (h1 : P 1) (hb : ∀ i, P (B i)) (hi : ∀ x, P x → P x⁻¹)
    (hm : ∀ x y, P x → P y → P (x * y)) (g : G) : P g := by
  have aux (w : FreeGroup I) : P (B.repr.symm w) := by
    refine FreeGroup.induction_on (C := fun u => P (B.repr.symm u)) w ?_ ?_ ?_ ?_
    · rw [map_one]
      exact h1
    · intro i
      exact hb i
    · intro i ih
      rw [map_inv]
      exact hi _ ih
    · intro u v hu hv
      rw [map_mul]
      exact hm _ _ hu hv
  simpa only [MulEquiv.symm_apply_apply] using aux (B.repr g)

variable (D : Deletion G I J)

def word (j : J) : G :=
  (D.pos j).1 * D.B (D.pos j).2 * (D.r (D.B (D.pos j).2))⁻¹ * (D.pos j).1⁻¹

lemma word_mem (j : J) : D.word j ∈ D.r.ker := by
  rw [MonoidHom.mem_ker]
  simp only [word, map_mul, map_inv, D.idem, mul_inv_cancel_right, mul_inv_cancel]

def liftKer : FreeGroup J →* D.r.ker :=
  FreeGroup.lift fun j : J => (⟨D.word j, D.word_mem j⟩ : D.r.ker)

def decode : FreeGroup J →* G := D.r.ker.subtype.comp D.liftKer

lemma decode_of (j : J) : D.decode (FreeGroup.of j) = D.word j := by
  rw [decode, MonoidHom.comp_apply, liftKer, FreeGroup.lift_apply_of] <;> rfl

/- For generation, keep track of the current representative a while
   reading the word. The representative for the next factor is a * r x. -/
def rewritable (x : G) : Prop :=
  ∀ a : G, D.r a = a → ∃ d, D.decode d = a * x * (D.r x)⁻¹ * a⁻¹

lemma rewrite_letter (i : I) : D.rewritable (D.B i) := by
  intro a ha
  by_cases h : D.moved i
  · obtain ⟨j, hj⟩ := D.covers a i ha h
    exact ⟨FreeGroup.of j, by rw [D.decode_of, word, hj]⟩
  · exact ⟨1, by rw [map_one, D.fixed i h, mul_inv_cancel_right, mul_inv_cancel]⟩

lemma rewrite_inverse (x : G) (hx : D.rewritable x) : D.rewritable x⁻¹ := by
  intro a ha
  obtain ⟨d, hd⟩ := hx (a * (D.r x)⁻¹) (by rw [map_mul, map_inv, D.idem, ha])
  refine ⟨d⁻¹, ?_⟩
  rw [map_inv, hd, map_inv]
  group

lemma rewrite_product (x y : G) (hx : D.rewritable x) (hy : D.rewritable y) :
    D.rewritable (x * y) := by
  intro a ha
  obtain ⟨d, hd⟩ := hx a ha
  obtain ⟨e, he⟩ := hy (a * D.r x) (by rw [map_mul, D.idem, ha])
  refine ⟨d * e, ?_⟩
  rw [map_mul, hd, he, map_mul]
  group

lemma rewrite_all (x : G) : D.rewritable x := by
  refine basisInduction D.B D.rewritable ?_ D.rewrite_letter D.rewrite_inverse
    D.rewrite_product x
  intro a _
  refine ⟨1, ?_⟩
  simp only [map_one, inv_one, mul_one, mul_inv_cancel]

lemma onto : Function.Surjective D.liftKer := by
  intro x
  have hx : D.r (x : G) = 1 := MonoidHom.mem_ker.mp x.property
  obtain ⟨d, hd⟩ := D.rewrite_all (x : G) 1 (map_one D.r)
  refine ⟨d, Subtype.ext ?_⟩
  change D.decode d = (x : G)
  simpa only [hx, inv_one, one_mul, mul_one] using hd

/- To test independence, record a free letter at the new position
   after each move. Outside the enumerated pairs the label is trivial. -/
def label (a : G) (i : I) : FreeGroup J :=
  Function.extend D.pos FreeGroup.of (fun _ => 1) (a, i)

lemma label_pos (j : J) :
    D.label (D.pos j).1 (D.pos j).2 = FreeGroup.of j :=
  D.inj.extend_apply FreeGroup.of (fun _ => 1) j

lemma label_fixed (a : G) (i : I) (hi : ¬ D.moved i) : D.label a i = 1 := by
  have hn : ¬ ∃ j, D.pos j = (a, i) := by
    rintro ⟨j, hj⟩
    have h := (D.pos_ok j).2
    rw [hj] at h
    exact hi h
  exact Function.extend_apply' (f := D.pos) FreeGroup.of (fun _ => 1) (a, i) hn

def step (i : I) : Equiv.Perm (G × FreeGroup J) where
  toFun t := (t.1 * (D.r (D.B i))⁻¹, D.label (t.1 * (D.r (D.B i))⁻¹) i * t.2)
  invFun t := (t.1 * D.r (D.B i), (D.label t.1 i)⁻¹ * t.2)
  left_inv := by
    rintro ⟨a, z⟩
    simp only [inv_mul_cancel_right, inv_mul_cancel_left]
  right_inv := by
    rintro ⟨a, z⟩
    simp only [mul_inv_cancel_right, mul_inv_cancel_left]

def act : G →* Equiv.Perm (G × FreeGroup J) := D.B.lift D.step

lemma act_letter (i : I) (a : G) (z : FreeGroup J) :
    D.act (D.B i) (a, z) =
      (a * (D.r (D.B i))⁻¹, D.label (a * (D.r (D.B i))⁻¹) i * z) := by
  have he : D.act (D.B i) = D.step i := by
    change FreeGroup.lift D.step (D.B.repr (D.B i)) = D.step i
    rw [FreeGroupBasis.repr_apply_coe, FreeGroup.lift_apply_of]
  rw [he] <;> rfl

def translates (x : G) : Prop :=
  ∀ (a : G) (z : FreeGroup J), D.act x (a, z) = (a * x⁻¹, z)

lemma translates_one : D.translates 1 := by
  intro a z
  rw [map_one, Equiv.Perm.one_apply, inv_one, mul_one]

lemma translates_inv (x : G) (hx : D.translates x) : D.translates x⁻¹ := by
  intro a z
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq, inv_inv, hx _ _, mul_inv_cancel_right]

lemma translates_mul (x y : G) (hx : D.translates x) (hy : D.translates y) :
    D.translates (x * y) := by
  intro a z
  rw [map_mul, Equiv.Perm.mul_apply, hy _ _, hx _ _, mul_inv_rev, mul_assoc]

lemma projected_letter (i : I) : D.translates (D.r (D.B i)) := by
  rcases D.projects i with h | ⟨k, hk, h⟩
  · rw [h]
    exact D.translates_one
  · rw [h]
    intro a z
    rw [D.act_letter, D.fixed k hk, D.label_fixed _ k hk, one_mul]

lemma projected (g : G) : D.translates (D.r g) := by
  refine basisInduction D.B (fun x => D.translates (D.r x)) ?_
    D.projected_letter ?_ ?_ g
  · rw [map_one]
    exact D.translates_one
  · intro x hx
    rw [map_inv]
    exact D.translates_inv _ hx
  · intro x y hx hy
    rw [map_mul]
    exact D.translates_mul _ _ hx hy

lemma act_word (j : J) (z : FreeGroup J) :
    D.act (D.word j) (1, z) = (1, FreeGroup.of j * z) := by
  have ha : D.translates (D.pos j).1 := by
    have h := D.projected (D.pos j).1
    rw [(D.pos_ok j).1] at h
    exact h
  have hai := D.translates_inv _ ha
  have hri := D.translates_inv _ (D.projected (D.B (D.pos j).2))
  rw [word, map_mul, Equiv.Perm.mul_apply, hai _ _, inv_inv, one_mul,
    map_mul, Equiv.Perm.mul_apply, hri _ _, inv_inv,
    map_mul, Equiv.Perm.mul_apply, D.act_letter, mul_inv_cancel_right,
    D.label_pos, ha _ _, mul_inv_cancel]

lemma act_decode (d : FreeGroup J) :
    ∀ z : FreeGroup J, D.act (D.decode d) (1, z) = (1, d * z) := by
  refine FreeGroup.induction_on (C := fun u =>
    ∀ z : FreeGroup J, D.act (D.decode u) (1, z) = (1, u * z)) d ?_ ?_ ?_ ?_
  · intro z
    rw [map_one, map_one, Equiv.Perm.one_apply, one_mul]
  · intro j z
    rw [D.decode_of, D.act_word]
  · intro j ih z
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih, mul_inv_cancel_left]
  · intro d e hd he z
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, he, hd, mul_assoc]

lemma faithful : Function.Injective D.liftKer := by
  intro d e h
  have h' : D.decode d = D.decode e := congrArg D.r.ker.subtype h
  have hd := D.act_decode d 1
  rw [h', D.act_decode, mul_one, mul_one] at hd
  exact congrArg Prod.snd hd.symm

theorem basis :
    ∃ C : FreeGroupBasis J D.r.ker, ∀ j, (C j : G) = D.word j := by
  let e := MulEquiv.ofBijective D.liftKer ⟨D.faithful, D.onto⟩
  refine ⟨FreeGroupBasis.ofRepr e.symm, fun j => ?_⟩
  change D.decode (FreeGroup.of j) = D.word j
  exact D.decode_of j

end Deletion

/- Deletions on F and their restrictions to the successive kernels. -/

lemma kill_of (i j : Fin 3) :
    kill i (FreeGroup.of j) = if j = i then 1 else FreeGroup.of j := by
  rw [kill, FreeGroup.lift_apply_of]

lemma kill_self (i : Fin 3) : kill i (FreeGroup.of i) = 1 := by
  rw [kill_of, if_pos rfl]

lemma kill_other {i j : Fin 3} (h : j ≠ i) : kill i (FreeGroup.of j) = FreeGroup.of j := by
  rw [kill_of, if_neg h]

lemma kill_twice (i : Fin 3) (x : F) : kill i (kill i x) = kill i x := by
  have h : (kill i).comp (kill i) = kill i := by
    apply FreeGroup.ext_hom
    intro k
    rw [MonoidHom.comp_apply]
    by_cases hk : k = i
    · subst k
      rw [kill_self, map_one]
    · rw [kill_other hk, kill_other hk]
  exact DFunLike.congr_fun h x

lemma kill_comm (i j : Fin 3) (x : F) : kill i (kill j x) = kill j (kill i x) := by
  have h : (kill i).comp (kill j) = (kill j).comp (kill i) := by
    apply FreeGroup.ext_hom
    intro k
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    by_cases hi : k = i <;> by_cases hj : k = j
    · simp only [kill_of, if_pos hi, if_pos hj, map_one]
    · simp only [kill_of, if_pos hi, if_neg hj, map_one]
    · simp only [kill_of, if_neg hi, if_pos hj, map_one]
    · simp only [kill_of, if_neg hi, if_neg hj]
  exact DFunLike.congr_fun h x

lemma still_killed (i j : Fin 3) {x : F} (h : kill j x = 1) : kill j (kill i x) = 1 := by
  rw [kill_comm, h, map_one]

lemma still_fixed (i j : Fin 3) {x : F} (h : kill j x = x) :
    kill j (kill i x) = kill i x := by
  rw [kill_comm, h]

abbrev Xker : Subgroup F := (kill 0).ker
abbrev XZker : Subgroup F := Xker ⊓ (kill 2).ker

lemma mem_XZ (x : F) : x ∈ XZker ↔ kill 0 x = 1 ∧ kill 2 x = 1 := by
  rw [XZker, Xker, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker]

lemma mem_K (x : F) : x ∈ K ↔ kill 2 x = 1 ∧ kill 1 x = 1 ∧ kill 0 x = 1 := by
  rw [K, MonoidHom.mem_ker, MonoidHom.prod_apply, MonoidHom.prod_apply]
  change (kill 2 x, kill 1 x, kill 0 x) = ((1 : F), (1 : F), (1 : F)) ↔ _
  simp only [Prod.mk.injEq]

def onX (i : Fin 3) : Xker →* Xker :=
  ((kill i).domRestrict Xker).codRestrict Xker fun x =>
    MonoidHom.mem_ker.mpr (still_killed i 0 (x := x.val) (MonoidHom.mem_ker.mp x.property))

def onXZ (i : Fin 3) : XZker →* XZker :=
  ((kill i).domRestrict XZker).codRestrict XZker fun x =>
    (mem_XZ (kill i x.val)).mpr ⟨still_killed i 0 ((mem_XZ x.val).mp x.property).1,
      still_killed i 2 ((mem_XZ x.val).mp x.property).2⟩

lemma onX_val (i : Fin 3) (x : Xker) : (onX i x : F) = kill i x := rfl

lemma onXZ_val (i : Fin 3) (x : XZker) : (onXZ i x : F) = kill i x := rfl

/- Flatten a kernel inside a subgroup back into the ambient group. -/
def flattenKer {H : Subgroup F} (f : H →* H) (T : Subgroup F)
    (sub : T ≤ H) (eqv : ∀ x : H, f x = 1 ↔ (x : F) ∈ T) : f.ker ≃* T where
  toFun x := ⟨x.val.val, (eqv x.val).mp (MonoidHom.mem_ker.mp x.property)⟩
  invFun x := ⟨⟨x.val, sub x.property⟩,
    MonoidHom.mem_ker.mpr ((eqv ⟨x.val, sub x.property⟩).mpr x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma basis_inside {H : Subgroup F} {I J : Type} (D : Deletion H I J)
    (T : Subgroup F) (sub : T ≤ H) (eqv : ∀ x : H, D.r x = 1 ↔ (x : F) ∈ T) :
    ∃ C : FreeGroupBasis J T, ∀ j, (C j : F) = (D.word j : F) := by
  obtain ⟨C, hc⟩ := D.basis
  refine ⟨C.map (flattenKer D.r T sub eqv), fun j => ?_⟩
  rw [FreeGroupBasis.map_apply]
  exact congrArg H.subtype (hc j)

/- First deletion. -/
abbrev UIndex := {u : F // kill 0 u = u}

def xword (u : F) : F := u * FreeGroup.of 0 * u⁻¹

def firstDeletion : Deletion F (Fin 3) UIndex where
  B := FreeGroupBasis.ofFreeGroup (Fin 3)
  r := kill 0
  idem := kill_twice 0
  moved := fun i => i = 0
  fixed := fun _ hi => kill_other hi
  projects := by
    intro i
    by_cases hi : i = 0
    · subst i
      exact Or.inl (kill_self 0)
    · exact Or.inr ⟨i, hi, kill_other hi⟩
  pos := fun u => (u.val, 0)
  inj := by
    intro a b h
    exact Subtype.ext (congrArg Prod.fst h)
  pos_ok := fun u => ⟨u.property, rfl⟩
  covers := by
    intro a i ha hi
    exact ⟨⟨a, ha⟩, Prod.ext rfl (Eq.symm hi)⟩

lemma first_basis : ∃ B : FreeGroupBasis UIndex Xker, ∀ u, (B u : F) = xword u.val := by
  obtain ⟨B, hB⟩ := firstDeletion.basis
  refine ⟨B, fun u => ?_⟩
  have h := hB u
  change (B u : F) = u.val * FreeGroup.of 0 * (kill 0 (FreeGroup.of 0))⁻¹ * u.val⁻¹ at h
  rw [kill_self, inv_one, mul_one] at h
  exact h

/- Second deletion. -/
structure Mid where
  v : F
  u : F
  hu : kill 0 u = u ∧ kill 2 u ≠ u
  hv : kill 2 v = v ∧ kill 0 v = 1

lemma mid_eq {s t : Mid} (hv : s.v = t.v) (hu : s.u = t.u) : s = t := by
  cases s
  cases t
  dsimp only at hv hu
  cases hv
  cases hu
  rfl

def midPos (s : Mid) : Xker × UIndex :=
  (⟨s.v, MonoidHom.mem_ker.mpr s.hv.2⟩, ⟨s.u, s.hu.1⟩)

lemma midPos_inj : Function.Injective midPos := by
  intro s t h
  exact mid_eq (congrArg (fun p : Xker × UIndex => p.1.val) h)
    (congrArg (fun p : Xker × UIndex => p.2.val) h)

lemma kill2_xword (u : F) : kill 2 (xword u) = xword (kill 2 u) := by
  have h : (0 : Fin 3) ≠ 2 := by omega
  simp only [xword, map_mul, map_inv, kill_other h]

def secondDeletion (B : FreeGroupBasis UIndex Xker) (h : ∀ u, (B u : F) = xword u.val) :
    Deletion Xker UIndex Mid where
  B := B
  r := onX 2
  idem := fun x => Subtype.ext (kill_twice 2 x.val)
  moved := fun u => kill 2 u.val ≠ u.val
  fixed := by
    intro u hu
    have he : kill 2 u.val = u.val := not_not.mp hu
    apply Subtype.ext
    rw [onX_val, h u, kill2_xword, he]
  projects := by
    intro u
    let k : UIndex := ⟨kill 2 u.val, still_fixed 2 0 u.property⟩
    have hk : kill 2 k.val = k.val := kill_twice 2 u.val
    refine Or.inr ⟨k, fun n => n hk, ?_⟩
    apply Subtype.ext
    rw [onX_val, h u, kill2_xword, h k] <;> rfl
  pos := midPos
  inj := midPos_inj
  pos_ok := fun s => ⟨Subtype.ext s.hv.1, s.hu.2⟩
  covers := by
    intro a u ha hu
    have he : kill 2 a.val = a.val := congrArg Xker.subtype ha
    exact ⟨⟨a.val, u.val, ⟨u.property, hu⟩, ⟨he, MonoidHom.mem_ker.mp a.property⟩⟩, rfl⟩

lemma onX_ker (x : Xker) : onX 2 x = 1 ↔ (x : F) ∈ XZker := by
  rw [mem_XZ]
  exact ⟨fun h => ⟨MonoidHom.mem_ker.mp x.property, congrArg Xker.subtype h⟩,
    fun h => Subtype.ext h.2⟩

lemma second_basis (B : FreeGroupBasis UIndex Xker) (hB : ∀ u, (B u : F) = xword u.val) :
    ∃ C : FreeGroupBasis Mid XZker, ∀ s, (C s : F) = b s.v s.u := by
  have sub : XZker ≤ Xker := fun _ h => (Subgroup.mem_inf.mp h).1
  obtain ⟨C, hc⟩ := basis_inside (secondDeletion B hB) XZker sub onX_ker
  refine ⟨C, fun s => ?_⟩
  rw [hc]
  let u : UIndex := ⟨s.u, s.hu.1⟩
  change s.v * (B u : F) * (kill 2 (B u : F))⁻¹ * s.v⁻¹ = b s.v s.u
  rw [hB u, kill2_xword] <;> rfl

/- Third deletion. The image of b can disappear altogether. Otherwise
   it is the letter with both indices projected by kill 1. -/

lemma kill1_b (v u : F) : kill 1 (b v u) = b (kill 1 v) (kill 1 u) := by
  have h : (0 : Fin 3) ≠ 1 := by omega
  simp only [b, map_mul, map_inv, kill_other h, kill_comm 1 2]

lemma b_trivial (v u : F) (h : kill 2 u = u) : b v u = 1 := by
  unfold b
  rw [h, mul_inv_cancel_right, mul_inv_cancel]

def projectedMid (s : Mid) (h : kill 2 (kill 1 s.u) ≠ kill 1 s.u) : Mid where
  v := kill 1 s.v
  u := kill 1 s.u
  hu := ⟨still_fixed 1 0 s.hu.1, h⟩
  hv := ⟨still_fixed 1 2 s.hv.1, still_killed 1 0 s.hv.2⟩

def moves (s : Mid) : Prop := ¬ (kill 1 s.v = s.v ∧ kill 1 s.u = s.u)

lemma fixed_mid (B : FreeGroupBasis Mid XZker) (hB : ∀ s, (B s : F) = b s.v s.u)
    (s : Mid) (hs : ¬ moves s) : onXZ 1 (B s) = B s := by
  have h : kill 1 s.v = s.v ∧ kill 1 s.u = s.u := not_not.mp hs
  apply Subtype.ext
  rw [onXZ_val, hB s, kill1_b, h.1, h.2]

lemma project_mid (B : FreeGroupBasis Mid XZker) (hB : ∀ s, (B s : F) = b s.v s.u)
    (s : Mid) : onXZ 1 (B s) = 1 ∨ ∃ k, ¬ moves k ∧ onXZ 1 (B s) = B k := by
  by_cases h : kill 2 (kill 1 s.u) = kill 1 s.u
  · left
    apply Subtype.ext
    rw [onXZ_val, hB s, kill1_b, b_trivial _ _ h, Subgroup.coe_one]
  · refine Or.inr ⟨projectedMid s h, ?_, ?_⟩
    · intro hn
      exact hn ⟨kill_twice 1 s.v, kill_twice 1 s.u⟩
    · apply Subtype.ext
      rw [onXZ_val, hB s, kill1_b, hB (projectedMid s h)] <;> rfl

lemma index_eq {s t : Index} (hp : s.p = t.p) (hv : s.v = t.v) (hu : s.u = t.u) :
    s = t := by
  cases s
  cases t
  dsimp only at hp hv hu
  cases hp
  cases hv
  cases hu
  rfl

def finalPos (t : Index) : XZker × Mid :=
  (⟨t.p, (mem_XZ t.p).mpr t.hp.2⟩, ⟨t.v, t.u, t.hu, t.hv⟩)

lemma finalPos_inj : Function.Injective finalPos := by
  intro s t h
  exact index_eq (congrArg (fun q : XZker × Mid => q.1.val) h)
    (congrArg (fun q : XZker × Mid => q.2.v) h)
    (congrArg (fun q : XZker × Mid => q.2.u) h)

def thirdDeletion (B : FreeGroupBasis Mid XZker) (hB : ∀ s, (B s : F) = b s.v s.u) :
    Deletion XZker Mid Index where
  B := B
  r := onXZ 1
  idem := fun x => Subtype.ext (kill_twice 1 x.val)
  moved := moves
  fixed := fixed_mid B hB
  projects := project_mid B hB
  pos := finalPos
  inj := finalPos_inj
  pos_ok := fun t => ⟨Subtype.ext t.hp.1, t.hvu⟩
  covers := by
    intro a s ha hs
    have he : kill 1 a.val = a.val := congrArg XZker.subtype ha
    exact ⟨⟨a.val, s.v, s.u, s.hu, s.hv, hs, ⟨he, (mem_XZ _).mp a.property⟩⟩, rfl⟩

lemma K_le_XZ : K ≤ XZker := by
  intro x hx
  obtain ⟨h2, _, h0⟩ := (mem_K x).mp hx
  exact (mem_XZ x).mpr ⟨h0, h2⟩

lemma onXZ_ker (x : XZker) : onXZ 1 x = 1 ↔ (x : F) ∈ K := by
  obtain ⟨h0, h2⟩ := (mem_XZ _).mp x.property
  rw [mem_K]
  exact ⟨fun h => ⟨h2, congrArg XZker.subtype h, h0⟩, fun h => Subtype.ext h.2.1⟩

lemma third_basis (B : FreeGroupBasis Mid XZker) (hB : ∀ s, (B s : F) = b s.v s.u) :
    ∃ C : FreeGroupBasis Index K, ∀ t, (C t : F) = c t := by
  obtain ⟨C, hc⟩ := basis_inside (thirdDeletion B hB) K K_le_XZ onXZ_ker
  refine ⟨C, fun t => ?_⟩
  rw [hc]
  let s : Mid := ⟨t.v, t.u, t.hu, t.hv⟩
  change t.p * (B s : F) * (kill 1 (B s : F))⁻¹ * t.p⁻¹ = c t
  rw [hB s] <;> rfl

lemma explicit_basis : ∃ B : FreeGroupBasis Index K, ∀ t, (B t : F) = c t := by
  obtain ⟨B, hb⟩ := first_basis
  obtain ⟨C, hc⟩ := second_basis B hb
  exact third_basis C hc

namespace Obstruction

/- Unitriangular matrices of size four. The entries p, q, r are on the
   first superdiagonal, s, t on the second, and w is the corner. -/
structure Upper where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  t : ℤ
  w : ℤ

lemma upper_ext {x y : Upper} (hp : x.p = y.p) (hq : x.q = y.q) (hr : x.r = y.r)
    (hs : x.s = y.s) (ht : x.t = y.t) (hw : x.w = y.w) : x = y := by
  cases x
  cases y
  dsimp only at hp hq hr hs ht hw
  cases hp
  cases hq
  cases hr
  cases hs
  cases ht
  cases hw
  rfl

def unitU : Upper := ⟨0, 0, 0, 0, 0, 0⟩

def times (x y : Upper) : Upper :=
  ⟨x.p + y.p, x.q + y.q, x.r + y.r,
   x.s + y.s + x.p * y.q, x.t + y.t + x.q * y.r,
   x.w + y.w + x.p * y.t + x.s * y.r⟩

def inverse (x : Upper) : Upper :=
  ⟨-x.p, -x.q, -x.r, x.p * x.q - x.s, x.q * x.r - x.t,
   -x.w + x.p * x.t + x.s * x.r - x.p * x.q * x.r⟩

lemma times_assoc (x y z : Upper) : times (times x y) z = times x (times y z) := by
  apply upper_ext <;> simp only [times] <;> ring

lemma unit_times (x : Upper) : times unitU x = x := by
  apply upper_ext <;> simp only [times, unitU] <;> ring

lemma times_unit (x : Upper) : times x unitU = x := by
  apply upper_ext <;> simp only [times, unitU] <;> ring

lemma inverse_times (x : Upper) : times (inverse x) x = unitU := by
  apply upper_ext <;> simp only [times, inverse, unitU] <;> ring

instance : Group Upper where
  one := unitU
  mul := times
  inv := inverse
  mul_assoc := times_assoc
  one_mul := unit_times
  mul_one := times_unit
  inv_mul_cancel := inverse_times

lemma mul_upper (x y : Upper) : x * y = times x y := rfl

/- Project to the two principal blocks of size three. -/
def topBlock : Upper →* Upper where
  toFun x := ⟨x.p, x.q, 0, x.s, 0, 0⟩
  map_one' := rfl
  map_mul' := by
    intro x y
    apply upper_ext <;> simp only [mul_upper, times] <;> ring

def bottomBlock : Upper →* Upper where
  toFun x := ⟨0, x.q, x.r, 0, x.t, 0⟩
  map_one' := rfl
  map_mul' := by
    intro x y
    apply upper_ext <;> simp only [mul_upper, times] <;> ring

lemma central (x y : Upper) (hb : bottomBlock y = 1) (ht : topBlock y = 1) :
    x * y = y * x := by
  have hp : y.p = 0 := congrArg Upper.p ht
  have hq : y.q = 0 := congrArg Upper.q ht
  have hr : y.r = 0 := congrArg Upper.r hb
  have hs : y.s = 0 := congrArg Upper.s ht
  have hty : y.t = 0 := congrArg Upper.t hb
  apply upper_ext <;> simp only [mul_upper, times, hp, hq, hr, hs, hty] <;> ring

/- Send y, x, z to the transvections in positions 12, 23, 34. -/
def gen (i : Fin 3) : Upper :=
  if i = 0 then ⟨0, 1, 0, 0, 0, 0⟩
  else if i = 1 then ⟨1, 0, 0, 0, 0, 0⟩
  else ⟨0, 0, 1, 0, 0, 0⟩

def rho : F →* Upper := FreeGroup.lift gen

lemma rho_of (i : Fin 3) : rho (FreeGroup.of i) = gen i := by
  rw [rho, FreeGroup.lift_apply_of]

lemma project_rho (f : Upper →* Upper) (i : Fin 3)
    (h : ∀ j, f (gen j) = if j = i then 1 else gen j) (g : F) :
    f (rho g) = rho (kill i g) := by
  have he : f.comp rho = rho.comp (kill i) := by
    apply FreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, rho_of, h, kill_of]
    by_cases hj : j = i
    · simp only [if_pos hj, map_one]
    · simp only [if_neg hj, rho_of]
  exact DFunLike.congr_fun he g

lemma proj_bottom (g : F) : bottomBlock (rho g) = rho (kill 1 g) := by
  refine project_rho bottomBlock 1 ?_ g
  intro j
  fin_cases j <;> rfl

lemma proj_top (g : F) : topBlock (rho g) = rho (kill 2 g) := by
  refine project_rho topBlock 2 ?_ g
  intro j
  fin_cases j <;> rfl

lemma inner_bottom {v : F} (hv : v ∈ (kill 1).ker) (w : F) :
    bottomBlock (rho ⁅v, w⁆) = 1 := by
  rw [proj_bottom, map_commutatorElement, MonoidHom.mem_ker.mp hv,
    commutatorElement_one_left, map_one]

lemma inner_top (v : F) {w : F} (hw : w ∈ (kill 2).ker) :
    topBlock (rho ⁅v, w⁆) = 1 := by
  rw [proj_top, map_commutatorElement, MonoidHom.mem_ker.mp hw,
    commutatorElement_one_right, map_one]

lemma closure_killed : Subgroup.closure A ≤ rho.ker := by
  apply (Subgroup.closure_le rho.ker).mpr
  rintro g ⟨u, _, v, hv, w, hw, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact central _ _ (inner_bottom hv w) (inner_top v hw)

def witness : F :=
  ⁅FreeGroup.of (1 : Fin 3), ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (2 : Fin 3)⁆⁆

lemma witness_mem : witness ∈ K := by
  rw [mem_K]
  simp only [witness, map_commutatorElement, kill_self,
    commutatorElement_one_left, commutatorElement_one_right, and_self]

lemma inner_value : ⁅gen 0, gen 2⁆ = (⟨0, 0, 0, 0, 1, 0⟩ : Upper) := by
  rfl

lemma witness_value : (rho witness).w = 1 := by
  rw [witness, map_commutatorElement, map_commutatorElement, rho_of, rho_of, rho_of,
    inner_value] <;> rfl

lemma not_generated : Subgroup.closure A ≠ K := by
  intro h
  have hm : witness ∈ Subgroup.closure A := h.symm ▸ witness_mem
  have hz : rho witness = 1 := MonoidHom.mem_ker.mp (closure_killed hm)
  have h0 : (rho witness).w = 0 := congrArg Upper.w hz
  exact one_ne_zero (witness_value.symm.trans h0)

end Obstruction

end

theorem main_proof :
    (∃ B : FreeGroupBasis Index K, ∀ t : Index, (B t : F) = c t) ∧
      Subgroup.closure A ≠ K := by
  exact ⟨explicit_basis, Obstruction.not_generated⟩

end OMA.S_mo_220169_c2

theorem OMA.solution : type_of% @OMA.S_mo_220169_c2.main := OMA.S_mo_220169_c2.main_proof
