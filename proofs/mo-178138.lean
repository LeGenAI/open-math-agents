import OMAStatements.S_mo_178138

namespace GradedTensorProof

open OMA.S_mo_178138
open scoped TensorProduct

noncomputable section

section Splitting

variable {k A B X : Type} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup X] [Module k X]

private theorem complement (S : Submodule k A) :
    ∃ Q : Submodule k A, Disjoint S Q ∧ S ⊔ Q = ⊤ := by
  classical
  obtain ⟨Q, hQ⟩ := zorn_le₀ {Q : Submodule k A | Disjoint S Q} (by
    intro c hc hchain
    by_cases he : c.Nonempty
    · refine ⟨sSup c, Submodule.disjoint_def.mpr ?_, fun U hU => le_sSup hU⟩
      intro x hx hu
      obtain ⟨U, hU, hxU⟩ := (Submodule.mem_sSup_of_directed he hchain.directedOn).mp hu
      exact Submodule.disjoint_def.mp (hc hU) x hx hxU
    · have : c = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      subst c
      exact ⟨⊥, disjoint_bot_right, by simp⟩)
  refine ⟨Q, hQ.1, top_unique ?_⟩
  intro x _
  by_contra hx
  let L := Submodule.span k ({x} : Set A)
  have hdis : Disjoint S (Q ⊔ L) := by
    apply Submodule.disjoint_def.mpr
    intro a ha hz
    obtain ⟨b, hb, c, hc, habc⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hc
    subst c
    by_cases h : r = 0
    · rw [h, zero_smul, add_zero] at habc
      exact Submodule.disjoint_def.mp hQ.1 a ha (habc ▸ hb)
    · have hd : r • x ∈ S ⊔ Q := by
        have hm := Submodule.sub_mem_sup ha hb
        have heq : a - b = r • x := by rw [← habc]; abel
        exact heq ▸ hm
      have hm := (S ⊔ Q).smul_mem r⁻¹ hd
      rw [smul_smul, inv_mul_cancel₀ h, one_smul] at hm
      exact (hx hm).elim
  have hle : Q ⊔ L ≤ Q := hQ.2 hdis le_sup_left
  exact hx (Submodule.mem_sup_right
    (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))))

private def sumEquiv (S Q : Submodule k A) (hd : Disjoint S Q) (ht : S ⊔ Q = ⊤) :
    (S × Q) ≃ₗ[k] A := by
  let f : (S × Q) →ₗ[k] A :=
    { toFun := fun a => a.1.val + a.2.val
      map_add' := fun a b => by
        change (a.1.val + b.1.val) + (a.2.val + b.2.val) =
          (a.1.val + a.2.val) + (b.1.val + b.2.val)
        abel
      map_smul' := fun r a => by
        change r • a.1.val + r • a.2.val = r • (a.1.val + a.2.val)
        exact (smul_add r a.1.val a.2.val).symm }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    change a.1.val + a.2.val = b.1.val + b.2.val at h
    have he : a.1.val - b.1.val = b.2.val - a.2.val := by
      calc
        _ = (a.1.val + a.2.val) - b.1.val - a.2.val := by abel
        _ = _ := by rw [h]; abel
    have hQ : a.1.val - b.1.val ∈ Q := by
      rw [he]
      exact Q.sub_mem b.2.property a.2.property
    have ho := Submodule.disjoint_def.mp hd _ (S.sub_mem a.1.property b.1.property) hQ
    have ho' : b.2.val - a.2.val = 0 := he ▸ ho
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp ho))
      (Subtype.ext (sub_eq_zero.mp ho').symm)
  · intro a
    have ha : a ∈ S ⊔ Q := ht.symm ▸ Submodule.mem_top
    obtain ⟨s, hs, q, hq, he⟩ := Submodule.mem_sup.mp ha
    exact ⟨(⟨s, hs⟩, ⟨q, hq⟩), he⟩

private theorem sumEquiv_apply (S Q : Submodule k A) (hd : Disjoint S Q)
    (ht : S ⊔ Q = ⊤) (a : S × Q) :
    sumEquiv S Q hd ht a = a.1.val + a.2.val := rfl

private def firstProj : A × B →ₗ[k] A where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def secondProj : A × B →ₗ[k] B where
  toFun := Prod.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def retract (S : Submodule k A) : A →ₗ[k] S :=
  let Q := Classical.choose (complement S)
  let hQ := Classical.choose_spec (complement S)
  (firstProj : S × Q →ₗ[k] S).comp (sumEquiv S Q hQ.1 hQ.2).symm.toLinearMap

private theorem retract_subtype (S : Submodule k A) :
    (retract S).comp S.subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  let Q := Classical.choose (complement S)
  let hQ := Classical.choose_spec (complement S)
  let e := sumEquiv S Q hQ.1 hQ.2
  change (e.symm x.val).1 = x
  have h : e (x, 0) = x.val := by simp only [e, sumEquiv_apply, Submodule.coe_zero, add_zero]
  rw [← h, LinearEquiv.symm_apply_apply]

private theorem tensorInclusion_injective (S : Submodule k A) (U : Submodule k B) :
    Function.Injective (TensorProduct.map S.subtype U.subtype) := by
  have h : (TensorProduct.map (retract S) (retract U)).comp
      (TensorProduct.map S.subtype U.subtype) = LinearMap.id := by
    rw [← TensorProduct.map_comp, retract_subtype, retract_subtype, TensorProduct.map_id]
  exact fun x y e => by
    have hx := DFunLike.congr_fun h x
    have hy := DFunLike.congr_fun h y
    exact hx.symm.trans ((congrArg (TensorProduct.map (retract S) (retract U)) e).trans hy)

private theorem tensorKernel (f : A →ₗ[k] B) (z : A ⊗[k] X)
    (hz : f.rTensor X z = 0) :
    ∃ t : LinearMap.ker f ⊗[k] X, (LinearMap.ker f).subtype.rTensor X t = z := by
  let S := LinearMap.ker f
  obtain ⟨Q, hd, ht⟩ := complement S
  let e := sumEquiv S Q hd ht
  let a : A →ₗ[k] S := (firstProj : S × Q →ₗ[k] S).comp e.symm.toLinearMap
  let b : A →ₗ[k] Q := (secondProj : S × Q →ₗ[k] Q).comp e.symm.toLinearMap
  have hab : S.subtype.comp a + Q.subtype.comp b = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (e.symm x).1.val + (e.symm x).2.val = x
    exact (sumEquiv_apply S Q hd ht (e.symm x)).symm.trans (e.apply_symm_apply x)
  let g := f.comp Q.subtype
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hd _ (LinearMap.mem_ker.mpr hx) x.property
  let u := (LinearEquiv.ofInjective g hg).symm.toLinearMap.comp (retract (LinearMap.range g))
  have hu : u.comp f = b := by
    apply LinearMap.ext
    intro x
    have hs : f (a x).val = 0 := LinearMap.mem_ker.mp (a x).property
    have he : (a x).val + (b x).val = x := DFunLike.congr_fun hab x
    have hf : f x = g (b x) := by
      calc
        f x = f ((a x).val + (b x).val) := congrArg f he.symm
        _ = g (b x) := by rw [map_add, hs, zero_add] <;> rfl
    have hr := DFunLike.congr_fun (retract_subtype (LinearMap.range g))
      (LinearEquiv.ofInjective g hg (b x))
    change (retract (LinearMap.range g)) (g (b x)) = _ at hr
    change (LinearEquiv.ofInjective g hg).symm (retract (LinearMap.range g) (f x)) = _
    rw [hf, hr, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
  have hb : b.rTensor X z = 0 := by
    rw [← hu, LinearMap.rTensor_comp, LinearMap.comp_apply, hz, map_zero]
  refine ⟨a.rTensor X z, ?_⟩
  have hz' := DFunLike.congr_fun
    (congrArg (fun l : A →ₗ[k] A => l.rTensor X) hab) z
  simpa only [LinearMap.rTensor_add, LinearMap.rTensor_comp, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.rTensor_id_apply, hb, map_zero, add_zero] using hz'

private def equations (F : ℕ → A →ₗ[k] B) (m : ℕ) : Submodule k A where
  carrier := {x | ∀ i < m, F i x = 0}
  zero_mem' := fun i _ => map_zero (F i)
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' r _ hx i hi := by rw [map_smul, hx i hi, smul_zero]

private theorem tensorEquations (F : ℕ → A →ₗ[k] B) (m : ℕ) (z : A ⊗[k] X)
    (hz : ∀ i < m, (F i).rTensor X z = 0) :
    ∃ t : equations F m ⊗[k] X, (equations F m).subtype.rTensor X t = z := by
  induction m with
  | zero =>
    let j : A →ₗ[k] equations F 0 :=
      LinearMap.id.codRestrict _ (fun _ i h => (Nat.not_lt_zero i h).elim)
    refine ⟨j.rTensor X z, ?_⟩
    change ((equations F 0).subtype.rTensor X).comp (j.rTensor X) z = z
    rw [← LinearMap.rTensor_comp]
    exact LinearMap.rTensor_id_apply X A z
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih (fun i hi => hz i (by omega))
    let g := (F m).comp (equations F m).subtype
    have hg : g.rTensor X t = 0 := by
      rw [show g = (F m).comp (equations F m).subtype from rfl,
        LinearMap.rTensor_comp, LinearMap.comp_apply, ht]
      exact hz m (by omega)
    obtain ⟨u, hu⟩ := tensorKernel g t hg
    let j : LinearMap.ker g →ₗ[k] equations F (m+1) :=
      ((equations F m).subtype.comp (LinearMap.ker g).subtype).codRestrict _ (by
        intro a i hi
        by_cases he : i = m
        · subst i
          exact LinearMap.mem_ker.mp a.property
        · exact a.val.property i (by omega))
    refine ⟨j.rTensor X u, ?_⟩
    calc
      _ = (equations F m).subtype.rTensor X ((LinearMap.ker g).subtype.rTensor X u) := by
        change (((equations F (m+1)).subtype.rTensor X).comp (j.rTensor X)) u =
          (((equations F m).subtype.rTensor X).comp ((LinearMap.ker g).subtype.rTensor X)) u
        rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp] <;> rfl
      _ = z := by rw [hu, ht]

private theorem tensorEquations_right (F : ℕ → B →ₗ[k] X) (m : ℕ) (z : A ⊗[k] B)
    (hz : ∀ i < m, (F i).lTensor A z = 0) :
    ∃ t : A ⊗[k] equations F m, (equations F m).subtype.lTensor A t = z := by
  let c := TensorProduct.comm k A B
  have hc : ∀ i < m, (F i).rTensor A (c z) = 0 := by
    intro i hi
    change TensorProduct.map (F i) LinearMap.id (c z) = 0
    rw [TensorProduct.map_comm]
    change TensorProduct.comm k A X ((F i).lTensor A z) = 0
    rw [hz i hi, map_zero]
  obtain ⟨t, ht⟩ := tensorEquations F m (c z) hc
  refine ⟨TensorProduct.comm k (equations F m) A t, ?_⟩
  change TensorProduct.map LinearMap.id (equations F m).subtype
    (TensorProduct.comm k (equations F m) A t) = z
  rw [TensorProduct.map_comm]
  change c.symm ((equations F m).subtype.rTensor A t) = z
  rw [ht, LinearEquiv.symm_apply_apply]

end Splitting

section Tensors

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]

private def join (p : ℕ) : (q : ℕ) → TensorPow k V p ⊗[k] TensorPow k V q ≃ₗ[k] TensorPow k V (p + q)
  | 0 => TensorProduct.rid k (TensorPow k V p)
  | q + 1 => (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) V).symm.trans
      ((join p q).rTensor V)

private def merge (p q : ℕ) {n : ℕ} (h : p + q = n) : TensorPow k V p ⊗[k] TensorPow k V q ≃ₗ[k] TensorPow k V n :=
  h ▸ join k V p q

private theorem merge_append (p q n : ℕ) (h : p + q = n)
    (x : TensorPow k V p) (y : TensorPow k V q) (v : V) :
    merge k V p (q+1) (n := n+1) (by omega) (x ⊗ₜ[k] (y ⊗ₜ[k] v)) =
      merge k V p q h (x ⊗ₜ[k] y) ⊗ₜ[k] v := by
  subst n
  rfl

private theorem tensorPow_induction (n : ℕ) {P : TensorPow k V (n+1) → Prop}
    (z : TensorPow k V (n+1)) (zero : P 0)
    (tmul : ∀ (x : TensorPow k V n) (v : V), P (x ⊗ₜ[k] v))
    (add : ∀ x y, P x → P y → P (x+y)) : P z :=
  TensorProduct.induction_on (R := k) (M := TensorPow k V n) (N := V)
    (motive := P) z zero tmul add

private theorem merge_right_zero (p : ℕ) : merge k V p 0 rfl = TensorProduct.rid k (TensorPow k V p) := rfl

private theorem merge_left_zero (q : ℕ) : merge k V 0 q (Nat.zero_add q) = TensorProduct.lid k (TensorPow k V q) := by
  induction q with
  | zero =>
    exact (TensorProduct.lid_eq_rid k).symm
  | succ q ih =>
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.ext'
    intro a z
    change k at a
    change merge k V 0 (q+1) (Nat.zero_add _) (a ⊗ₜ[k] z) = a • z
    induction z using tensorPow_induction k V q with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, smul_zero]
    | tmul y v =>
      erw [merge_append k V 0 q q (Nat.zero_add q), ih,
        TensorProduct.lid_tmul, TensorProduct.smul_tmul']
    | add y z hy hz =>
      erw [TensorProduct.tmul_add, map_add, smul_add, hy, hz]

private theorem merge_assoc (p q r : ℕ) (x : TensorPow k V p) (y : TensorPow k V q) (z : TensorPow k V r) :
    merge k V (p+q) r rfl (merge k V p q rfl (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      merge k V p (q+r) (by omega) (x ⊗ₜ[k] merge k V q r rfl (y ⊗ₜ[k] z)) := by
  induction r with
  | zero =>
    change k at z
    change z • merge k V p q rfl (x ⊗ₜ[k] y) =
      merge k V p q rfl (x ⊗ₜ[k] (z • y))
    rw [TensorProduct.tmul_smul, map_smul]
  | succ r ih =>
    induction z using tensorPow_induction k V r with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_zero, map_zero] <;> rfl
    | tmul z v =>
      erw [merge_append k V (p+q) r (p+q+r) rfl,
        merge_append k V q r (q+r) rfl,
        merge_append k V p (q+r) (p+q+r) (by omega), ih]
    | add z w hz hw =>
      erw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add,
        TensorProduct.tmul_add, map_add, hz, hw]

private theorem swap_last_map (p : ℕ) :
    swapAdj k V (p+2) p (by omega) = swapLastTwo k (TensorPow k V p) V := by
  rw [swapAdj] <;> exact dif_pos (rfl : p = p)

private theorem swap_last (p : ℕ) (x : TensorPow k V p) (a b : V) :
    swapAdj k V (p+2) p (by omega) ((x ⊗ₜ[k] a) ⊗ₜ[k] b) = (x ⊗ₜ[k] b) ⊗ₜ[k] a :=
  DFunLike.congr_fun (swap_last_map k V p) ((x ⊗ₜ[k] a) ⊗ₜ[k] b)

private theorem swap_append (n i : ℕ) (h : i+1 < n) (x : TensorPow k V n) (v : V) :
    swapAdj k V (n+1) i (by omega) (x ⊗ₜ[k] v) = swapAdj k V n i h x ⊗ₜ[k] v := by
  cases n with
  | zero => omega
  | succ n =>
    have hn : i ≠ n := by omega
    have hm : swapAdj k V (n+1+1) i (by omega) =
        (swapAdj k V (n+1) i h).rTensor V := by
      rw [swapAdj] <;> exact dif_neg hn
    exact DFunLike.congr_fun hm (x ⊗ₜ[k] v)

private theorem swap_merge_left (p q i : ℕ) (hi : i+1 < p) (x : TensorPow k V p) (y : TensorPow k V q) :
    swapAdj k V (p+q) i (by omega) (merge k V p q rfl (x ⊗ₜ[k] y)) =
      merge k V p q rfl (swapAdj k V p i hi x ⊗ₜ[k] y) := by
  induction q with
  | zero =>
    change k at y
    change swapAdj k V p i hi (y • x) = y • swapAdj k V p i hi x
    exact map_smul _ _ _
  | succ q ih =>
    induction y using tensorPow_induction k V q with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_zero, map_zero] <;> rfl
    | tmul y v =>
      erw [merge_append k V p q (p+q) rfl, swap_append k V (p+q) i (by omega), ih,
        merge_append k V p q (p+q) rfl]
    | add y z hy hz =>
      erw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add, hy, hz]

private theorem swap_merge_right (p q i : ℕ) (hi : i+1 < q) (x : TensorPow k V p) (y : TensorPow k V q) :
    swapAdj k V (p+q) (p+i) (by omega) (merge k V p q rfl (x ⊗ₜ[k] y)) =
      merge k V p q rfl (x ⊗ₜ[k] swapAdj k V q i hi y) := by
  induction q with
  | zero => omega
  | succ q ih =>
    induction y using tensorPow_induction k V q with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, map_zero, TensorProduct.tmul_zero, map_zero] <;> rfl
    | add y z hy hz =>
      erw [TensorProduct.tmul_add, map_add, map_add, map_add, TensorProduct.tmul_add, map_add, hy, hz]
    | tmul y b =>
      by_cases h : i+1 < q
      · erw [merge_append k V p q (p+q) rfl, swap_append k V (p+q) (p+i) (by omega),
          ih h, swap_append k V q i h, merge_append k V p q (p+q) rfl]
      · have hq : q = i+1 := by omega
        subst q
        induction y using tensorPow_induction k V i with
        | zero =>
          erw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero,
            TensorProduct.tmul_zero, map_zero] <;> rfl
        | add y z hy hz =>
          erw [TensorProduct.add_tmul, TensorProduct.tmul_add,
            map_add, map_add, map_add, TensorProduct.tmul_add, map_add, hy, hz] <;> rfl
        | tmul y a =>
          erw [merge_append k V p (i+1) (p+i+1) (by omega) x (y ⊗ₜ[k] a) b,
            merge_append k V p i (p+i) rfl x y a, swap_last k V (p+i),
            swap_last k V i, merge_append k V p (i+1) (p+i+1) (by omega) x (y ⊗ₜ[k] b) a,
            merge_append k V p i (p+i) rfl x y b] <;> rfl

/-- Move the last factor of a prefix left across q factors, beginning at position p. -/
private def slide (n p : ℕ) : (q : ℕ) → p+q < n → TensorPow k V n →ₗ[k] TensorPow k V n
  | 0, _ => LinearMap.id
  | q+1, h => (slide n p q (by omega)).comp (swapAdj k V n (p+q) (by omega))

private theorem slide_append (n p q : ℕ) (h : p+q < n) (x : TensorPow k V n) (v : V) :
    slide k V (n+1) p q (by omega) (x ⊗ₜ[k] v) =
      (slide k V n p q h x ⊗ₜ[k] v) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    erw [slide, slide, LinearMap.comp_apply, LinearMap.comp_apply,
      swap_append k V n (p+q) (by omega), ih (by omega)] <;> rfl

private theorem slide_merge (p q n : ℕ) (h : p+q = n)
    (x : TensorPow k V p) (y : TensorPow k V q) (v : V) :
    slide k V (n+1) p q (by omega) (merge k V p q h (x ⊗ₜ[k] y) ⊗ₜ[k] v) =
      merge k V (p+1) q (n := n+1) (by omega) ((x ⊗ₜ[k] v) ⊗ₜ[k] y) := by
  subst n
  induction q generalizing v with
  | zero =>
    change k at y
    change (y • x) ⊗ₜ[k] v = y • (x ⊗ₜ[k] v)
    exact (TensorProduct.smul_tmul' y x v).symm
  | succ q ih =>
    induction y using tensorPow_induction k V q with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, TensorProduct.zero_tmul, map_zero,
        TensorProduct.tmul_zero, map_zero]
    | add y z hy hz =>
      erw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, map_add,
        TensorProduct.tmul_add, map_add, hy, hz]
    | tmul y a =>
      erw [merge_append k V p q (p+q) rfl, slide, LinearMap.comp_apply, swap_last k V,
        slide_append k V (p+q+1) p q (by omega), ih,
        merge_append k V (p+1) q (p+q+1) (by omega)]

/-- Exchange two successive blocks by moving the factors of the second block one at a time. -/
private def shuffle (n p : ℕ) : (q : ℕ) → p+q ≤ n → TensorPow k V n →ₗ[k] TensorPow k V n
  | 0, _ => LinearMap.id
  | q+1, h => (slide k V n q p (by omega)).comp (shuffle n p q (by omega))

private theorem shuffle_append (n p q : ℕ) (h : p+q ≤ n) (x : TensorPow k V n) (v : V) :
    shuffle k V (n+1) p q (by omega) (x ⊗ₜ[k] v) =
      (shuffle k V n p q h x ⊗ₜ[k] v) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    erw [shuffle, shuffle, LinearMap.comp_apply, LinearMap.comp_apply, ih (by omega),
      slide_append k V n q p (by omega)] <;> rfl

private theorem shuffle_merge (p q n : ℕ) (h : p+q = n) (x : TensorPow k V p) (y : TensorPow k V q) :
    shuffle k V n p q (by omega) (merge k V p q h (x ⊗ₜ[k] y)) =
      merge k V q p (n := n) (by omega) (y ⊗ₜ[k] x) := by
  subst n
  induction q with
  | zero =>
    change k at y
    change y • x = merge k V 0 p (Nat.zero_add p) (y ⊗ₜ[k] x)
    erw [merge_left_zero k V p] <;> rfl
  | succ q ih =>
    induction y using tensorPow_induction k V q with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero, TensorProduct.zero_tmul, map_zero] <;> rfl
    | add y z hy hz =>
      erw [TensorProduct.tmul_add, map_add, map_add, TensorProduct.add_tmul, map_add, hy, hz]
    | tmul y v =>
      erw [merge_append k V p q (p+q) rfl, shuffle, LinearMap.comp_apply,
        shuffle_append k V (p+q) p q (by omega), ih, slide_merge k V q p (p+q) (by omega)]

private def eigen (s : k) (n : ℕ) : Submodule k (TensorPow k V n) :=
  equations (fun i => if h : i+1 < n then swapAdj k V n i h - s • LinearMap.id else 0) (n-1)

private theorem mem_eigen (s : k) (n : ℕ) (x : TensorPow k V n) :
    x ∈ eigen k V s n ↔ ∀ i (h : i+1 < n), swapAdj k V n i h x = s • x := by
  change (∀ i < n-1,
    (show TensorPow k V n →ₗ[k] TensorPow k V n from
      if h : i+1 < n then swapAdj k V n i h - s • LinearMap.id else 0) x = 0) ↔ _
  constructor
  · intro hx i h
    have hh := hx i (by omega)
    simpa only [dif_pos h, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] using hh
  · intro hx i hi
    have h : i+1 < n := by omega
    simp only [dif_pos h, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, hx i h]

private theorem slide_eigen (s : k) (n p q : ℕ) (h : p+q < n)
    (x : TensorPow k V n) (hx : x ∈ eigen k V s n) :
    slide k V n p q h x = s^q • x := by
  induction q with
  | zero => simp only [slide, LinearMap.id_apply, pow_zero, one_smul]
  | succ q ih =>
    simp only [slide, LinearMap.comp_apply, (mem_eigen k V s n x).mp hx (p+q) (by omega),
      map_smul, ih (by omega), smul_smul, pow_succ']

private theorem shuffle_eigen (s : k) (n p q : ℕ) (h : p+q ≤ n)
    (x : TensorPow k V n) (hx : x ∈ eigen k V s n) :
    shuffle k V n p q h x = s^(p*q) • x := by
  induction q with
  | zero => simp only [shuffle, LinearMap.id_apply, Nat.mul_zero, pow_zero, one_smul]
  | succ q ih =>
    simp only [shuffle, LinearMap.comp_apply, ih (by omega), map_smul,
      slide_eigen k V s n q p (by omega) x hx, smul_smul, Nat.mul_succ, pow_add]

private theorem merge_comm (s : k) (p q n : ℕ) (h : p+q = n)
    (x : eigen k V s n) :
    merge k V q p (n := n) (by omega)
      (TensorProduct.comm k (TensorPow k V p) (TensorPow k V q) ((merge k V p q h).symm x.val)) =
      s^(p*q) • x.val := by
  have he : (merge k V q p (n := n) (by omega)).toLinearMap.comp
        (TensorProduct.comm k (TensorPow k V p) (TensorPow k V q)).toLinearMap =
      (shuffle k V n p q (by omega)).comp (merge k V p q h).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
      using (shuffle_merge k V p q n h a b).symm
  have hz := DFunLike.congr_fun he ((merge k V p q h).symm x.val)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, shuffle_eigen k V s n p q (by omega) x.val x.property] using hz

end Tensors

section Restricted

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]
private theorem split_left (s : k) (p q : ℕ) (x : eigen k V s (p+q)) :
    ∃ u : eigen k V s p ⊗[k] TensorPow k V q, (eigen k V s p).subtype.rTensor (TensorPow k V q) u = (merge k V p q rfl).symm x.val := by
  refine tensorEquations
    (fun i => if h : i+1 < p then swapAdj k V p i h - s • LinearMap.id else 0)
    (p-1) ((merge k V p q rfl).symm x.val) ?_
  intro i hi
  have h : i+1 < p := by omega
  have hm : (merge k V p q rfl).toLinearMap.comp ((swapAdj k V p i h).rTensor (TensorPow k V q)) =
      (swapAdj k V (p+q) i (by omega)).comp (merge k V p q rfl).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul]
      using (swap_merge_left k V p q i h a b).symm
  have hz := DFunLike.congr_fun hm ((merge k V p q rfl).symm x.val)
  have he : (swapAdj k V p i h).rTensor (TensorPow k V q) ((merge k V p q rfl).symm x.val) =
      s • (merge k V p q rfl).symm x.val := by
    apply (merge k V p q rfl).injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      (mem_eigen k V s (p+q) x.val).mp x.property i (by omega), map_smul] using hz
  simp only [dif_pos h, LinearMap.rTensor_sub, LinearMap.rTensor_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.rTensor_id_apply, he, sub_self]

private theorem split_right (s : k) (p q : ℕ) (x : eigen k V s (p+q)) :
    ∃ u : TensorPow k V p ⊗[k] eigen k V s q, (eigen k V s q).subtype.lTensor (TensorPow k V p) u = (merge k V p q rfl).symm x.val := by
  refine tensorEquations_right
    (fun i => if h : i+1 < q then swapAdj k V q i h - s • LinearMap.id else 0)
    (q-1) ((merge k V p q rfl).symm x.val) ?_
  intro i hi
  have h : i+1 < q := by omega
  have hm : (merge k V p q rfl).toLinearMap.comp ((swapAdj k V q i h).lTensor (TensorPow k V p)) =
      (swapAdj k V (p+q) (p+i) (by omega)).comp (merge k V p q rfl).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul]
      using (swap_merge_right k V p q i h a b).symm
  have hz := DFunLike.congr_fun hm ((merge k V p q rfl).symm x.val)
  have he : (swapAdj k V q i h).lTensor (TensorPow k V p) ((merge k V p q rfl).symm x.val) =
      s • (merge k V p q rfl).symm x.val := by
    apply (merge k V p q rfl).injective
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      (mem_eigen k V s (p+q) x.val).mp x.property (p+i) (by omega), map_smul] using hz
  simp only [dif_pos h, LinearMap.lTensor_sub, LinearMap.lTensor_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.lTensor_id_apply, he, sub_self]

/-- Factor deconcatenation through the eigenspaces on both sides of the cut. -/
private def delta (s : k) (n p q : ℕ) (h : p+q=n) : eigen k V s n →ₗ[k] eigen k V s p ⊗[k] eigen k V s q :=
  (TensorProduct.map (retract (eigen k V s p)) (retract (eigen k V s q))).comp
    ((merge k V p q h).symm.toLinearMap.comp (eigen k V s n).subtype)

private theorem delta_spec (s : k) (n p q : ℕ) (h : p+q=n) :
    (TensorProduct.map (eigen k V s p).subtype (eigen k V s q).subtype).comp (delta k V s n p q h) =
      (merge k V p q h).symm.toLinearMap.comp (eigen k V s n).subtype := by
  subst n
  apply LinearMap.ext
  intro x
  let z := (merge k V p q rfl).symm x.val
  obtain ⟨u, hu⟩ := split_left k V s p q x
  obtain ⟨v, hv⟩ := split_right k V s p q x
  change (eigen k V s p).subtype.rTensor (TensorPow k V q) u = z at hu
  change (eigen k V s q).subtype.lTensor (TensorPow k V p) v = z at hv
  let a := (eigen k V s p).subtype.comp (retract (eigen k V s p))
  let b := (eigen k V s q).subtype.comp (retract (eigen k V s q))
  have ha : a.rTensor (TensorPow k V q) z = z := by
    rw [← hu]
    change (((eigen k V s p).subtype.comp (retract (eigen k V s p))).rTensor (TensorPow k V q))
      ((eigen k V s p).subtype.rTensor (TensorPow k V q) u) = _
    rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc, retract_subtype, LinearMap.comp_id]
  have hb : b.lTensor (TensorPow k V p) z = z := by
    rw [← hv]
    change (((eigen k V s q).subtype.comp (retract (eigen k V s q))).lTensor (TensorPow k V p))
      ((eigen k V s q).subtype.lTensor (TensorPow k V p) v) = _
    rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, retract_subtype, LinearMap.comp_id]
  change TensorProduct.map (eigen k V s p).subtype (eigen k V s q).subtype
    (TensorProduct.map (retract (eigen k V s p)) (retract (eigen k V s q)) z) = z
  rw [TensorProduct.map_map]
  change TensorProduct.map a b z = z
  rw [← LinearMap.lTensor_comp_rTensor (TensorPow k V p) a b, LinearMap.comp_apply, ha, hb]

private theorem delta_apply (s : k) (n p q : ℕ) (h : p+q=n) (x : eigen k V s n) :
    TensorProduct.map (eigen k V s p).subtype (eigen k V s q).subtype (delta k V s n p q h x) =
      (merge k V p q h).symm x.val :=
  DFunLike.congr_fun (delta_spec k V s n p q h) x

private def epsilon (s : k) : eigen k V s 0 ≃ₗ[k] k :=
  LinearEquiv.ofTop _ (top_unique (by
    intro x _
    exact (mem_eigen k V s 0 x).mpr (fun i hi => (Nat.not_lt_zero _ hi).elim)))

private theorem delta_left_unit (s : k) (n : ℕ) :
    (TensorProduct.lid k (eigen k V s n)).toLinearMap.comp
      ((epsilon k V s).toLinearMap.rTensor (eigen k V s n) |>.comp (delta k V s n 0 n (Nat.zero_add n))) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have he : (eigen k V s n).subtype.comp ((TensorProduct.lid k (eigen k V s n)).toLinearMap.comp
        ((epsilon k V s).toLinearMap.rTensor (eigen k V s n))) =
      (TensorProduct.lid k (TensorPow k V n)).toLinearMap.comp
        (TensorProduct.map (eigen k V s 0).subtype (eigen k V s n).subtype) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, TensorProduct.map_tmul, map_smul] <;> rfl
  have hz := DFunLike.congr_fun he (delta k V s n 0 n (Nat.zero_add n) x)
  refine hz.trans ?_
  change TensorProduct.lid k (TensorPow k V n)
    (TensorProduct.map (eigen k V s 0).subtype (eigen k V s n).subtype
      (delta k V s n 0 n (Nat.zero_add n) x)) = x.val
  erw [delta_apply k V s n 0 n (Nat.zero_add n) x, merge_left_zero k V n,
    LinearEquiv.apply_symm_apply]

private theorem delta_right_unit (s : k) (n : ℕ) :
    (TensorProduct.rid k (eigen k V s n)).toLinearMap.comp
      ((epsilon k V s).toLinearMap.lTensor (eigen k V s n) |>.comp (delta k V s n n 0 rfl)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have he : (eigen k V s n).subtype.comp ((TensorProduct.rid k (eigen k V s n)).toLinearMap.comp
        ((epsilon k V s).toLinearMap.lTensor (eigen k V s n))) =
      (TensorProduct.rid k (TensorPow k V n)).toLinearMap.comp
        (TensorProduct.map (eigen k V s n).subtype (eigen k V s 0).subtype) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul, TensorProduct.map_tmul, map_smul] <;> rfl
  have hz := DFunLike.congr_fun he (delta k V s n n 0 rfl x)
  refine hz.trans ?_
  change TensorProduct.rid k (TensorPow k V n)
    (TensorProduct.map (eigen k V s n).subtype (eigen k V s 0).subtype
      (delta k V s n n 0 rfl x)) = x.val
  erw [delta_apply k V s n n 0 rfl x, merge_right_zero k V n,
    LinearEquiv.apply_symm_apply]

private theorem delta_comm (s : k) (n p q : ℕ) (h : p+q=n) :
    (TensorProduct.comm k (eigen k V s p) (eigen k V s q)).toLinearMap.comp (delta k V s n p q h) =
      s^(p*q) • delta k V s n q p (by omega) := by
  apply LinearMap.ext
  intro x
  apply tensorInclusion_injective (eigen k V s q) (eigen k V s p)
  apply (merge k V q p (n := n) (by omega)).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    TensorProduct.map_comm, delta_apply, map_smul, LinearEquiv.apply_symm_apply,
    merge_comm]

private theorem merge_assoc_map (n p q r : ℕ) (h : p+q+r=n) :
    (merge k V (p+q) r h).toLinearMap.comp ((merge k V p q rfl).toLinearMap.rTensor (TensorPow k V r)) =
      (merge k V p (q+r) (by omega)).toLinearMap.comp
        (((merge k V q r rfl).toLinearMap.lTensor (TensorPow k V p)).comp
          (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).toLinearMap) := by
  subst n
  apply TensorProduct.ext_threefold
  intro x y z
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] using merge_assoc k V p q r x y z

private theorem split_assoc_map (n p q r : ℕ) (h : p+q+r=n) (x : TensorPow k V n) :
    (merge k V p q rfl).symm.toLinearMap.rTensor (TensorPow k V r) ((merge k V (p+q) r h).symm x) =
      (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).symm
        ((merge k V q r rfl).symm.toLinearMap.lTensor (TensorPow k V p) ((merge k V p (q+r) (by omega)).symm x)) := by
  let L := ((merge k V p q rfl).rTensor (TensorPow k V r)).trans (merge k V (p+q) r h)
  let R := ((TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) (TensorPow k V r)).trans
    ((merge k V q r rfl).lTensor (TensorPow k V p))).trans (merge k V p (q+r) (n := n) (by omega))
  have he : L = R := by
    apply LinearEquiv.toLinearMap_injective
    exact merge_assoc_map k V n p q r h
  have hz := congrArg (fun e : (TensorPow k V p ⊗[k] TensorPow k V q) ⊗[k] TensorPow k V r ≃ₗ[k] TensorPow k V n => e.symm x) he
  exact hz

private theorem tripleInclusion_injective (s : k) (p q r : ℕ) :
    Function.Injective
      (TensorProduct.map (TensorProduct.map (eigen k V s p).subtype (eigen k V s q).subtype) (eigen k V s r).subtype) := by
  let ret := TensorProduct.map (TensorProduct.map (retract (eigen k V s p)) (retract (eigen k V s q)))
    (retract (eigen k V s r))
  have h : ret.comp
      (TensorProduct.map (TensorProduct.map (eigen k V s p).subtype (eigen k V s q).subtype) (eigen k V s r).subtype) =
      LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    simp only [retract_subtype, TensorProduct.map_id]
  exact fun x y e => (DFunLike.congr_fun h x).symm.trans
    ((congrArg ret e).trans (DFunLike.congr_fun h y))

private theorem delta_assoc (s : k) (n p q r : ℕ) (h : p+q+r=n) :
    ((delta k V s (p+q) p q rfl).rTensor (eigen k V s r)).comp (delta k V s n (p+q) r h) =
      (TensorProduct.assoc k (eigen k V s p) (eigen k V s q) (eigen k V s r)).symm.toLinearMap.comp
        (((delta k V s (q+r) q r rfl).lTensor (eigen k V s p)).comp (delta k V s n p (q+r) (by omega))) := by
  apply LinearMap.ext
  intro x
  apply tripleInclusion_injective k V s p q r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_map_assoc_symm]
  have hl :
      TensorProduct.map (TensorProduct.map (eigen k V s p).subtype (eigen k V s q).subtype) (eigen k V s r).subtype
        ((delta k V s (p+q) p q rfl).rTensor (eigen k V s r) (delta k V s n (p+q) r h x)) =
      (merge k V p q rfl).symm.toLinearMap.rTensor (TensorPow k V r) ((merge k V (p+q) r h).symm x.val) := by
    calc
      _ = TensorProduct.map ((merge k V p q rfl).symm.toLinearMap.comp (eigen k V s (p+q)).subtype)
          (eigen k V s r).subtype (delta k V s n (p+q) r h x) := by
        rw [LinearMap.map_rTensor, delta_spec]
      _ = _ := by
        rw [← LinearMap.rTensor_map, delta_apply]
  have hr :
      TensorProduct.map (eigen k V s p).subtype (TensorProduct.map (eigen k V s q).subtype (eigen k V s r).subtype)
        ((delta k V s (q+r) q r rfl).lTensor (eigen k V s p) (delta k V s n p (q+r) (by omega) x)) =
      (merge k V q r rfl).symm.toLinearMap.lTensor (TensorPow k V p) ((merge k V p (q+r) (by omega)).symm x.val) := by
    calc
      _ = TensorProduct.map (eigen k V s p).subtype
          ((merge k V q r rfl).symm.toLinearMap.comp (eigen k V s (q+r)).subtype)
            (delta k V s n p (q+r) (by omega) x) := by
        rw [LinearMap.map_lTensor, delta_spec]
      _ = _ := by
        rw [← LinearMap.lTensor_map, delta_apply]
  rw [hl, hr]
  exact split_assoc_map k V n p q r h x.val

end Restricted

section Iteration

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
private def sourceDelta (C : GradedCocommCoalgebra k) (d n p q : ℕ) (h : p+q=n) :
    C.carrier (d*n) →ₗ[k] C.carrier (d*p) ⊗[k] C.carrier (d*q) :=
  C.comul (d*n) (d*p) (d*q) (by rw [← Nat.mul_add, h])

private theorem source_assoc_aux (C : GradedCocommCoalgebra k) (n p q r a b : ℕ)
    (ha : p+q=a) (hb : q+r=b) (hl : a+r=n) (hr : p+b=n) :
    ((C.comul a p q ha).rTensor (C.carrier r)).comp (C.comul n a r hl) =
      (TensorProduct.assoc k (C.carrier p) (C.carrier q) (C.carrier r)).symm.toLinearMap.comp
        (((C.comul b q r hb).lTensor (C.carrier p)).comp (C.comul n p b hr)) := by
  subst a
  subst b
  exact C.coassoc n p q r hl

private theorem source_assoc (C : GradedCocommCoalgebra k) (d n p q r : ℕ) (h : p+q+r=n) :
    ((sourceDelta C d (p+q) p q rfl).rTensor (C.carrier (d*r))).comp
      (sourceDelta C d n (p+q) r h) =
      (TensorProduct.assoc k (C.carrier (d*p)) (C.carrier (d*q)) (C.carrier (d*r))).symm.toLinearMap.comp
        (((sourceDelta C d (q+r) q r rfl).lTensor (C.carrier (d*p))).comp
          (sourceDelta C d n p (q+r) (by omega))) :=
  source_assoc_aux C _ _ _ _ _ _ (Nat.mul_add ..).symm (Nat.mul_add ..).symm _ _

private theorem source_left_unit (C : GradedCocommCoalgebra k) (d n : ℕ)
    (x : C.carrier (d*n)) :
    TensorProduct.lid k (C.carrier (d*n))
      (C.counit.toLinearMap.rTensor (C.carrier (d*n)) (sourceDelta C d n 0 n (Nat.zero_add n) x)) = x := by
  exact DFunLike.congr_fun (C.counit_left (d*n)) x

private theorem source_right_unit (C : GradedCocommCoalgebra k) (d n : ℕ)
    (x : C.carrier (d*n)) :
    TensorProduct.rid k (C.carrier (d*n))
      (C.counit.toLinearMap.lTensor (C.carrier (d*n)) (sourceDelta C d n n 0 rfl x)) = x :=
  DFunLike.congr_fun (C.counit_right (d*n)) x

private def iterate (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) : (n : ℕ) → C.carrier (d*n) →ₗ[k] TensorPow k V n
  | 0 => C.counit.toLinearMap
  | n+1 => (TensorProduct.map (iterate C d f n) f).comp (sourceDelta C d (n+1) n 1 rfl)

private theorem iterate_one (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) (x : C.carrier (d*1)) :
    TensorProduct.lid k V (iterate C d f 1 x) = f x := by
  have h :
      (TensorProduct.lid k V).toLinearMap.comp (TensorProduct.map C.counit.toLinearMap f) =
        f.comp ((TensorProduct.lid k (C.carrier (d*1))).toLinearMap.comp
          (C.counit.toLinearMap.rTensor (C.carrier (d*1)))) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
  have hx := DFunLike.congr_fun h (sourceDelta C d 1 0 1 rfl x)
  exact hx.trans (congrArg f (source_left_unit C d 1 x))

private theorem iterate_split (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) (n p q : ℕ) (h : p+q=n) (x : C.carrier (d*n)) :
    iterate C d f n x =
      merge k V p q h (TensorProduct.map (iterate C d f p) (iterate C d f q)
        (sourceDelta C d n p q h x)) := by
  subst n
  induction q with
  | zero =>
    have he :
        (TensorProduct.rid k (TensorPow k V p)).toLinearMap.comp
            (TensorProduct.map (iterate C d f p) C.counit.toLinearMap) =
          (iterate C d f p).comp ((TensorProduct.rid k (C.carrier (d*p))).toLinearMap.comp
            (C.counit.toLinearMap.lTensor (C.carrier (d*p)))) := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
    have hz := DFunLike.congr_fun he (sourceDelta C d p p 0 rfl x)
    exact (congrArg (iterate C d f p) (source_right_unit C d p x)).symm.trans hz.symm
  | succ q ih =>
    let a := iterate C d f p
    let b := iterate C d f q
    let l := sourceDelta C d (p+q) p q rfl
    let r := sourceDelta C d (q+1) q 1 rfl
    have hi : iterate C d f (p+q) = (merge k V p q rfl).toLinearMap.comp
        ((TensorProduct.map a b).comp l) := LinearMap.ext ih
    have hm : (TensorProduct.map (merge k V p q rfl).toLinearMap LinearMap.id) =
        (merge k V p (q+1) rfl).toLinearMap.comp
          (TensorProduct.assoc k (TensorPow k V p) (TensorPow k V q) V).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro y z v
      exact (merge_append k V p q (p+q) rfl y z v).symm
    have hc :
        (TensorProduct.assoc k (C.carrier (d*p)) (C.carrier (d*q))
          (C.carrier (d*1))) (l.rTensor (C.carrier (d*1))
            (sourceDelta C d (p+q+1) (p+q) 1 rfl x)) =
        r.lTensor (C.carrier (d*p)) (sourceDelta C d (p+q+1) p (q+1) rfl x) := by
      apply (TensorProduct.assoc k (C.carrier (d*p)) (C.carrier (d*q))
        (C.carrier (d*1))).symm.injective
      simpa only [LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap] using DFunLike.congr_fun
        (source_assoc C d (p+q+1) p q 1 rfl) x
    change TensorProduct.map (iterate C d f (p+q)) f
        (sourceDelta C d (p+q+1) (p+q) 1 rfl x) =
      merge k V p (q+1) rfl (TensorProduct.map a ((TensorProduct.map b f).comp r)
        (sourceDelta C d (p+q+1) p (q+1) rfl x))
    have hmap :
        TensorProduct.map (iterate C d f (p+q)) f =
          ((TensorProduct.map (merge k V p q rfl).toLinearMap LinearMap.id).comp
            (TensorProduct.map (TensorProduct.map a b) f)).comp
              (l.rTensor (C.carrier (d*1))) := by
      rw [hi]
      apply TensorProduct.ext'
      intro y v
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
        LinearMap.rTensor_tmul, LinearMap.id_apply]
    let z := l.rTensor (C.carrier (d*1)) (sourceDelta C d (p+q+1) (p+q) 1 rfl x)
    let u := sourceDelta C d (p+q+1) p (q+1) rfl x
    let collapse : TensorPow k V p ⊗[k] (TensorPow k V q ⊗[k] V) →
        TensorPow k V (p+q) ⊗[k] V := merge k V p (q+1) rfl
    have hstart := DFunLike.congr_fun hmap (sourceDelta C d (p+q+1) (p+q) 1 rfl x)
    have hmerge := DFunLike.congr_fun hm (TensorProduct.map (TensorProduct.map a b) f z)
    change TensorProduct.map (iterate C d f (p+q)) f
        (sourceDelta C d (p+q+1) (p+q) 1 rfl x) =
      collapse (TensorProduct.map a ((TensorProduct.map b f).comp r) u)
    refine hstart.trans (hmerge.trans ?_)
    refine (congrArg collapse (TensorProduct.map_map_assoc a b f z).symm).trans ?_
    refine (congrArg (fun t => collapse (TensorProduct.map a (TensorProduct.map b f) t)) hc).trans ?_
    exact congrArg collapse (LinearMap.map_lTensor (C.carrier (d*p)) a (TensorProduct.map b f) r u)

private def sign (k : Type) [Field k] (d : ℕ) : k := (-1 : k)^(d*d)

private theorem iterate_eigen (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) (n : ℕ) (x : C.carrier (d*n)) :
    iterate C d f n x ∈ eigen k V (sign k d) n := by
  induction n with
  | zero =>
    exact (mem_eigen k V _ _ _).mpr (fun i hi => (Nat.not_lt_zero _ hi).elim)
  | succ n ih =>
    apply (mem_eigen k V _ _ _).mpr
    intro i hi
    by_cases h : i+1 < n
    · have hw : (swapAdj k V (n+1) i hi).comp (TensorProduct.map (iterate C d f n) f) =
          sign k d • TensorProduct.map (iterate C d f n) f := by
        apply TensorProduct.ext'
        intro y z
        change swapAdj k V (n+1) i hi (iterate C d f n y ⊗ₜ[k] f z) =
          sign k d • (iterate C d f n y ⊗ₜ[k] f z)
        have hswap : @Eq (TensorPow k V n ⊗[k] V)
            (swapAdj k V (n+1) i hi (iterate C d f n y ⊗ₜ[k] f z))
            (swapAdj k V n i h (iterate C d f n y) ⊗ₜ[k] f z) :=
          swap_append k V n i h (iterate C d f n y) (f z)
        have hy := (mem_eigen k V _ _ _).mp (ih y) i h
        refine hswap.trans ((congrArg (fun t : TensorPow k V n => t ⊗ₜ[k] f z) hy).trans ?_)
        exact (TensorProduct.smul_tmul' (sign k d) (iterate C d f n y) (f z)).symm
      exact DFunLike.congr_fun hw (sourceDelta C d (n+1) n 1 rfl x)
    · cases n with
      | zero => omega
      | succ m =>
        have he : i = m := by omega
        subst i
        let a := iterate C d f m
        let b := sourceDelta C d 2 1 1 rfl
        let c := sourceDelta C d (m+2) m 2 rfl
        let U := C.carrier (d*1)
        have hb : (TensorProduct.comm k U U).toLinearMap.comp b = sign k d • b := by
          have hs : sign k d = (-1 : k)^((d*1)*(d*1)) := by simp only [sign, Nat.mul_one]
          rw [hs]
          exact C.cocomm (d*2) (d*1) (d*1) (by rw [← Nat.mul_add])
        have hh : (TensorProduct.comm k V V).toLinearMap.comp ((TensorProduct.map f f).comp b) =
            sign k d • ((TensorProduct.map f f).comp b) := by
          apply LinearMap.ext
          intro y
          have hy := DFunLike.congr_fun hb y
          change TensorProduct.comm k V V (TensorProduct.map f f (b y)) =
            sign k d • TensorProduct.map f f (b y)
          rw [← TensorProduct.map_comm]
          change TensorProduct.map f f ((TensorProduct.comm k U U).toLinearMap (b y)) = _
          rw [show (TensorProduct.comm k U U).toLinearMap (b y) = sign k d • b y from hy,
            map_smul]
        have hc := DFunLike.congr_fun (source_assoc C d (m+2) m 1 1 rfl) x
        let l := sourceDelta C d (m+1) m 1 rfl
        let z := sourceDelta C d (m+2) (m+1) 1 rfl x
        have hw : iterate C d f (m+2) x =
            (TensorProduct.assoc k (TensorPow k V m) V V).symm
              (TensorProduct.map a ((TensorProduct.map f f).comp b) (c x)) := by
          calc
            _ = TensorProduct.map (TensorProduct.map a f) f (l.rTensor U z) := by
              change TensorProduct.map ((TensorProduct.map a f).comp l) f z = _
              rw [LinearMap.rTensor_def, TensorProduct.map_map, LinearMap.comp_id]
            _ = TensorProduct.map (TensorProduct.map a f) f
                ((TensorProduct.assoc k (C.carrier (d*m)) U U).symm (b.lTensor _ (c x))) :=
              congrArg (TensorProduct.map (TensorProduct.map a f) f) hc
            _ = _ := by
              rw [TensorProduct.map_map_assoc_symm, LinearMap.lTensor_def, TensorProduct.map_map,
                LinearMap.comp_id]
        rw [swap_last_map k V m, hw]
        let e := TensorProduct.assoc k (TensorPow k V m) V V
        let g := (TensorProduct.map f f).comp b
        let w := c x
        let t := (TensorProduct.comm k V V).toLinearMap
        have ht : t.comp g = sign k d • g := hh
        change e.symm (t.lTensor (TensorPow k V m) (e (e.symm (TensorProduct.map a g w)))) =
          sign k d • e.symm (TensorProduct.map a g w)
        rw [LinearEquiv.apply_symm_apply]
        calc
          _ = e.symm (TensorProduct.map a (t.comp g) w) :=
            congrArg e.symm (LinearMap.lTensor_map (C.carrier (d*m)) t a g w)
          _ = e.symm (sign k d • TensorProduct.map a g w) := by
            rw [ht, TensorProduct.map_smul_right, LinearMap.smul_apply]
          _ = _ := map_smul e.symm _ _

private def lift (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) (n : ℕ) :
    C.carrier (d*n) →ₗ[k] eigen k V (sign k d) n :=
  (iterate C d f n).codRestrict _ (iterate_eigen C d f n)

end Iteration

section Grading

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]
/-- The Boolean selects cogenerators in degree two when true and in degree one when false. -/
private def width : Bool → ℕ
  | false => 1
  | true => 2

private def length : Bool → ℕ → ℕ
  | false, n => n
  | true, n => n/2

private def good : Bool → ℕ → Prop
  | false, _ => True
  | true, n => n%2=0

private instance (b : Bool) (n : ℕ) : Decidable (good b n) := by
  cases b <;> unfold good <;> infer_instance

private theorem degree_eq (b : Bool) (n : ℕ) (h : good b n) :
    width b * length b n = n := by
  cases b
  · exact Nat.one_mul n
  · change n%2=0 at h
    change 2*(n/2)=n
    omega

private theorem good_mul (b : Bool) (m : ℕ) : good b (width b*m) := by
  cases b
  · trivial
  · change (2*m)%2=0
    omega

private theorem length_mul (b : Bool) (m : ℕ) : length b (width b*m) = m := by
  cases b
  · exact Nat.one_mul m
  · change (2*m)/2=m
    omega

private theorem good_sum (b : Bool) (n p q : ℕ) (h : p+q=n)
    (hp : good b p) (hq : good b q) : good b n := by
  cases b
  · trivial
  · change p%2=0 at hp
    change q%2=0 at hq
    change n%2=0
    omega

private theorem length_sum (b : Bool) (n p q : ℕ) (h : p+q=n)
    (hp : good b p) (hq : good b q) : length b p + length b q = length b n := by
  cases b
  · exact h
  · change p%2=0 at hp
    change q%2=0 at hq
    change p/2+q/2=n/2
    omega

private theorem graded_sign (b : Bool) (p q : ℕ) (hp : good b p) (hq : good b q) :
    sign k (width b) ^ (length b p * length b q) = (-1 : k)^(p*q) := by
  unfold sign
  rw [← pow_mul]
  congr 1
  calc
    _ = (width b * length b p) * (width b * length b q) := by ac_rfl
    _ = _ := by rw [degree_eq b p hp, degree_eq b q hq]

private def subEquiv {A : Type} [AddCommGroup A] [Module k A]
    {S U : Submodule k A} (h : S = U) : S ≃ₗ[k] U :=
  h ▸ LinearEquiv.refl k S

private theorem subEquiv_val {A : Type} [AddCommGroup A] [Module k A]
    {S U : Submodule k A} (h : S = U) (x : S) : (subEquiv k h x).val = x.val := by
  subst U
  rfl

private def gradedSub (b : Bool) (n : ℕ) : Submodule k (TensorPow k V (length b n)) :=
  if good b n then eigen k V (sign k (width b)) (length b n) else ⊥

private def toEigen (b : Bool) (n : ℕ) (h : good b n) :
    gradedSub k V b n ≃ₗ[k] eigen k V (sign k (width b)) (length b n) :=
  subEquiv k (if_pos h)

private def badSubsingleton (b : Bool) (n : ℕ) (h : ¬ good b n) : Subsingleton (gradedSub k V b n) :=
  ⟨fun x y => Subtype.ext (((Submodule.mem_bot k).mp
    (show x.val ∈ (⊥ : Submodule k (TensorPow k V (length b n))) by
      simpa only [gradedSub, if_neg h] using x.property)).trans
        ((Submodule.mem_bot k).mp
          (show y.val ∈ (⊥ : Submodule k (TensorPow k V (length b n))) by
            simpa only [gradedSub, if_neg h] using y.property)).symm)⟩

private def epsilonAt (s : k) (a : ℕ) (h : a=0) : eigen k V s a ≃ₗ[k] k :=
  h.symm ▸ epsilon k V s

private theorem length_zero (b : Bool) : length b 0 = 0 := by cases b <;> rfl

private def gradedCounit (b : Bool) : gradedSub k V b 0 ≃ₗ[k] k :=
  (toEigen k V b 0 (by cases b <;> decide)).trans
    (epsilonAt k V (sign k (width b)) (length b 0) (length_zero b))

private def gradedDelta (b : Bool) (n p q : ℕ) (h : p+q=n) :
    gradedSub k V b n →ₗ[k] gradedSub k V b p ⊗[k] gradedSub k V b q :=
  if hp : good b p then
    if hq : good b q then
      (TensorProduct.map (toEigen k V b p hp).symm.toLinearMap
        (toEigen k V b q hq).symm.toLinearMap).comp
        ((delta k V (sign k (width b)) (length b n) (length b p) (length b q)
          (length_sum b n p q h hp hq)).comp
            (toEigen k V b n (good_sum b n p q h hp hq)).toLinearMap)
    else 0
  else 0

private theorem delta_left_at (s : k) (n a : ℕ) (ha : a=0) (h : a+n=n) (x : eigen k V s n) :
    TensorProduct.lid k (eigen k V s n)
      ((epsilonAt k V s a ha).toLinearMap.rTensor (eigen k V s n) (delta k V s n a n h x)) = x := by
  subst a
  exact DFunLike.congr_fun (delta_left_unit k V s n) x

private theorem delta_right_at (s : k) (n a : ℕ) (ha : a=0) (h : n+a=n) (x : eigen k V s n) :
    TensorProduct.rid k (eigen k V s n)
      ((epsilonAt k V s a ha).toLinearMap.lTensor (eigen k V s n) (delta k V s n n a h x)) = x := by
  subst a
  exact DFunLike.congr_fun (delta_right_unit k V s n) x

private theorem delta_assoc_aux (s : k) (n p q r a c : ℕ)
    (ha : p+q=a) (hc : q+r=c) (hl : a+r=n) (hr : p+c=n) (x : eigen k V s n) :
    (delta k V s a p q ha).rTensor (eigen k V s r) (delta k V s n a r hl x) =
      (TensorProduct.assoc k (eigen k V s p) (eigen k V s q) (eigen k V s r)).symm
        ((delta k V s c q r hc).lTensor (eigen k V s p) (delta k V s n p c hr x)) := by
  subst a
  subst c
  exact DFunLike.congr_fun (delta_assoc k V s n p q r hl) x

section Naturality

variable {A A' C C' U U' W W' : Type}
  [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
  [AddCommGroup C] [Module k C] [AddCommGroup C'] [Module k C']
  [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

private theorem conj_right (a : A ≃ₗ[k] A') (c : C ≃ₗ[k] C') (u : U ≃ₗ[k] U')
    (w : W ≃ₗ[k] W') (f : A' →ₗ[k] U' ⊗[k] W') (z : A' ⊗[k] C') :
    (((TensorProduct.map u.symm.toLinearMap w.symm.toLinearMap).comp
      (f.comp a.toLinearMap)).rTensor C)
        (TensorProduct.map a.symm.toLinearMap c.symm.toLinearMap z) =
      TensorProduct.map (TensorProduct.map u.symm.toLinearMap w.symm.toLinearMap)
        c.symm.toLinearMap (f.rTensor C' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem conj_left (a : A ≃ₗ[k] A') (c : C ≃ₗ[k] C') (u : U ≃ₗ[k] U')
    (w : W ≃ₗ[k] W') (f : C' →ₗ[k] U' ⊗[k] W') (z : A' ⊗[k] C') :
    (((TensorProduct.map u.symm.toLinearMap w.symm.toLinearMap).comp
      (f.comp c.toLinearMap)).lTensor A)
        (TensorProduct.map a.symm.toLinearMap c.symm.toLinearMap z) =
      TensorProduct.map a.symm.toLinearMap
        (TensorProduct.map u.symm.toLinearMap w.symm.toLinearMap) (f.lTensor A' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem conj_lid (a : A ≃ₗ[k] A') (c : C ≃ₗ[k] C') (f : A' →ₗ[k] k)
    (z : A' ⊗[k] C') :
    TensorProduct.lid k C ((f.comp a.toLinearMap).rTensor C
        (TensorProduct.map a.symm.toLinearMap c.symm.toLinearMap z)) =
      c.symm (TensorProduct.lid k C' (f.rTensor C' z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem conj_rid (a : A ≃ₗ[k] A') (c : C ≃ₗ[k] C') (f : C' →ₗ[k] k)
    (z : A' ⊗[k] C') :
    TensorProduct.rid k A ((f.comp c.toLinearMap).lTensor A
        (TensorProduct.map a.symm.toLinearMap c.symm.toLinearMap z)) =
      a.symm (TensorProduct.rid k A' (f.lTensor A' z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Naturality

private def target (b : Bool) : GradedCocommCoalgebra k where
  carrier n := gradedSub k V b n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  counit := gradedCounit k V b
  comul := gradedDelta k V b
  counit_left n := by
    by_cases hn : good b n
    · have h0 : good b 0 := by cases b <;> decide
      apply LinearMap.ext
      intro x
      change TensorProduct.lid k (gradedSub k V b n)
        (((epsilonAt k V (sign k (width b)) (length b 0) (length_zero b)).toLinearMap.comp
          (toEigen k V b 0 h0).toLinearMap).rTensor (gradedSub k V b n) (gradedDelta k V b n 0 n (Nat.zero_add n) x)) = x
      simp only [gradedDelta, dif_pos h0, dif_pos hn, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [conj_lid, delta_left_at, LinearEquiv.symm_apply_apply]
    · letI := badSubsingleton k V b n hn
      exact Subsingleton.elim _ _
  counit_right n := by
    by_cases hn : good b n
    · have h0 : good b 0 := by cases b <;> decide
      apply LinearMap.ext
      intro x
      change TensorProduct.rid k (gradedSub k V b n)
        (((epsilonAt k V (sign k (width b)) (length b 0) (length_zero b)).toLinearMap.comp
          (toEigen k V b 0 h0).toLinearMap).lTensor (gradedSub k V b n) (gradedDelta k V b n n 0 rfl x)) = x
      simp only [gradedDelta, dif_pos hn, dif_pos h0, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      rw [conj_rid, delta_right_at, LinearEquiv.symm_apply_apply]
    · letI := badSubsingleton k V b n hn
      exact Subsingleton.elim _ _
  coassoc n p q r h := by
    by_cases hp : good b p
    · by_cases hq : good b q
      · by_cases hr : good b r
        · have hpq := good_sum b (p+q) p q rfl hp hq
          have hqr := good_sum b (q+r) q r rfl hq hr
          have hn := good_sum b n (p+q) r h hpq hr
          apply LinearMap.ext
          intro x
          change (gradedDelta k V b (p+q) p q rfl).rTensor (gradedSub k V b r) (gradedDelta k V b n (p+q) r h x) =
            (TensorProduct.assoc k (gradedSub k V b p) (gradedSub k V b q) (gradedSub k V b r)).symm
              ((gradedDelta k V b (q+r) q r rfl).lTensor (gradedSub k V b p) (gradedDelta k V b n p (q+r) (by omega) x))
          simp only [gradedDelta, dif_pos hp, dif_pos hq, dif_pos hr, dif_pos hpq, dif_pos hqr,
            LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          rw [conj_right, conj_left, ← TensorProduct.map_map_assoc_symm]
          exact congrArg _ (delta_assoc_aux k V (sign k (width b)) _ _ _ _ _ _
            (length_sum b (p+q) p q rfl hp hq) (length_sum b (q+r) q r rfl hq hr)
            (length_sum b n (p+q) r h hpq hr) (length_sum b n p (q+r) (by omega) hp hqr)
            (toEigen k V b n hn x))
        · letI := badSubsingleton k V b r hr
          exact Subsingleton.elim _ _
      · letI := badSubsingleton k V b q hq
        exact Subsingleton.elim _ _
    · letI := badSubsingleton k V b p hp
      exact Subsingleton.elim _ _
  cocomm n p q h := by
    by_cases hp : good b p
    · by_cases hq : good b q
      · apply LinearMap.ext
        intro x
        change TensorProduct.comm k (gradedSub k V b p) (gradedSub k V b q) (gradedDelta k V b n p q h x) =
          (-1 : k)^(p*q) • gradedDelta k V b n q p (by omega) x
        simp only [gradedDelta, dif_pos hp, dif_pos hq, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, ← TensorProduct.map_comm]
        have hd := DFunLike.congr_fun (delta_comm k V (sign k (width b))
          (length b n) (length b p) (length b q) (length_sum b n p q h hp hq))
            (toEigen k V b n (good_sum b n p q h hp hq) x)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.smul_apply, graded_sign k b p q hp hq] at hd
        rw [hd, map_smul]
      · letI := badSubsingleton k V b q hq
        exact Subsingleton.elim _ _
    · letI := badSubsingleton k V b p hp
      exact Subsingleton.elim _ _

end Grading

section UniversalProperty

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]
private theorem lift_map (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) (n p q : ℕ) (h : p+q=n) (x : C.carrier (d*n)) :
    TensorProduct.map (lift C d f p) (lift C d f q) (sourceDelta C d n p q h x) =
      delta k V (sign k d) n p q h (lift C d f n x) := by
  apply tensorInclusion_injective (eigen k V (sign k d) p) (eigen k V (sign k d) q)
  rw [TensorProduct.map_map, delta_apply]
  apply (merge k V p q h).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (iterate_split C d f n p q h x).symm

private def liftAt (C : GradedCocommCoalgebra k) (d : ℕ) (f : C.carrier (d*1) →ₗ[k] V)
    (m n : ℕ) (h : d*m=n) : C.carrier n →ₗ[k] eigen k V (sign k d) m :=
  h ▸ lift C d f m

private theorem liftAt_map (C : GradedCocommCoalgebra k) (d : ℕ)
    (f : C.carrier (d*1) →ₗ[k] V) (n p q a c m : ℕ)
    (hp : d*a=p) (hq : d*c=q) (hn : d*m=n) (h : p+q=n) (hs : a+c=m) (x : C.carrier n) :
    TensorProduct.map (liftAt k V C d f a p hp) (liftAt k V C d f c q hq) (C.comul n p q h x) =
      delta k V (sign k d) m a c hs (liftAt k V C d f m n hn x) := by
  subst p
  subst q
  subst n
  exact lift_map k V C d f m a c hs x

private theorem liftAt_zero (C : GradedCocommCoalgebra k) (d : ℕ) (f : C.carrier (d*1) →ₗ[k] V)
    (m : ℕ) (hm : m=0) (hn : d*m=0) (x : C.carrier 0) :
    epsilonAt k V (sign k d) m hm (liftAt k V C d f m 0 hn x) = C.counit x := by
  subst m
  rfl

private def genOne (s : k) : eigen k V s 1 ≃ₗ[k] V :=
  (LinearEquiv.ofTop _ (top_unique (by
    intro x _
    exact (mem_eigen k V s 1 x).mpr (fun i hi => by omega)))).trans (TensorProduct.lid k V)

private def genAt (s : k) (m : ℕ) (hm : m=1) : eigen k V s m ≃ₗ[k] V :=
  hm.symm ▸ genOne k V s

private theorem liftAt_one (C : GradedCocommCoalgebra k) (d : ℕ) (f : C.carrier (d*1) →ₗ[k] V)
    (m : ℕ) (hm : m=1) (hn : d*m=d*1) (x : C.carrier (d*1)) :
    genAt k V (sign k d) m hm (liftAt k V C d f m (d*1) hn x) = f x := by
  subst m
  exact iterate_one C d f x

private def projection (b : Bool) : gradedSub k V b (width b*1) ≃ₗ[k] V :=
  (toEigen k V b (width b*1) (good_mul b 1)).trans
    (genAt k V (sign k (width b)) (length b (width b*1)) (length_mul b 1))

private def liftGraded (b : Bool) (C : GradedCocommCoalgebra k)
    (f : C.carrier (width b*1) →ₗ[k] V) (n : ℕ) : C.carrier n →ₗ[k] gradedSub k V b n :=
  if h : good b n then
    (toEigen k V b n h).symm.toLinearMap.comp
      (liftAt k V C (width b) f (length b n) n (degree_eq b n h))
  else 0

private def hom (b : Bool) (C : GradedCocommCoalgebra k) (f : C.carrier (width b*1) →ₗ[k] V) :
    GradedCoalgHom C (target k V b) where
  toFun := liftGraded k V b C f
  map_counit := by
    have h0 : good b 0 := by cases b <;> decide
    apply LinearMap.ext
    intro x
    change gradedCounit k V b (liftGraded k V b C f 0 x) = C.counit x
    simp only [gradedCounit, LinearEquiv.trans_apply, liftGraded, dif_pos h0, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact liftAt_zero k V C (width b) f (length b 0) (length_zero b) (degree_eq b 0 h0) x
  map_comul n p q h := by
    by_cases hp : good b p
    · by_cases hq : good b q
      · have hn := good_sum b n p q h hp hq
        apply LinearMap.ext
        intro x
        change TensorProduct.map (liftGraded k V b C f p) (liftGraded k V b C f q)
            (C.comul n p q h x) = gradedDelta k V b n p q h (liftGraded k V b C f n x)
        simp only [gradedDelta, liftGraded, dif_pos hp, dif_pos hq, dif_pos hn, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, TensorProduct.map_comp]
        exact congrArg _ (liftAt_map k V C (width b) f n p q
          (length b p) (length b q) (length b n) (degree_eq b p hp) (degree_eq b q hq)
          (degree_eq b n hn) h (length_sum b n p q h hp hq) x)
      · letI : Subsingleton ((target k V b).carrier q) := badSubsingleton k V b q hq
        exact Subsingleton.elim _ _
    · letI : Subsingleton ((target k V b).carrier p) := badSubsingleton k V b p hp
      exact Subsingleton.elim _ _

private theorem hom_proj (b : Bool) (C : GradedCocommCoalgebra k)
    (f : C.carrier (width b*1) →ₗ[k] V) :
    (projection k V b).toLinearMap.comp ((hom k V b C f).toFun (width b*1)) = f := by
  apply LinearMap.ext
  intro x
  change projection k V b (liftGraded k V b C f (width b*1) x) = f x
  simp only [projection, LinearEquiv.trans_apply, liftGraded, dif_pos (good_mul b 1),
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact liftAt_one k V C (width b) f (length b (width b*1)) (length_mul b 1)
    (degree_eq b (width b*1) (good_mul b 1)) x

private theorem gradedDelta_injective (b : Bool) (n p q : ℕ) (h : p+q=n)
    (hp : good b p) (hq : good b q) : Function.Injective (gradedDelta k V b n p q h) := by
  intro x y he
  simp only [gradedDelta, dif_pos hp, dif_pos hq, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at he
  have he' := (TensorProduct.congr (toEigen k V b p hp).symm (toEigen k V b q hq).symm).injective he
  have hv := congrArg (TensorProduct.map
    (eigen k V (sign k (width b)) (length b p)).subtype
    (eigen k V (sign k (width b)) (length b q)).subtype) he'
  rw [delta_apply, delta_apply] at hv
  exact (toEigen k V b n (good_sum b n p q h hp hq)).injective
    (Subtype.ext ((merge k V (length b p) (length b q) (length_sum b n p q h hp hq)).symm.injective hv))

private theorem hom_ext {C G : GradedCocommCoalgebra k} (F H : GradedCoalgHom C G)
    (h : ∀ n, F.toFun n = H.toFun n) : F = H := by
  cases F with
  | mk F fc fm =>
    cases H with
    | mk H hc hm =>
      change ∀ n, F n = H n at h
      cases funext h
      rfl

private theorem universal (b : Bool) (C : GradedCocommCoalgebra k)
    (f : C.carrier (width b*1) →ₗ[k] V) :
    ∃! F : GradedCoalgHom C (target k V b),
      (projection k V b).toLinearMap.comp (F.toFun (width b*1)) = f := by
  let H := hom k V b C f
  refine ⟨H, hom_proj k V b C f, ?_⟩
  intro F hF
  have hgen : F.toFun (width b*1) = H.toFun (width b*1) := by
    apply LinearMap.ext
    intro x
    apply (projection k V b).injective
    exact DFunLike.congr_fun (hF.trans (hom_proj k V b C f).symm) x
  have hbase : F.toFun 0 = H.toFun 0 := by
    apply LinearMap.ext
    intro x
    apply (target k V b).counit.injective
    exact DFunLike.congr_fun (F.map_counit.trans H.map_counit.symm) x
  have hmul : ∀ m, F.toFun (width b*m) = H.toFun (width b*m) := by
    intro m
    induction m with
    | zero => exact hbase
    | succ m ih =>
      have hsplit : width b*m + width b*1 = width b*(m+1) := (Nat.mul_add ..).symm
      apply LinearMap.ext
      intro x
      apply gradedDelta_injective k V b _ _ _ hsplit (good_mul b m) (good_mul b 1)
      change (target k V b).comul _ _ _ hsplit (F.toFun _ x) =
        (target k V b).comul _ _ _ hsplit (H.toFun _ x)
      change ((target k V b).comul _ _ _ hsplit).comp (F.toFun _) x =
        ((target k V b).comul _ _ _ hsplit).comp (H.toFun _) x
      rw [← F.map_comul _ _ _ hsplit, ← H.map_comul _ _ _ hsplit, ih, hgen]
  apply hom_ext k F H
  intro n
  by_cases hn : good b n
  · have h := degree_eq b n hn
    rw [← h]
    exact hmul (length b n)
  · letI : Subsingleton ((target k V b).carrier n) := badSubsingleton k V b n hn
    exact Subsingleton.elim _ _

end UniversalProperty

section Comparison

variable (k V : Type) [Field k] [AddCommGroup V] [Module k V]

private theorem sign_one : sign k 1 = -1 := by
  simp only [sign, Nat.mul_one, pow_one]

private theorem sign_two : sign k 2 = 1 := by
  change (-1 : k)^(2+2) = 1
  rw [pow_add, neg_one_sq, one_mul]

private theorem eigen_alt (n : ℕ) : eigen k V (-1) n = AltSubspace k V n := by
  apply SetLike.ext
  intro x
  rw [mem_eigen]
  change (∀ i (h : i+1<n), swapAdj k V n i h x = (-1 : k) • x) ↔
    (∀ i (h : i+1<n), swapAdj k V n i h x = -x)
  simp only [neg_one_smul]

private theorem eigen_sym (n : ℕ) : eigen k V 1 n = SymSubspace k V n := by
  apply SetLike.ext
  intro x
  rw [mem_eigen]
  change (∀ i (h : i+1<n), swapAdj k V n i h x = (1 : k) • x) ↔
    (∀ i (h : i+1<n), swapAdj k V n i h x = x)
  simp only [one_smul]

private def altEquiv (n : ℕ) : (target k V false).carrier n ≃ₗ[k] AltSubspace k V n :=
  subEquiv k (show gradedSub k V false n = AltSubspace k V n by
    change eigen k V (sign k 1) n = AltSubspace k V n
    rw [sign_one, eigen_alt])

private def dividedEquiv (n : ℕ) : (target k V true).carrier n ≃ₗ[k] DivPowSub k V n :=
  subEquiv k (show gradedSub k V true n = DivPowSub k V n by
    change (if n%2=0 then eigen k V (sign k 2) (n/2) else ⊥) =
      (if n%2=0 then SymSubspace k V (n/2) else ⊥)
    rw [sign_two, eigen_sym])

private theorem altProjection :
    (projection k V false).toLinearMap =
      (altDegOneEquiv k V).toLinearMap.comp (altEquiv k V 1).toLinearMap := by
  apply LinearMap.ext
  intro x
  let y : gradedSub k V false 1 := x
  have hg : good false 1 := by trivial
  change TensorProduct.lid k V ((toEigen k V false 1 hg y).val) =
    TensorProduct.lid k V ((altEquiv k V 1 y).val)
  apply congrArg (TensorProduct.lid k V)
  unfold toEigen altEquiv
  calc
    _ = y.val := subEquiv_val k _ y
    _ = _ := (subEquiv_val k _ y).symm

private theorem dividedProjection :
    (projection k V true).toLinearMap =
      (divPowDegTwoEquiv k V).toLinearMap.comp (dividedEquiv k V 2).toLinearMap := by
  apply LinearMap.ext
  intro x
  let y : gradedSub k V true 2 := x
  have hg : good true 2 := by decide
  change TensorProduct.lid k V ((toEigen k V true 2 hg y).val) =
    TensorProduct.lid k V ((dividedEquiv k V 2 y).val)
  apply congrArg (TensorProduct.lid k V)
  unfold toEigen dividedEquiv
  calc
    _ = y.val := subEquiv_val k _ y
    _ = _ := (subEquiv_val k _ y).symm

end Comparison

theorem main_proof :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V], (2 : k) ≠ 0 →
      (∃ (E : GradedCocommCoalgebra k) (eE : ∀ n, E.carrier n ≃ₗ[k] AltSubspace k V n),
        ∀ (C : GradedCocommCoalgebra k) (f : C.carrier 1 →ₗ[k] V),
          ∃! Φ : GradedCoalgHom C E,
            (altDegOneEquiv k V).toLinearMap.comp
              ((eE 1).toLinearMap.comp (Φ.toFun 1)) = f) ∧
      (∃ (G : GradedCocommCoalgebra k) (eG : ∀ n, G.carrier n ≃ₗ[k] DivPowSub k V n),
        ∀ (C : GradedCocommCoalgebra k) (f : C.carrier 2 →ₗ[k] V),
          ∃! Φ : GradedCoalgHom C G,
            (divPowDegTwoEquiv k V).toLinearMap.comp
              ((eG 2).toLinearMap.comp (Φ.toFun 2)) = f) := by
  intro k V hk hV hM htwo
  constructor
  · refine ⟨target k V false, altEquiv k V, ?_⟩
    intro C f
    have hp (F : GradedCoalgHom C (target k V false)) :
        (altDegOneEquiv k V).toLinearMap.comp
            ((altEquiv k V 1).toLinearMap.comp (F.toFun 1)) =
          (projection k V false).toLinearMap.comp (F.toFun (width false*1)) := by
      calc
        _ = ((altDegOneEquiv k V).toLinearMap.comp (altEquiv k V 1).toLinearMap).comp
            (F.toFun 1) :=
          (LinearMap.comp_assoc (F.toFun 1) (altEquiv k V 1).toLinearMap
            (altDegOneEquiv k V).toLinearMap).symm
        _ = _ := congrArg (fun g : (target k V false).carrier 1 →ₗ[k] V =>
          g.comp (F.toFun 1)) (altProjection k V).symm
    obtain ⟨F, hF, huniq⟩ := universal k V false C f
    refine ⟨F, (hp F).trans hF, ?_⟩
    intro F' hF'
    exact huniq F' ((hp F').symm.trans hF')
  · refine ⟨target k V true, dividedEquiv k V, ?_⟩
    intro C f
    have hp (F : GradedCoalgHom C (target k V true)) :
        (divPowDegTwoEquiv k V).toLinearMap.comp
            ((dividedEquiv k V 2).toLinearMap.comp (F.toFun 2)) =
          (projection k V true).toLinearMap.comp (F.toFun (width true*1)) := by
      calc
        _ = ((divPowDegTwoEquiv k V).toLinearMap.comp (dividedEquiv k V 2).toLinearMap).comp
            (F.toFun 2) :=
          (LinearMap.comp_assoc (F.toFun 2) (dividedEquiv k V 2).toLinearMap
            (divPowDegTwoEquiv k V).toLinearMap).symm
        _ = _ := congrArg (fun g : (target k V true).carrier 2 →ₗ[k] V =>
          g.comp (F.toFun 2)) (dividedProjection k V).symm
    obtain ⟨F, hF, huniq⟩ := universal k V true C f
    refine ⟨F, (hp F).trans hF, ?_⟩
    intro F' hF'
    exact huniq F' ((hp F').symm.trans hF')

end

end GradedTensorProof

theorem OMA.solution : type_of% @OMA.S_mo_178138.main := GradedTensorProof.main_proof
