import OMAStatements.S_mo_277892
import Mathlib

namespace Sol

/-- The subgroup of `ℤ` that is everything when `p` holds and zero otherwise. -/
def sg (p : Prop) : AddSubgroup ℤ where
  carrier := {x | p ∨ x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rcases ha with ha | ha
    · exact Or.inl ha
    · rcases hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr (by rw [ha, hb]; rfl)
  zero_mem' := Or.inr rfl
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (by rw [ha]; rfl)

theorem mem_sg (p : Prop) (x : ℤ) : x ∈ sg p ↔ p ∨ x = 0 := Iff.rfl

theorem triv_sg (p : Prop) (hp : ¬ p) (x : ↥(sg p)) : x = 0 :=
  Subtype.ext (((mem_sg p x).mp x.2).resolve_left hp)

/-- The identity of `ℤ` restricted to `sg p → sg q` when `p → q`, and zero otherwise. -/
noncomputable def incl0 (p q : Prop) : ↥(sg p) →+ ↥(sg q) :=
  AddMonoidHom.mk'
    (fun x => ⟨@ite ℤ (p → q) (Classical.propDecidable _) (x : ℤ) 0, by
      by_cases h : p → q
      · rw [if_pos h]
        rcases (mem_sg p x).mp x.2 with hp | h0
        · exact Or.inl (h hp)
        · exact Or.inr h0
      · rw [if_neg h]
        exact Or.inr rfl⟩)
    (by
      intro x y
      apply Subtype.ext
      by_cases h : p → q
      · simp only [if_pos h, AddSubgroup.coe_add]
      · simp only [if_neg h, AddSubgroup.coe_add, add_zero])

theorem coe_incl0 (p q : Prop) (x : ↥(sg p)) :
    ((incl0 p q x : ↥(sg q)) : ℤ) = @ite ℤ (p → q) (Classical.propDecidable _) (x : ℤ) 0 :=
  rfl

theorem exact_sg (p q r : Prop) (h : q → (p ↔ ¬ r)) (x : ↥(sg q)) :
    incl0 q r x = 0 ↔ ∃ y : ↥(sg p), incl0 p q y = x := by
  rcases (mem_sg q x).mp x.2 with hq | hx0
  · by_cases hr : r
    · have hp : ¬ p := fun hp => (h hq).mp hp hr
      constructor
      · intro hz
        refine ⟨0, ?_⟩
        rw [map_zero]
        apply Subtype.ext
        have h1 := congrArg Subtype.val hz
        rw [coe_incl0, if_pos (fun _ => hr)] at h1
        rw [h1]
        rfl
      · rintro ⟨y, rfl⟩
        have hy : (y : ℤ) = 0 := ((mem_sg p y).mp y.2).resolve_left hp
        apply Subtype.ext
        rw [coe_incl0, coe_incl0, hy]
        by_cases h2 : q → r
        · rw [if_pos h2]
          by_cases h3 : p → q
          · rw [if_pos h3]
            rfl
          · rw [if_neg h3]
            rfl
        · rw [if_neg h2]
          rfl
    · have hp : p := (h hq).mpr hr
      constructor
      · intro _
        refine ⟨⟨(x : ℤ), Or.inl hp⟩, ?_⟩
        apply Subtype.ext
        rw [coe_incl0, if_pos (fun _ => hq)]
      · intro _
        apply Subtype.ext
        rw [coe_incl0, if_neg (fun hqr => hr (hqr hq))]
        rfl
  · have hx : x = 0 := Subtype.ext hx0
    subst hx
    constructor
    · intro _
      exact ⟨0, map_zero _⟩
    · intro _
      exact map_zero _

def P (m : ℤ) (i : ℕ) (k : ℤ) : Prop := i = 1 ∧ k ≤ m - 2

def Q (m : ℤ) (i : ℕ) (k : ℤ) : Prop := i = 0 ∧ k = m - 1

noncomputable def ex (m : ℤ) : OMA.S_mo_277892.HyperplaneCohomSeq where
  HX i k := ↥(sg (P m i k))
  HXH i k := ↥(sg (Q m i k))
  addX i k := AddSubgroup.toAddCommGroup (sg (P m i k))
  addXH i k := AddSubgroup.toAddCommGroup (sg (Q m i k))
  mulH i k := incl0 (P m i (k - 1)) (P m i k)
  res i k := incl0 (P m i k) (Q m i k)
  conn i k := incl0 (Q m i k) (P m (i + 1) (k - 1))
  exact_X i k x := exact_sg (P m i (k - 1)) (P m i k) (Q m i k) (by
    intro hq
    unfold P Q at *
    constructor
    · intro _
      omega
    · intro _
      omega) x
  exact_XH i k y := exact_sg (P m i k) (Q m i k) (P m (i + 1) (k - 1)) (by
    intro hq
    unfold P Q at *
    constructor
    · intro _
      omega
    · intro hh
      exfalso
      apply hh
      omega) y
  exact_conn i k z := exact_sg (Q m i k) (P m (i + 1) (k - 1)) (P m (i + 1) k) (by
    intro hq
    unfold P Q at *
    constructor
    · intro _
      omega
    · intro _
      omega) z

theorem claim1 (S : OMA.S_mo_277892.HyperplaneCohomSeq) (m : ℤ)
    (h : OMA.S_mo_277892.IsCMRegular S.HX S.addX m) :
    OMA.S_mo_277892.IsCMRegular S.HXH S.addXH m := by
  intro i hi y
  have key : ∀ k : ℤ, k = m - ((i + 1 : ℕ) : ℤ) →
      ∀ x : S.HX (i + 1) k, x = (S.addX (i + 1) k).zero := by
    intro k hk
    subst hk
    exact h (i + 1) (by omega)
  have hc := key (m - (i : ℤ) - 1) (by omega) (S.conn i (m - i) y)
  obtain ⟨x, hx⟩ := (S.exact_XH i (m - i) y).mp hc
  rw [← hx, h i hi x]
  letI := S.addX
  letI := S.addXH
  exact map_zero (S.res i (m - i))

theorem claim2_pt (S : OMA.S_mo_277892.HyperplaneCohomSeq) (i : ℕ) (k : ℤ) :
    (∀ y : S.HXH i k, y = (S.addXH i k).zero) ↔
      Function.Surjective (S.mulH i k) ∧ Function.Injective (S.mulH (i + 1) k) := by
  letI := S.addX
  letI := S.addXH
  constructor
  · intro hy
    refine ⟨fun x => (S.exact_X i k x).mp (hy _), ?_⟩
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := (S.exact_conn i k z).mp hz
    rw [hy y]
    exact map_zero _
  · rintro ⟨hs, hinj⟩ y
    have h1 : S.conn i k y = 0 := by
      apply hinj
      rw [map_zero]
      exact (S.exact_conn i k _).mpr ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (S.exact_XH i k y).mp h1
    obtain ⟨x', rfl⟩ := hs x
    exact (S.exact_X i k _).mpr ⟨x', rfl⟩

theorem claim2 (S : OMA.S_mo_277892.HyperplaneCohomSeq) (m : ℤ) :
    OMA.S_mo_277892.IsCMRegular S.HXH S.addXH (m - 1) ↔
      (∀ i : ℕ, 1 ≤ i →
        Function.Surjective (S.mulH i (m - 1 - i)) ∧
        Function.Injective (S.mulH (i + 1) (m - 1 - i))) := by
  unfold OMA.S_mo_277892.IsCMRegular
  exact forall_congr' fun i => forall_congr' fun _ => claim2_pt S i (m - 1 - i)

theorem claim3 (m : ℤ) :
    OMA.S_mo_277892.IsCMRegular (ex m).HX (ex m).addX m ∧
      ¬ OMA.S_mo_277892.IsCMRegular (ex m).HX (ex m).addX (m - 1) ∧
      OMA.S_mo_277892.IsCMRegular (ex m).HXH (ex m).addXH (m - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi x
    exact triv_sg (P m i (m - i)) (by unfold P; omega) x
  · intro h
    let x : ↥(sg (P m 1 (m - 1 - ((1 : ℕ) : ℤ)))) := ⟨1, Or.inl ⟨rfl, by omega⟩⟩
    have h2 := h 1 le_rfl x
    have h3 : (1 : ℤ) = 0 := congrArg Subtype.val h2
    omega
  · intro i hi y
    exact triv_sg (Q m i (m - 1 - i)) (by unfold Q; omega) y

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_277892.main :=
  ⟨Sol.claim1, Sol.claim2, fun m => ⟨Sol.ex m, Sol.claim3 m⟩⟩
