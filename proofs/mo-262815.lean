import OMAStatements.S_mo_262815

namespace Sol

open OMA.S_mo_262815

theorem part_a (T : Window) (t : T.U × T.V) : differential T (boundary T t) = 0 := by
  have h1 := T.squareB t.1
  have h2 := T.squareA t.2
  have h3 := T.naturality t.2
  refine Prod.ext ?_ ?_
  · show (T.b₀ - T.b₁) ((T.u₀ - T.u₁) t.1 + T.d t.2) - T.e ((T.v₀ - T.v₁) t.2) = 0
    rw [map_add, h1, h3, zero_add, sub_self]
  · show (T.a₀ - T.a₁) ((T.v₀ - T.v₁) t.2) = 0
    exact h2

theorem part_b (T : Window) (z : Raw T) :
    (∃ x : Descent T, forgetData x = z) ↔ differential T z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    have ht := x.iso.target
    have hc := x.coherence
    refine Prod.ext ?_ ?_
    · show (T.b₀ - T.b₁) x.obj - T.e x.iso.label = 0
      rw [AddMonoidHom.sub_apply, show T.b₀ x.obj - T.b₁ x.obj - T.e x.iso.label
          = T.b₀ x.obj - (T.b₁ x.obj + T.e x.iso.label) by abel, ht, sub_self]
    · show (T.a₀ - T.a₁) x.iso.label = 0
      rw [AddMonoidHom.sub_apply, hc, sub_self]
  · intro h
    have h1 : (T.b₀ - T.b₁) z.1 - T.e z.2 = 0 := congrArg Prod.fst h
    have h2 : (T.a₀ - T.a₁) z.2 = 0 := congrArg Prod.snd h
    rw [AddMonoidHom.sub_apply] at h1 h2
    refine ⟨⟨z.1, ⟨z.2, ?_⟩, sub_eq_zero.mp h2⟩, rfl⟩
    apply eq_of_sub_eq_zero
    rw [show T.b₁ z.1 + T.e z.2 - T.b₀ z.1 = -(T.b₀ z.1 - T.b₁ z.1 - T.e z.2) by abel, h1,
      neg_zero]

theorem part_c (T : Window) (x y : Raw T) :
    Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t := by
  constructor
  · rintro ⟨c⟩
    have ht := c.iso.target
    have hc := c.commutes
    refine ⟨(c.obj, c.iso.label), Prod.ext ?_ ?_⟩
    · show y.1 - x.1 = (T.u₀ - T.u₁) c.obj + T.d c.iso.label
      rw [AddMonoidHom.sub_apply]
      apply eq_of_sub_eq_zero
      rw [show y.1 - x.1 - (T.u₀ c.obj - T.u₁ c.obj + T.d c.iso.label)
          = (y.1 + T.u₁ c.obj) - (x.1 + T.u₀ c.obj + T.d c.iso.label) by abel, ht, sub_self]
    · show y.2 - x.2 = (T.v₀ - T.v₁) c.iso.label
      rw [AddMonoidHom.sub_apply]
      apply eq_of_sub_eq_zero
      rw [show y.2 - x.2 - (T.v₀ c.iso.label - T.v₁ c.iso.label)
          = (y.2 + T.v₁ c.iso.label) - (x.2 + T.v₀ c.iso.label) by abel, hc, sub_self]
  · rintro ⟨t, ht⟩
    have h1 : y.1 - x.1 = (T.u₀ - T.u₁) t.1 + T.d t.2 := congrArg Prod.fst ht
    have h2 : y.2 - x.2 = (T.v₀ - T.v₁) t.2 := congrArg Prod.snd ht
    rw [AddMonoidHom.sub_apply] at h1 h2
    refine ⟨⟨t.1, ⟨t.2, ?_⟩, ?_⟩⟩
    · apply eq_of_sub_eq_zero
      rw [show x.1 + T.u₀ t.1 + T.d t.2 - (y.1 + T.u₁ t.1)
          = -((y.1 - x.1) - (T.u₀ t.1 - T.u₁ t.1 + T.d t.2)) by abel, h1, sub_self, neg_zero]
    · show x.2 + T.v₀ t.2 = y.2 + T.v₁ t.2
      apply eq_of_sub_eq_zero
      rw [show x.2 + T.v₀ t.2 - (y.2 + T.v₁ t.2)
          = -((y.2 - x.2) - (T.v₀ t.2 - T.v₁ t.2)) by abel, h2, sub_self, neg_zero]

theorem descent_ext {S : Window} (x y : Descent S) (h : forgetData x = forgetData y) :
    x = y := by
  obtain ⟨xo, ⟨xl, xt⟩, xc⟩ := x
  obtain ⟨yo, ⟨yl, yt⟩, yc⟩ := y
  simp only [forgetData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

def toCyc {J : Type} (T : J → Window) (x : Σ i, Descent (T i)) : Σ i, Cycles (T i) :=
  ⟨x.1, ⟨forgetData x.2, (part_b (T x.1) _).mp ⟨x.2, rfl⟩⟩⟩

theorem toCyc_bij {J : Type} (T : J → Window) : Function.Bijective (toCyc T) := by
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := congrArg Sigma.fst h
    subst hij
    have h3 : forgetData x = forgetData y :=
      eq_of_heq (congr_arg_heq (fun c : (Σ i, Cycles (T i)) => c.2.val) h)
    rw [descent_ext x y h3]
  · rintro ⟨i, ⟨z, hz⟩⟩
    obtain ⟨x, hx⟩ := (part_b (T i) z).mpr hz
    subst hx
    exact ⟨⟨i, x⟩, rfl⟩

theorem rel_iff {J : Type} (T : J → Window) (r : ∀ i j, Set (Raw (T i) → Raw (T j)))
    (a b : Σ i, Descent (T i)) :
    descRel T r a b ↔ cohomRel T r (toCyc T a) (toCyc T b) := by
  constructor
  · rintro ⟨k, f, g, hf, hg, hc⟩
    exact ⟨k, f, g, hf, hg, (part_c _ _ _).mp hc⟩
  · rintro ⟨k, f, g, hf, hg, hc⟩
    exact ⟨k, f, g, hf, hg, (part_c _ _ _).mpr hc⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  refine ⟨fun T => ⟨Sol.part_a T, Sol.part_b T, Sol.part_c T⟩, ?_⟩
  intro J T r
  refine ⟨Quot.congr (Equiv.ofBijective (Sol.toCyc T) (Sol.toCyc_bij T)) (Sol.rel_iff T r), ?_⟩
  intro i x
  exact ⟨(Sol.part_b (T i) _).mp ⟨x, rfl⟩, rfl⟩
