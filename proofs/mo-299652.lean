import OMAStatements.S_mo_299652
import Mathlib

namespace Sol

open OMA.S_mo_299652

theorem val_add {g : Nat} (s t : Ext3 g) (a b c : SympIdx g) :
    (ext3Add s t).val a b c = s.val a b c + t.val a b c := rfl

theorem val_neg {g : Nat} (t : Ext3 g) (a b c : SympIdx g) :
    (ext3Neg t).val a b c = - t.val a b c := rfl

theorem scale_val {g : Nat} (k : Int) (t : Ext3 g) (a b c : SympIdx g) :
    (ext3Scale k t).val a b c = k * t.val a b c := rfl

theorem wedge3_val {g : Nat} (u v w : VecH g) (a b c : SympIdx g) :
    (wedge3 u v w).val a b c =
      u a * v b * w c - u a * v c * w b
      - u b * v a * w c + u b * v c * w a
      + u c * v a * w b - u c * v b * w a := rfl

theorem eX_inr {g : Nat} (i a : Fin g) : eX i (Sum.inr a) = 0 := rfl

theorem eY_inl {g : Nat} (i a : Fin g) : eY i (Sum.inl a) = 0 := rfl

theorem eX_inl {g : Nat} (i a : Fin g) : eX i (Sum.inl a) = if a = i then 1 else 0 := rfl

theorem eY_inr {g : Nat} (i a : Fin g) : eY i (Sum.inr a) = if a = i then 1 else 0 := rfl

theorem coord_add {g : Nat} (i j : Fin g) (s t : Ext3 g) :
    coord i j (ext3Add s t) = coord i j s + coord i j t := rfl

theorem coord_neg {g : Nat} (i j : Fin g) (t : Ext3 g) :
    coord i j (ext3Neg t) = - coord i j t := rfl

theorem mixed_zero {g : Nat} : mixed (@ext3Zero g) := by
  intro a b c
  exact ⟨rfl, rfl⟩

theorem mixed_add {g : Nat} {s t : Ext3 g} (hs : mixed s) (ht : mixed t) :
    mixed (ext3Add s t) := by
  intro a b c
  obtain ⟨h1, h2⟩ := hs a b c
  obtain ⟨h3, h4⟩ := ht a b c
  refine ⟨?_, ?_⟩
  · rw [val_add]; omega
  · rw [val_add]; omega

theorem mixed_neg {g : Nat} {t : Ext3 g} (ht : mixed t) : mixed (ext3Neg t) := by
  intro a b c
  obtain ⟨h1, h2⟩ := ht a b c
  refine ⟨?_, ?_⟩
  · rw [val_neg]; omega
  · rw [val_neg]; omega

theorem bp_mixed {g : Nat} (i j : Fin g) : mixed (wedge3 (eX i) (eY i) (eY j)) := by
  intro a b c
  refine ⟨?_, ?_⟩
  · first
    | (rw [wedge3_val]; simp [eX_inr, eY_inl]; done)
    | (simp [wedge3, eX, eY]; done)
  · first
    | (rw [wedge3_val]; simp [eX_inr, eY_inl]; done)
    | (simp [wedge3, eX, eY]; done)

theorem bp_coord {g : Nat} (i j : Fin g) : coord i j (wedge3 (eX i) (eY i) (eY j)) = 0 := by
  show (wedge3 (eX i) (eY i) (eY j)).val (Sum.inl i) (Sum.inl j) (Sum.inr i) = 0
  first
  | (rw [wedge3_val]; simp [eX_inr, eY_inl]; done)
  | (simp [wedge3, eX, eY]; done)

theorem part2_mixed {g : Nat} (m : Int) (i j : Fin g) :
    mixed (ext3Scale m (wedge3 (eX i) (eX j) (eY i))) := by
  intro a b c
  refine ⟨?_, ?_⟩
  · first
    | (rw [scale_val, wedge3_val]; simp [eX_inr, eY_inl]; done)
    | (simp [ext3Scale, wedge3, eX, eY]; done)
  · first
    | (rw [scale_val, wedge3_val]; simp [eX_inr, eY_inl]; done)
    | (simp [ext3Scale, wedge3, eX, eY]; done)

theorem part2_coord {g : Nat} (m : Int) (i j : Fin g) (hij : i ≠ j) :
    coord i j (ext3Scale m (wedge3 (eX i) (eX j) (eY i))) = m := by
  show (ext3Scale m (wedge3 (eX i) (eX j) (eY i))).val (Sum.inl i) (Sum.inl j) (Sum.inr i) = m
  have hji : j ≠ i := fun h => hij h.symm
  have e1 : eX i (Sum.inl i) = 1 := by
    first | (rw [eX_inl, if_pos rfl]) | (simp [eX_inl]; done)
  have e2 : eX j (Sum.inl j) = 1 := by
    first | (rw [eX_inl, if_pos rfl]) | (simp [eX_inl]; done)
  have e3 : eY i (Sum.inr i) = 1 := by
    first | (rw [eY_inr, if_pos rfl]) | (simp [eY_inr]; done)
  have e4 : eX i (Sum.inl j) = 0 := by
    first | (rw [eX_inl, if_neg hji]) | (simp [eX_inl, hji]; done)
  have e5 : eX j (Sum.inl i) = 0 := by
    first | (rw [eX_inl, if_neg hij]) | (simp [eX_inl, hij]; done)
  rw [scale_val, wedge3_val]
  first
  | (rw [e1, e2, e3, e4, e5, eX_inr, eX_inr, eY_inl, eY_inl]; ring)
  | (simp only [e1, e2, e3, e4, e5, eX_inr, eY_inl]; ring)
  | (simp [e1, e2, e3, e4, e5, eX_inr, eY_inl]; done)
  | (simp [eX_inr, eY_inl, eX_inl, eY_inr, hij, hji]; done)

theorem part1 {I : Type} {g : Nat} {G : OMA.S_mo_299652.Grp I} (τ : JohnsonHom G g) (f : I)
    (i j : Fin g) (hf : τ.toFun f = wedge3 (eX i) (eY i) (eY j)) (x : I)
    (hx : Generated τ f x) : mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0 := by
  induction hx with
  | ker x h =>
    rw [h]
    exact ⟨mixed_zero, rfl⟩
  | bp =>
    rw [hf]
    exact ⟨bp_mixed i j, bp_coord i j⟩
  | prod x y _ _ ihx ihy =>
    obtain ⟨hmx, hcx⟩ := ihx
    obtain ⟨hmy, hcy⟩ := ihy
    rw [τ.map_mul]
    refine ⟨mixed_add hmx hmy, ?_⟩
    rw [coord_add]
    omega
  | inv x _ ih =>
    obtain ⟨hm, hc⟩ := ih
    rw [τ.map_inv]
    refine ⟨mixed_neg hm, ?_⟩
    rw [coord_neg]
    omega

end Sol

open OMA.S_mo_299652 in
theorem OMA.solution : type_of% @OMA.S_mo_299652.main := by
  intro g i j hij I G τ hsurj f hf
  refine ⟨fun x hx => Sol.part1 τ f i j hf x hx, ?_, ?_⟩
  · intro m
    obtain ⟨x, hx⟩ := hsurj (ext3Scale m (wedge3 (eX i) (eX j) (eY i)))
    refine ⟨x, ?_, ?_⟩
    · rw [hx]
      exact Sol.part2_mixed m i j
    · rw [hx]
      exact Sol.part2_coord m i j hij
  · intro x y hne hgen
    have h := (Sol.part1 τ f i j hf _ hgen).2
    rw [τ.map_mul, τ.map_inv, Sol.coord_add, Sol.coord_neg] at h
    omega
