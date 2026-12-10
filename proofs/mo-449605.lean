import OMAStatements.S_mo_449605

namespace LocalModule

open OMA.S_mo_449605 CategoryTheory MonoidalCategory
open scoped MonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
theorem comp_assoc_aux {X Y Z P Q R E E' D : C} (f : X ⟶ P) (g : Y ⟶ Q) (h : Z ⟶ R)
    (b₁ : P ⊗ Q ⟶ E) (b₂ : E ⊗ R ⟶ D) (b₃ : Q ⊗ R ⟶ E') (b₄ : P ⊗ E' ⟶ D)
    (H : b₁ ▷ R ≫ b₂ = (α_ P Q R).hom ≫ P ◁ b₃ ≫ b₄) :
    (α_ X Y Z).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ b₃)) ≫ b₄ = (((f ⊗ₘ g) ≫ b₁) ⊗ₘ h) ≫ b₂ := by
  have h1 : ((f ⊗ₘ g) ≫ b₁) ⊗ₘ h = ((f ⊗ₘ g) ⊗ₘ h) ≫ b₁ ▷ R := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : f ⊗ₘ ((g ⊗ₘ h) ≫ b₃) = (f ⊗ₘ (g ⊗ₘ h)) ≫ P ◁ b₃ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2, Category.assoc, Category.assoc, H, associator_naturality_assoc]

omit [BraidedCategory C] in
theorem comp_left_aux {Y Q P : C} (e : 𝟙_ C ⟶ P) (f : Y ⟶ Q) (b : P ⊗ Q ⟶ Q)
    (H : e ▷ Q ≫ b = (λ_ Q).hom) : (λ_ Y).hom ≫ f = (e ⊗ₘ f) ≫ b := by
  rw [tensorHom_def', Category.assoc, H, leftUnitor_naturality]

omit [BraidedCategory C] in
theorem comp_right_aux {Y Q P : C} (e : 𝟙_ C ⟶ P) (f : Y ⟶ Q) (b : Q ⊗ P ⟶ Q)
    (H : Q ◁ e ≫ b = (ρ_ Q).hom) : (ρ_ Y).hom ≫ f = (f ⊗ₘ e) ≫ b := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, H, rightUnitor_naturality]

omit [BraidedCategory C] in
theorem id_comp_aux {P Q D : C} {f : P ⟶ P} {g : Q ⟶ Q} (b : P ⊗ Q ⟶ D) (hf : f = 𝟙 P)
    (hg : g = 𝟙 Q) : (f ⊗ₘ g) ≫ b = b := by
  rw [hf, hg, id_tensorHom_id, Category.id_comp]

variable (A M : C) [MonObj A] [ModObj A M]

/-- The left action, as a morphism from the tensor product. -/
def act : A ⊗ M ⟶ M := ModObj.smul (M := A) (X := M)

omit [BraidedCategory C] in
theorem one_act : η[A] ▷ M ≫ act A M = (λ_ M).hom := ModObj.one_smul (M := A) M

omit [BraidedCategory C] in
theorem mul_act : μ[A] ▷ M ≫ act A M = (α_ A A M).hom ≫ A ◁ act A M ≫ act A M :=
  ModObj.mul_smul (M := A) M

/-- The right action obtained by crossing the algebra to the left. -/
def ract : M ⊗ A ⟶ M := (β_ M A).hom ≫ act A M

theorem mixed_assoc [IsCommMonObj A] :
    act A M ▷ A ≫ ract A M = (α_ A M A).hom ≫ A ◁ ract A M ≫ act A M := by
  have hc : (β_ A A).hom ▷ M ≫ μ[A] ▷ M = μ[A] ▷ M := by
    rw [← comp_whiskerRight, IsCommMonObj.mul_comm]
  have ha : A ◁ act A M ≫ act A M = (α_ A A M).inv ≫ μ[A] ▷ M ≫ act A M := by
    rw [mul_act, Iso.inv_hom_id_assoc]
  unfold ract
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [ha, Iso.hom_inv_id_assoc, reassoc_of% hc]

theorem ract_assoc [IsCommMonObj A] :
    ract A M ▷ A ≫ ract A M = (α_ M A A).hom ≫ M ◁ μ[A] ≫ ract A M := by
  have ha : (α_ A A M).inv ≫ μ[A] ▷ M ≫ act A M = A ◁ act A M ≫ act A M := by
    rw [mul_act, Iso.inv_hom_id_assoc]
  have h1 : ract A M ▷ A = (β_ M A).hom ▷ A ≫ act A M ▷ A := by
    unfold ract
    rw [comp_whiskerRight]
  rw [h1, Category.assoc, mixed_assoc]
  unfold ract
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc]
  rw [ha]

theorem ract_one : M ◁ η[A] ≫ ract A M = (ρ_ M).hom := by
  unfold ract
  rw [BraidedCategory.braiding_naturality_right_assoc, one_act, braiding_leftUnitor]

/-- The binary operations. -/
def bin : (a b c : Bool) → a.toNat + b.toNat = c.toNat →
    (colorObject A M a ⊗ colorObject A M b ⟶ colorObject A M c)
  | false, false, false, _ => μ[A]
  | false, true, true, _ => act A M
  | true, false, true, _ => ract A M
  | false, false, true, h => absurd h (by decide)
  | false, true, false, h => absurd h (by decide)
  | true, false, false, h => absurd h (by decide)
  | true, true, false, h => absurd h (by decide)
  | true, true, true, h => absurd h (by decide)

/-- The operation of a tree. -/
def op : (t : TensorTree) → (c : Bool) → t.markedInputs = c.toNat →
    (t.eval A M ⟶ colorObject A M c)
  | .unit, false, _ => η[A]
  | .unit, true, h => absurd h (by decide)
  | .leaf false, false, _ => 𝟙 A
  | .leaf true, true, _ => 𝟙 M
  | .leaf false, true, h => absurd h (by decide)
  | .leaf true, false, h => absurd h (by decide)
  | .node s t, false, h =>
      (op s false (Nat.eq_zero_of_add_eq_zero_right h) ⊗ₘ
        op t false (Nat.eq_zero_of_add_eq_zero_left h)) ≫ bin A M false false false rfl
  | .node s t, true, h =>
      if hs : s.markedInputs = 0 then
        (op s false hs ⊗ₘ op t true (by
          change s.markedInputs + t.markedInputs = 1 at h
          change t.markedInputs = 1
          omega)) ≫ bin A M false true true rfl
      else
        (op s true (by
          change s.markedInputs + t.markedInputs = 1 at h
          change s.markedInputs = 1
          omega) ⊗ₘ op t false (by
          change s.markedInputs + t.markedInputs = 1 at h
          change t.markedInputs = 0
          omega)) ≫ bin A M true false true rfl

theorem op_node (s t : TensorTree) (a b c : Bool) (hs : s.markedInputs = a.toNat)
    (ht : t.markedInputs = b.toNat) (h : a.toNat + b.toNat = c.toNat)
    (hc : (TensorTree.node s t).markedInputs = c.toNat) :
    op A M (.node s t) c hc = (op A M s a hs ⊗ₘ op A M t b ht) ≫ bin A M a b c h := by
  cases a <;> cases b <;> cases c <;> first
    | exact absurd h (by decide)
    | rfl
    | (rw [op]; exact dif_pos hs)
    | (rw [op]; exact dif_neg (by rw [hs]; decide))

theorem op_leaf (c : Bool) (h : (TensorTree.leaf c).markedInputs = c.toNat) :
    op A M (.leaf c) c h = 𝟙 (colorObject A M c) := by
  cases c <;> rfl

theorem op_bin (a b c : Bool) (h : a.toNat + b.toNat = c.toNat) :
    op A M (.node (.leaf a) (.leaf b)) c h = bin A M a b c h := by
  exact (op_node A M (.leaf a) (.leaf b) a b c rfl rfl h h).trans
    (id_comp_aux _ (op_leaf A M a rfl) (op_leaf A M b rfl))

theorem exists_color {n : ℕ} (h : n ≤ 1) : ∃ b : Bool, n = b.toNat := by
  interval_cases n
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem toNat_le (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide

omit [MonObj A] [ModObj A M] in
theorem move_marked {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (m : BraidMove A M s t f) : s.markedInputs = t.markedInputs := by
  induction m with
  | reassociate s t r => simp only [TensorTree.markedInputs]; omega
  | cross s t => simp only [TensorTree.markedInputs]; omega
  | removeLeftUnit s => simp only [TensorTree.markedInputs]; omega
  | removeRightUnit s => simp only [TensorTree.markedInputs]; omega
  | tensorLeft r _ ih => simp only [TensorTree.markedInputs]; omega
  | tensorRight r _ ih => simp only [TensorTree.markedInputs]; omega

theorem bin_assoc [IsCommMonObj A] (a b d e e' c : Bool) (h1 : a.toNat + b.toNat = e.toNat)
    (h2 : e.toNat + d.toNat = c.toNat) (h3 : b.toNat + d.toNat = e'.toNat)
    (h4 : a.toNat + e'.toNat = c.toNat) :
    bin A M a b e h1 ▷ colorObject A M d ≫ bin A M e d c h2 =
      (α_ _ _ _).hom ≫ colorObject A M a ◁ bin A M b d e' h3 ≫ bin A M a e' c h4 := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases e' <;> cases c <;> first
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)
    | exact absurd h3 (by decide)
    | exact absurd h4 (by decide)
    | exact MonObj.mul_assoc A
    | exact mul_act A M
    | exact mixed_assoc A M
    | exact ract_assoc A M

theorem bin_cross [IsCommMonObj A] (hl : (β_ A M).hom ≫ (β_ M A).hom ≫ act A M = act A M)
    (a b c : Bool) (h1 : a.toNat + b.toNat = c.toNat) (h2 : b.toNat + a.toNat = c.toNat) :
    (β_ (colorObject A M a) (colorObject A M b)).hom ≫ bin A M b a c h2 = bin A M a b c h1 := by
  cases a <;> cases b <;> cases c <;> first
    | exact absurd h1 (by decide)
    | exact IsCommMonObj.mul_comm A
    | exact hl
    | rfl

theorem bin_one_left (c : Bool) (h : false.toNat + c.toNat = c.toNat) :
    η[A] ▷ colorObject A M c ≫ bin A M false c c h = (λ_ (colorObject A M c)).hom := by
  cases c
  · exact MonObj.one_mul A
  · exact one_act A M

theorem bin_one_right (c : Bool) (h : c.toNat + false.toNat = c.toNat) :
    colorObject A M c ◁ η[A] ≫ bin A M c false c h = (ρ_ (colorObject A M c)).hom := by
  cases c
  · exact MonObj.mul_one A
  · exact ract_one A M

theorem equivariant [IsCommMonObj A]
    (hl : (β_ A M).hom ≫ (β_ M A).hom ≫ act A M = act A M)
    {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M} (m : BraidMove A M s t f) :
    ∀ (c : Bool) (hs : s.markedInputs = c.toNat) (ht : t.markedInputs = c.toNat),
      f ≫ op A M t c ht = op A M s c hs := by
  induction m with
  | reassociate s t r =>
    intro c hs ht
    have hc := toNat_le c
    have hs' : s.markedInputs + t.markedInputs + r.markedInputs = c.toNat := hs
    obtain ⟨a, ha⟩ := exists_color (n := s.markedInputs) (by omega)
    obtain ⟨b, hb⟩ := exists_color (n := t.markedInputs) (by omega)
    obtain ⟨d, hd⟩ := exists_color (n := r.markedInputs) (by omega)
    obtain ⟨e, he⟩ := exists_color (n := (TensorTree.node s t).markedInputs)
      (by change s.markedInputs + t.markedInputs ≤ 1; omega)
    obtain ⟨e', he'⟩ := exists_color (n := (TensorTree.node t r).markedInputs)
      (by change t.markedInputs + r.markedInputs ≤ 1; omega)
    have k1 : a.toNat + b.toNat = e.toNat := by rw [← ha, ← hb, ← he]; rfl
    have k2 : b.toNat + d.toNat = e'.toNat := by rw [← hb, ← hd, ← he']; rfl
    have k3 : e.toNat + d.toNat = c.toNat := by omega
    have k4 : a.toNat + e'.toNat = c.toNat := by omega
    have E1 := op_node A M (.node s t) r e d c he hd k3 hs
    rw [op_node A M s t a b e ha hb k1 he] at E1
    have E2 := op_node A M s (.node t r) a e' c ha he' k4 ht
    rw [op_node A M t r b d e' hb hd k2 he'] at E2
    refine (congrArg (CategoryStruct.comp _) E2).trans (Eq.trans ?_ E1.symm)
    exact comp_assoc_aux _ _ _ _ _ _ _ (bin_assoc A M a b d e e' c k1 k3 k2 k4)
  | cross s t =>
    intro c hs ht
    have hc := toNat_le c
    have hs' : s.markedInputs + t.markedInputs = c.toNat := hs
    obtain ⟨a, ha⟩ := exists_color (n := s.markedInputs) (by omega)
    obtain ⟨b, hb⟩ := exists_color (n := t.markedInputs) (by omega)
    rw [op_node A M s t a b c ha hb (by omega), op_node A M t s b a c hb ha (by omega),
      ← bin_cross A M hl a b c (by omega) (by omega)]
    exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm
  | removeLeftUnit s =>
    intro c hs ht
    have k : false.toNat + c.toNat = c.toNat := by simp
    exact (comp_left_aux _ _ _ (bin_one_left A M c k)).trans
      (op_node A M .unit s false c c rfl ht k hs).symm
  | removeRightUnit s =>
    intro c hs ht
    have k : c.toNat + false.toNat = c.toNat := by simp
    exact (comp_right_aux _ _ _ (bin_one_right A M c k)).trans
      (op_node A M s .unit c false c ht rfl k hs).symm
  | @tensorLeft s t f r m ih =>
    intro c hs ht
    have hc := toNat_le c
    have hm := move_marked A M m
    have hs' : r.markedInputs + s.markedInputs = c.toNat := hs
    obtain ⟨a, ha⟩ := exists_color (n := r.markedInputs) (by omega)
    obtain ⟨b, hb⟩ := exists_color (n := s.markedInputs) (by omega)
    rw [op_node A M r s a b c ha hb (by omega), op_node A M r t a b c ha (hm ▸ hb) (by omega),
      ← ih b hb (hm ▸ hb)]
    exact whiskerLeft_comp_tensorHom_assoc _ _ _ _
  | @tensorRight s t f r m ih =>
    intro c hs ht
    have hc := toNat_le c
    have hm := move_marked A M m
    have hs' : s.markedInputs + r.markedInputs = c.toNat := hs
    obtain ⟨a, ha⟩ := exists_color (n := r.markedInputs) (by omega)
    obtain ⟨b, hb⟩ := exists_color (n := s.markedInputs) (by omega)
    rw [op_node A M s r b a c hb ha (by omega), op_node A M t r b a c (hm ▸ hb) ha (by omega),
      ← ih b hb (hm ▸ hb)]
    exact whiskerRight_comp_tensorHom_assoc _ _ _ _

theorem main_proof : type_of% @OMA.S_mo_449605.main.{v, u} := by
  intro C _ _ _ A _ _ M _
  constructor
  · intro hl
    exact ⟨{
      operation := op A M
      identity := fun c => op_leaf A M c rfl
      unit := rfl
      multiplication := op_bin A M false false false rfl
      leftAction := op_bin A M false true true rfl
      substitution := fun s t a b c hs ht h => by
        rw [op_node A M s t a b c hs ht h, op_bin]
      equivariance := fun m c hs ht => equivariant A M hl m c hs ht }⟩
  · rintro ⟨E⟩
    have h1 := E.equivariance (.cross (.leaf false) (.leaf true)) true rfl rfl
    have h2 := E.equivariance (.cross (.leaf true) (.leaf false)) true rfl rfl
    rw [← h2, E.leftAction] at h1
    exact h1

end LocalModule

theorem OMA.solution : type_of% @OMA.S_mo_449605.main := LocalModule.main_proof
