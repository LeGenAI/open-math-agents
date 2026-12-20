import OMAStatements.S_mo_489206

namespace Sol
open OMA.S_mo_489206

variable {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ)

theorem mem_block (i : Node n) (x : V R a) :
    x ∈ block R a i ↔ ∀ t, ¬ (i.l ≤ t ∧ t ≤ i.r) → x t = 0 := Iff.rfl

noncomputable def proj (i : Node n) : V R a →ₗ[R] block R a i where
  toFun x := ⟨fun t => if i.l ≤ t ∧ t ≤ i.r then x t else 0,
    (mem_block R a i _).2 (fun t ht => if_neg ht)⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    show (if i.l ≤ t ∧ t ≤ i.r then (x + y) t else 0) =
      (if i.l ≤ t ∧ t ≤ i.r then x t else 0) + (if i.l ≤ t ∧ t ≤ i.r then y t else 0)
    split_ifs <;> simp
  map_smul' c x := by
    apply Subtype.ext
    funext t
    show (if i.l ≤ t ∧ t ≤ i.r then (c • x) t else 0) =
      c • (if i.l ≤ t ∧ t ≤ i.r then x t else 0)
    split_ifs <;> simp

theorem proj_coe (i : Node n) (z : block R a i) : proj R a i z = z := by
  apply Subtype.ext
  funext t
  have hz := (mem_block R a i z).1 z.2 t
  show (if i.l ≤ t ∧ t ≤ i.r then (z : V R a) t else 0) = (z : V R a) t
  by_cases h : i.l ≤ t ∧ t ≤ i.r
  · rw [if_pos h]
  · rw [if_neg h, hz h]

theorem coe_mem_map_iff {M : Type} [AddCommGroup M] [Module R M] (S : Submodule R M)
    (U : Submodule R S) (z : S) : (z : M) ∈ U.map S.subtype ↔ z ∈ U := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.1 h
    have hwz : w = z := Subtype.ext he
    rw [← hwz]
    exact hw
  · intro h
    exact Submodule.mem_map_of_mem h

theorem frame_map_iff {M : Type} [AddCommGroup M] [Module R M] (S : Submodule R M)
    (p : M →ₗ[R] S) (hp : ∀ z : S, p z = z) (d : ℕ) (U : Submodule R S) :
    Frame R d (U.map S.subtype) ↔ Frame R d U := by
  constructor
  · rintro ⟨u, q, hq, hU⟩
    have hmem : ∀ x, u x ∈ S := by
      intro x
      obtain ⟨w, _, hw⟩ := Submodule.mem_map.1 ((hU (u x)).2 ⟨x, rfl⟩)
      rw [← hw]
      exact w.2
    refine ⟨LinearMap.codRestrict S u hmem, q ∘ₗ S.subtype, fun x => ?_, fun z => ?_⟩
    · simp [hq]
    · rw [← coe_mem_map_iff R S U z, hU]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨u, q, hq, hU⟩
    refine ⟨S.subtype ∘ₗ u, q ∘ₗ p, fun x => ?_, fun y => ?_⟩
    · simp [hp, hq]
    · rw [Submodule.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := (hU z).1 hz
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨u x, (hU (u x)).2 ⟨x, rfl⟩, rfl⟩

theorem mem_ambient (U : Diagram R a) (i : Node n) (z : block R a i) :
    (z : V R a) ∈ ambient R a U i ↔ z ∈ U i :=
  coe_mem_map_iff R (block R a i) (U i) z

theorem ambient_le_block (U : Diagram R a) (i : Node n) :
    ambient R a U i ≤ block R a i := by
  intro y hy
  obtain ⟨z, _, hz⟩ := Submodule.mem_map.1 hy
  rw [← hz]
  exact z.2

theorem coe_arrowMap {i j : Node n} (h : Arrow i j) (x : block R a i) :
    ((arrowMap R a h x : block R a j) : V R a) = (x : V R a) := rfl

theorem frame_ambient_iff (U : Diagram R a) (i : Node n) (d : ℕ) :
    Frame R d (ambient R a U i) ↔ Frame R d (U i) :=
  frame_map_iff R (block R a i) (proj R a i) (proj_coe R a i) d (U i)

theorem part1 (U : Diagram R a) : QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
  constructor
  · rintro ⟨hF, hA⟩
    refine ⟨fun i => (frame_ambient_iff R a U i _).2 (hF i), ?_, ?_, ?_⟩
    · intro i j h y hy
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
      have h2 := (mem_ambient R a U j (arrowMap R a h z)).2 (hA i j h z hz)
      rw [coe_arrowMap] at h2
      exact h2
    · intro i _ x hx t hrt
      exact (mem_block R a i x).1 (ambient_le_block R a U i hx) t
        (fun h => not_le.2 hrt h.2)
    · intro i _ x hx t htl
      exact (mem_block R a i x).1 (ambient_le_block R a U i hx) t
        (fun h => not_le.2 htl h.1)
  · rintro ⟨hF, hA, _, _⟩
    refine ⟨fun i => (frame_ambient_iff R a U i _).1 (hF i), ?_⟩
    intro i j h x hx
    have h1 := hA i j h ((mem_ambient R a U i x).2 hx)
    rw [← coe_arrowMap R a h x] at h1
    exact (mem_ambient R a U j _).1 h1

def leftNode (i : Node n) : Node n where
  l := ⟨0, by have := i.r.isLt; omega⟩
  r := i.r
  lt := by
    have h : i.l.val < i.r.val := i.lt
    show 0 < i.r.val
    omega

def rightNode (i : Node n) : Node n where
  l := i.l
  r := ⟨n - 1, by have := i.r.isLt; omega⟩
  lt := by
    have h : i.l.val < i.r.val := i.lt
    have h2 := i.r.isLt
    show i.l.val < n - 1
    omega

theorem W_le_block (W : Node n → Submodule R (V R a)) (hW : ArrayLocus R a W) (i : Node n) :
    W i ≤ block R a i := by
  obtain ⟨_, hmono, h3, h4⟩ := hW
  have hrn : i.r.val < n := i.r.isLt
  have hj : Arrow i (leftNode i) := ⟨show (0 : ℕ) ≤ i.l.val from Nat.zero_le _, le_refl _⟩
  have hk : Arrow i (rightNode i) := ⟨le_refl _, show i.r.val ≤ n - 1 by omega⟩
  intro x hx
  have hx3 := h3 (leftNode i) rfl x (hmono i (leftNode i) hj hx)
  have hx4 := h4 (rightNode i) (show n - 1 + 1 = n by omega) x (hmono i (rightNode i) hk hx)
  refine (mem_block R a i x).2 (fun t ht => ?_)
  by_cases h1 : i.l ≤ t
  · exact hx3 t (not_le.1 (fun h2 => ht ⟨h1, h2⟩))
  · exact hx4 t (not_le.1 h1)

theorem ambient_inj (U U' : Diagram R a) (h : ambient R a U = ambient R a U') : U = U' := by
  funext i
  apply Submodule.ext
  intro z
  rw [← mem_ambient R a U i z, ← mem_ambient R a U' i z, h]

def pull (W : Node n → Submodule R (V R a)) : Diagram R a :=
  fun i => (W i).comap (block R a i).subtype

theorem part2 (W : Node n → Submodule R (V R a)) (hW : ArrayLocus R a W) :
    ∃! U : Diagram R a, QuiverGrass R a U ∧ ambient R a U = W := by
  have hamb : ambient R a (pull R a W) = W := by
    funext i
    show ((W i).comap (block R a i).subtype).map (block R a i).subtype = W i
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.2 (W_le_block R a W hW i)
  refine ⟨pull R a W, ⟨(part1 R a (pull R a W)).2 (by rw [hamb]; exact hW), hamb⟩, ?_⟩
  rintro U' ⟨_, h'⟩
  exact ambient_inj R a U' (pull R a W) (h'.trans hamb.symm)

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  intro n R _ a
  exact ⟨fun U => Sol.part1 R a U, fun W hW => Sol.part2 R a W hW⟩
