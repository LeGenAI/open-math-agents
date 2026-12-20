import OMAStatements.S_mo_318966

namespace Sol

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃

/-- If `f a - a ∈ I^2` for all `a`, then `f x - x ∈ I^(n+1)` whenever `x ∈ I^n`. -/
theorem step {R : Type*} [CommRing R] (I : Ideal R) (f : R →+* R)
    (hf : ∀ a, f a - a ∈ I ^ 2) : ∀ n : ℕ, ∀ x ∈ I ^ n, f x - x ∈ I ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact Ideal.pow_le_pow_right (by norm_num) (hf x)
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on (C := fun z => f z - z ∈ I ^ (n + 1 + 1)) hx ?_ ?_
    · intro a ha b hb
      have hfa : f a ∈ I := by
        have h1 : f a - a ∈ I := Ideal.pow_le_self (by norm_num) (hf a)
        have h2 := I.add_mem h1 ha
        simpa using h2
      have e : f (a * b) - a * b = f a * (f b - b) + (f a - a) * b := by
        rw [map_mul]; ring
      show f (a * b) - a * b ∈ I ^ (n + 1 + 1)
      rw [e]
      refine Ideal.add_mem _ ?_ ?_
      · have h3 : f a * (f b - b) ∈ I * I ^ (n + 1) := Ideal.mul_mem_mul hfa (ih b hb)
        rwa [← pow_succ'] at h3
      · have h4 : (f a - a) * b ∈ I ^ 2 * I ^ n := Ideal.mul_mem_mul (hf a) hb
        rwa [← pow_add, show 2 + n = n + 1 + 1 by omega] at h4
    · intro x y hx hy
      have e : f (x + y) - (x + y) = (f x - x) + (f y - y) := by rw [map_add]; ring
      show f (x + y) - (x + y) ∈ I ^ (n + 1 + 1)
      rw [e]
      exact Ideal.add_mem _ hx hy

/-- The successive approximation sequence `u (k+1) = u k + (y - f (u k))`. -/
def seq {R : Type*} [CommRing R] (f : R →+* R) (y : R) : ℕ → R
  | 0 => 0
  | k + 1 => seq f y k + (y - f (seq f y k))

theorem part1 (R : Type) [CommRing R] (I : Ideal R) (hc : OMA.S_mo_318966.complete R I)
    (f : R →+* R) (hf : ∀ a, f a - a ∈ I ^ 2) : Function.Bijective f := by
  have hs := step I f hf
  have hmap : ∀ n : ℕ, ∀ x ∈ I ^ n, f x ∈ I ^ n := by
    intro n x hx
    have h1 : f x - x ∈ I ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) (hs n x hx)
    have h2 := Ideal.add_mem _ h1 hx
    simpa using h2
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hc.1
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hs n x ih
      rw [hx, zero_sub] at h1
      simpa using h1
  · intro y
    have herr : ∀ k : ℕ, y - f (seq f y k) ∈ I ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h := hs k _ ih
        have hseq : seq f y (k + 1) = seq f y k + (y - f (seq f y k)) := rfl
        have e : y - f (seq f y (k + 1)) =
            -(f (y - f (seq f y k)) - (y - f (seq f y k))) := by
          rw [hseq, map_add]; ring
        rw [e]
        exact neg_mem h
    have hcau : ∀ m n : ℕ, m ≤ n → seq f y n - seq f y m ∈ I ^ m := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have hseq : seq f y (n + 1) = seq f y n + (y - f (seq f y n)) := rfl
        have e : seq f y (n + 1) - seq f y m =
            (seq f y n - seq f y m) + (y - f (seq f y n)) := by
          rw [hseq]; ring
        rw [e]
        exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn (herr n))
    obtain ⟨x, hx⟩ := hc.2 (seq f y) hcau
    refine ⟨x, ?_⟩
    have h0 : f x - y = 0 := by
      apply hc.1
      intro m
      have e : f x - y = f (x - seq f y m) - (y - f (seq f y m)) := by
        rw [map_sub]; ring
      rw [e]
      exact Ideal.sub_mem _ (hmap m _ (hx m)) (herr m)
    exact sub_eq_zero.mp h0

/-- Exact functors carry images to images, so isomorphic arrows have isomorphic images. -/
noncomputable def isoImg {C D E : Type*} [Category.{v₁} C] [Category.{v₂} D]
    [Category.{v₃} E] [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ E) (G : D ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {U V : C} {X Y : D} (a : U ⟶ V) (b : X ⟶ Y)
    (L : F.obj U ≅ G.obj X) (M : F.obj V ≅ G.obj Y)
    (h : L.hom ≫ G.map b = F.map a ≫ M.hom) : F.obj (image a) ≅ G.obj (image b) := by
  haveI : Epi (F.map (factorThruImage a)) := preserves_epi_of_preservesColimit F _
  haveI : Mono (F.map (image.ι a)) := preserves_mono_of_preservesLimit F _
  haveI : Epi (G.map (factorThruImage b)) := preserves_epi_of_preservesColimit G _
  haveI : Mono (G.map (image.ι b)) := preserves_mono_of_preservesLimit G _
  haveI : StrongEpi (F.map (factorThruImage a)) := strongEpi_of_epi _
  haveI : StrongEpi (L.hom ≫ G.map (factorThruImage b)) := strongEpi_of_epi _
  have h' : F.map a = L.hom ≫ G.map b ≫ M.inv := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have comm : (L.hom ≫ G.map (factorThruImage b)) ≫ (G.map (image.ι b) ≫ M.inv) =
      F.map a := by
    rw [h']
    simp only [Category.assoc]
    rw [← G.map_comp_assoc, image.fac]
  exact (image.isoStrongEpiMono (F.map (factorThruImage a)) (F.map (image.ι a))
      (by rw [← F.map_comp, image.fac])) ≪≫
    (image.isoStrongEpiMono (L.hom ≫ G.map (factorThruImage b)) (G.map (image.ι b) ≫ M.inv)
      comm).symm

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_318966.main := by
  refine ⟨fun R _ I hc f hf => Sol.part1 R I hc f hf, ?_⟩
  intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M h
  refine ⟨Sol.isoImg F G a b L M h, ?_⟩
  intro W _ stalk φ
  rw [CategoryTheory.Functor.mapIso_hom]
  exact (φ.naturality _).symm
