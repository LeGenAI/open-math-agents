import OMAStatements.S_mo_244709
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Sol

open OMA.S_mo_244709

section General

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem w_ext {x y : Witt2 A} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  obtain ⟨x0, x1⟩ := x
  obtain ⟨y0, y1⟩ := y
  change x0 = y0 at h0
  change x1 = y1 at h1
  subst h0
  subst h1
  rfl

theorem p2_ext {x y : Prod2 A} (h0 : x.fst = y.fst) (h1 : x.snd = y.snd) : x = y := by
  obtain ⟨x0, x1⟩ := x
  obtain ⟨y0, y1⟩ := y
  change x0 = y0 at h0
  change x1 = y1 at h1
  subst h0
  subst h1
  rfl

theorem crh_zero (f : CRingHom A B) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_zero] at h
  linear_combination -h

theorem crh_neg (f : CRingHom A B) (x : A) : f.toFun (-x) = -f.toFun x := by
  have h := f.map_add (-x) x
  rw [neg_add_cancel, crh_zero] at h
  linear_combination -h

theorem crh_sub (f : CRingHom A B) (x y : A) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg x y, f.map_add, crh_neg, ← sub_eq_add_neg]

theorem crh_two (f : CRingHom A B) : f.toFun 2 = 2 := by
  have h : (2 : A) = 1 + 1 := one_add_one_eq_two.symm
  rw [h, f.map_add, f.map_one, one_add_one_eq_two]

theorem crh_ext {f g : CRingHom A B} (h : f.toFun = g.toFun) : f = g := by
  obtain ⟨f1, _, _, _⟩ := f
  obtain ⟨g1, _, _, _⟩ := g
  change f1 = g1 at h
  subst h
  rfl

theorem wh_ext {f g : Witt2Hom A C} (h : f.toFun = g.toFun) : f = g := by
  obtain ⟨f1, _, _, _⟩ := f
  obtain ⟨g1, _, _, _⟩ := g
  change f1 = g1 at h
  subst h
  rfl

theorem alg_ext {sB : CRingHom A B} {sC : CRingHom A C} {f g : AlgHom sB sC}
    (h : f.hom.toFun = g.hom.toFun) : f = g := by
  obtain ⟨f1, _⟩ := f
  obtain ⟨g1, _⟩ := g
  have e : f1 = g1 := crh_ext h
  subst e
  rfl

theorem walg_ext {sB : CRingHom A B} {α : Witt2Hom A C} {f g : Witt2AlgHom sB α}
    (h : f.hom.toFun = g.hom.toFun) : f = g := by
  obtain ⟨f1, _⟩ := f
  obtain ⟨g1, _⟩ := g
  have e : f1 = g1 := wh_ext h
  subst e
  rfl

theorem wh_zero (α : Witt2Hom A C) : α.toFun (witt2Zero A) = 0 := by
  have h := α.map_add (witt2Zero A) (witt2Zero A)
  have hz : witt2Add (witt2Zero A) (witt2Zero A) = witt2Zero A := by
    apply w_ext <;> simp only [witt2Add, witt2Zero] <;> ring
  rw [hz] at h
  linear_combination -h

theorem wmap_one (f : CRingHom A B) : witt2Map f (witt2One A) = witt2One B :=
  w_ext f.map_one (crh_zero f)

theorem wmap_add (f : CRingHom A B) (x y : Witt2 A) :
    witt2Map f (witt2Add x y) = witt2Add (witt2Map f x) (witt2Map f y) := by
  apply w_ext
  · exact f.map_add x.c0 y.c0
  · show f.toFun (x.c1 + y.c1 - x.c0 * y.c0) =
      f.toFun x.c1 + f.toFun y.c1 - f.toFun x.c0 * f.toFun y.c0
    rw [crh_sub, f.map_add, f.map_mul]

theorem wmap_mul (f : CRingHom A B) (x y : Witt2 A) :
    witt2Map f (witt2Mul x y) = witt2Mul (witt2Map f x) (witt2Map f y) := by
  apply w_ext
  · exact f.map_mul x.c0 y.c0
  · show f.toFun (x.c0 * x.c0 * y.c1 + y.c0 * y.c0 * x.c1 + 2 * (x.c1 * y.c1)) =
      f.toFun x.c0 * f.toFun x.c0 * f.toFun y.c1 + f.toFun y.c0 * f.toFun y.c0 * f.toFun x.c1 +
        2 * (f.toFun x.c1 * f.toFun y.c1)
    simp only [f.map_add, f.map_mul, crh_two]

theorem trunc_add (x y : Witt2 A) : witt2Trunc (witt2Add x y) = witt2Trunc x + witt2Trunc y := rfl

theorem trunc_mul (x y : Witt2 A) : witt2Trunc (witt2Mul x y) = witt2Trunc x * witt2Trunc y := rfl

theorem ghost_add (x y : Witt2 A) :
    witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y := by
  simp only [witt2Ghost1, witt2Add]
  ring

theorem ghost_mul (x y : Witt2 A) :
    witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y := by
  simp only [witt2Ghost1, witt2Mul]
  ring

theorem ghost_map (f : CRingHom A B) (x : Witt2 A) :
    witt2Ghost1 (witt2Map f x) = f.toFun (witt2Ghost1 x) := by
  show f.toFun x.c0 * f.toFun x.c0 + 2 * f.toFun x.c1 = f.toFun (x.c0 * x.c0 + 2 * x.c1)
  rw [f.map_add, f.map_mul, f.map_mul, crh_two]

end General

section Part1

theorem w_ring (A : Type) [CommRing A] : IsWitt2CommRing A := by
  unfold IsWitt2CommRing
  refine ⟨fun x y z => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun x y z => ?_,
    fun x y => ?_, fun x => ?_, fun x y z => ?_⟩ <;>
    apply w_ext <;> simp only [witt2Add, witt2Mul, witt2Zero, witt2One, witt2Neg] <;> ring

theorem versch_iff {A : Type} [CommRing A] (x : Witt2 A) :
    witt2Trunc x = 0 ↔ ∃ a : A, witt2Versch a = x := by
  constructor
  · intro h
    exact ⟨x.c1, w_ext h.symm rfl⟩
  · rintro ⟨a, rfl⟩
    rfl

theorem vv {A : Type} [CommRing A] (h2 : (2 : A) = 0) (a b : A) :
    witt2Mul (witt2Versch a) (witt2Versch b) = witt2Zero A := by
  apply w_ext
  · show (0 : A) * 0 = 0
    ring
  · show (0 : A) * 0 * b + 0 * 0 * a + 2 * (a * b) = 0
    linear_combination (a * b) * h2

theorem part1 (A : Type) [CommRing A] :
      IsWitt2CommRing A ∧
      (∀ (B : Type) [CommRing B] (f : CRingHom A B),
        witt2Map f (witt2One A) = witt2One B ∧
        (∀ x y, witt2Map f (witt2Add x y) = witt2Add (witt2Map f x) (witt2Map f y)) ∧
        (∀ x y, witt2Map f (witt2Mul x y) = witt2Mul (witt2Map f x) (witt2Map f y))) ∧
      (∀ x y : Witt2 A,
        witt2Trunc (witt2Add x y) = witt2Trunc x + witt2Trunc y ∧
        witt2Trunc (witt2Mul x y) = witt2Trunc x * witt2Trunc y ∧
        witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y ∧
        witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y) ∧
      (∀ x : Witt2 A, witt2Trunc x = 0 ↔ ∃ a : A, witt2Versch a = x) ∧
      ((2 : A) = 0 → ∀ a b : A, witt2Mul (witt2Versch a) (witt2Versch b) = witt2Zero A) := by
  refine ⟨w_ring A, ?_, fun x y => ⟨rfl, rfl, ghost_add x y, ghost_mul x y⟩,
    fun x => versch_iff x, fun h2 a b => vv h2 a b⟩
  intro B _ f
  exact ⟨wmap_one f, wmap_add f, wmap_mul f⟩

end Part1

section Part3

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem diag_one (u : A) : witt2Diag u 1 = witt2One A := by
  apply w_ext
  · rfl
  · show u * (1 - 1 * 1) = 0
    ring

theorem diag_add (u : A) (hu : 2 * u = 1) (a b : A) :
    witt2Diag u (a + b) = witt2Add (witt2Diag u a) (witt2Diag u b) := by
  apply w_ext
  · rfl
  · show u * (a + b - (a + b) * (a + b)) = u * (a - a * a) + u * (b - b * b) - a * b
    linear_combination (-(a * b)) * hu

theorem diag_mul (u : A) (hu : 2 * u = 1) (a b : A) :
    witt2Diag u (a * b) = witt2Mul (witt2Diag u a) (witt2Diag u b) := by
  apply w_ext
  · rfl
  · show u * (a * b - a * b * (a * b)) =
      a * a * (u * (b - b * b)) + b * b * (u * (a - a * a)) +
        2 * (u * (a - a * a) * (u * (b - b * b)))
    linear_combination (-(u * (a - a * a) * (b - b * b))) * hu

theorem ghost_diag (u : A) (hu : 2 * u = 1) (b : A) : witt2Ghost1 (witt2Diag u b) = b := by
  show b * b + 2 * (u * (b - b * b)) = b
  linear_combination (b - b * b) * hu

theorem diag_map (f : CRingHom A B) (u a : A) :
    witt2Diag (f.toFun u) (f.toFun a) = witt2Map f (witt2Diag u a) := by
  apply w_ext
  · rfl
  · show f.toFun u * (f.toFun a - f.toFun a * f.toFun a) = f.toFun (u * (a - a * a))
    rw [f.map_mul, crh_sub, f.map_mul]

theorem idem0_map (f : CRingHom A B) (u : A) :
    witt2Map f (witt2Idem0 u) = witt2Idem0 (f.toFun u) :=
  w_ext f.map_one (crh_neg f u)

theorem idem1_map (f : CRingHom A B) (u : A) :
    witt2Map f (witt2Idem1 u) = witt2Idem1 (f.toFun u) :=
  w_ext (crh_zero f) rfl

theorem hu_map (f : CRingHom A B) (u : A) (hu : 2 * u = 1) : 2 * f.toFun u = 1 := by
  rw [← crh_two f, ← f.map_mul, hu, f.map_one]

theorem idem_sum (u : A) (α : Witt2Hom A C) :
    α.toFun (witt2Idem0 u) + α.toFun (witt2Idem1 u) = 1 := by
  have h : witt2Add (witt2Idem0 u) (witt2Idem1 u) = witt2One A := by
    apply w_ext <;> simp only [witt2Add, witt2Idem0, witt2Idem1, witt2One] <;> ring
  rw [← α.map_add, h, α.map_one]

theorem idem00 (u : A) (hu : 2 * u = 1) (α : Witt2Hom A C) :
    α.toFun (witt2Idem0 u) * α.toFun (witt2Idem0 u) = α.toFun (witt2Idem0 u) := by
  have h : witt2Mul (witt2Idem0 u) (witt2Idem0 u) = witt2Idem0 u := by
    apply w_ext
    · show (1 : A) * 1 = 1
      ring
    · show (1 : A) * 1 * (-u) + 1 * 1 * (-u) + 2 * ((-u) * (-u)) = -u
      linear_combination u * hu
  rw [← α.map_mul, h]

theorem idem11 (u : A) (hu : 2 * u = 1) (α : Witt2Hom A C) :
    α.toFun (witt2Idem1 u) * α.toFun (witt2Idem1 u) = α.toFun (witt2Idem1 u) := by
  have h : witt2Mul (witt2Idem1 u) (witt2Idem1 u) = witt2Idem1 u := by
    apply w_ext
    · show (0 : A) * 0 = 0
      ring
    · show (0 : A) * 0 * u + 0 * 0 * u + 2 * (u * u) = u
      linear_combination u * hu
  rw [← α.map_mul, h]

theorem idem01 (u : A) (hu : 2 * u = 1) (α : Witt2Hom A C) :
    α.toFun (witt2Idem0 u) * α.toFun (witt2Idem1 u) = 0 := by
  have h : witt2Mul (witt2Idem0 u) (witt2Idem1 u) = witt2Zero A := by
    apply w_ext
    · show (1 : A) * 0 = 0
      ring
    · show (1 : A) * 1 * u + 0 * 0 * (-u) + 2 * ((-u) * u) = 0
      linear_combination (-u) * hu
  rw [← α.map_mul, h, wh_zero]

theorem key (u : A) (hu : 2 * u = 1) (x : Witt2 A) :
    witt2Add (witt2Mul (witt2Idem0 u) (witt2Diag u (witt2Trunc x)))
      (witt2Mul (witt2Idem1 u) (witt2Diag u (witt2Ghost1 x))) = x := by
  apply w_ext
  · simp only [witt2Add, witt2Mul, witt2Idem0, witt2Idem1, witt2Diag, witt2Trunc, witt2Ghost1]
    ring
  · simp only [witt2Add, witt2Mul, witt2Idem0, witt2Idem1, witt2Diag, witt2Trunc, witt2Ghost1]
    linear_combination (-u * x.c0 ^ 4 - 4 * u * x.c0 ^ 2 * x.c1 + 2 * u * x.c0 ^ 2 - u * x.c0 -
      4 * u * x.c1 ^ 2 + 2 * u * x.c1 + x.c1) * hu

def dS (u : A) (hu : 2 * u = 1) (α : Witt2Hom A C) : CRingHom A C where
  toFun a := α.toFun (witt2Diag u a)
  map_one := by
    show α.toFun (witt2Diag u 1) = 1
    rw [diag_one, α.map_one]
  map_add a b := by
    show α.toFun (witt2Diag u (a + b)) = α.toFun (witt2Diag u a) + α.toFun (witt2Diag u b)
    rw [diag_add u hu, α.map_add]
  map_mul a b := by
    show α.toFun (witt2Diag u (a * b)) = α.toFun (witt2Diag u a) * α.toFun (witt2Diag u b)
    rw [diag_mul u hu, α.map_mul]

def adjTo (u : A) (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (φ : Witt2AlgHom sB α) : AlgHom sB (dS u hu α) where
  hom := dS (sB.toFun u) (hu_map sB u hu) φ.hom
  commutes a := by
    show φ.hom.toFun (witt2Diag (sB.toFun u) (sB.toFun a)) = α.toFun (witt2Diag u a)
    rw [diag_map, φ.commutes]

def fromFun (u : A) (α : Witt2Hom A C) (g : CRingHom B C) (x : Witt2 B) : C :=
  α.toFun (witt2Idem0 u) * g.toFun (witt2Trunc x) + α.toFun (witt2Idem1 u) * g.toFun (witt2Ghost1 x)

theorem fromFun_one (u : A) (α : Witt2Hom A C) (g : CRingHom B C) :
    fromFun u α g (witt2One B) = 1 := by
  unfold fromFun
  have h : witt2Ghost1 (witt2One B) = 1 := by
    simp only [witt2Ghost1, witt2One] <;> ring
  rw [h]
  change α.toFun (witt2Idem0 u) * g.toFun 1 + α.toFun (witt2Idem1 u) * g.toFun 1 = 1
  rw [g.map_one, mul_one, mul_one, idem_sum]

theorem fromFun_add (u : A) (α : Witt2Hom A C) (g : CRingHom B C) (x y : Witt2 B) :
    fromFun u α g (witt2Add x y) = fromFun u α g x + fromFun u α g y := by
  unfold fromFun
  rw [trunc_add, ghost_add, g.map_add, g.map_add]
  ring

theorem fromFun_mul (u : A) (hu : 2 * u = 1) (α : Witt2Hom A C) (g : CRingHom B C)
    (x y : Witt2 B) :
    fromFun u α g (witt2Mul x y) = fromFun u α g x * fromFun u α g y := by
  unfold fromFun
  rw [trunc_mul, ghost_mul, g.map_mul, g.map_mul]
  linear_combination
    (-(g.toFun (witt2Trunc x) * g.toFun (witt2Trunc y))) * idem00 u hu α +
    (-(g.toFun (witt2Trunc x) * g.toFun (witt2Ghost1 y) +
      g.toFun (witt2Ghost1 x) * g.toFun (witt2Trunc y))) * idem01 u hu α +
    (-(g.toFun (witt2Ghost1 x) * g.toFun (witt2Ghost1 y))) * idem11 u hu α

theorem fromFun_comm (u : A) (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (ψ : AlgHom sB (dS u hu α)) (x : Witt2 A) :
    fromFun u α ψ.hom (witt2Map sB x) = α.toFun x := by
  unfold fromFun
  rw [ghost_map]
  change α.toFun (witt2Idem0 u) * ψ.hom.toFun (sB.toFun (witt2Trunc x)) +
    α.toFun (witt2Idem1 u) * ψ.hom.toFun (sB.toFun (witt2Ghost1 x)) = α.toFun x
  rw [ψ.commutes, ψ.commutes]
  change α.toFun (witt2Idem0 u) * α.toFun (witt2Diag u (witt2Trunc x)) +
    α.toFun (witt2Idem1 u) * α.toFun (witt2Diag u (witt2Ghost1 x)) = α.toFun x
  rw [← α.map_mul, ← α.map_mul, ← α.map_add, key u hu x]

def adjFrom (u : A) (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (ψ : AlgHom sB (dS u hu α)) : Witt2AlgHom sB α where
  hom := ⟨fromFun u α ψ.hom, fromFun_one u α ψ.hom, fromFun_add u α ψ.hom,
    fromFun_mul u hu α ψ.hom⟩
  commutes := fromFun_comm u hu sB α ψ

theorem from_to (u : A) (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (φ : Witt2AlgHom sB α) : adjFrom u hu sB α (adjTo u hu sB α φ) = φ := by
  apply walg_ext
  funext x
  show α.toFun (witt2Idem0 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Trunc x)) +
    α.toFun (witt2Idem1 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Ghost1 x)) = φ.hom.toFun x
  rw [← φ.commutes (witt2Idem0 u), ← φ.commutes (witt2Idem1 u), idem0_map, idem1_map,
    ← φ.hom.map_mul, ← φ.hom.map_mul, ← φ.hom.map_add, key (sB.toFun u) (hu_map sB u hu) x]

theorem to_from (u : A) (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (ψ : AlgHom sB (dS u hu α)) : adjTo u hu sB α (adjFrom u hu sB α ψ) = ψ := by
  apply alg_ext
  funext b
  show α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc (witt2Diag (sB.toFun u) b)) +
    α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 (witt2Diag (sB.toFun u) b)) = ψ.hom.toFun b
  rw [ghost_diag (sB.toFun u) (hu_map sB u hu) b]
  change α.toFun (witt2Idem0 u) * ψ.hom.toFun b + α.toFun (witt2Idem1 u) * ψ.hom.toFun b =
    ψ.hom.toFun b
  rw [← add_mul, idem_sum, one_mul]

end Part3

theorem part3 (A : Type) [CommRing A] (u : A) (hu : (2 : A) * u = 1) :
      (∀ x : Witt2 A, witt2GhostInv u (witt2Trunc x) (witt2Ghost1 x) = x) ∧
      (∀ x y : A,
        witt2Trunc (witt2GhostInv u x y) = x ∧
        witt2Ghost1 (witt2GhostInv u x y) = y) ∧
      (∀ (B C : Type) [CommRing B] [CommRing C] (sB : CRingHom A B) (α : Witt2Hom A C),
        ∃ (Δs : CRingHom A C)
          (adjTo : Witt2AlgHom sB α → AlgHom sB Δs)
          (adjFrom : AlgHom sB Δs → Witt2AlgHom sB α),
          (∀ a, Δs.toFun a = α.toFun (witt2Diag u a)) ∧
          (∀ φ b, (adjTo φ).hom.toFun b = φ.hom.toFun (witt2Diag (sB.toFun u) b)) ∧
          (∀ ψ x, (adjFrom ψ).hom.toFun x =
            α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc x) +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)) ∧
          (∀ φ, adjFrom (adjTo φ) = φ) ∧
          (∀ ψ, adjTo (adjFrom ψ) = ψ)) := by
  refine ⟨fun x => ?_, fun x y => ⟨rfl, ?_⟩, ?_⟩
  · apply w_ext
    · rfl
    · show u * (x.c0 * x.c0 + 2 * x.c1 - x.c0 * x.c0) = x.c1
      linear_combination x.c1 * hu
  · show x * x + 2 * (u * (y - x * x)) = y
    linear_combination (y - x * x) * hu
  · intro B C _ _ sB α
    exact ⟨dS u hu α, Sol.adjTo u hu sB α, Sol.adjFrom u hu sB α, fun _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, from_to u hu sB α, to_from u hu sB α⟩

section Part2

variable {A : Type} [CommRing A]

def pr1 (A : Type) [CommRing A] : CRingHom (Prod2 A) A :=
  ⟨Prod2.fst, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def pr2 (A : Type) [CommRing A] : CRingHom (Prod2 A) A :=
  ⟨Prod2.snd, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def e10 (A : Type) [CommRing A] : Prod2 A := ⟨1, 0⟩

def e01 (A : Type) [CommRing A] : Prod2 A := ⟨0, 1⟩

def E1 (A : Type) [CommRing A] : Witt2 (Prod2 A) := ⟨e10 A, 0⟩

def E2 (A : Type) [CommRing A] : Witt2 (Prod2 A) := ⟨e01 A, 0⟩

theorem fst_add (x y : Prod2 A) : (x + y).fst = x.fst + y.fst := rfl
theorem snd_add (x y : Prod2 A) : (x + y).snd = x.snd + y.snd := rfl
theorem fst_mul (x y : Prod2 A) : (x * y).fst = x.fst * y.fst := rfl
theorem snd_mul (x y : Prod2 A) : (x * y).snd = x.snd * y.snd := rfl
theorem fst_zero : (0 : Prod2 A).fst = 0 := rfl
theorem snd_zero : (0 : Prod2 A).snd = 0 := rfl
theorem fst_one : (1 : Prod2 A).fst = 1 := rfl
theorem snd_one : (1 : Prod2 A).snd = 1 := rfl
theorem fst_sub (x y : Prod2 A) : (x - y).fst = x.fst - y.fst := crh_sub (pr1 A) x y
theorem snd_sub (x y : Prod2 A) : (x - y).snd = x.snd - y.snd := crh_sub (pr2 A) x y
theorem fst_two : (2 : Prod2 A).fst = 2 := crh_two (pr1 A)
theorem snd_two : (2 : Prod2 A).snd = 2 := crh_two (pr2 A)
theorem diag_fst (a : A) : ((prod2Diag A).toFun a).fst = a := rfl
theorem diag_snd (a : A) : ((prod2Diag A).toFun a).snd = a := rfl
theorem pr1_apply (p : Prod2 A) : (pr1 A).toFun p = p.fst := rfl
theorem pr2_apply (p : Prod2 A) : (pr2 A).toFun p = p.snd := rfl

theorem e10_idem : e10 A * e10 A = e10 A :=
  p2_ext (show (1 : A) * 1 = 1 by ring) (show (0 : A) * 0 = 0 by ring)

theorem e_sum : e10 A + e01 A = 1 :=
  p2_ext (show (1 : A) + 0 = 1 by ring) (show (0 : A) + 1 = 1 by ring)

theorem decomp (x : Witt2 (Prod2 A)) :
    witt2Add (witt2Mul (witt2Map (prod2Diag A) (witt2Map (pr1 A) x)) (E1 A))
      (witt2Mul (witt2Map (prod2Diag A) (witt2Map (pr2 A) x)) (E2 A)) = x := by
  apply w_ext <;> apply p2_ext <;>
    simp only [witt2Add, witt2Mul, witt2Map, E1, E2, e10, e01, pr1_apply, pr2_apply, diag_fst,
      diag_snd, fst_add, fst_mul, fst_sub, fst_two, fst_zero, snd_add, snd_mul, snd_sub, snd_two,
      snd_zero] <;> ring

theorem E1_idem : witt2Mul (E1 A) (E1 A) = E1 A := by
  apply w_ext <;> apply p2_ext <;>
    simp only [witt2Mul, E1, e10, fst_add, fst_mul, fst_two, fst_zero, snd_add, snd_mul, snd_two,
      snd_zero] <;> ring

theorem E_sum : witt2Add (E1 A) (E2 A) = witt2One (Prod2 A) := by
  apply w_ext <;> apply p2_ext <;>
    simp only [witt2Add, witt2One, E1, E2, e10, e01, fst_add, fst_mul, fst_sub, fst_zero, fst_one,
      snd_add, snd_mul, snd_sub, snd_zero, snd_one] <;> ring

theorem psi_dec {Cbar : Type} [CommRing Cbar] {sCbar : CRingHom A Cbar}
    (ψ : AlgHom (prod2Diag A) sCbar) (p : Prod2 A) :
    ψ.hom.toFun p = sCbar.toFun p.fst * ψ.hom.toFun (e10 A) +
      sCbar.toFun p.snd * ψ.hom.toFun (e01 A) := by
  have hp : p = (prod2Diag A).toFun p.fst * e10 A + (prod2Diag A).toFun p.snd * e01 A := by
    apply p2_ext
    · show p.fst = p.fst * 1 + p.snd * 0
      ring
    · show p.snd = p.fst * 0 + p.snd * 1
      ring
  calc ψ.hom.toFun p
      = ψ.hom.toFun ((prod2Diag A).toFun p.fst * e10 A + (prod2Diag A).toFun p.snd * e01 A) :=
        congrArg ψ.hom.toFun hp
    _ = sCbar.toFun p.fst * ψ.hom.toFun (e10 A) + sCbar.toFun p.snd * ψ.hom.toFun (e01 A) := by
        rw [ψ.hom.map_add, ψ.hom.map_mul, ψ.hom.map_mul, ψ.commutes, ψ.commutes]

theorem he01 {Cbar : Type} [CommRing Cbar] {sCbar : CRingHom A Cbar}
    (ψ : AlgHom (prod2Diag A) sCbar) :
    ψ.hom.toFun (e01 A) = 1 - ψ.hom.toFun (e10 A) := by
  have h := ψ.hom.map_add (e10 A) (e01 A)
  rw [e_sum, ψ.hom.map_one] at h
  linear_combination -h

def liftFun {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C) (x : Witt2 (Prod2 A)) : C :=
  α.toFun (witt2Map (pr1 A) x) * ε + α.toFun (witt2Map (pr2 A) x) * (1 - ε)

theorem liftFun_one {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C) :
    liftFun α ε (witt2One (Prod2 A)) = 1 := by
  unfold liftFun
  rw [wmap_one, wmap_one, α.map_one]
  ring

theorem liftFun_add {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C)
    (x y : Witt2 (Prod2 A)) :
    liftFun α ε (witt2Add x y) = liftFun α ε x + liftFun α ε y := by
  unfold liftFun
  rw [wmap_add, wmap_add, α.map_add, α.map_add]
  ring

theorem liftFun_mul {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C) (hε : ε * ε = ε)
    (x y : Witt2 (Prod2 A)) :
    liftFun α ε (witt2Mul x y) = liftFun α ε x * liftFun α ε y := by
  unfold liftFun
  rw [wmap_mul, wmap_mul, α.map_mul, α.map_mul]
  linear_combination
    (-((α.toFun (witt2Map (pr1 A) x) - α.toFun (witt2Map (pr2 A) x)) *
      (α.toFun (witt2Map (pr1 A) y) - α.toFun (witt2Map (pr2 A) y)))) * hε

theorem liftFun_diag {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C) (x : Witt2 A) :
    liftFun α ε (witt2Map (prod2Diag A) x) = α.toFun x := by
  unfold liftFun
  have h1 : witt2Map (pr1 A) (witt2Map (prod2Diag A) x) = x := w_ext rfl rfl
  have h2 : witt2Map (pr2 A) (witt2Map (prod2Diag A) x) = x := w_ext rfl rfl
  rw [h1, h2]
  ring

def liftW {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C) (hε : ε * ε = ε) :
    Witt2Hom (Prod2 A) C :=
  ⟨liftFun α ε, liftFun_one α ε, liftFun_add α ε, liftFun_mul α ε hε⟩

def liftA {C : Type} [CommRing C] (α : Witt2Hom A C) (ε : C) (hε : ε * ε = ε) :
    Witt2AlgHom (prod2Diag A) α :=
  ⟨liftW α ε hε, liftFun_diag α ε⟩

theorem lift_prop {C Cbar : Type} [CommRing C] [CommRing Cbar] (α : Witt2Hom A C)
    (sCbar : CRingHom A Cbar) (red : SqZeroReduction α sCbar) (ψ : AlgHom (prod2Diag A) sCbar)
    (ε : C) (hqε : red.q.toFun ε = ψ.hom.toFun (e10 A)) (x : Witt2 (Prod2 A)) :
    red.q.toFun (liftFun α ε x) = ψ.hom.toFun (witt2Trunc x) := by
  unfold liftFun
  rw [red.q.map_add, red.q.map_mul, red.q.map_mul, crh_sub, red.q.map_one, red.q_compat,
    red.q_compat, hqε, psi_dec ψ (witt2Trunc x), he01 ψ]
  try rfl

theorem hom_dec {C : Type} [CommRing C] {α : Witt2Hom A C} (φ : Witt2AlgHom (prod2Diag A) α)
    (x : Witt2 (Prod2 A)) :
    φ.hom.toFun x = α.toFun (witt2Map (pr1 A) x) * φ.hom.toFun (E1 A) +
      α.toFun (witt2Map (pr2 A) x) * (1 - φ.hom.toFun (E1 A)) := by
  have hE2 : φ.hom.toFun (E2 A) = 1 - φ.hom.toFun (E1 A) := by
    have h := φ.hom.map_add (E1 A) (E2 A)
    rw [E_sum, φ.hom.map_one] at h
    linear_combination -h
  calc φ.hom.toFun x
      = φ.hom.toFun (witt2Add (witt2Mul (witt2Map (prod2Diag A) (witt2Map (pr1 A) x)) (E1 A))
          (witt2Mul (witt2Map (prod2Diag A) (witt2Map (pr2 A) x)) (E2 A))) :=
        (congrArg φ.hom.toFun (decomp x)).symm
    _ = α.toFun (witt2Map (pr1 A) x) * φ.hom.toFun (E1 A) +
          α.toFun (witt2Map (pr2 A) x) * (1 - φ.hom.toFun (E1 A)) := by
        rw [φ.hom.map_add, φ.hom.map_mul, φ.hom.map_mul, φ.commutes, φ.commutes, hE2]

theorem lift_idem {C : Type} [CommRing C] (c : C) (h : (c * c - c) * (c * c - c) = 0) :
    (c + (1 - c - c) * (c * c - c)) * (c + (1 - c - c) * (c * c - c)) =
      c + (1 - c - c) * (c * c - c) := by
  linear_combination (4 * c * c - 4 * c - 3) * h

theorem idem_unique {C : Type} [CommRing C] {e f : C} (he : e * e = e) (hf : f * f = f)
    (h : (e - f) * (e - f) = 0) : e = f := by
  linear_combination (e - f) * h - (e + 1 - 3 * f) * he - (3 * e - f - 1) * hf

theorem etale (A : Type) [CommRing A] : IsWitt2FormallyEtale (prod2Diag A) := by
  unfold IsWitt2FormallyEtale
  intro C Cbar _ _ α sCbar red ψ
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := red.q_surj (ψ.hom.toFun (e10 A))
    have hEb : ψ.hom.toFun (e10 A) * ψ.hom.toFun (e10 A) = ψ.hom.toFun (e10 A) := by
      rw [← ψ.hom.map_mul, e10_idem]
    have hcc : red.q.toFun (c * c - c) = 0 := by
      rw [crh_sub, red.q.map_mul, hc, hEb, sub_self]
    have hqε : red.q.toFun (c + (1 - c - c) * (c * c - c)) = ψ.hom.toFun (e10 A) := by
      rw [red.q.map_add, red.q.map_mul, hcc, mul_zero, add_zero, hc]
    exact ⟨liftA α _ (lift_idem c (red.sq_zero _ _ hcc hcc)),
      fun x => lift_prop α sCbar red ψ _ hqε x⟩
  · intro φ₁ φ₂ h₁ h₂
    have i1 : φ₁.hom.toFun (E1 A) * φ₁.hom.toFun (E1 A) = φ₁.hom.toFun (E1 A) := by
      rw [← φ₁.hom.map_mul, E1_idem]
    have i2 : φ₂.hom.toFun (E1 A) * φ₂.hom.toFun (E1 A) = φ₂.hom.toFun (E1 A) := by
      rw [← φ₂.hom.map_mul, E1_idem]
    have hd : red.q.toFun (φ₁.hom.toFun (E1 A) - φ₂.hom.toFun (E1 A)) = 0 := by
      rw [crh_sub, h₁, h₂, sub_self]
    have heq := idem_unique i1 i2 (red.sq_zero _ _ hd hd)
    apply walg_ext
    funext x
    rw [hom_dec φ₁ x, hom_dec φ₂ x, heq]

end Part2

section Part2b

variable {A B C Cbar : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing Cbar]
  {sB : CRingHom A B} {α : Witt2Hom A C} {sCbar : CRingHom A Cbar}

def rFun (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α) (b : B) : Cbar :=
  red.q.toFun (φ.hom.toFun ⟨b, 0⟩)

theorem rFun_one (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α) :
    rFun red φ 1 = 1 := by
  unfold rFun
  show red.q.toFun (φ.hom.toFun (witt2One B)) = 1
  rw [φ.hom.map_one, red.q.map_one]

theorem rFun_add (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α)
    (hV : ∀ b : B, red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) (b b' : B) :
    rFun red φ (b + b') = rFun red φ b + rFun red φ b' := by
  unfold rFun
  have h : witt2Add (⟨b, 0⟩ : Witt2 B) ⟨b', 0⟩ =
      witt2Add ⟨b + b', 0⟩ (witt2Versch (-(b * b'))) := by
    apply w_ext <;> simp only [witt2Add, witt2Versch] <;> ring
  rw [← red.q.map_add, ← φ.hom.map_add, h, φ.hom.map_add, red.q.map_add, hV, add_zero]

theorem rFun_mul (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α) (b b' : B) :
    rFun red φ (b * b') = rFun red φ b * rFun red φ b' := by
  unfold rFun
  have h : witt2Mul (⟨b, 0⟩ : Witt2 B) ⟨b', 0⟩ = ⟨b * b', 0⟩ := by
    apply w_ext <;> simp only [witt2Mul] <;> ring
  rw [← red.q.map_mul, ← φ.hom.map_mul, h]

theorem rFun_comm (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α) (a : A) :
    rFun red φ (sB.toFun a) = sCbar.toFun a := by
  unfold rFun
  have h : (⟨sB.toFun a, 0⟩ : Witt2 B) = witt2Map sB ⟨a, 0⟩ := w_ext rfl (crh_zero sB).symm
  rw [h, φ.commutes]
  exact red.q_compat ⟨a, 0⟩

def toR (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α)
    (hV : ∀ b : B, red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) : AlgHom sB sCbar :=
  ⟨⟨rFun red φ, rFun_one red φ, rFun_add red φ hV, rFun_mul red φ⟩, rFun_comm red φ⟩

theorem split_x (x : Witt2 B) : witt2Add ⟨x.c0, 0⟩ (witt2Versch x.c1) = x := by
  apply w_ext <;> simp only [witt2Add, witt2Versch] <;> ring

theorem q_phi (red : SqZeroReduction α sCbar) (φ : Witt2AlgHom sB α)
    (hV : ∀ b : B, red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) (x : Witt2 B) :
    red.q.toFun (φ.hom.toFun x) = rFun red φ x.c0 := by
  unfold rFun
  calc red.q.toFun (φ.hom.toFun x)
      = red.q.toFun (φ.hom.toFun (witt2Add ⟨x.c0, 0⟩ (witt2Versch x.c1))) := by
        rw [split_x x]
    _ = red.q.toFun (φ.hom.toFun ⟨x.c0, 0⟩) := by
        rw [φ.hom.map_add, red.q.map_add, hV, add_zero]

theorem toR_surj (red : SqZeroReduction α sCbar) (hEt : IsWitt2FormallyEtale sB)
    (hV : ∀ (φ : Witt2AlgHom sB α) (b : B), red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0)
    (ψ : AlgHom sB sCbar) : ∃ φ : Witt2AlgHom sB α, toR red φ (hV φ) = ψ := by
  obtain ⟨⟨φ, hφ⟩, _⟩ := hEt C Cbar α sCbar red ψ
  exact ⟨φ, alg_ext (funext fun b => hφ ⟨b, 0⟩)⟩

theorem toR_inj (red : SqZeroReduction α sCbar) (hEt : IsWitt2FormallyEtale sB)
    (φ₁ φ₂ : Witt2AlgHom sB α)
    (h1 : ∀ b : B, red.q.toFun (φ₁.hom.toFun (witt2Versch b)) = 0)
    (h2 : ∀ b : B, red.q.toFun (φ₂.hom.toFun (witt2Versch b)) = 0)
    (h : toR red φ₁ h1 = toR red φ₂ h2) : φ₁ = φ₂ := by
  apply (hEt C Cbar α sCbar red (toR red φ₁ h1)).2 φ₁ φ₂
  · intro x
    exact q_phi red φ₁ h1 x
  · intro x
    rw [h]
    exact q_phi red φ₂ h2 x

end Part2b

theorem part2 (A : Type) [CommRing A] (h2 : (2 : A) = 0) :
      IsWitt2FormallyEtale (prod2Diag A) ∧
      (∀ (B C Cbar : Type) [CommRing B] [CommRing C] [CommRing Cbar]
        (sB : CRingHom A B) (α : Witt2Hom A C) (sCbar : CRingHom A Cbar)
        (red : SqZeroReduction α sCbar),
        IsWitt2FormallyEtale sB →
        (∀ (φ : Witt2AlgHom sB α) (b : B),
          red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) →
        ∃ (toR : Witt2AlgHom sB α → AlgHom sB sCbar),
          (∀ φ b, (toR φ).hom.toFun b = red.q.toFun (φ.hom.toFun ⟨b, 0⟩)) ∧
          (∀ ψ : AlgHom sB sCbar, ∃ φ : Witt2AlgHom sB α, toR φ = ψ) ∧
          (∀ φ₁ φ₂ : Witt2AlgHom sB α, toR φ₁ = toR φ₂ → φ₁ = φ₂)) := by
  refine ⟨etale A, ?_⟩
  intro B C Cbar _ _ _ sB α sCbar red hEt hV
  exact ⟨fun φ => Sol.toR red φ (hV φ), fun _ _ => rfl, toR_surj red hEt hV,
    fun φ₁ φ₂ h => toR_inj red hEt φ₁ φ₂ (hV φ₁) (hV φ₂) h⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_244709.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _
    exact Sol.part1 A
  · intro A _ h2
    exact Sol.part2 A h2
  · intro A _ u hu
    exact Sol.part3 A u hu
