import OMAStatements.S_mo_470195

namespace Sol

open OMA.S_mo_470195

theorem dot_zero {K : Type} [Lean.Grind.Field K] :
    ∀ {m : Nat} (a y : Fin m → K), (∀ j, a j = 0) → dot a y = 0
  | 0, _, _, _ => rfl
  | m+1, a, y, h => by
    have ih := dot_zero (fun j : Fin m => a j.succ) (fun j => y j.succ) (fun j => h j.succ)
    have h0 := h 0
    simp only [dot]
    grind

theorem dot_agree {K : Type} [Lean.Grind.Field K] :
    ∀ {m : Nat} (a y z : Fin m → K) (i : Fin m),
    (∀ j, j ≠ i → y j = z j) → dot a y = dot a z + a i * (y i - z i)
  | 0, _, _, _, i, _ => i.elim0
  | m+1, a, y, z, i, h => by
    simp only [dot]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin m => y j.succ) = (fun j => z j.succ) :=
        funext fun j => h j.succ (Fin.succ_ne_zero j)
      have hD := congrArg (dot (fun j : Fin m => a j.succ)) ht
      grind
    | succ i' =>
      have h0 : y 0 = z 0 := h 0 (fun e => Fin.succ_ne_zero i' e.symm)
      have ih := dot_agree (fun j : Fin m => a j.succ) (fun j => y j.succ) (fun j => z j.succ) i'
        (fun j hj => h j.succ (fun e => hj (Fin.succ_inj.mp e)))
      grind

theorem patch_same {K : Type} [Lean.Grind.Field K] {m : Nat} (y : Fin m → K) (i : Fin m)
    (c : K) : patch y i c i = c := by
  simp [patch]

theorem patch_ne {K : Type} [Lean.Grind.Field K] {m : Nat} (y : Fin m → K) (i : Fin m)
    (c : K) (j : Fin m) (h : j ≠ i) : patch y i c j = y j := by
  simp [patch, h]

theorem patch_patch {K : Type} [Lean.Grind.Field K] {m : Nat} (y : Fin m → K) (i : Fin m)
    (c d : K) : patch (patch y i c) i d = patch y i d := by
  funext j
  by_cases h : j = i <;> simp [patch, h]

theorem patch_self {K : Type} [Lean.Grind.Field K] {m : Nat} (y : Fin m → K) (i : Fin m) :
    patch y i (y i) = y := by
  funext j
  by_cases h : j = i <;> simp [patch, h]

def sol {K : Type} [Lean.Grind.Field K] {m : Nat} (a : Fin m → K) (R : K) (i : Fin m)
    (y : Fin m → K) : Fin m → K :=
  patch y i ((R - dot a (patch y i 0)) * (a i)⁻¹)

theorem sol_fwd {K : Type} [Lean.Grind.Field K] {m : Nat} (a : Fin m → K) (R : K) (i : Fin m)
    (hai : a i ≠ 0) (y : Fin m → K) (hy : y i = 0) :
    dot a (sol a R i y) = R ∧ patch (sol a R i y) i 0 = y := by
  have hinv : a i * (a i)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hai
  constructor
  · unfold sol
    have h := dot_agree a (patch y i ((R - dot a (patch y i 0)) * (a i)⁻¹)) (patch y i 0) i
      (fun j hj => (patch_ne y i _ j hj).trans (patch_ne y i _ j hj).symm)
    rw [h, patch_same, patch_same]
    grind
  · unfold sol
    rw [patch_patch]
    funext j
    by_cases h : j = i <;> simp [patch, h, hy]

theorem sol_bwd {K : Type} [Lean.Grind.Field K] {m : Nat} (a : Fin m → K) (R : K) (i : Fin m)
    (hai : a i ≠ 0) (y : Fin m → K) (hy : dot a y = R) :
    patch y i 0 i = 0 ∧ sol a R i (patch y i 0) = y := by
  have hinv : a i * (a i)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hai
  refine ⟨patch_same y i 0, ?_⟩
  unfold sol
  rw [patch_patch, patch_patch]
  have h := dot_agree a y (patch y i 0) i (fun j hj => (patch_ne y i 0 j hj).symm)
  rw [patch_same] at h
  have hc : (R - dot a (patch y i 0)) * (a i)⁻¹ = y i := by grind
  rw [hc]
  exact patch_self y i

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_470195.main := by
  intro K _ n m l r o F hconn x
  constructor
  · intro hc y
    have hx : (fun _ => x o) = x := funext fun j => (hc j).symm
    have hF : F (fun _ => x o) = F x := congrArg F hx
    have hz := Sol.dot_zero (fun j => x (l j) - x (r j)) y (fun j => by
      show x (l j) - x (r j) = 0
      have h1 := hc (l j)
      have h2 := hc (r j)
      grind)
    show OMA.S_mo_470195.dot (fun j => x (l j) - x (r j)) y = F (fun _ => x o) - F x
    rw [hz, hF]
    grind
  · intro hnc
    have hex : ∃ i, x (l i) ≠ x (r i) := by
      apply Classical.byContradiction
      intro hne
      apply hnc
      apply hconn x
      intro i
      apply Classical.byContradiction
      intro h
      exact hne ⟨i, h⟩
    obtain ⟨i, hi⟩ := hex
    have hai : (fun j => x (l j) - x (r j)) i ≠ 0 := by
      show x (l i) - x (r i) ≠ 0
      intro h
      apply hi
      grind
    refine ⟨i, Sol.sol (fun j => x (l j) - x (r j)) (F (fun _ => x o) - F x) i, ?_, ?_⟩
    · intro y hy
      exact Sol.sol_fwd (fun j => x (l j) - x (r j)) (F (fun _ => x o) - F x) i hai y hy
    · intro y hy
      exact Sol.sol_bwd (fun j => x (l j) - x (r j)) (F (fun _ => x o) - F x) i hai y hy
