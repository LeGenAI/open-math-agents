import OMAStatements.S_mo_131982

namespace Sol
open Lean.Grind OMA.S_mo_131982

theorem D_sub {K : Type} [IntModule K] (D : K → K) (hadd : ∀ x y, D (x+y) = D x + D y)
    (x y : K) : D (x - y) = D x - D y := by
  have h := hadd (x - y) y
  rw [Lean.Grind.AddCommGroup.sub_add_cancel] at h
  rw [h]
  exact Lean.Grind.AddCommGroup.add_sub_cancel.symm

theorem D_total {K : Type} [IntModule K] (D : K → K) (h0 : D 0 = 0)
    (hadd : ∀ x y, D (x+y) = D x + D y) (b : Nat → K) :
    ∀ i, D (total b i) = total (fun j => D (b j)) i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    show D (total b i + b i) = total (fun j => D (b j)) i + D (b i)
    rw [hadd, ih]

theorem total_incl_le {K : Type} [IntModule K] (n : Nat) (c : K) :
    ∀ i, i ≤ n → total (incl n c) i = 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hne : i ≠ n := by omega
    show total (incl n c) i + incl n c i = 0
    rw [ih (by omega)]
    show (0 : K) + (if i = n then c else 0) = 0
    rw [if_neg hne]
    exact Lean.Grind.AddCommMonoid.add_zero 0

theorem total_dEdge_le {K : Type} [IntModule K] (D : K → K) (n : Nat) (a b : Nat → K) :
    ∀ i, i ≤ n → total (dEdge D n a b) i = a i - a 0 - total (fun j => D (b j)) i := by
  intro i
  induction i with
  | zero =>
    intro _
    show (0 : K) = a 0 - a 0 - 0
    grind
  | succ i ih =>
    intro hi
    have hne : i ≠ n := by omega
    show total (dEdge D n a b) i + (edge n a i - D (b i)) =
      a (i+1) - a 0 - (total (fun j => D (b j)) i + D (b i))
    rw [ih (by omega)]
    show a i - a 0 - total (fun j => D (b j)) i +
        ((if i = n then a 0 - a n else a (i+1) - a i) - D (b i)) =
      a (i+1) - a 0 - (total (fun j => D (b j)) i + D (b i))
    rw [if_neg hne]
    grind

theorem conj1 {K : Type} [IntModule K] (D : K → K) (hadd : ∀ x y, D (x+y) = D x + D y)
    (hDD : ∀ x, D (D x) = 0) (n : Nat) (a b : Nat → K) (i : Nat) :
    dEdge D n (fun j => D (a j)) (dEdge D n a b) i = 0 := by
  have hs := D_sub D hadd
  show edge n (fun j => D (a j)) i - D (edge n a i - D (b i)) = 0
  rw [hs, hDD]
  by_cases h : i = n
  · show (if i = n then D (a 0) - D (a n) else D (a (i+1)) - D (a i)) -
        (D (if i = n then a 0 - a n else a (i+1) - a i) - 0) = 0
    simp only [if_pos h, hs]
    grind
  · show (if i = n then D (a 0) - D (a n) else D (a (i+1)) - D (a i)) -
        (D (if i = n then a 0 - a n else a (i+1) - a i) - 0) = 0
    simp only [if_neg h, hs]
    grind

theorem conj2 {K : Type} [IntModule K] (n : Nat) (c : K) : total (incl n c) (n+1) = c := by
  show total (incl n c) n + incl n c n = c
  rw [total_incl_le n c n (Nat.le_refl n)]
  show (0 : K) + (if n = n then c else 0) = c
  rw [if_pos rfl]
  exact Lean.Grind.AddCommMonoid.zero_add c

theorem conj3 {K : Type} [IntModule K] (D : K → K) (h0 : D 0 = 0)
    (hadd : ∀ x y, D (x+y) = D x + D y) (n : Nat) (a b : Nat → K) :
    total (dEdge D n a b) (n+1) = -D (total b (n+1)) := by
  rw [D_total D h0 hadd b (n+1)]
  show total (dEdge D n a b) n + (edge n a n - D (b n)) =
    -(total (fun j => D (b j)) n + D (b n))
  rw [total_dEdge_le D n a b n (Nat.le_refl n)]
  show a n - a 0 - total (fun j => D (b j)) n +
      ((if n = n then a 0 - a n else a (n+1) - a n) - D (b n)) =
    -(total (fun j => D (b j)) n + D (b n))
  rw [if_pos rfl]
  grind

theorem conj4 {K : Type} [IntModule K] (D : K → K) (h0 : D 0 = 0) (n : Nat) (x c : K)
    (i : Nat) : dEdge D n (fun _ => x) (incl n c) i = incl n (-D c) i := by
  show (if i = n then x - x else x - x) - D (if i = n then c else 0) =
    (if i = n then -D c else 0)
  by_cases h : i = n
  · simp only [if_pos h]
    grind
  · simp only [if_neg h, h0]
    grind

theorem conj5 {K : Type} [IntModule K] (D : K → K) (h0 : D 0 = 0)
    (hadd : ∀ x y, D (x+y) = D x + D y) (n : Nat) (a b : Nat → K) (i : Nat) (hi : i ≤ n) :
    D (total b i) + total (dEdge D n a b) i = a i - a 0 ∧
      edge n (total b) i = b i - incl n (total b (n+1)) i := by
  constructor
  · rw [D_total D h0 hadd b i, total_dEdge_le D n a b i hi]
    grind
  · show (if i = n then total b 0 - total b n else total b (i+1) - total b i) =
      b i - (if i = n then total b (n+1) else 0)
    by_cases h : i = n
    · simp only [if_pos h]
      rw [h]
      show (0 : K) - total b n = b n - (total b n + b n)
      grind
    · simp only [if_neg h]
      show total b i + b i - total b i = b i - 0
      grind

theorem conj6 {K : Type} [IntModule K] (D : K → K) (A : Type) (d : A → A) (f g : A → K) :
    (∀ x, (D (f x), -D (g x)) = (f (d x), g (d x))) ↔
      (∀ x, D (f x) = f (d x)) ∧ (∀ x, D (g x) + g (d x) = 0) := by
  constructor
  · intro h
    refine ⟨fun x => (Prod.mk.inj (h x)).1, fun x => ?_⟩
    have e := (Prod.mk.inj (h x)).2
    rw [← e]
    exact Lean.Grind.AddCommGroup.add_neg_cancel (D (g x))
  · intro h x
    have e : -D (g x) = g (d x) := by
      have h2 := h.2 x
      grind
    rw [h.1 x, e]

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_131982.main := by
  intro K _ D h0 hadd hDD n a b
  exact ⟨fun i => Sol.conj1 D hadd hDD n a b i, fun c => Sol.conj2 n c,
    Sol.conj3 D h0 hadd n a b, fun x c i => Sol.conj4 D h0 n x c i,
    fun i hi => Sol.conj5 D h0 hadd n a b i hi, fun A d f g => Sol.conj6 D A d f g⟩
