import OMAStatements.S_mo_221026
import Mathlib.Tactic.Ring

namespace Sol

open OMA.S_mo_221026

theorem copies_succ (d m : Nat) (l : List Nat) : copies d (m+1) l = d :: copies d m l := rfl

theorem copies_zero (d : Nat) (l : List Nat) : copies d 0 l = l := rfl

theorem raw_succ (p a : Nat → Nat) (j : Nat) :
    raw p a (j+1) = copies (p j - 1) (a j) (raw p a j) := rfl

theorem raw_zero (p a : Nat → Nat) : raw p a 0 = [] := rfl

theorem budget_succ (p : Nat → Nat) (j : Nat) : budget p (j+1) = budget p j + (p j - 1) := rfl

theorem copies_append (d m : Nat) (l r : List Nat) :
    copies d m l ++ r = copies d m (l ++ r) := by
  induction m with
  | zero => rw [copies_zero, copies_zero]
  | succ m ih => rw [copies_succ, copies_succ, List.cons_append, ih]

theorem sum_copies (d m : Nat) (l : List Nat) :
    (copies d m l).sum = m * d + l.sum := by
  induction m with
  | zero => rw [copies_zero, Nat.zero_mul, Nat.zero_add]
  | succ m ih => rw [copies_succ, List.sum_cons, ih]; ring

theorem mem_copies {d m : Nat} {l : List Nat} {x : Nat} (h : x ∈ copies d m l) :
    x = d ∨ x ∈ l := by
  induction m with
  | zero =>
    rw [copies_zero] at h
    exact Or.inr h
  | succ m ih =>
    rw [copies_succ, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl h
    · exact ih h

theorem sum_raw_le (p a : Nat → Nat) (N k : Nat) (ha : ∀ j, j < k → a j ≤ N) :
    ∀ j, j ≤ k → (raw p a j).sum ≤ N * budget p j := by
  intro j
  induction j with
  | zero => intro _; rw [raw_zero]; exact Nat.zero_le _
  | succ j ih =>
    intro hj
    rw [raw_succ, sum_copies]
    have h1 : a j * (p j - 1) ≤ N * (p j - 1) := Nat.mul_le_mul_right _ (ha j (by omega))
    have h2 := ih (by omega)
    calc a j * (p j - 1) + (raw p a j).sum ≤ N * (p j - 1) + N * budget p j :=
          Nat.add_le_add h1 h2
      _ = N * budget p (j+1) := by rw [budget_succ, Nat.mul_add, Nat.add_comm]

theorem pos_raw (p a : Nat → Nat) (hp : ∀ i, 2 < p i) :
    ∀ j, ∀ d ∈ raw p a j, 0 < d := by
  intro j
  induction j with
  | zero =>
    intro d hd
    rw [raw_zero] at hd
    exact absurd hd List.not_mem_nil
  | succ j ih =>
    intro d hd
    rw [raw_succ] at hd
    rcases mem_copies hd with h | h
    · have := hp j
      omega
    · exact ih d h

theorem betti_copies {T : Type} (cls : List Nat → T) (betti : T → Nat)
    (hcons : ∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l))
    (d m : Nat) (hd : 0 < d) (l : List Nat) :
    betti (cls (copies d m l)) = (d+1)^m * betti (cls l) := by
  induction m with
  | zero => rw [copies_zero, Nat.pow_zero, Nat.one_mul]
  | succ m ih => rw [copies_succ, hcons _ _ hd, ih]; ring

theorem betti_rep {T : Type} (cls : List Nat → T) (betti : T → Nat)
    (h0 : betti (cls []) = 1)
    (hcons : ∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l)) (m : Nat) :
    betti (cls (List.replicate m 1)) = 2 ^ m := by
  induction m with
  | zero => rw [List.replicate_zero, h0, Nat.pow_zero]
  | succ m ih => rw [List.replicate_succ, hcons _ _ Nat.one_pos, ih]; ring

theorem v_pow_p (p : Nat → Nat) (v : Nat → Nat → Nat) (hp : ∀ i, 2 < p i)
    (hvp : ∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0)
    (i j m n : Nat) (hn : 0 < n) :
    v i (p j ^ m * n) = v i n + m * (if i = j then 1 else 0) := by
  induction m with
  | zero => rw [Nat.pow_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
    have hpj : 0 < p j := by
      have := hp j
      omega
    have hpos : 0 < p j ^ m * n := Nat.mul_pos (Nat.pow_pos hpj) hn
    rw [Nat.pow_succ, Nat.mul_comm (p j ^ m) (p j), Nat.mul_assoc, hvp i j _ hpos, ih]
    ring

theorem v_pow_two (v : Nat → Nat → Nat) (hv2 : ∀ i n, 0 < n → v i (2*n) = v i n)
    (i m n : Nat) (hn : 0 < n) : v i (2 ^ m * n) = v i n := by
  induction m with
  | zero => rw [Nat.pow_zero, Nat.one_mul]
  | succ m ih =>
    have hpos : 0 < 2 ^ m * n := Nat.mul_pos (Nat.pow_pos (by omega)) hn
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc, hv2 i _ hpos, ih]

theorem v_betti_raw {T : Type} (cls : List Nat → T) (betti : T → Nat)
    (hcons : ∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l))
    (p : Nat → Nat) (v : Nat → Nat → Nat) (hp : ∀ i, 2 < p i)
    (hvp : ∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0)
    (a : Nat → Nat) (r : List Nat) (hr : 0 < betti (cls r)) (i : Nat) :
    ∀ j, 0 < betti (cls (raw p a j ++ r)) ∧
      v i (betti (cls (raw p a j ++ r))) = v i (betti (cls r)) + if i < j then a i else 0 := by
  intro j
  induction j with
  | zero =>
    rw [raw_zero, List.nil_append, if_neg (Nat.not_lt_zero i), Nat.add_zero]
    exact ⟨hr, rfl⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpj : 0 < p j - 1 := by
      have := hp j
      omega
    have hsub : p j - 1 + 1 = p j := by
      have := hp j
      omega
    have hB : betti (cls (raw p a (j+1) ++ r)) = p j ^ a j * betti (cls (raw p a j ++ r)) := by
      rw [raw_succ, copies_append, betti_copies cls betti hcons _ _ hpj, hsub]
    rw [hB]
    refine ⟨Nat.mul_pos (Nat.pow_pos (by omega)) ih1, ?_⟩
    rw [v_pow_p p v hp hvp i j (a j) _ ih1, ih2]
    by_cases h1 : i = j
    · subst h1
      rw [if_neg (Nat.lt_irrefl i), if_pos rfl, if_pos (Nat.lt_succ_self i)]
      omega
    · by_cases h2 : i < j
      · rw [if_pos h2, if_neg h1, if_pos (by omega : i < j + 1)]
        omega
      · rw [if_neg h2, if_neg h1, if_neg (by omega : ¬ i < j + 1), Nat.mul_zero]

def lift {k N : Nat} (x : Fin k → Fin (N+1)) (j : Nat) : Nat :=
  if h : j < k then (x ⟨j, h⟩ : Nat) else 0

theorem lift_le {k N : Nat} (x : Fin k → Fin (N+1)) : ∀ j, j < k → lift x j ≤ N := by
  intro j hj
  unfold lift
  rw [dif_pos hj]
  exact Nat.le_of_lt_succ (x ⟨j, hj⟩).isLt

theorem lift_val {k N : Nat} (x : Fin k → Fin (N+1)) (i : Fin k) : lift x i = (x i : Nat) := by
  unfold lift
  rw [dif_pos i.isLt]

theorem construct {T : Type} (cls : List Nat → T) (betti : T → Nat) (p : Nat → Nat)
    (v : Nat → Nat → Nat)
    (h0 : betti (cls []) = 1)
    (hcons : ∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l))
    (hp : ∀ i, 2 < p i)
    (hv1 : ∀ i, v i 1 = 0)
    (hv2 : ∀ i n, 0 < n → v i (2*n) = v i n)
    (hvp : ∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0)
    (k n N : Nat) (hN : N * budget p k ≤ n) :
    ∃ F : (Fin k → Fin (N + 1)) → List Nat,
      (∀ x, (F x).sum = n ∧ ∀ d ∈ F x, 0 < d) ∧
      ∀ x y, cls (F x) = cls (F y) → x = y := by
  have hsum : ∀ x : Fin k → Fin (N + 1), (raw p (lift x) k).sum ≤ n := fun x =>
    Nat.le_trans (sum_raw_le p (lift x) N k (lift_le x) k (Nat.le_refl k)) hN
  have key : ∀ (x : Fin k → Fin (N + 1)) (i : Fin k),
      v i (betti (cls (raw p (lift x) k ++ List.replicate (n - (raw p (lift x) k).sum) 1)))
        = (x i : Nat) := by
    intro x i
    have hr := betti_rep cls betti h0 hcons (n - (raw p (lift x) k).sum)
    have hrpos : 0 < betti (cls (List.replicate (n - (raw p (lift x) k).sum) 1)) := by
      rw [hr]
      exact Nat.pow_pos (by omega)
    have h2 : v i (2 ^ (n - (raw p (lift x) k).sum)) = 0 := by
      have h3 := v_pow_two v hv2 i (n - (raw p (lift x) k).sum) 1 Nat.one_pos
      rw [Nat.mul_one] at h3
      rw [h3, hv1]
    rw [(v_betti_raw cls betti hcons p v hp hvp (lift x) _ hrpos i k).2, hr, h2, Nat.zero_add,
      if_pos i.isLt, lift_val]
  refine ⟨fun x => raw p (lift x) k ++ List.replicate (n - (raw p (lift x) k).sum) 1, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · show (raw p (lift x) k ++ List.replicate (n - (raw p (lift x) k).sum) 1).sum = n
      rw [List.sum_append_nat, List.sum_replicate_nat, Nat.mul_one]
      have := hsum x
      omega
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact pos_raw p (lift x) hp k d h
      · rw [List.eq_of_mem_replicate h]
        exact Nat.one_pos
  · intro x y hxy
    funext i
    apply Fin.ext
    exact (key x i).symm.trans ((congrArg (fun t => v i (betti t)) hxy).trans (key y i))

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_221026.main := by
  intro T cls betti p v h0 hcons hp hv1 hv2 hvp k
  refine ⟨OMA.S_mo_221026.budget p k + 1, Nat.succ_pos _, fun n => ?_⟩
  exact Sol.construct cls betti p v h0 hcons hp hv1 hv2 hvp k n
    (n / (OMA.S_mo_221026.budget p k + 1))
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.div_mul_le_self n _))
