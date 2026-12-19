import OMAStatements.S_mo_350906
import Mathlib

namespace Sol

open OMA.S_mo_350906

/-! Sums over lists -/

theorem sumRat_eq (l : List ℚ) : sumRat l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumRat, ih]

theorem sum_map_sub' {β : Type} (l : List β) (f g : β → ℚ) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem sum_sum_mul {β γ : Type} (L1 : List β) (L2 : List γ) (A : β → ℚ) (B : γ → ℚ) :
    (L1.map (fun p => (L2.map (fun q => A p * B q)).sum)).sum =
      (L1.map A).sum * (L2.map B).sum := by
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]

theorem range_succ' (n : ℕ) : List.range (n + 1) = List.range n ++ [n] := List.range_succ

theorem sum_range_first (T : ℕ → ℚ) (hT : ∀ k, T (k + 1) = 0) :
    ∀ n, ((List.range (n + 1)).map T).sum = T 0 := by
  intro n
  induction n with
  | zero =>
    have e : List.range (0 + 1) = [0] := rfl
    rw [e]
    simp
  | succ n ih =>
    rw [range_succ' (n + 1), List.map_append, List.sum_append, ih]
    simp [hT n]

theorem sum_range_first_two (T : ℕ → ℚ) (hT : ∀ k, T (k + 2) = 0) :
    ∀ n, ((List.range (n + 2)).map T).sum = T 0 + T 1 := by
  intro n
  induction n with
  | zero =>
    have e : List.range (0 + 2) = [0, 1] := rfl
    rw [e]
    simp
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, range_succ' (n + 2), List.map_append,
      List.sum_append, ih]
    simp [hT n]

/-! Splits and the series product -/

theorem splits_nil {α : Type} : splits ([] : List α) = [([], [])] := rfl

theorem splits_cons {α : Type} (a : α) (as : List α) :
    splits (a :: as) = ([], a :: as) :: (splits as).map (fun p => (a :: p.1, p.2)) := rfl

theorem sum_splits_cons {α : Type} (a : α) (as : List α) (F : List α × List α → ℚ) :
    ((splits (a :: as)).map F).sum =
      F ([], a :: as) + ((splits as).map (fun p => F (a :: p.1, p.2))).sum := by
  rw [splits_cons, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem mem_splits {α : Type} : ∀ (w : List α) (p : List α × List α),
    p ∈ splits w → p.1 ++ p.2 = w := by
  intro w
  induction w with
  | nil =>
    intro p hp
    rw [splits_nil, List.mem_singleton] at hp
    subst hp
    rfl
  | cons a w ih =>
    intro p hp
    rw [splits_cons, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · show a :: (q.1 ++ q.2) = a :: w
      rw [ih q hq]

theorem oneSeries_nil {α : Type} : (oneSeries : Series α) [] = 1 := rfl

theorem oneSeries_cons {α : Type} (a : α) (l : List α) : (oneSeries : Series α) (a :: l) = 0 :=
  rfl

theorem oneSeries_rep_succ {α : Type} (a : α) (n : ℕ) :
    (oneSeries : Series α) (List.replicate (n + 1) a) = 0 := rfl

theorem oneSeries_apply {α : Type} (w : List α) :
    (oneSeries : Series α) w = if w = [] then 1 else 0 := by
  cases w with
  | nil => rfl
  | cons a w => simp [oneSeries_cons]

theorem mulSeries_nil {α : Type} (f g : Series α) : mulSeries f g [] = f [] * g [] := by
  simp [mulSeries, splits_nil, sumRat]

theorem mulSeries_cons {α : Type} (f g : Series α) (a : α) (w : List α) :
    mulSeries f g (a :: w) = f [] * g (a :: w) + mulSeries (fun u => f (a :: u)) g w := by
  simp only [mulSeries, sumRat_eq, sum_splits_cons]

theorem mulSeries_eq {α : Type} (f g : Series α) :
    mulSeries f g = fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum := by
  funext w
  simp only [mulSeries, sumRat_eq]

theorem mulSeries_zero_left_apply {α : Type} (g : Series α) (w : List α) :
    mulSeries (fun _ => (0 : ℚ)) g w = 0 := by
  simp [mulSeries, sumRat_eq]

theorem mulSeries_zero_right_apply {α : Type} (g : Series α) (w : List α) :
    mulSeries g (fun _ => (0 : ℚ)) w = 0 := by
  simp [mulSeries, sumRat_eq]

theorem mulSeries_zero_left {α : Type} (g : Series α) : mulSeries zeroSeries g = zeroSeries :=
  funext (fun w => mulSeries_zero_left_apply g w)

theorem mulSeries_zero_right {α : Type} (g : Series α) : mulSeries g zeroSeries = zeroSeries :=
  funext (fun w => mulSeries_zero_right_apply g w)

theorem mulSeries_one_left {α : Type} (g : Series α) : mulSeries oneSeries g = g := by
  funext w
  cases w with
  | nil => rw [mulSeries_nil, oneSeries_nil, one_mul]
  | cons a w =>
    rw [mulSeries_cons, oneSeries_nil, one_mul]
    have e : (fun u => (oneSeries : Series α) (a :: u)) = fun _ => 0 :=
      funext (fun u => oneSeries_cons a u)
    rw [e, mulSeries_zero_left_apply, add_zero]

theorem mulSeries_one_right_apply {α : Type} :
    ∀ (w : List α) (g : Series α), mulSeries g oneSeries w = g w := by
  intro w
  induction w with
  | nil => intro g; rw [mulSeries_nil, oneSeries_nil, mul_one]
  | cons a w ih =>
    intro g
    rw [mulSeries_cons, oneSeries_cons, mul_zero, zero_add, ih]

theorem mulSeries_one_right {α : Type} (g : Series α) : mulSeries g oneSeries = g :=
  funext (fun w => mulSeries_one_right_apply w g)

theorem addSeries_zero_left {α : Type} (g : Series α) : addSeries zeroSeries g = g := by
  funext w
  show (0 : ℚ) + g w = g w
  ring

/-! Tensors -/

theorem addTensor_comm {α : Type} (F G : Tensor α) : addTensor F G = addTensor G F := by
  funext uv
  show F uv + G uv = G uv + F uv
  ring

theorem mulTensor_add_left {α : Type} (F1 F2 G : Tensor α) :
    mulTensor (addTensor F1 F2) G = addTensor (mulTensor F1 G) (mulTensor F2 G) := by
  funext uv
  simp only [mulTensor, addTensor, sumRat_eq, add_mul, List.sum_map_add]

theorem mulTensor_add_right {α : Type} (F G1 G2 : Tensor α) :
    mulTensor F (addTensor G1 G2) = addTensor (mulTensor F G1) (mulTensor F G2) := by
  funext uv
  simp only [mulTensor, addTensor, sumRat_eq, mul_add, List.sum_map_add]

theorem mulTensor_pure {α : Type} (a b c d : Series α) :
    mulTensor (pureTensor a b) (pureTensor c d) = pureTensor (mulSeries a c) (mulSeries b d) := by
  funext uv
  simp only [mulTensor, pureTensor, mulSeries, sumRat_eq]
  rw [← sum_sum_mul]
  refine congrArg List.sum (List.map_congr_left (fun p _ => ?_))
  refine congrArg List.sum (List.map_congr_left (fun q _ => ?_))
  ring

/-! Shuffle -/

theorem shuffle_nil_left (v : WordXY) : shuffle [] v = [v] := by
  cases v <;> simp [shuffle]

theorem shuffle_nil_right (u : WordXY) : shuffle u [] = [u] := by
  cases u <;> simp [shuffle]

theorem shuffle_cons_cons (a b : XY) (u v : WordXY) :
    shuffle (a :: u) (b :: v) =
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·) := by
  simp only [shuffle]

theorem mem_shuffle_length : ∀ (u v s : WordXY), s ∈ shuffle u v →
    s.length = u.length + v.length := by
  intro u
  induction u with
  | nil =>
    intro v s hs
    rw [shuffle_nil_left, List.mem_singleton] at hs
    subst hs
    simp
  | cons a u ihu =>
    intro v
    induction v with
    | nil =>
      intro s hs
      rw [shuffle_nil_right, List.mem_singleton] at hs
      subst hs
      simp
    | cons b v ihv =>
      intro s hs
      simp only [shuffle_cons_cons, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := ihu _ _ hx
        simp only [List.length_cons] at this ⊢
        omega
      · have := ihv _ hx
        simp only [List.length_cons] at this ⊢
        omega

theorem shuffle_deconcat : ∀ (u v : WordXY) (F : WordXY × WordXY → ℚ),
    ((shuffle u v).map (fun s => ((splits s).map F).sum)).sum =
      ((splits u).map (fun p => ((splits v).map (fun q =>
        ((shuffle p.1 q.1).map (fun x1 =>
          ((shuffle p.2 q.2).map (fun x2 => F (x1, x2))).sum)).sum)).sum)).sum := by
  intro u
  induction u with
  | nil =>
    intro v F
    simp [shuffle_nil_left, splits_nil]
  | cons a u ihu =>
    intro v
    induction v with
    | nil =>
      intro F
      simp [shuffle_nil_right, splits_nil]
    | cons b v ihv =>
      intro F
      have h1 := ihu (b :: v) (fun q => F (a :: q.1, q.2))
      have h2 := ihv (fun q => F (b :: q.1, q.2))
      simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, splits_cons,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, List.map_map, Function.comp_def, List.sum_map_add, add_zero] at h1 h2 ⊢
      linarith

theorem deltaShuffle_mul (f g : Series XY) :
    deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g) := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaShuffle, mulTensor, sumRat_eq]
  rw [mulSeries_eq, shuffle_deconcat u v (fun p => f p.1 * g p.2)]
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]

theorem deltaShuffle_one : deltaShuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaShuffle, pureTensor, sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · simp [shuffle_nil_left, oneSeries_nil]
  · rcases v with _ | ⟨b, v⟩
    · simp [shuffle_nil_right, oneSeries_nil, oneSeries_cons]
    · simp [shuffle_cons_cons, oneSeries_cons, Function.comp_def]

theorem deltaShuffle_gen (c : XY) :
    deltaShuffle (genSeries c) =
      addTensor (pureTensor (genSeries c) oneSeries) (pureTensor oneSeries (genSeries c)) := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaShuffle, addTensor, pureTensor, sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · rw [shuffle_nil_left]
    simp [genSeries, oneSeries_nil]
  · rcases v with _ | ⟨b, v⟩
    · rw [shuffle_nil_right]
      simp [genSeries, oneSeries_nil]
    · simp only [oneSeries_cons, mul_zero, zero_mul, add_zero]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have hl := mem_shuffle_length _ _ s hs
      simp only [genSeries]
      rw [if_neg]
      rintro rfl
      simp only [List.length_cons, List.length_nil] at hl
      omega

theorem deltaShuffle_sub_apply (f g : Series XY) (uv : WordXY × WordXY) :
    deltaShuffle (subSeries f g) uv = deltaShuffle f uv - deltaShuffle g uv := by
  simp only [deltaShuffle, subSeries, sumRat_eq]
  exact sum_map_sub' _ _ _

theorem isPrimShuffle_sub {f g : Series XY} (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (subSeries f g) := by
  have hf' : deltaShuffle f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f) := hf
  have hg' : deltaShuffle g = addTensor (pureTensor g oneSeries) (pureTensor oneSeries g) := hg
  show deltaShuffle (subSeries f g) =
    addTensor (pureTensor (subSeries f g) oneSeries) (pureTensor oneSeries (subSeries f g))
  funext uv
  rw [deltaShuffle_sub_apply, hf', hg']
  simp only [addTensor, pureTensor, subSeries]
  ring

theorem isPrimShuffle_bracket {f g : Series XY} (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (bracketSeries f g) := by
  have hf' : deltaShuffle f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f) := hf
  have hg' : deltaShuffle g = addTensor (pureTensor g oneSeries) (pureTensor oneSeries g) := hg
  have e1 : deltaShuffle (mulSeries f g) =
      addTensor (addTensor (pureTensor (mulSeries f g) oneSeries) (pureTensor f g))
        (addTensor (pureTensor g f) (pureTensor oneSeries (mulSeries f g))) := by
    rw [deltaShuffle_mul, hf', hg', mulTensor_add_left, mulTensor_add_right, mulTensor_add_right]
    simp only [mulTensor_pure, mulSeries_one_left, mulSeries_one_right]
  have e2 : deltaShuffle (mulSeries g f) =
      addTensor (addTensor (pureTensor (mulSeries g f) oneSeries) (pureTensor g f))
        (addTensor (pureTensor f g) (pureTensor oneSeries (mulSeries g f))) := by
    rw [deltaShuffle_mul, hf', hg', mulTensor_add_left, mulTensor_add_right, mulTensor_add_right]
    simp only [mulTensor_pure, mulSeries_one_left, mulSeries_one_right]
  show deltaShuffle (subSeries (mulSeries f g) (mulSeries g f)) =
    addTensor (pureTensor (subSeries (mulSeries f g) (mulSeries g f)) oneSeries)
      (pureTensor oneSeries (subSeries (mulSeries f g) (mulSeries g f)))
  funext uv
  rw [deltaShuffle_sub_apply, e1, e2]
  simp only [addTensor, pureTensor, subSeries]
  ring

/-! Stuffle -/

theorem stuffle_nil_left (v : WordY) : stuffle [] v = [v] := by
  cases v <;> simp [stuffle]

theorem stuffle_nil_right (u : WordY) : stuffle u [] = [u] := by
  cases u <;> simp [stuffle]

theorem stuffle_cons_cons (a b : YIdx) (u v : WordY) :
    stuffle (a :: u) (b :: v) =
      (stuffle u (b :: v)).map (a :: ·) ++ (stuffle (a :: u) v).map (b :: ·) ++
        (stuffle u v).map (YIdx.add a b :: ·) := by
  simp only [stuffle]

theorem stuffle_single (a b : YIdx) : stuffle [a] [b] = [[a, b], [b, a], [YIdx.add a b]] := by
  simp [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right]

theorem stuffle_one_two (a b c : YIdx) :
    stuffle [a] [b, c] =
      [[a, b, c], [b, a, c], [b, c, a], [b, YIdx.add a c], [YIdx.add a b, c]] := by
  simp [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right]

theorem stuffle_two_one (a b c : YIdx) :
    stuffle [a, b] [c] =
      [[a, b, c], [a, c, b], [a, YIdx.add b c], [c, a, b], [YIdx.add a c, b]] := by
  simp [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right]

theorem mem_stuffle_length : ∀ (u v s : WordY), s ∈ stuffle u v →
    u.length ≤ s.length ∧ v.length ≤ s.length := by
  intro u
  induction u with
  | nil =>
    intro v s hs
    rw [stuffle_nil_left, List.mem_singleton] at hs
    subst hs
    simp
  | cons a u ihu =>
    intro v
    induction v with
    | nil =>
      intro s hs
      rw [stuffle_nil_right, List.mem_singleton] at hs
      subst hs
      simp
    | cons b v ihv =>
      intro s hs
      simp only [stuffle_cons_cons, List.mem_append, List.mem_map] at hs
      rcases hs with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · have := ihu _ _ hx
        simp only [List.length_cons] at this ⊢
        omega
      · have := ihv _ hx
        simp only [List.length_cons] at this ⊢
        omega
      · have := ihu _ _ hx
        simp only [List.length_cons] at this ⊢
        omega

theorem stuffle_deconcat : ∀ (u v : WordY) (F : WordY × WordY → ℚ),
    ((stuffle u v).map (fun s => ((splits s).map F).sum)).sum =
      ((splits u).map (fun p => ((splits v).map (fun q =>
        ((stuffle p.1 q.1).map (fun x1 =>
          ((stuffle p.2 q.2).map (fun x2 => F (x1, x2))).sum)).sum)).sum)).sum := by
  intro u
  induction u with
  | nil =>
    intro v F
    simp [stuffle_nil_left, splits_nil]
  | cons a u ihu =>
    intro v
    induction v with
    | nil =>
      intro F
      simp [stuffle_nil_right, splits_nil]
    | cons b v ihv =>
      intro F
      have h1 := ihu (b :: v) (fun q => F (a :: q.1, q.2))
      have h2 := ihv (fun q => F (b :: q.1, q.2))
      have h3 := ihu v (fun q => F (YIdx.add a b :: q.1, q.2))
      simp only [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right, splits_cons,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, List.map_map, Function.comp_def, List.sum_map_add, add_zero]
        at h1 h2 h3 ⊢
      linarith

theorem deltaStuffle_mul (f g : Series YIdx) :
    deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g) := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaStuffle, mulTensor, sumRat_eq]
  rw [mulSeries_eq, stuffle_deconcat u v (fun p => f p.1 * g p.2)]
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]

theorem deltaStuffle_one : deltaStuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaStuffle, pureTensor, sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · simp [stuffle_nil_left, oneSeries_nil]
  · rcases v with _ | ⟨b, v⟩
    · simp [stuffle_nil_right, oneSeries_nil, oneSeries_cons]
    · simp [stuffle_cons_cons, oneSeries_cons, Function.comp_def]

theorem sum_range_delta_aux (i : ℕ) (g : ℕ → ℚ) : ∀ k : ℕ,
    ((List.range k).map (fun m => (if i = m then (1 : ℚ) else 0) * g m)).sum =
      if i < k then g i else 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_succ', List.map_append, List.sum_append, ih]
    by_cases h1 : i < k
    · have h2 : i ≠ k := by omega
      have h3 : i < k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i = k
      · subst h2
        simp
      · have h3 : ¬ i < k + 1 := by omega
        simp [h1, h2, h3]

theorem sum_range_gen (k i j : ℕ) :
    ((List.range k).map (fun m => genSeries (yGen m) [(⟨i⟩ : YIdx)] *
        genSeries (yGen (k - 1 - m)) [(⟨j⟩ : YIdx)])).sum =
      if i + j + 1 = k then 1 else 0 := by
  have e : ∀ m, genSeries (yGen m) [(⟨i⟩ : YIdx)] * genSeries (yGen (k - 1 - m)) [(⟨j⟩ : YIdx)] =
      (if i = m then (1 : ℚ) else 0) * (if j = k - 1 - m then 1 else 0) := by
    intro m
    simp [genSeries, yGen]
  simp only [e]
  rw [sum_range_delta_aux i (fun m => if j = k - 1 - m then (1 : ℚ) else 0) k]
  by_cases h1 : i < k
  · rw [if_pos h1]
    by_cases h2 : j = k - 1 - i
    · rw [if_pos h2, if_pos (show i + j + 1 = k by omega)]
    · rw [if_neg h2, if_neg (show ¬ i + j + 1 = k by omega)]
  · rw [if_neg h1, if_neg (show ¬ i + j + 1 = k by omega)]

theorem stuffle_gen_long (k : ℕ) (u v : WordY) (hl : 2 ≤ u.length ∨ 2 ≤ v.length) :
    ((stuffle u v).map (genSeries (yGen k))).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have := mem_stuffle_length u v s hs
  simp only [genSeries]
  rw [if_neg]
  rintro rfl
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem range_gen_long (k : ℕ) (u v : WordY) (hl : 2 ≤ u.length ∨ 2 ≤ v.length) :
    ((List.range k).map (fun m => genSeries (yGen m) u * genSeries (yGen (k - 1 - m)) v)).sum
      = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨m, _, rfl⟩ := hx
  rcases hl with hl | hl
  · have h0 : genSeries (yGen m) u = 0 := by
      simp only [genSeries]
      rw [if_neg]
      rintro rfl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    rw [h0, zero_mul]
  · have h0 : genSeries (yGen (k - 1 - m)) v = 0 := by
      simp only [genSeries]
      rw [if_neg]
      rintro rfl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    rw [h0, mul_zero]

theorem deltaStuffle_gen (k : ℕ) : deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaStuffle, stuffleGenRHS, pureTensor, sumRat_eq]
  rcases u with _ | ⟨c, u⟩
  · rw [stuffle_nil_left]
    simp [genSeries, oneSeries_nil]
  · rcases v with _ | ⟨d, v⟩
    · rw [stuffle_nil_right]
      simp [genSeries, oneSeries_nil]
    · simp only [oneSeries_cons, mul_zero, zero_mul, zero_add]
      by_cases hl : 2 ≤ (c :: u).length ∨ 2 ≤ (d :: v).length
      · rw [stuffle_gen_long k _ _ hl, range_gen_long k _ _ hl]
      · have hu : u = [] := by
          cases u with
          | nil => rfl
          | cons _ _ =>
            simp only [List.length_cons] at hl
            omega
        have hv : v = [] := by
          cases v with
          | nil => rfl
          | cons _ _ =>
            simp only [List.length_cons] at hl
            omega
        subst hu
        subst hv
        obtain ⟨i⟩ := c
        obtain ⟨j⟩ := d
        rw [sum_range_gen, stuffle_single]
        simp [genSeries, yGen, YIdx.add]

/-! The encoding `π̃_y` -/

theorem encodeWord_nil : encodeWord [] = [] := rfl

theorem encodeWord_cons (g : YIdx) (w : WordY) :
    encodeWord (g :: w) = List.replicate g.pred XY.x ++ XY.y :: encodeWord w := by
  show encodeGen g ++ (w.map encodeGen).flatten = _
  simp [encodeGen, encodeWord]

theorem rep_y_inj : ∀ (p q : ℕ) (A B : WordXY),
    List.replicate p XY.x ++ XY.y :: A = List.replicate q XY.x ++ XY.y :: B → p = q ∧ A = B := by
  intro p
  induction p with
  | zero =>
    intro q A B h
    cases q with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | succ q => simp [List.replicate_succ] at h
  | succ p ih =>
    intro q A B h
    cases q with
    | zero => simp [List.replicate_succ] at h
    | succ q =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih q A B h
      exact ⟨by omega, h2⟩

theorem encodeWord_inj : ∀ (v w : WordY), encodeWord v = encodeWord w → v = w := by
  intro v
  induction v with
  | nil =>
    intro w h
    cases w with
    | nil => rfl
    | cons g w =>
      rw [encodeWord_nil, encodeWord_cons] at h
      simp at h
  | cons g v ih =>
    intro w h
    cases w with
    | nil =>
      rw [encodeWord_nil, encodeWord_cons] at h
      simp at h
    | cons g' w =>
      rw [encodeWord_cons, encodeWord_cons] at h
      obtain ⟨h1, h2⟩ := rep_y_inj _ _ _ _ h
      have h3 := ih w h2
      obtain ⟨p⟩ := g
      obtain ⟨p'⟩ := g'
      change p = p' at h1
      subst h1
      subst h3
      rfl

theorem encodeWord_last : ∀ (v : WordY), encodeWord v = [] ∨ ∃ M, encodeWord v = M ++ [XY.y] := by
  intro v
  induction v with
  | nil => left; rfl
  | cons g v ih =>
    right
    rcases ih with h | ⟨M, h⟩
    · exact ⟨List.replicate g.pred XY.x, by rw [encodeWord_cons, h]⟩
    · exact ⟨List.replicate g.pred XY.x ++ XY.y :: M, by rw [encodeWord_cons, h]; simp⟩

theorem encodeWord_ne (v : WordY) (L : WordXY) : encodeWord v ≠ L ++ [XY.x] := by
  intro h
  rcases encodeWord_last v with h' | ⟨M, h'⟩
  · rw [h'] at h
    simp at h
  · rw [h'] at h
    have := congrArg List.getLast? h
    simp at this

theorem part3 (w : WordY) (k : ℕ) :
    piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
      if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries := by
  funext v
  show (if encodeWord v = encodeWord w ++ List.replicate k XY.x then (1 : ℚ) else 0) = _
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    show _ = (if v = w then (1 : ℚ) else 0)
    simp only [List.replicate_zero, List.append_nil]
    by_cases h : v = w
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (encodeWord_inj _ _ h')
  · rw [if_neg hk]
    show _ = (0 : ℚ)
    rw [if_neg]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [List.replicate_succ', ← List.append_assoc]
    exact encodeWord_ne v _

/-! Part 4: first-order deformations -/

theorem corrTerm_one : corrTerm (oneSeries : Series XY) = zeroSeries := by
  funext w
  show corrTerm oneSeries w = (0 : ℚ)
  simp only [corrTerm]
  by_cases h : isY1PowerGe2 w = true
  · rw [if_pos h, oneSeries_apply, if_neg (by simp), zero_mul]
  · rw [if_neg h]

theorem corrTerm_nil (f : Series XY) : corrTerm f [] = 0 := by
  simp only [corrTerm]
  rw [if_neg (by decide)]

theorem piYtilde_one : piYtilde (oneSeries : Series XY) = oneSeries := by
  funext w
  cases w with
  | nil => rfl
  | cons g w =>
    show (oneSeries : Series XY) (encodeWord (g :: w)) = oneSeries (g :: w)
    rw [encodeWord_cons, oneSeries_cons, oneSeries_apply, if_neg (by simp)]

theorem pow_zero_dual (p : DualSeries YIdx) : powDualSeries p 0 = oneDualSeries := rfl

theorem pow_succ_dual (p : DualSeries YIdx) (k : ℕ) :
    powDualSeries p (k + 1) = mulDualSeries p (powDualSeries p k) := rfl

theorem pow_fst_succ (h : Series YIdx) (k : ℕ) :
    (powDualSeries (zeroSeries, h) (k + 1)).1 = zeroSeries := by
  rw [pow_succ_dual]
  exact mulSeries_zero_left _

theorem pow_one_dual (h : Series YIdx) : powDualSeries (zeroSeries, h) 1 = (zeroSeries, h) := by
  show mulDualSeries (zeroSeries, h) oneDualSeries = _
  show (mulSeries zeroSeries oneSeries,
    addSeries (mulSeries zeroSeries zeroSeries) (mulSeries h oneSeries)) = _
  simp only [mulSeries_zero_left, mulSeries_one_right, addSeries_zero_left]

theorem pow_ge_two_dual (h : Series YIdx) (k : ℕ) :
    powDualSeries (zeroSeries, h) (k + 2) = (zeroSeries, zeroSeries) := by
  induction k with
  | zero =>
    show mulDualSeries (zeroSeries, h) (powDualSeries (zeroSeries, h) 1) = _
    rw [pow_one_dual]
    show (mulSeries zeroSeries zeroSeries,
      addSeries (mulSeries zeroSeries h) (mulSeries h zeroSeries)) = _
    simp only [mulSeries_zero_left, mulSeries_zero_right, addSeries_zero_left]
  | succ k ih =>
    show mulDualSeries (zeroSeries, h) (powDualSeries (zeroSeries, h) (k + 2)) = _
    rw [ih]
    show (mulSeries zeroSeries zeroSeries,
      addSeries (mulSeries zeroSeries zeroSeries) (mulSeries h zeroSeries)) = _
    simp only [mulSeries_zero_left, mulSeries_zero_right, addSeries_zero_left]

theorem factNat_zero : factNat 0 = 1 := rfl

theorem factNat_one : factNat 1 = 1 := rfl

theorem exp_zero_h (h : Series YIdx) (h0 : h [] = 0) :
    expDualSeries (zeroSeries, h) = (oneSeries, h) := by
  refine Prod.ext ?_ ?_
  · funext w
    show sumRat ((List.range (w.length + 1)).map (fun k =>
      (powDualSeries (zeroSeries, h) k).1 w / (factNat k : ℚ))) = oneSeries w
    rw [sumRat_eq]
    have hT : ∀ k, (fun k => (powDualSeries (zeroSeries, h) k).1 w / (factNat k : ℚ)) (k + 1)
        = 0 := by
      intro k
      show (powDualSeries (zeroSeries, h) (k + 1)).1 w / (factNat (k + 1) : ℚ) = 0
      rw [pow_fst_succ]
      exact zero_div _
    rw [sum_range_first (fun k => (powDualSeries (zeroSeries, h) k).1 w / (factNat k : ℚ)) hT
      w.length]
    rw [pow_zero_dual, factNat_zero]
    show (oneSeries : Series YIdx) w / ((1 : ℕ) : ℚ) = oneSeries w
    rw [Nat.cast_one, div_one]
  · funext w
    show sumRat ((List.range (w.length + 1)).map (fun k =>
      (powDualSeries (zeroSeries, h) k).2 w / (factNat k : ℚ))) = h w
    rw [sumRat_eq]
    rcases w with _ | ⟨a, w⟩
    · rw [h0]
      have e : List.range (([] : WordY).length + 1) = [0] := rfl
      rw [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero_dual,
        factNat_zero]
      show ((0 : ℚ) / ((1 : ℕ) : ℚ)) + 0 = 0
      simp
    · have hT : ∀ k, (fun k => (powDualSeries (zeroSeries, h) k).2 (a :: w) / (factNat k : ℚ))
          (k + 2) = 0 := by
        intro k
        show (powDualSeries (zeroSeries, h) (k + 2)).2 (a :: w) / (factNat (k + 2) : ℚ) = 0
        rw [pow_ge_two_dual]
        exact zero_div _
      have := sum_range_first_two
        (fun k => (powDualSeries (zeroSeries, h) k).2 (a :: w) / (factNat k : ℚ)) hT w.length
      show ((List.range (w.length + 2)).map
        (fun k => (powDualSeries (zeroSeries, h) k).2 (a :: w) / (factNat k : ℚ))).sum = h (a :: w)
      rw [this, pow_one_dual, pow_zero_dual, factNat_zero, factNat_one]
      show (0 : ℚ) / ((1 : ℕ) : ℚ) + h (a :: w) / ((1 : ℕ) : ℚ) = h (a :: w)
      simp

theorem gamma_one (f : Series XY) : gammaFactorDual (oneSeries, f) = (oneSeries, corrTerm f) := by
  show expDualSeries (corrTerm oneSeries, corrTerm f) = _
  rw [corrTerm_one]
  exact exp_zero_h _ (corrTerm_nil f)

theorem part4b (f : Series XY) : edsMapDual (oneSeries, f) = (oneSeries, piY f) := by
  show mulDualSeries (gammaFactorDual (oneSeries, f)) (piYtilde oneSeries, piYtilde f) =
    (oneSeries, addSeries (piYtilde f) (corrTerm f))
  rw [gamma_one, piYtilde_one]
  show (mulSeries oneSeries oneSeries,
    addSeries (mulSeries oneSeries (piYtilde f)) (mulSeries (corrTerm f) oneSeries)) = _
  simp only [mulSeries_one_left, mulSeries_one_right]

theorem part4a (f : Series XY) : IsGroupLikeShuffleDual (oneSeries, f) ↔ IsPrimShuffle f := by
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    show deltaShuffle f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f)
    rw [addTensor_comm]
    exact h2
  · intro h
    have h' : deltaShuffle f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f) := h
    show (deltaShuffle oneSeries, deltaShuffle f) =
      (pureTensor oneSeries oneSeries, addTensor (pureTensor oneSeries f) (pureTensor f oneSeries))
    rw [deltaShuffle_one, h', addTensor_comm]

theorem part4c (f : Series XY) :
    IsGroupLikeStuffleDual (edsMapDual (oneSeries, f)) ↔ IsPrimStuffle (piY f) := by
  rw [part4b f]
  constructor
  · intro h
    have h2 := congrArg Prod.snd h
    show deltaStuffle (piY f) = addTensor (pureTensor (piY f) oneSeries) (pureTensor oneSeries (piY f))
    rw [addTensor_comm]
    exact h2
  · intro h
    have h' : deltaStuffle (piY f) =
        addTensor (pureTensor (piY f) oneSeries) (pureTensor oneSeries (piY f)) := h
    show (deltaStuffle oneSeries, deltaStuffle (piY f)) =
      (pureTensor oneSeries oneSeries,
        addTensor (pureTensor oneSeries (piY f)) (pureTensor (piY f) oneSeries))
    rw [deltaStuffle_one, h', addTensor_comm]

/-! Part 5 -/

theorem encodeWord_rep_y1 (n : ℕ) : encodeWord (List.replicate n y1) = List.replicate n XY.y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, encodeWord_cons, ih]
    rfl

theorem shuffle_single_rep (a : XY) : ∀ m : ℕ,
    shuffle [a] (List.replicate m a) = List.replicate (m + 1) (List.replicate (m + 1) a) := by
  intro m
  induction m with
  | zero => simp [shuffle_nil_right]
  | succ m ih =>
    show shuffle [a] (a :: List.replicate m a) = _
    rw [shuffle_cons_cons, shuffle_nil_left, ih]
    simp [List.replicate_succ]

theorem part5a (f : Series XY) (hf : IsPrimShuffle f) (n : ℕ) (hn : 2 ≤ n) :
    piYtilde f (List.replicate n y1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  change f (encodeWord (List.replicate (m + 1 + 1) y1)) = 0
  rw [encodeWord_rep_y1]
  have hf' : deltaShuffle f = addTensor (pureTensor f oneSeries) (pureTensor oneSeries f) := hf
  have h := congrFun hf' ([XY.y], List.replicate (m + 1) XY.y)
  change sumRat ((shuffle [XY.y] (List.replicate (m + 1) XY.y)).map f) =
    f [XY.y] * oneSeries (List.replicate (m + 1) XY.y) +
      oneSeries [XY.y] * f (List.replicate (m + 1) XY.y) at h
  rw [sumRat_eq, shuffle_single_rep, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
    oneSeries_rep_succ, oneSeries_cons, mul_zero, zero_mul, add_zero] at h
  have hpos : (0 : ℚ) < ((m + 1 + 1 : ℕ) : ℚ) := by positivity
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' hpos.ne'
  · exact h'

theorem part5b (g : Series YIdx) (hg : IsPrimStuffle g) : g [y1, y1] = -(1 / 2 : ℚ) * g [y2] := by
  have hg' : deltaStuffle g = addTensor (pureTensor g oneSeries) (pureTensor oneSeries g) := hg
  have h := congrFun hg' ([y1], [y1])
  change sumRat ((stuffle [y1] [y1]).map g) = g [y1] * oneSeries [y1] + oneSeries [y1] * g [y1]
    at h
  rw [sumRat_eq, stuffle_single, show YIdx.add y1 y1 = y2 from rfl, oneSeries_cons] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_zero, zero_mul,
    add_zero] at h
  linarith

theorem part5c (f : Series XY) (hf : IsPrimShuffle f) (hxy : f [XY.x, XY.y] ≠ 0) :
    ¬ IsPrimStuffle (piYtilde f) := by
  intro h
  have h1 := part5b _ h
  have h2 := part5a f hf 2 le_rfl
  change f (encodeWord [y1, y1]) = -(1 / 2 : ℚ) * f (encodeWord [y2]) at h1
  change f (encodeWord (List.replicate 2 y1)) = 0 at h2
  rw [show encodeWord [y1, y1] = [XY.y, XY.y] from rfl,
    show encodeWord [y2] = [XY.x, XY.y] from rfl] at h1
  rw [show encodeWord (List.replicate 2 y1) = [XY.y, XY.y] from rfl] at h2
  apply hxy
  linarith

/-! Part 6: weights, homogeneity, explicit values -/

def wt (w : WordY) : ℕ := (w.map (fun g => g.pred + 1)).sum

theorem wt_nil : wt [] = 0 := rfl

theorem wt_cons (g : YIdx) (w : WordY) : wt (g :: w) = g.pred + 1 + wt w := by
  simp [wt]

theorem mem_stuffle_wt : ∀ (u v s : WordY), s ∈ stuffle u v → wt s = wt u + wt v := by
  intro u
  induction u with
  | nil =>
    intro v s hs
    rw [stuffle_nil_left, List.mem_singleton] at hs
    subst hs
    rw [wt_nil, zero_add]
  | cons a u ihu =>
    intro v
    induction v with
    | nil =>
      intro s hs
      rw [stuffle_nil_right, List.mem_singleton] at hs
      subst hs
      rw [wt_nil, add_zero]
    | cons b v ihv =>
      intro s hs
      simp only [stuffle_cons_cons, List.mem_append, List.mem_map] at hs
      rcases hs with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · have := ihu _ _ hx
        simp only [wt_cons] at this ⊢
        omega
      · have := ihv _ hx
        simp only [wt_cons] at this ⊢
        omega
      · have := ihu _ _ hx
        simp only [wt_cons, YIdx.add] at this ⊢
        omega

theorem wt_pos (w : WordY) (h : w ≠ []) : 1 ≤ wt w := by
  cases w with
  | nil => exact absurd rfl h
  | cons g w =>
    rw [wt_cons]
    omega

theorem wt_eq_zero (w : WordY) (h : wt w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons g w =>
    rw [wt_cons] at h
    omega

theorem wt_one (w : WordY) (h : wt w = 1) : w = [y1] := by
  cases w with
  | nil =>
    rw [wt_nil] at h
    omega
  | cons g w =>
    rw [wt_cons] at h
    have h2 : wt w = 0 := by omega
    rw [wt_eq_zero w h2]
    obtain ⟨p⟩ := g
    change p + 1 + wt w = 1 at h
    have hp : p = 0 := by omega
    subst hp
    rfl

theorem wt_two (w : WordY) (h : wt w = 2) : w = [y2] ∨ w = [y1, y1] := by
  cases w with
  | nil =>
    rw [wt_nil] at h
    omega
  | cons g w =>
    rw [wt_cons] at h
    obtain ⟨p⟩ := g
    change p + 1 + wt w = 2 at h
    by_cases hp : p = 0
    · subst hp
      right
      rw [wt_one w (by omega)]
      rfl
    · left
      have hp1 : p = 1 := by omega
      subst hp1
      rw [wt_eq_zero w (by omega)]
      rfl

theorem encodeWord_length (w : WordY) : (encodeWord w).length = wt w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [encodeWord_cons, wt_cons]
    simp only [List.length_append, List.length_replicate, List.length_cons, ih]
    omega

theorem wt_all_y1 (w : WordY) (h : ∀ g ∈ w, g = y1) : wt w = w.length := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wt_cons, ih (fun x hx => h x (by simp [hx])), h g (by simp)]
    show 0 + 1 + w.length = w.length + 1
    omega

theorem isY1_spec (w : WordY) (h : isY1PowerGe2 w = true) :
    2 ≤ w.length ∧ ∀ g ∈ w, g = y1 := by
  simpa [isY1PowerGe2] using h

def Homog (n : ℕ) (f : Series XY) : Prop := ∀ w : WordXY, w.length ≠ n → f w = 0

theorem homog_gen (a : XY) : Homog 1 (genSeries a) := by
  intro w hw
  simp only [genSeries]
  rw [if_neg]
  rintro rfl
  exact hw rfl

theorem homog_mul {p q : ℕ} {f g : Series XY} (hf : Homog p f) (hg : Homog q g) :
    Homog (p + q) (mulSeries f g) := by
  intro w hw
  simp only [mulSeries, sumRat_eq]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have hrw := mem_splits w r hr
  show f r.1 * g r.2 = 0
  by_cases h1 : r.1.length = p
  · have h2 : r.2.length ≠ q := by
      intro h2
      apply hw
      rw [← hrw, List.length_append, h1, h2]
    rw [hg _ h2, mul_zero]
  · rw [hf _ h1, zero_mul]

theorem homog_sub {n : ℕ} {f g : Series XY} (hf : Homog n f) (hg : Homog n g) :
    Homog n (subSeries f g) := by
  intro w hw
  show f w - g w = 0
  rw [hf w hw, hg w hw, sub_zero]

theorem homog_bracket {p q : ℕ} {f g : Series XY} (hf : Homog p f) (hg : Homog q g) :
    Homog (p + q) (bracketSeries f g) := by
  unfold bracketSeries
  apply homog_sub (homog_mul hf hg)
  rw [Nat.add_comm]
  exact homog_mul hg hf

theorem homog_f2 : Homog 2 f2 := by
  unfold f2 lieX lieY
  exact homog_bracket (homog_gen _) (homog_gen _)

theorem homog_f3 : Homog 3 f3 := by
  unfold f3
  have hx : Homog 1 lieX := homog_gen _
  have hy : Homog 1 lieY := homog_gen _
  exact homog_sub (homog_bracket hx homog_f2) (homog_bracket hy homog_f2)

theorem piY_apply (f : Series XY) (w : WordY) : piY f w = f (encodeWord w) + corrTerm f w := rfl

theorem corrTerm_false (f : Series XY) (w : WordY) (h : isY1PowerGe2 w = false) :
    corrTerm f w = 0 := by
  simp only [corrTerm]
  rw [if_neg (by rw [h]; decide)]

theorem piY_support (f : Series XY) (n : ℕ) (hf : Homog n f) (w : WordY) (hw : wt w ≠ n) :
    piY f w = 0 := by
  rw [piY_apply, hf _ (by rw [encodeWord_length]; exact hw), zero_add]
  simp only [corrTerm]
  by_cases h : isY1PowerGe2 w = true
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := isY1_spec w h
    rw [wt_all_y1 w h2] at hw
    rw [hf (List.replicate (w.length - 1) XY.x ++ [XY.y])
      (by simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil]; omega), zero_mul]
  · rw [if_neg h]

theorem primStuffle_of_support (g : Series YIdx) (n : ℕ)
    (hsupp : ∀ w, wt w ≠ n → g w = 0) (hn : n ≠ 0)
    (hcases : ∀ u v : WordY, u ≠ [] → v ≠ [] → wt u + wt v = n →
      ((stuffle u v).map g).sum = 0) :
    IsPrimStuffle g := by
  have g0 : g [] = 0 := hsupp [] (by rw [wt_nil]; exact Ne.symm hn)
  funext uv
  obtain ⟨u, v⟩ := uv
  show sumRat ((stuffle u v).map g) = g u * oneSeries v + oneSeries u * g v
  rw [sumRat_eq]
  rcases u with _ | ⟨a, u⟩
  · rw [stuffle_nil_left, g0, oneSeries_nil]
    simp
  · rcases v with _ | ⟨b, v⟩
    · rw [stuffle_nil_right, g0, oneSeries_nil]
      simp
    · simp only [oneSeries_cons, mul_zero, zero_mul, add_zero]
      by_cases hw : wt (a :: u) + wt (b :: v) = n
      · exact hcases _ _ (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw
      · apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        apply hsupp
        rw [mem_stuffle_wt _ _ _ hs]
        exact hw

/-! Explicit values -/

def y3 : YIdx := ⟨2⟩

theorem x_ne_y : XY.x ≠ XY.y := by decide

theorem y_ne_x : XY.y ≠ XY.x := by decide

theorem f2_xy : f2 [XY.x, XY.y] = 1 := by
  norm_num [f2, bracketSeries, subSeries, mulSeries_cons, mulSeries_nil, lieX, lieY, genSeries, x_ne_y, y_ne_x]

theorem f2_yy : f2 [XY.y, XY.y] = 0 := by
  norm_num [f2, bracketSeries, subSeries, mulSeries_cons, mulSeries_nil, lieX, lieY, genSeries, x_ne_y, y_ne_x]

theorem f3_xxy : f3 [XY.x, XY.x, XY.y] = 1 := by
  norm_num [f3, f2, bracketSeries, subSeries, mulSeries_cons, mulSeries_nil, lieX, lieY,
    genSeries, x_ne_y, y_ne_x]

theorem f3_xyy : f3 [XY.x, XY.y, XY.y] = 1 := by
  norm_num [f3, f2, bracketSeries, subSeries, mulSeries_cons, mulSeries_nil, lieX, lieY,
    genSeries, x_ne_y, y_ne_x]

theorem f3_yxy : f3 [XY.y, XY.x, XY.y] = -2 := by
  norm_num [f3, f2, bracketSeries, subSeries, mulSeries_cons, mulSeries_nil, lieX, lieY,
    genSeries, x_ne_y, y_ne_x]

theorem f3_yyy : f3 [XY.y, XY.y, XY.y] = 0 := by
  norm_num [f3, f2, bracketSeries, subSeries, mulSeries_cons, mulSeries_nil, lieX, lieY,
    genSeries, x_ne_y, y_ne_x]

theorem corrTerm_y1y1 (f : Series XY) : corrTerm f [y1, y1] = -(1 / 2 : ℚ) * f [XY.x, XY.y] := by
  simp only [corrTerm]
  rw [if_pos (by decide)]
  rw [show List.replicate ([y1, y1].length - 1) XY.x ++ [XY.y] = [XY.x, XY.y] from rfl]
  rw [show ((-1 : ℚ) ^ ([y1, y1].length - 1) / (([y1, y1].length : ℕ) : ℚ)) = -(1 / 2) by
    norm_num]
  ring

theorem corrTerm_y1y1y1 (f : Series XY) :
    corrTerm f [y1, y1, y1] = (1 / 3 : ℚ) * f [XY.x, XY.x, XY.y] := by
  simp only [corrTerm]
  rw [if_pos (by decide)]
  rw [show List.replicate ([y1, y1, y1].length - 1) XY.x ++ [XY.y] = [XY.x, XY.x, XY.y] from rfl]
  rw [show ((-1 : ℚ) ^ ([y1, y1, y1].length - 1) / (([y1, y1, y1].length : ℕ) : ℚ)) = 1 / 3 by
    norm_num]
  ring

theorem pf2_y1y1 : piY f2 [y1, y1] = -(1 / 2 : ℚ) := by
  rw [piY_apply, corrTerm_y1y1, f2_xy, show encodeWord [y1, y1] = [XY.y, XY.y] from rfl, f2_yy]
  ring

theorem pf2_y2 : piY f2 [y2] = 1 := by
  rw [piY_apply, corrTerm_false _ _ (by decide), show encodeWord [y2] = [XY.x, XY.y] from rfl,
    f2_xy, add_zero]

theorem pf3_y1y2 : piY f3 [y1, y2] = -2 := by
  rw [piY_apply, corrTerm_false _ _ (by decide),
    show encodeWord [y1, y2] = [XY.y, XY.x, XY.y] from rfl, f3_yxy, add_zero]

theorem pf3_y2y1 : piY f3 [y2, y1] = 1 := by
  rw [piY_apply, corrTerm_false _ _ (by decide),
    show encodeWord [y2, y1] = [XY.x, XY.y, XY.y] from rfl, f3_xyy, add_zero]

theorem pf3_y3 : piY f3 [y3] = 1 := by
  rw [piY_apply, corrTerm_false _ _ (by decide),
    show encodeWord [y3] = [XY.x, XY.x, XY.y] from rfl, f3_xxy, add_zero]

theorem pf3_y1y1y1 : piY f3 [y1, y1, y1] = 1 / 3 := by
  rw [piY_apply, corrTerm_y1y1y1, f3_xxy,
    show encodeWord [y1, y1, y1] = [XY.y, XY.y, XY.y] from rfl, f3_yyy]
  ring

theorem pt3_y1y1y1 : piYtilde f3 [y1, y1, y1] = 0 := by
  show f3 (encodeWord [y1, y1, y1]) = 0
  rw [show encodeWord [y1, y1, y1] = [XY.y, XY.y, XY.y] from rfl, f3_yyy]

theorem pt3_y1y2 : piYtilde f3 [y1, y2] = -2 := by
  show f3 (encodeWord [y1, y2]) = -2
  rw [show encodeWord [y1, y2] = [XY.y, XY.x, XY.y] from rfl, f3_yxy]

theorem pt3_y2y1 : piYtilde f3 [y2, y1] = 1 := by
  show f3 (encodeWord [y2, y1]) = 1
  rw [show encodeWord [y2, y1] = [XY.x, XY.y, XY.y] from rfl, f3_xyy]

/-! The six statements of part 6 -/

theorem primX : IsPrimShuffle lieX := deltaShuffle_gen XY.x

theorem primY : IsPrimShuffle lieY := deltaShuffle_gen XY.y

theorem primF2 : IsPrimShuffle f2 := isPrimShuffle_bracket primX primY

theorem primF3 : IsPrimShuffle f3 :=
  isPrimShuffle_sub (isPrimShuffle_bracket primX primF2) (isPrimShuffle_bracket primY primF2)

theorem notPrimTildeF2 : ¬ IsPrimStuffle (piYtilde f2) :=
  part5c f2 primF2 (by rw [f2_xy]; norm_num)

theorem notPrimTildeF3 : ¬ IsPrimStuffle (piYtilde f3) := by
  intro h
  have h' : deltaStuffle (piYtilde f3) =
      addTensor (pureTensor (piYtilde f3) oneSeries) (pureTensor oneSeries (piYtilde f3)) := h
  have h1 := congrFun h' ([y1], [y1, y1])
  change sumRat ((stuffle [y1] [y1, y1]).map (piYtilde f3)) =
    piYtilde f3 [y1] * oneSeries [y1, y1] + oneSeries [y1] * piYtilde f3 [y1, y1] at h1
  rw [sumRat_eq, stuffle_one_two, show YIdx.add y1 y1 = y2 from rfl, oneSeries_cons,
    oneSeries_cons] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pt3_y1y1y1, pt3_y1y2,
    pt3_y2y1, mul_zero, zero_mul] at h1
  norm_num at h1

theorem primPiYF2 : IsPrimStuffle (piY f2) := by
  apply primStuffle_of_support _ 2 (piY_support f2 2 homog_f2) (by norm_num)
  intro u v hu hv huv
  have hu1 := wt_pos u hu
  have hv1 := wt_pos v hv
  rw [wt_one u (by omega), wt_one v (by omega), stuffle_single,
    show YIdx.add y1 y1 = y2 from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pf2_y1y1, pf2_y2]
  norm_num

theorem primPiYF3 : IsPrimStuffle (piY f3) := by
  apply primStuffle_of_support _ 3 (piY_support f3 3 homog_f3) (by norm_num)
  intro u v hu hv huv
  have hu1 := wt_pos u hu
  have hv1 := wt_pos v hv
  have e11 : YIdx.add y1 y1 = y2 := rfl
  have e12 : YIdx.add y1 y2 = y3 := rfl
  have e21 : YIdx.add y2 y1 = y3 := rfl
  rcases (show (wt u = 1 ∧ wt v = 2) ∨ (wt u = 2 ∧ wt v = 1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [wt_one u h1]
    rcases wt_two v h2 with rfl | rfl
    · rw [stuffle_single, e12]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pf3_y1y2, pf3_y2y1,
        pf3_y3]
      norm_num
    · rw [stuffle_one_two, e11]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pf3_y1y1y1, pf3_y1y2,
        pf3_y2y1]
      norm_num
  · rw [wt_one v h2]
    rcases wt_two u h1 with rfl | rfl
    · rw [stuffle_single, e21]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pf3_y1y2, pf3_y2y1,
        pf3_y3]
      norm_num
    · rw [stuffle_two_one, e11]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pf3_y1y1y1, pf3_y1y2,
        pf3_y2y1]
      norm_num

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_350906.main := by
  refine ⟨⟨Sol.deltaShuffle_one, Sol.deltaShuffle_gen OMA.S_mo_350906.XY.x,
      Sol.deltaShuffle_gen OMA.S_mo_350906.XY.y, Sol.deltaShuffle_mul⟩,
    ⟨Sol.deltaStuffle_one, Sol.deltaStuffle_gen, Sol.deltaStuffle_mul⟩,
    Sol.part3,
    fun f => ⟨Sol.part4a f, Sol.part4b f, Sol.part4c f⟩,
    ⟨Sol.part5a, Sol.part5b, Sol.part5c⟩,
    ⟨⟨Sol.primF2, Sol.notPrimTildeF2, Sol.primPiYF2⟩,
      ⟨Sol.primF3, Sol.notPrimTildeF3, Sol.primPiYF3⟩⟩⟩
