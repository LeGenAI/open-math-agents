import OMAStatements.S_mo_425858_c2

namespace OMA.S_mo_425858_c2

/-- A sign that turns `t` into `|t|`. -/
def sg (t : ℤ) : ℤ := if t < 0 then -1 else 1

theorem sg_mul (t : ℤ) : sg t * t = |t| := by
  unfold sg
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

theorem sg_sq (t : ℤ) : sg t * sg t = 1 := by
  unfold sg
  split_ifs <;> norm_num

/-- Descent: every solution of `z² = x² + y² + 2` is orthogonal to a vector of square `-1`. -/
theorem key : ∀ n : ℕ, ∀ z x y : ℤ, z.natAbs = n → z ^ 2 = x ^ 2 + y ^ 2 + 2 →
    ∃ c a b : ℤ, a ^ 2 + b ^ 2 - c ^ 2 = 1 ∧ z * c = x * a + y * b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z x y hn h
  -- the nonnegative triple
  set Z := |z| with hZ
  set X := |x| with hX
  set Y := |y| with hY
  have hZ0 : 0 ≤ Z := abs_nonneg z
  have hX0 : 0 ≤ X := abs_nonneg x
  have hY0 : 0 ≤ Y := abs_nonneg y
  have hq : Z ^ 2 = X ^ 2 + Y ^ 2 + 2 := by
    rw [hZ, hX, hY, sq_abs, sq_abs, sq_abs]; exact h
  have hZn : Z = (n : ℤ) := by rw [hZ, ← hn, Int.natCast_natAbs]
  have core : ∃ c a b : ℤ, a ^ 2 + b ^ 2 - c ^ 2 = 1 ∧ Z * c = X * a + Y * b := by
    rcases eq_or_lt_of_le hX0 with hx0 | hx0
    · exact ⟨0, 1, 0, by ring, by rw [← hx0]; ring⟩
    rcases eq_or_lt_of_le hY0 with hy0 | hy0
    · exact ⟨0, 0, 1, by ring, by rw [← hy0]; ring⟩
    have hxy : 1 ≤ X * Y := by nlinarith
    have hle : Z ≤ X + Y := by nlinarith
    have hXZ : X < Z := by nlinarith
    have hYZ : Y < Z := by nlinarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨1, 1, 1, by ring, by rw [heq]; ring⟩
    -- reflect in (1, 1, 1)
    have hlt' : (3 * Z - 2 * X - 2 * Y).natAbs < n := by
      have h1 : |3 * Z - 2 * X - 2 * Y| < Z := abs_lt.mpr ⟨by linarith, by linarith⟩
      have h2 : ((3 * Z - 2 * X - 2 * Y).natAbs : ℤ) < (n : ℤ) := by
        rw [Int.natCast_natAbs, ← hZn]; exact h1
      omega
    obtain ⟨c, a, b, h1, h2⟩ := ih _ hlt' (3 * Z - 2 * X - 2 * Y) (2 * Z - X - 2 * Y)
      (2 * Z - 2 * X - Y) rfl (by linear_combination hq)
    exact ⟨3 * c - 2 * a - 2 * b, 2 * c - a - 2 * b, 2 * c - 2 * a - b,
      by linear_combination h1, by linear_combination h2⟩
  obtain ⟨c, a, b, h1, h2⟩ := core
  have ez := sg_mul z
  have ex := sg_mul x
  have ey := sg_mul y
  have qz := sg_sq z
  have qx := sg_sq x
  have qy := sg_sq y
  refine ⟨sg z * c, sg x * a, sg y * b, ?_, ?_⟩
  · linear_combination h1 + a ^ 2 * qx + b ^ 2 * qy - c ^ 2 * qz
  · linear_combination h2 + c * ez - a * ex - b * ey

theorem part1 (L : ℤ × ℤ × ℤ) (hL : inter L L = 4) :
    ∃ E, inter E E = -2 ∧ inter E L = 0 := by
  obtain ⟨z, x, y⟩ := L
  simp only [inter] at hL
  obtain ⟨c, a, b, h1, h2⟩ := key _ z x y rfl (by linarith)
  refine ⟨(c, a, b), ?_, ?_⟩
  · simp only [inter]; linear_combination (-2 : ℤ) * h1
  · simp only [inter]; linear_combination (2 : ℤ) * h2

theorem part2 : ¬ ∃ L, QuarticClass L := by
  rintro ⟨L, -, hL4, -, hE⟩
  exact hE (part1 L hL4)

theorem main_proof :
    (∀ L, inter L L = 4 → ∃ E, inter E E = -2 ∧ inter E L = 0) ∧
      (¬ ∃ L, QuarticClass L) ∧
      {d : ℤ | ∃ L, QuarticClass L ∧ d = inter ramification L} = ∅ := by
  refine ⟨part1, part2, ?_⟩
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨L, hL, -⟩
  exact part2 ⟨L, hL⟩

end OMA.S_mo_425858_c2

theorem OMA.solution : type_of% @OMA.S_mo_425858_c2.main := OMA.S_mo_425858_c2.main_proof
