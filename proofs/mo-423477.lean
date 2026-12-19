import OMAStatements.S_mo_423477

namespace Sol

open OMA.S_mo_423477

/-! ### Part 1: unital DGAs over `𝔽₂` -/

theorem part1 {A : Type} (D : DGAF2 A) :
    ((∀ z : A, D.d z = D.zero → ∃ y : A, D.d y = z) ↔ (∃ e : A, D.d e = D.one)) ∧
      ((∃ e : A, D.d e = D.one) → ¬ Nonempty (Augmentation D)) := by
  refine ⟨⟨fun h => h D.one D.d_one, ?_⟩, ?_⟩
  · rintro ⟨e, he⟩ z hz
    refine ⟨D.mul e z, ?_⟩
    rw [D.d_leibniz, he, hz, D.one_mul, D.mul_zero, D.add_comm, D.zero_add]
  · rintro ⟨e, he⟩ ⟨ε⟩
    have h1 := ε.eval_d e
    rw [he, ε.eval_one] at h1
    cases h1

/-! ### Part 2: positive grading -/

theorem length_le_wordDeg {n : Nat} (deg : Fin n → Nat) (hdeg : ∀ i : Fin n, deg i ≥ 1)
    (w : List (Fin n)) : w.length ≤ wordDeg deg w := by
  induction w with
  | nil => simp [wordDeg]
  | cons i rest ih =>
    have := hdeg i
    simp only [List.length_cons, wordDeg]
    omega

theorem wordDeg_eq_zero_iff {n : Nat} (deg : Fin n → Nat) (hdeg : ∀ i : Fin n, deg i ≥ 1)
    (w : List (Fin n)) : wordDeg deg w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [wordDeg]
  | cons i rest =>
    have := hdeg i
    constructor
    · intro h
      simp only [wordDeg] at h
      omega
    · intro h
      cases h

/-- All words of length at most `k`. -/
def wordsUpTo (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => [] :: (List.finRange n).flatMap (fun i => (wordsUpTo n k).map (List.cons i))

theorem mem_wordsUpTo {n : Nat} (k : Nat) (w : List (Fin n)) :
    w ∈ wordsUpTo n k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons i rest => simp [wordsUpTo]
  | succ k ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons i rest =>
      simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map, List.length_cons]
      constructor
      · rintro (h | ⟨j, _, v, hv, hvw⟩)
        · cases h
        · obtain ⟨-, rfl⟩ := List.cons.inj hvw
          have := (ih _).1 hv
          omega
      · intro h
        right
        exact ⟨i, List.mem_finRange i, rest, (ih rest).2 (by omega), rfl⟩

theorem exists_enum {n : Nat} (deg : Fin n → Nat) (hdeg : ∀ i : Fin n, deg i ≥ 1) (N : Nat) :
    ∃ L : List (List (Fin n)), ∀ w : List (Fin n), w ∈ L ↔ wordDeg deg w = N := by
  refine ⟨(wordsUpTo n N).filter (fun w => decide (wordDeg deg w = N)), fun w => ?_⟩
  simp only [List.mem_filter, mem_wordsUpTo, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := length_le_wordDeg deg hdeg w
    omega

/-! ### Part 3: the constant term of a boundary vanishes -/

theorem mem_freeMul {n : Nat} (p q : FreeAlg n) (x : List (Fin n)) :
    x ∈ freeMul p q ↔ ∃ u, u ∈ p ∧ ∃ v, v ∈ q ∧ u ++ v = x := by
  simp only [freeMul, List.mem_flatMap, List.mem_map]

theorem nil_not_mem_dWord {n : Nat} (genDiff : Fin n → FreeAlg n)
    (hgen : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → u ≠ [])
    (w : List (Fin n)) : [] ∉ dWord genDiff w := by
  cases w with
  | nil => simp [dWord]
  | cons i rest =>
    intro h
    simp only [dWord, List.mem_append, mem_freeMul] at h
    rcases h with ⟨u, hu, v, _, huv⟩ | ⟨u, hu, v, _, huv⟩
    · exact hgen i u hu (List.append_eq_nil_iff.mp huv).1
    · rw [List.mem_singleton] at hu
      subst hu
      simp at huv

theorem nil_not_mem_dAlg {n : Nat} (genDiff : Fin n → FreeAlg n)
    (hgen : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → u ≠ [])
    (p : FreeAlg n) : [] ∉ dAlg genDiff p := by
  intro h
  simp only [dAlg, List.mem_flatMap] at h
  obtain ⟨w, _, hw⟩ := h
  exact nil_not_mem_dWord genDiff hgen w hw

theorem parityIn_of_not_mem {n : Nat} (w : List (Fin n)) (q : FreeAlg n) (h : w ∉ q) :
    parityIn w q = false := by
  induction q with
  | nil => rfl
  | cons u rest ih =>
    have h1 : w ≠ u := fun e => h (e ▸ List.mem_cons_self)
    have h2 : w ∉ rest := fun e => h (List.mem_cons_of_mem u e)
    have hne : (u == w) = false := beq_false_of_ne (Ne.symm h1)
    simp [parityIn, hne, ih h2]

theorem not_boundary_one {n : Nat} (genDiff : Fin n → FreeAlg n)
    (hgen : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → u ≠ []) :
    ¬ ∃ p : FreeAlg n, AlgEq (dAlg genDiff p) [[]] := by
  rintro ⟨p, hp⟩
  have h := hp []
  rw [parityIn_of_not_mem [] _ (nil_not_mem_dAlg genDiff hgen p)] at h
  have h' : parityIn ([] : List (Fin n)) [[]] = true := rfl
  rw [h'] at h
  cases h

theorem part3 {n : Nat} (deg : Fin n → Nat) (genDiff : Fin n → FreeAlg n)
    (hdeg : ∀ i : Fin n, deg i ≥ 2)
    (hd : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → wordDeg deg u + 1 = deg i) :
    (∀ p : FreeAlg n, parityIn [] (dAlg genDiff p) = false) ∧
      ¬ ∃ p : FreeAlg n, AlgEq (dAlg genDiff p) [[]] := by
  have hgen : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → u ≠ [] := by
    intro i u hu hnil
    have h1 := hd i u hu
    have h2 := hdeg i
    subst hnil
    simp only [wordDeg] at h1
    omega
  exact ⟨fun p => parityIn_of_not_mem [] _ (nil_not_mem_dAlg genDiff hgen p),
    not_boundary_one genDiff hgen⟩

/-! ### Part 4: the unknot and the stabilized unknot -/

theorem unknot_deg :
    ∀ (i : Fin 1) (u : List (Fin 1)), u ∈ (fun _ : Fin 1 => ([] : FreeAlg 1)) i →
      wordDeg (fun _ : Fin 1 => 1) u + 1 = (fun _ : Fin 1 => 1) i := by
  intro i u hu
  simp at hu

theorem unknot_not_boundary :
    ¬ ∃ p : FreeAlg 1, AlgEq (dAlg (fun _ : Fin 1 => ([] : FreeAlg 1)) p) [[]] :=
  not_boundary_one _ (by intro i u hu; simp at hu)

theorem stab_deg :
    ∀ (i : Fin 1) (u : List (Fin 1)), u ∈ (fun _ : Fin 1 => ([[]] : FreeAlg 1)) i →
      wordDeg (fun _ : Fin 1 => 1) u + 1 = (fun _ : Fin 1 => 1) i := by
  intro i u hu
  have hu' : u = [] := List.mem_singleton.mp hu
  subst hu'
  rfl

theorem stab_dAlg : dAlg (fun _ : Fin 1 => ([[]] : FreeAlg 1)) [[0]] = [[]] := by
  decide

theorem stab_boundary :
    ∃ e : FreeAlg 1, AlgEq (dAlg (fun _ : Fin 1 => ([[]] : FreeAlg 1)) e) [[]] :=
  ⟨[[0]], fun w => by rw [stab_dAlg]⟩

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_423477.main := by
  refine ⟨fun {A} D => Sol.part1 D,
    fun n deg hdeg => ⟨Sol.length_le_wordDeg deg hdeg, Sol.wordDeg_eq_zero_iff deg hdeg,
      Sol.exists_enum deg hdeg⟩,
    fun n deg genDiff hdeg hd => Sol.part3 deg genDiff hdeg hd, ?_⟩
  intro deg1 diffUnknot diffStab
  exact ⟨fun _ => Nat.le_refl 1, Sol.unknot_deg, Sol.unknot_not_boundary, Sol.stab_deg,
    Sol.stab_boundary⟩
