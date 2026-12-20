import OMAStatements.S_mo_431956

namespace Sol

theorem X_pos {K : Type} [Zero K] (a : OMA.S_mo_431956.A K) {i : Int} (h : 0 < i) (n : Nat) :
    OMA.S_mo_431956.X a i n = a (i - 1) n := if_pos h

theorem X_npos {K : Type} [Zero K] (a : OMA.S_mo_431956.A K) {i : Int} (h : ¬ 0 < i)
    (n : Nat) : OMA.S_mo_431956.X a i n = 0 := if_neg h

theorem Y_neg {K : Type} [Zero K] (a : OMA.S_mo_431956.A K) {i : Int} (h : i < 0) (n : Nat) :
    OMA.S_mo_431956.Y a i n = a (i + 1) n := if_pos h

theorem Y_nneg {K : Type} [Zero K] (a : OMA.S_mo_431956.A K) {i : Int} (h : ¬ i < 0)
    (n : Nat) : OMA.S_mo_431956.Y a i n = 0 := if_neg h

theorem first_neg {K : Type} [Zero K] (a b : OMA.S_mo_431956.A K) {i : Int} (h : i < 0)
    (n : Nat) : OMA.S_mo_431956.first a b i n = b (i + 1) n := if_pos h

theorem first_nneg {K : Type} [Zero K] (a b : OMA.S_mo_431956.A K) {i : Int} (h : ¬ i < 0)
    (n : Nat) : OMA.S_mo_431956.first a b i n = OMA.S_mo_431956.X a i n := if_neg h

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_431956.main := by
  intro K _ u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro hc
      refine ⟨fun i n => c (i + 1) n, fun i n => c (i - 1) n, ?_⟩
      funext i n
      by_cases h : i < 0
      · rw [Sol.first_neg _ _ h]
        simp
      · by_cases h' : 0 < i
        · rw [Sol.first_nneg _ _ h, Sol.X_pos _ h']
          simp
        · have h0 : i = 0 := by omega
          subst h0
          rw [Sol.first_nneg _ _ h, Sol.X_npos _ h']
          exact hc n
    · rintro ⟨a, b, rfl⟩ j
      have h0 : ¬ (0 : Int) < 0 := by omega
      rw [Sol.first_nneg _ _ h0, Sol.X_npos _ h0]
  · intro a b
    constructor
    · intro h
      have hp : ∀ i n, OMA.S_mo_431956.first a b i n = 0 :=
        fun i n => congrFun (congrFun h i) n
      refine ⟨fun i n => a (i - 1) n, fun i n => b (i + 1) n, ?_, ?_⟩
      · funext i n
        by_cases hi : i < 0
        · rw [Sol.Y_neg _ hi]
          simp
        · rw [Sol.Y_nneg _ hi]
          have hi1 : ¬ (i + 1 < 0) := by omega
          have hi2 : 0 < i + 1 := by omega
          have h1 := hp (i + 1) n
          rw [Sol.first_nneg _ _ hi1, Sol.X_pos _ hi2] at h1
          simpa using h1
      · funext i n
        by_cases hi : 0 < i
        · rw [Sol.X_pos _ hi]
          simp
        · rw [Sol.X_npos _ hi]
          have hi1 : i - 1 < 0 := by omega
          have h1 := hp (i - 1) n
          rw [Sol.first_neg _ _ hi1] at h1
          simpa using h1
    · rintro ⟨p, q, rfl, rfl⟩
      funext i n
      show OMA.S_mo_431956.first (OMA.S_mo_431956.Y p) (OMA.S_mo_431956.X q) i n = 0
      by_cases hi : i < 0
      · have hi1 : ¬ 0 < i + 1 := by omega
        rw [Sol.first_neg _ _ hi, Sol.X_npos _ hi1]
      · rw [Sol.first_nneg _ _ hi]
        by_cases hi' : 0 < i
        · have hi1 : ¬ i - 1 < 0 := by omega
          rw [Sol.X_pos _ hi', Sol.Y_nneg _ hi1]
        · rw [Sol.X_npos _ hi']
  · intro a
    constructor
    · intro h
      have hp : ∀ i n, OMA.S_mo_431956.X a i n = 0 := fun i n => congrFun (congrFun h i) n
      refine ⟨fun i n => a (i - 1) n, ?_⟩
      funext i n
      by_cases hi : i < 0
      · rw [Sol.Y_neg _ hi]
        simp
      · rw [Sol.Y_nneg _ hi]
        have hi2 : 0 < i + 1 := by omega
        have h1 := hp (i + 1) n
        rw [Sol.X_pos _ hi2] at h1
        simpa using h1
    · rintro ⟨p, rfl⟩
      funext i n
      show OMA.S_mo_431956.X (OMA.S_mo_431956.Y p) i n = 0
      by_cases hi : 0 < i
      · have hi1 : ¬ i - 1 < 0 := by omega
        rw [Sol.X_pos _ hi, Sol.Y_nneg _ hi1]
      · rw [Sol.X_npos _ hi]
  · intro a
    constructor
    · intro h
      have hp : ∀ i n, OMA.S_mo_431956.Y a i n = 0 := fun i n => congrFun (congrFun h i) n
      refine ⟨fun i n => a (i + 1) n, ?_⟩
      funext i n
      by_cases hi : 0 < i
      · rw [Sol.X_pos _ hi]
        simp
      · rw [Sol.X_npos _ hi]
        have hi1 : i - 1 < 0 := by omega
        have h1 := hp (i - 1) n
        rw [Sol.Y_neg _ hi1] at h1
        simpa using h1
    · rintro ⟨p, rfl⟩
      funext i n
      show OMA.S_mo_431956.Y (OMA.S_mo_431956.X p) i n = 0
      by_cases hi : i < 0
      · have hi1 : ¬ 0 < i + 1 := by omega
        rw [Sol.Y_neg _ hi, Sol.X_npos _ hi1]
      · rw [Sol.Y_nneg _ hi]
  · refine ⟨fun _ => u, OMA.S_mo_431956.z, ?_, ?_⟩
    · funext n
      cases n <;> rfl
    · rintro ⟨p, hp, _⟩
      exact hu (congrFun hp 0)
  · refine ⟨OMA.S_mo_431956.z, fun _ => u, ?_, ?_⟩
    · funext n
      cases n <;> rfl
    · rintro ⟨p, _, hp⟩
      exact hu (congrFun hp 0)
  · intro a
    constructor
    · intro h
      refine ⟨fun n => a (n + 1), ?_⟩
      funext n
      cases n with
      | zero => exact h
      | succ n => rfl
    · rintro ⟨b, rfl⟩
      rfl
