import OMAStatements.S_mo_206807

namespace Sol

open OMA.S_mo_206807

theorem part1 (A : Lang) (hA : NP A) (hx : ∃ x, A x) (hy : ∃ y, ¬A y)
    (hc : ¬Complete A) : ∃ L, NP L ∧ ¬P L := by
  by_contra hcon
  have hall : ∀ L, NP L → P L := fun L hL => by
    by_contra hP
    exact hcon ⟨L, hL, hP⟩
  apply hc
  refine ⟨hA, fun L hL => ?_⟩
  obtain ⟨f, hf, hfL⟩ := hall L hL
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨fun x => if f x = [true] then a else b, ?_, ?_⟩
  · exact FP.branch (f := fun x _ => f x) (g := fun _ _ => [true]) (h := fun _ _ => a)
      (j := fun _ _ => b) hf (FP.const [true]) (FP.const a) (FP.const b)
  · intro x
    rw [hfL x]
    by_cases h : f x = [true]
    · simp [h, ha]
    · simp [h, hb]

def pad (k : ℕ) (u : W) : W := List.replicate ((u.length + 2) ^ k) false ++ ([true] ++ u)

theorem strip_cand (N : ℕ) (u : W) : strip (List.replicate N false ++ ([true] ++ u)) = u := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

theorem strip_pad (k : ℕ) (u : W) : strip (pad k u) = u := strip_cand _ u

theorem length_pad (k : ℕ) (u : W) :
    (pad k u).length = (u.length + 2) ^ k + 1 + u.length := by
  simp [pad] <;> omega

theorem fp_pad (k : ℕ) : FP (fun x _ => pad k x) :=
  FP.seq (f := fun x y => x ++ y) (g := fun x _ => List.replicate ((x.length + 2) ^ k) false)
    (h := fun x _ => [true] ++ x) FP.append (FP.zeros k)
    (FP.seq (f := fun x y => x ++ y) (g := fun _ _ => [true]) (h := fun x _ => x)
      FP.append (FP.const [true]) FP.fst)

theorem red_trans {L A B : Lang} (h1 : Red L A) (h2 : Red A B) : Red L B := by
  obtain ⟨f, hf, hfL⟩ := h1
  obtain ⟨g, hg, hgA⟩ := h2
  refine ⟨fun x => g (f x), ?_, fun x => (hfL x).trans (hgA (f x))⟩
  exact FP.seq (f := fun x _ => g x) (g := fun x _ => f x) (h := fun x _ => f x) hg hf hf

def padLang (k : ℕ) (A : Lang) : Lang := fun x => pad k (strip x) = x ∧ A (strip x)

theorem red_pad (k : ℕ) (A : Lang) : Red A (padLang k A) := by
  refine ⟨pad k, fp_pad k, fun u => ?_⟩
  simp [padLang, strip_pad]

def vB (k : ℕ) (v : Op) : Op := fun x y => if pad k (strip x) = x then v (strip x) y else [false]

theorem fp_vB (k : ℕ) {v : Op} (hv : FP v) : FP (vB k v) :=
  FP.branch (f := fun x _ => pad k (strip x)) (g := fun x _ => x) (h := fun x y => v (strip x) y)
    (j := fun _ _ => [false])
    (FP.seq (f := fun x _ => pad k x) (g := fun x _ => strip x) (h := fun x _ => strip x)
      (fp_pad k) FP.skip FP.skip)
    FP.fst
    (FP.seq (f := v) (g := fun x _ => strip x) (h := fun _ y => y) hv FP.skip FP.snd)
    (FP.const [false])

theorem verifies_pad (k : ℕ) (A : Lang) (v : Op) (hv : Verifies A v) :
    Verifies (padLang k A) (vB k v) := by
  refine ⟨fp_vB k hv.1, fun x => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := (hv.2 (strip x)).mp h2
    refine ⟨w, ?_⟩
    show (if pad k (strip x) = x then v (strip x) w else [false]) = [true]
    rw [if_pos h1]
    exact hw
  · rintro ⟨w, hw⟩
    change (if pad k (strip x) = x then v (strip x) w else [false]) = [true] at hw
    by_cases h1 : pad k (strip x) = x
    · rw [if_pos h1] at hw
      exact ⟨h1, (hv.2 (strip x)).mpr ⟨w, hw⟩⟩
    · rw [if_neg h1] at hw
      exact absurd hw (by decide)

theorem cert_pad (d : ℕ) (v : Op)
    (hd : ∀ x w, v x w = [true] → w.length ≤ (x.length + 2) ^ d) :
    ∀ x w, vB (2 * d + 2) v x w = [true] → w.length ≤ x.length.sqrt := by
  intro x w h
  change (if pad (2 * d + 2) (strip x) = x then v (strip x) w else [false]) = [true] at h
  by_cases h1 : pad (2 * d + 2) (strip x) = x
  · rw [if_pos h1] at h
    have hw := hd _ _ h
    rw [← h1, length_pad]
    refine le_trans hw (Nat.le_sqrt.mpr ?_)
    have hpos : (strip x).length + 2 > 0 := by omega
    calc ((strip x).length + 2) ^ d * ((strip x).length + 2) ^ d
        = ((strip x).length + 2) ^ (2 * d) := by ring
      _ ≤ ((strip x).length + 2) ^ (2 * d + 2) := Nat.pow_le_pow_right hpos (by omega)
      _ ≤ ((strip x).length + 2) ^ (2 * d + 2) + 1 + (strip x).length := by omega
  · rw [if_neg h1] at h
    exact absurd h (by decide)

def enc : W → ℕ
  | [] => 1
  | false :: u => 2 * enc u
  | true :: u => 2 * enc u + 1

theorem enc_pos (u : W) : 0 < enc u := by
  induction u with
  | nil => simp [enc]
  | cons b u ih =>
    cases b
    · simp only [enc]
      omega
    · simp only [enc]
      omega

theorem enc_lt (u : W) : enc u < 2 ^ (u.length + 1) := by
  induction u with
  | nil => simp [enc]
  | cons b u ih =>
    rw [List.length_cons, pow_succ]
    cases b
    · simp only [enc]
      omega
    · simp only [enc]
      omega

theorem enc_inj : ∀ u u' : W, enc u = enc u' → u = u' := by
  intro u
  induction u with
  | nil =>
    intro u' h
    cases u' with
    | nil => rfl
    | cons b u' =>
      have := enc_pos u'
      cases b <;> simp only [enc] at h <;> omega
  | cons b u ih =>
    intro u' h
    cases u' with
    | nil =>
      have := enc_pos u
      cases b <;> simp only [enc] at h <;> omega
    | cons b' u' =>
      cases b <;> cases b' <;> simp only [enc] at h
      all_goals first
        | omega
        | rw [ih u' (by omega)]

theorem census (d : ℕ) (A : Lang) (n : ℕ) (S : Finset W)
    (hS : ∀ x ∈ S, padLang (2 * d + 2) A x ∧ x.length ≤ n) :
    S.card ≤ 2 ^ (n.sqrt + 1) := by
  have key : ∀ x ∈ S, (strip x).length ≤ n.sqrt := by
    intro x hx
    obtain ⟨⟨h1, _⟩, h2⟩ := hS x hx
    rw [← h1, length_pad] at h2
    apply Nat.le_sqrt.mpr
    have hpos : (strip x).length + 2 > 0 := by omega
    calc (strip x).length * (strip x).length
        ≤ ((strip x).length + 2) * ((strip x).length + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = ((strip x).length + 2) ^ 2 := (pow_two _).symm
      _ ≤ ((strip x).length + 2) ^ (2 * d + 2) := Nat.pow_le_pow_right hpos (by omega)
      _ ≤ n := by omega
  calc S.card ≤ (Finset.range (2 ^ (n.sqrt + 1))).card := by
        apply Finset.card_le_card_of_injOn (fun x => enc (strip x))
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_range]
          show enc (strip x) < 2 ^ (n.sqrt + 1)
          have h1 := enc_lt (strip x)
          have h2 : 2 ^ ((strip x).length + 1) ≤ 2 ^ (n.sqrt + 1) :=
            Nat.pow_le_pow_right (by omega) (by have := key x hx; omega)
          omega
        · intro x hx y hy hxy
          have h1 := (hS x hx).1.1
          have h2 := (hS y hy).1.1
          have h3 := enc_inj _ _ hxy
          rw [← h1, ← h2, h3]
    _ = 2 ^ (n.sqrt + 1) := Finset.card_range _

theorem part2 (A : Lang) (hA : Complete A) : ∃ B, Complete B ∧ Red A B ∧
    (∀ n : ℕ, ∀ S : Finset W, (∀ x ∈ S, B x ∧ x.length ≤ n) →
      S.card ≤ 2 ^ (n.sqrt + 1)) ∧
    (∃ v, Verifies B v ∧ ∀ x w, v x w = [true] → w.length ≤ x.length.sqrt) := by
  obtain ⟨⟨v, hv, d, hd⟩, hred⟩ := hA
  have hver := verifies_pad (2 * d + 2) A v hv
  have hcert := cert_pad d v hd
  refine ⟨padLang (2 * d + 2) A,
    ⟨⟨vB (2 * d + 2) v, hver, 1, ?_⟩, fun L hL => red_trans (hred L hL) (red_pad _ A)⟩,
    red_pad _ A, fun n S hS => census d A n S hS, vB (2 * d + 2) v, hver, hcert⟩
  intro x w h
  have h1 := hcert x w h
  have h2 := Nat.sqrt_le_self x.length
  rw [pow_one]
  omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_206807.main :=
  ⟨fun A hA hx hy hc => Sol.part1 A hA hx hy hc, fun A hA => Sol.part2 A hA⟩
